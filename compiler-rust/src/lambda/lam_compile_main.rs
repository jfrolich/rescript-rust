//! The JS-backend Lambda simplification pipeline over the Lambda arena.
//!
//! Port of `compiler/core/lam_compile_main.ml:148-200` and
//! `Lam_coercion.coerce_and_group_big_lambda` (lam_coercion.ml:82-208). Each
//! pass reads and appends to one [`LamArena`]; a pass that leaves a subterm
//! unchanged returns its handle, as OCaml's physical sharing does.

use ahash::{AHashMap, AHashSet};

use crate::cmi::persistent_env::CmjExportArity;
use crate::ident::Ident;
use crate::lambda::arena::{IdentId, Lam, LamArena, LamList, Node};
use crate::lambda::lam_analysis::no_side_effects;
use crate::lambda::lam_arity::Arity;
use crate::lambda::lam_compat::{FieldDbgInfo, LetKind};
use crate::lambda::lam_compile_context::RecFlag;
use crate::lambda::lam_pass_collect::{
    ExternalArityResolver, KnownArities, Query, collect_info, element_of_lambda, get_arity,
};
use crate::lambda::lam_pass_deep_flatten::deep_flatten;
use crate::lambda::lam_pass_exits::simplify_exits;
use crate::lambda::lam_pass_lets_dce::simplify_lets;
use crate::lambda::lam_pass_remove_alias::ExternalInlineResolver;
use crate::lambda::lam_pass_remove_alias::simplify_alias;
use crate::lambda::lam_primitive::{Mutable, Primitive};
use crate::lambda::lam_stats::{Element, IdKind, LamStats};
use crate::lambda::lam_tag_info::TagInfo;
use crate::lambda::{FlatMakePath, LamLoc, lam_pass_guard_raises, lam_pass_sroa};

/// The simplified program and the `Lam_stats.t` it was simplified with
/// (lam_coercion.ml:200-208). CMJ export arities are read from the final
/// metadata rather than recollected.
pub struct Simplified {
    /// The arena holding the simplified program.
    pub arena: LamArena,
    /// The simplified program.
    pub lam: Lam,
    /// The metadata the program was simplified with.
    pub meta: LamStats,
}

/// The idents of the module-export `Pmakeblock` at the end of the top-level
/// `let`/`let rec`/sequence spine, with its arguments.
pub(crate) fn module_export(a: &LamArena, mut lam: Lam) -> Option<(&[Ident], &[Lam])> {
    loop {
        match a.node(lam) {
            Node::Let { body, .. } | Node::LetRec { body, .. } | Node::Sequence(_, body) => {
                lam = body
            }
            Node::Prim { .. } => {
                return match a.as_prim(lam)? {
                    (Primitive::Pmakeblock(TagInfo::ModuleExport(ids), _), args, _) => {
                        Some((ids, args))
                    }
                    _ => None,
                };
            }
            _ => return None,
        }
    }
}

/// lam_compile_main.ml:148-200, then `Lam_coercion.handle_exports`.
pub fn simplify_for_js_backend(
    lam: &crate::lambda::Lambda,
    jsx_preserve: bool,
    external_inline: &mut ExternalInlineResolver<'_>,
    external_arity: &mut ExternalArityResolver<'_>,
    flat_make_paths: &[FlatMakePath],
) -> Simplified {
    let mut a = LamArena::with_capacity(1024);
    let lam = a.import(lam);
    simplify_in_arena(a, lam, jsx_preserve, external_inline, external_arity, flat_make_paths)
}

/// [`simplify_for_js_backend`] over a program already in `a`.
pub fn simplify_in_arena(
    mut a: LamArena,
    lam: Lam,
    jsx_preserve: bool,
    external_inline: &mut ExternalInlineResolver<'_>,
    external_arity: &mut ExternalArityResolver<'_>,
    flat_make_paths: &[FlatMakePath],
) -> Simplified {
    // `meta` is built once with the `Translmod.transl_implementation`
    // exports (lam_compile_main.ml:150-153), which the lowered Lambda carries
    // in its module-export block.
    let exports = module_export(&a, lam)
        .map(|(ids, _)| ids.to_vec())
        .unwrap_or_default();
    let mut meta = LamStats::new(exports);
    // OCaml's `Ident.rename` reads the global `Ident.currentstamp`; start the
    // shared counter past every stamp of the program.
    meta.id_gen.set_current_stamp(a.ident_stamp_bound());
    let id_gen = meta.id_gen.clone();
    let a = &mut a;

    // lam_compile_main.ml:148
    let lam = deep_flatten(a, lam, &id_gen);
    // lam_compile_main.ml:159
    let lam = simplify_exits(a, lam, &id_gen);
    // lam_compile_main.ml:161-167
    collect_info(a, &mut meta, lam, Query::Ask, external_arity);
    let lam = simplify_alias(a, &mut meta, lam, jsx_preserve, external_inline);
    // lam_compile_main.ml:169-174
    let lam = deep_flatten(a, lam, &id_gen);
    collect_info(a, &mut meta, lam, Query::Ask, external_arity);
    let lam = simplify_alias(a, &mut meta, lam, jsx_preserve, external_inline);
    // lam_compile_main.ml:337-341
    let lam = deep_flatten(a, lam, &id_gen);
    let lam = simplify_exits(a, lam, &id_gen);
    collect_info(a, &mut meta, lam, Query::Ask, external_arity);
    let lam = simplify_alias(a, &mut meta, lam, jsx_preserve, external_inline);
    // lam_compile_main.ml:193
    let lam = simplify_lets(a, lam);
    // Scalar replacement of local mutable blocks.
    let lam = lam_pass_sroa::simplify(a, lam, &id_gen);
    // lam_compile_main.ml:200
    let lam = simplify_exits(a, lam, &id_gen);
    // Last, after every pass that can produce `if a then raise e else c`.
    let lam = lam_pass_guard_raises::guard_raises(a, lam);
    // lam_compile_main.ml:212, lam_coercion.ml:196
    let lam = handle_exports(a, &mut meta, lam, flat_make_paths.is_empty(), external_arity);
    let arena = std::mem::take(a);
    let mut simplified = Simplified { arena, lam, meta };
    add_flat_make_aliases(&mut simplified, flat_make_paths);
    simplified
}

/// `Lam_coercion.handle_exports` (lam_coercion.ml:82-172) on the trailing
/// module-export block. OCaml splits the program into `Lam_group.t`s and
/// binds every export argument that is not a same-named variable to a fresh
/// group; the JS compiler here walks one term, so those groups become `let`s
/// just outside the block, the first export's outermost.
///
/// `ends`: no flat `make` alias follows the program. OCaml has the aliases
/// among the groups when it joins them (lam_compile_main.ml:372), so an
/// expression before one is a statement of its own.
fn handle_exports(
    a: &mut LamArena,
    meta: &mut LamStats,
    lam: Lam,
    ends: bool,
    external_arity: &mut ExternalArityResolver<'_>,
) -> Lam {
    let mut groups = Vec::new();
    let last = toplevel_groups(a, &mut groups, lam);
    remove_unreachable(a, &mut groups, last);
    let mut result = bind_exports(a, meta, last, external_arity);
    if ends && matches!(a.node(result), Node::Prim { .. }) {
        join_last_expressions(a, &mut groups);
    }
    for group in groups.into_iter().rev() {
        result = match group {
            Group::Single(kind, id, value) => a.let_with(kind, id, value, result),
            Group::Recursive(ids, values) => a.letrec_with(ids, values, result),
            Group::Nop(first) => a.seq_raw(first, result),
        };
    }
    result
}

/// `Js_output.concat` (js_output.ml:140-142) joins the groups from the last one
/// on, so a pure expression with no statement after it is the end of a comma
/// that starts with an effect, and stays in it: `f(1); r.a` reads `a`. Makes one
/// group of the expressions that end the program, back to the last one that is
/// an application: it has an effect, so what is before it cannot change what
/// stays. The arena counts the joins: each statement keeps a counter of loop
/// labels of its own (lam_compile_main.ml:53-63). One step per group joined,
/// none for a program that ends in an application.
fn join_last_expressions(a: &mut LamArena, groups: &mut Vec<Group>) {
    while let [.., Group::Nop(before), Group::Nop(last)] = groups[..] {
        let first = match a.node(last) {
            Node::Sequence(first, _) => first,
            _ => last,
        };
        if matches!(a.node(first), Node::Apply { .. }) {
            return;
        }
        groups.pop();
        let joined = a.join_statements(before, last);
        *groups.last_mut().expect("the group before") = Group::Nop(joined);
    }
}

/// `Lam_dce.remove` (lam_dce.ml:41-90), called where OCaml calls it: on the
/// groups of the coerced program (lam_coercion.ml:167), after the last Lambda
/// pass and before the flat `make` aliases and the lowering. Drops the toplevel
/// functions, aliases and other pure bindings that nothing reaches, see
/// [`unreached`]; a statement stays, a pure one too (lam_dce.ml:82).
///
/// Cost: that of [`unreached`], and one step per binding when it finds one.
fn remove_unreachable(a: &mut LamArena, groups: &mut Vec<Group>, last: Lam) {
    let unnamed = unreached(a, groups, last, &mut 0);
    if unnamed.left == 0 {
        return;
    }
    groups.retain_mut(|group| match *group {
        Group::Single(_, id, _) => !unnamed.holds(a.ident(id)),
        Group::Nop(_) => true,
        Group::Recursive(ids, values) => {
            let values = a.list(values);
            let bindings = a
                .ident_run(ids, values.len())
                .iter()
                .copied()
                .zip(values.iter().copied());
            let kept: Vec<_> = bindings
                .filter(|(id, _)| !unnamed.holds(*id))
                .collect();
            if kept.len() != values.len() && !kept.is_empty() {
                let (ids, values) = a.bindings(&kept);
                *group = Group::Recursive(ids, values);
            }
            !kept.is_empty()
        }
    });
}

/// `Lam_dce.transitive_closure` (lam_dce.ml:25-39) from the roots of `remove`:
/// the bindings it does not visit, each with its value. The roots are the
/// arguments of the export block `last`, the values of `Strict` and `Variable`
/// bindings and of recursive ones that are no function, and the statements with
/// an effect. A simplified program has unreached bindings only in recursive
/// groups, and where only they, an alias or a pure statement name them.
///
/// Cost: three steps per toplevel binding, one step per export, and the empty
/// table: one entry per stamp between the lowest and the highest of the
/// functions, aliases and `StrictOpt` bindings. A module that exports all of
/// these is done then, no value read. Another one reads the values reached, one
/// step per node (`steps`) and one read of the table per variable, until each
/// binding was named: a module without an unreached binding stops at the first
/// use of the last one, one with an unreached binding reads all.
fn unreached(a: &LamArena, groups: &[Group], last: Lam, steps: &mut usize) -> Unnamed {
    let mut unnamed = Unnamed::between(a, groups);
    if unnamed.entries.is_empty() {
        return unnamed;
    }
    for group in groups {
        group.bindings(a, |id, value, droppable| {
            if droppable {
                unnamed.add(id, value);
            }
        });
    }
    let mut work = Vec::with_capacity(groups.len());
    // The exports before any value: most bindings are exported. A term that is
    // no program can end in a variable in place of the block.
    let mut export = |export| match a.node(export) {
        Node::Var(id) => work.extend(unnamed.take(a.ident(id))),
        _ => work.push(export),
    };
    match a.node(last) {
        Node::Var(_) => export(last),
        _ => a.iter_children(last, export),
    }
    if unnamed.left == 0 {
        return unnamed;
    }
    for group in groups {
        if let Group::Nop(first) = *group
            && !no_side_effects(a, first)
        {
            work.push(first);
        }
        group.bindings(a, |_, value, droppable| {
            if !droppable {
                work.push(value);
            }
        });
    }
    while unnamed.left != 0 {
        let Some(lam) = work.pop() else { break };
        *steps += 1;
        if let Node::Var(id) | Node::Assign { id, .. } = a.node(lam) {
            work.extend(unnamed.take(a.ident(id)));
        }
        a.iter_children(lam, |child| work.push(child));
    }
    unnamed
}

/// Toplevel bindings that nothing named yet, each with its value, by stamp: a
/// bound variable has one, and is that stamp (`Ident::same`).
struct Unnamed {
    /// The stamp of the first entry.
    low: i32,
    /// By stamp the position in `values` and one more, or 0: all zeros at
    /// first, which an allocation gives without a write per entry.
    entries: Vec<u32>,
    values: Vec<Lam>,
    /// The entries that are not 0.
    left: usize,
}

impl Unnamed {
    /// The empty table for the droppable bindings of `groups`. One step per
    /// binding, and one table of zeros.
    fn between(a: &LamArena, groups: &[Group]) -> Self {
        let (mut low, mut high, mut count) = (i32::MAX, i32::MIN, 0);
        for group in groups {
            group.bindings(a, |id, _, droppable| {
                if droppable {
                    low = low.min(id.stamp());
                    high = high.max(id.stamp());
                    count += 1;
                }
            });
        }
        let entries = if count == 0 { 0 } else { high.abs_diff(low) as usize + 1 };
        Self { low, entries: vec![0; entries], values: Vec::with_capacity(count), left: 0 }
    }

    /// The entry of `id`; past the end for a variable outside the range. O(1).
    #[inline]
    fn at(&self, id: Ident) -> usize {
        id.stamp().wrapping_sub(self.low) as u32 as usize
    }

    /// O(1).
    #[inline]
    fn add(&mut self, id: Ident, value: Lam) {
        let at = self.at(id);
        self.values.push(value);
        self.left += usize::from(self.entries[at] == 0);
        self.entries[at] = self.values.len() as u32;
    }

    /// The value of `id` when this is the first time it is named. O(1).
    #[inline]
    fn take(&mut self, id: Ident) -> Option<Lam> {
        let at = self.at(id);
        let position = std::mem::take(self.entries.get_mut(at)?).checked_sub(1)?;
        self.left -= 1;
        Some(self.values[position as usize])
    }

    /// O(1).
    fn holds(&self, id: Ident) -> bool {
        self.entries.get(self.at(id)).is_some_and(|entry| *entry != 0)
    }
}

/// A toplevel group (`Lam_group.t`).
enum Group {
    Single(LetKind, IdentId, Lam),
    Recursive(IdentId, LamList),
    Nop(Lam),
}

impl Group {
    /// The variables the group binds, each with its value and whether the
    /// binding goes when nothing names it: a function, an alias, a pure value
    /// (lam_dce.ml:41-90). One step per binding.
    #[inline]
    fn bindings(&self, a: &LamArena, mut f: impl FnMut(Ident, Lam, bool)) {
        match *self {
            Group::Single(kind, id, value) => {
                f(a.ident(id), value, matches!(kind, LetKind::Alias | LetKind::StrictOpt));
            }
            Group::Recursive(ids, values) => {
                let values = a.list(values);
                for (id, value) in a.ident_run(ids, values.len()).iter().zip(values) {
                    f(*id, *value, matches!(a.node(*value), Node::Function { .. }));
                }
            }
            Group::Nop(_) => {}
        }
    }
}

/// `Lam_coercion.flatten` (lam_coercion.ml:174-184): the bindings and
/// sequences on the toplevel spine of `lam`, those in a bound value and in the
/// head of a sequence too, appended to `groups`; gives what is left. One step
/// per group; recursive only in the nesting of values and heads.
fn toplevel_groups(a: &LamArena, groups: &mut Vec<Group>, mut lam: Lam) -> Lam {
    loop {
        match a.node(lam) {
            Node::Let {
                kind,
                id,
                value,
                body,
            } => {
                let value = toplevel_groups(a, groups, value);
                groups.push(Group::Single(kind, id, value));
                lam = body;
            }
            Node::LetRec { ids, values, body } => {
                groups.push(Group::Recursive(ids, values));
                lam = body;
            }
            Node::Sequence(first, second) => {
                let first = toplevel_groups(a, groups, first);
                // `Lam_group.nop_cons` (lam_group.ml:36-39).
                if !matches!(
                    a.node(first),
                    Node::Var(_) | Node::Const(_) | Node::Function { .. }
                ) {
                    groups.push(Group::Nop(first));
                }
                lam = second;
            }
            _ => return lam,
        }
    }
}

/// `Lam_coercion.handle_exports` on the trailing module-export block `lam`.
/// O(exports), plus `get_arity` of each that is no variable; any other term is
/// given back.
fn bind_exports(
    a: &mut LamArena,
    meta: &mut LamStats,
    lam: Lam,
    external_arity: &mut ExternalArityResolver<'_>,
) -> Lam {
    match a.node(lam) {
        Node::Prim { args, info }
            if matches!(
                a.prim_payload(info).primitive,
                Primitive::Pmakeblock(TagInfo::ModuleExport(_), _)
            ) =>
        {
            let p = a.prim_payload(info);
            let Primitive::Pmakeblock(TagInfo::ModuleExport(export_ids), mutable_) = &p.primitive
            else {
                unreachable!("guarded by the match arm")
            };
            let (export_ids, mutable_, loc) = (export_ids.clone(), *mutable_, p.loc);
            let args = a.list_vec(args);
            let mut new_args = Vec::with_capacity(args.len());
            let mut new_ids = Vec::with_capacity(export_ids.len());
            let mut hoisted = Vec::new();
            for (export_id, arg) in export_ids.into_iter().zip(args) {
                match a.as_var(arg) {
                    // lam_coercion.ml:100-111
                    Some(id) if id.name() == export_id.name() => {
                        new_ids.push(id);
                        new_args.push(arg);
                    }
                    // lam_coercion.ml:112-121
                    Some(id) => {
                        let new_id = export_id.rename(&meta.id_gen);
                        if let Some(kind) = meta.ident_tbl.get(&id).cloned() {
                            meta.ident_tbl.insert(new_id, kind);
                        }
                        new_ids.push(new_id);
                        new_args.push(a.var(new_id));
                        hoisted.push((new_id, arg, LetKind::Alias));
                    }
                    // lam_coercion.ml:122-157
                    None => {
                        let new_id = export_id.rename(&meta.id_gen);
                        // Asked here, before anything is lowered.
                        let arity = get_arity(a, &meta.ident_tbl, &KnownArities::new(), arg, Query::Ask, external_arity);
                        if !arity.first_arity_na() {
                            let lambda = matches!(a.node(arg), Node::Function { .. })
                                .then_some((arg, RecFlag::NonRec));
                            meta.ident_tbl
                                .insert(new_id, IdKind::FunctionId { arity, lambda });
                        }
                        new_ids.push(new_id);
                        new_args.push(a.var(new_id));
                        hoisted.push((new_id, arg, LetKind::Strict));
                    }
                }
            }
            // lam_coercion.ml:200-205
            meta.exports = new_ids.clone();
            meta.export_idents = new_ids.iter().copied().collect();
            let mut result = a.prim_raw(
                Primitive::Pmakeblock(TagInfo::ModuleExport(new_ids), mutable_),
                &new_args,
                loc,
            );
            for (id, value, kind) in hoisted.into_iter().rev() {
                result = a.let_(kind, id, value, result);
            }
            result
        }
        _ => lam,
    }
}

/// `Lam_compile_main.flat_make_aliases`, appended as `Single (Alias, id,
/// lam)` groups after coercion: every nested `make` of the final signature is
/// also exported under its flat name (see `Translmod.implementation`). The
/// alias resolves the source path through toplevel aliases and known module
/// blocks. When that ends at a toplevel binding, the alias names it
/// (`let A$B$make = make`), which bundlers can drop when it is unused. When it
/// ends at a module of another compilation unit, possibly awaited, the alias
/// reads that unit's flat export (`let A$make = Other.B$make`), so a
/// re-exported client component never reads `make` from a client reference.
/// Otherwise it reads the value through the module objects. The paths carry
/// the runtime field positions, which a coerced module block shares with its
/// signature. The name check that raises in OCaml runs at the end of
/// translation (`RawLambdaConverter::check_flat_make_exports`).
fn add_flat_make_aliases(s: &mut Simplified, paths: &[FlatMakePath]) {
    if paths.is_empty() {
        return;
    }
    let a = &mut s.arena;
    let mut groups: AHashMap<Ident, Lam> = AHashMap::new();
    collect_groups(a, s.lam, &mut groups);
    let exports: Vec<Ident> = module_export(a, s.lam)
        .map(|(ids, _)| ids.to_vec())
        .unwrap_or_default();
    let mut aliases = Vec::with_capacity(paths.len());
    for path in paths {
        if let Some(alias) = flat_make_alias(a, path, &exports, &groups, &s.meta.id_gen) {
            aliases.push(alias);
        }
    }
    s.lam = append_aliases(a, s.lam, &aliases);
    let ids: Vec<Ident> = aliases.iter().map(|(id, _)| *id).collect();
    s.meta.exports.extend(ids.iter().copied());
    s.meta.export_idents.extend(ids);
}

/// `resolve` follows a toplevel binding bound to `Lvar`, `Lglobal_module`, a
/// module field read or a block.
fn is_followed_binding(a: &LamArena, bound: Lam) -> bool {
    match a.node(bound) {
        Node::Var(_) | Node::GlobalModule(_) => true,
        Node::Prim { info, .. } => matches!(
            a.prim_payload(info).primitive,
            Primitive::Pfield(_, FieldDbgInfo::Module { .. }) | Primitive::Pmakeblock(_, _)
        ),
        _ => false,
    }
}

/// One alias of `Lam_compile_main.flat_make_aliases`: the flat export
/// identifier and the value it is bound to. `None` when the path does not
/// start at an export, which the translation check has already reported.
fn flat_make_alias(
    a: &mut LamArena,
    path: &FlatMakePath,
    exports: &[Ident],
    groups: &AHashMap<Ident, Lam>,
    id_gen: &crate::context::IdGenerator,
) -> Option<(Ident, Lam)> {
    /// Reads only toplevel bindings and other compilation units, so it can
    /// be evaluated again in the alias.
    fn is_path(a: &LamArena, lam: Lam, groups: &AHashMap<Ident, Lam>) -> bool {
        match a.node(lam) {
            Node::Var(id) => groups.contains_key(&a.ident(id)),
            Node::GlobalModule(_) => true,
            Node::Prim { .. } => match a.as_prim(lam) {
                Some((Primitive::Pfield(_, FieldDbgInfo::Module { .. }), [base], _)) => {
                    is_path(a, *base, groups)
                }
                _ => false,
            },
            _ => false,
        }
    }
    /// Follows toplevel bindings that hold a module or an alias, and reads of
    /// known module block fields.
    fn resolve(
        a: &mut LamArena,
        seen: &AHashSet<Ident>,
        lam: Lam,
        groups: &AHashMap<Ident, Lam>,
    ) -> Lam {
        match a.node(lam) {
            Node::Var(id) => {
                let id = a.ident(id);
                if seen.contains(&id) {
                    return lam;
                }
                match groups
                    .get(&id)
                    .copied()
                    .filter(|bound| is_followed_binding(a, *bound))
                {
                    Some(bound) => {
                        let mut seen = seen.clone();
                        seen.insert(id);
                        resolve(a, &seen, bound, groups)
                    }
                    None => lam,
                }
            }
            Node::Prim { .. } => {
                let Some((
                    primitive @ Primitive::Pfield(pos, FieldDbgInfo::Module { name }),
                    [base],
                    loc,
                )) = a.as_prim(lam)
                else {
                    return lam;
                };
                let (primitive, pos, name, base, loc) =
                    (primitive.clone(), *pos, *name, *base, loc);
                let base = resolve(a, seen, base, groups);
                if let Some((Primitive::Pmakeblock(TagInfo::Module(names), _), args, _)) =
                    a.as_prim(base)
                    && let Ok(index) = usize::try_from(pos)
                    && names.get(index).is_some_and(|field| *field == name)
                {
                    let field = args[index];
                    return resolve(a, seen, field, groups);
                }
                a.prim(primitive, &[base], loc)
            }
            _ => lam,
        }
    }

    let names = path
        .iter()
        .map(|step| step.name.as_str())
        .collect::<Vec<_>>();
    let name = crate::lambda::flat_export_name(&names);
    // `Map_string` built by folding the exports left to right: a later
    // export of the same name wins.
    let top_id = exports.iter().rev().find(|id| id.name() == names[0])?;
    // `Location.in_file (Location.get_input_name ())`: a ghost location,
    // without a source mapping.
    let mut read = a.var(*top_id);
    for step in &path[1..] {
        read = a.prim(
            Primitive::Pfield(
                step.pos,
                FieldDbgInfo::Module {
                    name: crate::name::Name::new(&step.name),
                },
            ),
            &[read],
            LamLoc::NONE,
        );
    }
    let resolved = resolve(a, &AHashSet::new(), read, groups);
    let alias = if is_path(a, resolved, groups) {
        resolved
    } else {
        read
    };
    Some((id_gen.create(&name), alias))
}

/// `Lam_compile_main.is_awaited_unit`: `await import(Unit)` of a whole
/// compilation unit.
fn is_awaited_unit(a: &LamArena, lam: Lam) -> bool {
    let Some((Primitive::Pawait, [import], _)) = a.as_prim(lam) else {
        return false;
    };
    matches!(
        a.as_prim(*import),
        Some((Primitive::Pimport(source), _, _))
            if matches!(
                source.as_ref(),
                crate::lambda::lam_primitive::ImportSource::ImportModule { path, .. }
                    if path.is_empty()
            )
    )
}

/// `Lam_compile_main.awaited_units` (see `Lam_stats.awaited_units`): every
/// local bound to an awaited compilation unit, at any depth. One step per node
/// of `lam`, none in a program without `import(...)`.
pub fn awaited_units(a: &LamArena, lam: Lam) -> AHashSet<Ident> {
    fn collect(a: &LamArena, lam: Lam, units: &mut AHashSet<Ident>) {
        if let Node::Let { id, value, .. } = a.node(lam)
            && is_awaited_unit(a, value)
        {
            units.insert(a.ident(id));
        }
        a.iter_children(lam, |child| collect(a, child, units));
    }
    let mut units = AHashSet::new();
    if a.may_import() {
        collect(a, lam, &mut units);
    }
    units
}

fn collect_groups(a: &LamArena, mut lam: Lam, groups: &mut AHashMap<Ident, Lam>) {
    loop {
        match a.node(lam) {
            Node::Let {
                id, value, body, ..
            } => {
                groups.insert(a.ident(id), value);
                lam = body;
            }
            Node::LetRec { ids, values, body } => {
                let values = a.list(values);
                for (id, value) in a.ident_run(ids, values.len()).iter().zip(values) {
                    groups.insert(*id, *value);
                }
                lam = body;
            }
            Node::Sequence(_, body) => lam = body,
            _ => return,
        }
    }
}

fn append_aliases(a: &mut LamArena, lam: Lam, aliases: &[(Ident, Lam)]) -> Lam {
    match a.node(lam) {
        Node::Let {
            kind,
            id,
            value,
            body,
        } => {
            let body = append_aliases(a, body, aliases);
            a.let_with(kind, id, value, body)
        }
        Node::LetRec { ids, values, body } => {
            let body = append_aliases(a, body, aliases);
            a.letrec_with(ids, values, body)
        }
        Node::Sequence(first, second) => {
            let second = append_aliases(a, second, aliases);
            a.seq_raw(first, second)
        }
        Node::Prim { args, info } => {
            let p = a.prim_payload(info);
            let Primitive::Pmakeblock(TagInfo::ModuleExport(ids), mutable_) = &p.primitive else {
                return lam;
            };
            let (mut ids, mutable_, loc) = (ids.clone(), *mutable_, p.loc);
            let mut args = a.list_vec(args);
            ids.extend(aliases.iter().map(|(id, _)| *id));
            for (id, _) in aliases {
                args.push(a.var(*id));
            }
            let mut result = a.prim(
                Primitive::Pmakeblock(TagInfo::ModuleExport(ids), mutable_),
                &args,
                loc,
            );
            for (id, value) in aliases.iter().rev() {
                result = a.let_(LetKind::Alias, *id, *value, result);
            }
            result
        }
        _ => lam,
    }
}

/// The export of the `Pmakeblock` `block`: `arity` of each element, with the
/// tag of a record, whose fields a reader names. One step per element, and a
/// copy of the names.
fn block_arities(a: &LamArena, block: Lam, arity: impl FnMut(Lam) -> Arity) -> CmjExportArity {
    let Some((Primitive::Pmakeblock(tag, _), args, _)) = a.as_prim(block) else {
        unreachable!("the arities of a term that is not a block")
    };
    let arities = args.iter().copied().map(arity).collect();
    match tag.record_fields() {
        Some(_) => CmjExportArity::Record(Box::new(tag.clone()), arities),
        None => CmjExportArity::Submodule(arities),
    }
}

#[cfg(test)]
thread_local! {
    /// Bindings [`ExportValues::of`] looked up on this thread.
    static EXPORT_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The exports of a simplified program and the values they stand for.
pub(crate) struct ExportValues<'a> {
    /// The exported identifiers, in export order.
    pub(crate) ids: &'a [Ident],
    /// For each of `ids`, the value of the last top-level binding of the
    /// variable the export names; the export argument itself when it is no
    /// variable or nothing binds it.
    ///
    /// OCaml's `export_map` keeps the first binding and none of a `let rec`
    /// (lam_coercion.ml:161-172). An identifier is bound once, so first and
    /// last are the same.
    pub(crate) values: Vec<Lam>,
}

impl<'a> ExportValues<'a> {
    /// `None` when `lam` does not end in a module-export block.
    ///
    /// O(top-level items + exports): two walks along the spine, the first to
    /// its end, and one table lookup per binding. Allocates the table and the
    /// values, both of the size of the exports.
    pub(crate) fn of(a: &'a LamArena, mut lam: Lam) -> Option<Self> {
        let (ids, args) = module_export(a, lam)?;
        let mut values = args.to_vec();
        // From a bound identifier to its place in the export list. A hash map:
        // that list goes from place to identifier only, and an identifier
        // carries no index but a stamp, which is sparse.
        let mut slots: AHashMap<Ident, usize> = AHashMap::with_capacity(args.len());
        for (slot, &arg) in args.iter().enumerate() {
            if let Some(id) = a.as_var(arg) {
                // `bind_exports` keeps the variable of an export that has the
                // variable's name and makes a new one for any other, and the
                // names of a unit's exports differ.
                let twice = slots.insert(id, slot);
                debug_assert!(twice.is_none(), "{id:?} is exported under two names");
            }
        }
        // Bindings come in program order, so the last one of an identifier
        // stays.
        let mut bind = |id: Ident, value: Lam| {
            #[cfg(test)]
            EXPORT_STEPS.with(|steps| steps.set(steps.get() + 1));
            if let Some(&slot) = slots.get(&id) {
                values[slot] = value;
            }
        };
        loop {
            match a.node(lam) {
                Node::Let {
                    id, value, body, ..
                } => {
                    bind(a.ident(id), value);
                    lam = body;
                }
                Node::LetRec { ids, values, body } => {
                    let values = a.list(values);
                    for (id, value) in a.ident_run(ids, values.len()).iter().zip(values) {
                        bind(*id, *value);
                    }
                    lam = body;
                }
                Node::Sequence(_, body) => lam = body,
                _ => break,
            }
        }
        Some(Self { ids, values })
    }
}

/// `.cmj` export arities, from `Lam_stats_export.values_of_export`
/// (lam_stats_export.ml:32-49) over the final metadata. `exports` are those of
/// `s`. One step per export and per element of an exported block.
pub(crate) fn cmj_export_arities(
    s: &Simplified,
    exports: &ExportValues<'_>,
    external_arity: &mut ExternalArityResolver<'_>,
) -> AHashMap<String, CmjExportArity> {
    let (a, meta) = (&s.arena, &s.meta);
    let mut arities = AHashMap::new();
    for (export, &value) in exports.ids.iter().zip(&exports.values) {
        let name = export.name().to_string();
        match meta.ident_tbl.get(export) {
            Some(IdKind::FunctionId { arity, .. }) => {
                arities.insert(name, CmjExportArity::Single(arity.clone()));
            }
            Some(IdKind::ImmutableBlock(items)) => {
                let items = items
                    .iter()
                    .map(|item| match item {
                        Element::Na => Arity::na(),
                        Element::SimpleForm(lam) => {
                            get_arity(a, &meta.ident_tbl, &KnownArities::new(), *lam, Query::Read, external_arity)
                        }
                    })
                    .collect();
                arities.insert(name, CmjExportArity::Submodule(items));
            }
            // An `ImmutableBlock` in OCaml, so an element that is no variable,
            // constant or member of a module has no arity.
            Some(IdKind::Record(block)) => {
                let items = block_arities(a, *block, |lam| match element_of_lambda(a, lam) {
                    Element::Na => Arity::na(),
                    Element::SimpleForm(lam) => {
                        get_arity(a, &meta.ident_tbl, &KnownArities::new(), lam, Query::Read, external_arity)
                    }
                });
                arities.insert(name, items);
            }
            _ => {
                if let Some((Primitive::Pmakeblock(_, Mutable::Immutable), ..)) = a.as_prim(value) {
                    let items = block_arities(a, value, |lam| {
                        get_arity(a, &meta.ident_tbl, &KnownArities::new(), lam, Query::Read, external_arity)
                    });
                    arities.insert(name, items);
                }
            }
        }
    }
    arities
}

#[cfg(test)]
mod regression_tests {
    use super::*;
    use crate::ident::IdentFlags;
    use crate::lambda::Lambda;
    fn id(name: &str, stamp: i32) -> Ident {
        Ident::new(name, stamp, IdentFlags::NONE)
    }
    fn step(pos: i32, name: &str) -> crate::lambda::FlatMakeStep {
        crate::lambda::FlatMakeStep {
            pos,
            name: name.into(),
        }
    }
    fn export_node(exports: Vec<Ident>, args: Vec<Lambda>) -> Lambda {
        Lambda::prim(
            Primitive::Pmakeblock(TagInfo::ModuleExport(exports), Mutable::Immutable),
            args,
            LamLoc::NONE,
        )
    }

    fn run(input: Lambda, paths: &[FlatMakePath]) -> Simplified {
        simplify_for_js_backend(&input, false, &mut |_, _| None, &mut |_: &_, _: &str| None, paths)
    }
    fn export_values(result: &Simplified) -> Vec<(Ident, Lambda)> {
        let mut groups = AHashMap::new();
        collect_groups(&result.arena, result.lam, &mut groups);
        let (ids, values) = super::module_export(&result.arena, result.lam).unwrap();
        ids.iter()
            .zip(values)
            .map(|(id, value)| {
                let value = result
                    .arena
                    .as_var(*value)
                    .and_then(|id| groups.get(&id).copied())
                    .unwrap_or(*value);
                (*id, result.arena.export(value))
            })
            .collect()
    }

    /// `let`s of `bindings`, then the export of `exports` as variables.
    fn program(a: &mut LamArena, bindings: &[(Ident, Lam)], exports: &[Ident]) -> Lam {
        let args: Vec<Lam> = exports.iter().map(|id| a.var(*id)).collect();
        let mut lam = a.prim_raw(
            Primitive::Pmakeblock(TagInfo::ModuleExport(exports.to_vec()), Mutable::Immutable),
            &args,
            LamLoc::NONE,
        );
        for (id, value) in bindings.iter().rev() {
            lam = a.let_(LetKind::Strict, *id, *value, lam);
        }
        lam
    }

    #[test]
    fn an_export_stands_for_the_last_binding_of_its_identifier() {
        let mut a = LamArena::with_capacity(16);
        let [first, second, other] = [1, 2, 3].map(|n| {
            let constant = Lambda::const_(crate::lambda::Constant::string(n.to_string()));
            a.import(&constant)
        });
        let (x, same_name, y, unbound) = (id("x", 1), id("x", 2), id("y", 3), id("z", 4));
        let bindings = [(x, first), (y, other), (x, second), (same_name, other)];
        let lam = program(&mut a, &bindings, &[y, x, unbound]);
        let exports = ExportValues::of(&a, lam).unwrap();
        assert_eq!(exports.ids, [y, x, unbound]);
        assert_eq!(exports.values[..2], [other, second]);
        assert_eq!(a.as_var(exports.values[2]), Some(unbound));
        assert!(ExportValues::of(&a, first).is_none());
    }

    /// The walk goes on behind a sequence and a `let rec`, and reads the
    /// bindings of the latter.
    #[test]
    fn an_export_is_found_behind_a_sequence_and_in_a_let_rec() {
        let mut a = LamArena::with_capacity(16);
        let [first, second, third, fourth] = [1, 2, 3, 4].map(|n| {
            let constant = Lambda::const_(crate::lambda::Constant::string(n.to_string()));
            a.import(&constant)
        });
        let (x, f, g, y) = (id("x", 1), id("f", 2), id("g", 3), id("y", 4));
        let lam = program(&mut a, &[(y, fourth)], &[x, f, g, y]);
        let lam = a.letrec(&[(f, second), (g, third)], lam);
        let lam = a.seq_raw(first, lam);
        let lam = a.let_(LetKind::Strict, x, first, lam);
        let exports = ExportValues::of(&a, lam).unwrap();
        assert_eq!(exports.values, [first, second, third, fourth]);
    }

    #[test]
    fn export_values_take_one_step_per_binding() {
        for count in [1_000, 10_000] {
            let mut a = LamArena::with_capacity(16);
            let value = a.import(&Lambda::unit());
            let ids: Vec<Ident> = (1..=count).map(|n| id("v", n)).collect();
            let bindings: Vec<_> = ids.iter().map(|id| (*id, value)).collect();
            let lam = program(&mut a, &bindings, &ids);
            let before = EXPORT_STEPS.with(std::cell::Cell::get);
            let exports = ExportValues::of(&a, lam).unwrap();
            assert!(exports.values.iter().all(|exported| *exported == value));
            let steps = EXPORT_STEPS.with(std::cell::Cell::get) - before;
            assert_eq!(steps, count as usize);
        }
    }

    #[test]
    fn flat_alias_of_another_unit_reads_its_flat_export_path() {
        let module = id("Provider", 1);
        let other = id("Sidebar", 0);
        let input = Lambda::let_(
            LetKind::Alias,
            module,
            Lambda::prim(
                Primitive::Pfield(
                    0,
                    FieldDbgInfo::Module {
                        name: "Provider".into(),
                    },
                ),
                vec![Lambda::global_module(other)],
                LamLoc::NONE,
            ),
            export_node(vec![module], vec![Lambda::var(module)]),
        );
        let result = run(input, &[vec![step(0, "Provider"), step(0, "make")]]);
        let (_, value) = export_values(&result)
            .into_iter()
            .find(|(id, _)| id.name() == "Provider$make")
            .unwrap();
        // `Sidebar.Provider.make`, a path the JS backend reads as the flat
        // export `Sidebar.Provider$make`.
        let Lambda::Lprim(make) = &value else {
            panic!("{value:?}")
        };
        assert!(matches!(
            (&make.primitive, make.args.as_slice()),
            (Primitive::Pfield(0, FieldDbgInfo::Module { name }), [Lambda::Lprim(_)]) if name == "make"
        ));
    }
    #[test]
    fn flat_aliases_follow_the_paths_and_are_exported_in_path_order() {
        let first = id("make", 2);
        let second = id("make", 3);
        let module_a = id("A", 1);
        let module_b = id("B", 4);
        let block = |binding| {
            Lambda::prim(
                Primitive::Pmakeblock(TagInfo::Module(vec!["make".into()]), Mutable::Immutable),
                vec![Lambda::var(binding)],
                LamLoc::NONE,
            )
        };
        let function =
            || Lambda::function_(0, vec![], Lambda::unit(), Default::default(), LamLoc::NONE);
        let input = Lambda::let_(
            LetKind::Strict,
            first,
            function(),
            Lambda::let_(
                LetKind::Strict,
                module_a,
                block(first),
                Lambda::let_(
                    LetKind::Strict,
                    second,
                    function(),
                    Lambda::let_(
                        LetKind::Strict,
                        module_b,
                        block(second),
                        export_node(
                            vec![module_a, module_b],
                            vec![Lambda::var(module_a), Lambda::var(module_b)],
                        ),
                    ),
                ),
            ),
        );
        let result = run(
            input,
            &[
                vec![step(0, "A"), step(0, "make")],
                vec![step(1, "B"), step(0, "make")],
            ],
        );
        let names = result
            .meta
            .exports
            .iter()
            .map(|id| id.name())
            .collect::<Vec<_>>();
        assert_eq!(names[names.len() - 2..], ["A$make", "B$make"]);
        // Each alias resolves through the module block to a toplevel binding.
        for (id, value) in export_values(&result) {
            if id.name().ends_with("$make") {
                assert!(matches!(value, Lambda::Lvar(_)), "{value:?}");
            }
        }
        assert!(
            !super::module_export(&result.arena, result.lam)
                .unwrap()
                .1
                .is_empty()
        );
    }

    /// What `remove_unreachable` keeps of five groups when the exports read
    /// `last`: `t` (strict), `a` (an alias of `t`), and the functions `f` and
    /// `g` of one group, each calling itself, `f` also reading `a`; with
    /// `effect`, a statement that calls `g`.
    fn kept(last: &str, effect: bool) -> Vec<String> {
        let mut a = LamArena::new();
        let (t, alias, f, g) = (id("t", 1), id("a", 2), id("f", 3), id("g", 4));
        let one = a.const_(crate::lambda::lam_constant::Constant::int(1));
        let of_t = a.var(t);
        let (vf, va, vg) = (a.var(f), a.var(alias), a.var(g));
        let body = a.seq_raw(vf, va);
        let (ff, fg) = (function(&mut a, body), function(&mut a, vg));
        let ids = [t, alias].map(|id| a.let_(LetKind::Strict, id, one, one));
        let [t_id, alias_id] = ids.map(|lam| match a.node(lam) {
            Node::Let { id, .. } => id,
            _ => unreachable!(),
        });
        let (ids, values) = a.bindings(&[(f, ff), (g, fg)]);
        let call = a.prim_raw(Primitive::Praise, &[vg], LamLoc::NONE);
        let mut groups = vec![
            Group::Single(LetKind::Strict, t_id, one),
            Group::Single(LetKind::Alias, alias_id, of_t),
            Group::Recursive(ids, values),
            Group::Nop(if effect { call } else { vg }),
        ];
        let last = match last {
            "f" => vf,
            "g" => vg,
            _ => one,
        };
        let last = a.prim_raw(Primitive::Pmakearray, &[last], LamLoc::NONE);
        remove_unreachable(&mut a, &mut groups, last);
        names(&a, &groups)
    }

    /// The variables `groups` bind, in order.
    fn names(a: &LamArena, groups: &[Group]) -> Vec<String> {
        groups
            .iter()
            .flat_map(|group| match *group {
                Group::Single(_, id, _) => vec![a.ident(id).name().to_string()],
                Group::Recursive(ids, values) => a
                    .ident_run(ids, a.list(values).len())
                    .iter()
                    .map(|id| id.name().to_string())
                    .collect(),
                Group::Nop(_) => vec![],
            })
            .collect()
    }

    fn function(a: &mut LamArena, body: Lam) -> Lam {
        a.function_(
            0,
            &[],
            body,
            crate::lambda::FunctionAttribute::default(),
            LamLoc::NONE,
        )
    }

    fn single(a: &mut LamArena, kind: LetKind, id: Ident, value: Lam) -> Group {
        let binding = a.let_(kind, id, value, value);
        let Node::Let { id, .. } = a.node(binding) else {
            unreachable!()
        };
        Group::Single(kind, id, value)
    }

    /// Nothing is exported and one statement assigns `s = () => b`: `s` stays
    /// for the assignment, `b` for the function assigned, `h` for its alias
    /// `b`, `e` for its effect and `j` for `e`. Only `dead` goes.
    #[test]
    fn what_an_assignment_an_alias_or_an_effect_names_stays() {
        let mut a = LamArena::new();
        let [s, h, b, j, e, dead] = [
            ("s", 1),
            ("h", 2),
            ("b", 3),
            ("j", 4),
            ("e", 5),
            ("dead", 6),
        ]
        .map(|(name, stamp)| id(name, stamp));
        let one = a.const_(crate::lambda::lam_constant::Constant::int(1));
        let (vh, vb, vj) = (a.var(h), a.var(b), a.var(j));
        let effect = a.prim_raw(Primitive::Praise, &[vj], LamLoc::NONE);
        let mut groups = Vec::new();
        for (kind, id, value) in [
            (LetKind::StrictOpt, s, one),
            (LetKind::StrictOpt, h, function(&mut a, one)),
            (LetKind::Alias, b, vh),
            (LetKind::StrictOpt, j, function(&mut a, one)),
            (LetKind::Strict, e, effect),
            (LetKind::StrictOpt, dead, function(&mut a, vh)),
        ] {
            groups.push(single(&mut a, kind, id, value));
        }
        let assigned = function(&mut a, vb);
        groups.push(Group::Nop(a.assign(s, assigned)));
        let last = a.prim_raw(Primitive::Pmakearray, &[], LamLoc::NONE);
        remove_unreachable(&mut a, &mut groups, last);
        assert_eq!(names(&a, &groups), ["s", "h", "b", "j", "e"]);
        groups.truncate(3);
        remove_unreachable(&mut a, &mut groups, vb);
        assert_eq!(names(&a, &groups), ["h", "b"]);
    }

    /// `n` functions, each with a body of two nodes: exported, none is read; one
    /// that calls the next, each is read once, up to the last name.
    #[test]
    fn a_module_that_exports_its_functions_reads_no_value() {
        for n in [1_000, 10_000] {
            for chained in [false, true] {
                let mut a = LamArena::new();
                let ids: Vec<_> = (0..n).map(|i| id("f", i + 1)).collect();
                let vars: Vec<_> = ids.iter().map(|id| a.var(*id)).collect();
                let mut groups = Vec::new();
                for i in 0..n as usize {
                    let next = vars[(i + 1) % n as usize];
                    let value = function(&mut a, next);
                    groups.push(single(&mut a, LetKind::StrictOpt, ids[i], value));
                }
                let exports = if chained { &vars[..1] } else { &vars[..] };
                let last = a.prim_raw(Primitive::Pmakearray, exports, LamLoc::NONE);
                let mut steps = 0;
                assert_eq!(unreached(&a, &groups, last, &mut steps).left, 0);
                assert_eq!(steps, if chained { 2 * (n as usize - 1) } else { 0 });
            }
        }
    }

    /// `n` expressions without an effect of their own at the end of a program:
    /// one group and one node per expression, and no recursion along the
    /// program, which a small stack shows.
    #[test]
    fn the_groups_of_a_long_program_are_linear() {
        let run = |n: usize| {
            let mut a = LamArena::new();
            let object = a.var(id("r", 1));
            let field = || Primitive::Pfield(0, FieldDbgInfo::Record { name: crate::name::Name::new("a") });
            let end = a.prim_raw(Primitive::Pmakearray, &[], LamLoc::NONE);
            let mut root = end;
            for _ in 0..n {
                let read = a.prim_raw(field(), &[object], LamLoc::NONE);
                root = a.seq_raw(read, root);
            }
            let mut groups = Vec::new();
            assert_eq!(toplevel_groups(&a, &mut groups, root), end);
            assert_eq!(groups.len(), n);
            let nodes = a.node_count();
            join_last_expressions(&mut a, &mut groups);
            assert_eq!((groups.len(), a.node_count() - nodes), (1, n - 1));
            assert_eq!(a.joined_statements() as usize, n - 1);
        };
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || [1_000, 10_000].map(run))
            .unwrap()
            .join()
            .unwrap();
    }

    /// An awaited unit is found, also in a copy of the arena, and an arena
    /// without `import(...)` asks for no walk.
    #[test]
    fn awaited_units_are_found_when_the_arena_has_an_import() {
        let mut a = LamArena::new();
        let (unit, other) = (id("unit", 1), id("other", 2));
        let one = a.const_(crate::lambda::lam_constant::Constant::int(1));
        let plain = a.let_(LetKind::Strict, other, one, one);
        assert!(!a.may_import());
        assert!(awaited_units(&a, plain).is_empty());
        let source = crate::lambda::lam_primitive::ImportSource::ImportModule {
            module_: id("M", 0),
            path: vec![],
        };
        let import = a.prim_raw(Primitive::Pimport(Box::new(source)), &[], LamLoc::NONE);
        let awaited = a.prim_raw(Primitive::Pawait, &[import], LamLoc::NONE);
        let root = a.let_(LetKind::Strict, unit, awaited, plain);
        assert_eq!(
            awaited_units(&a, root).into_iter().collect::<Vec<_>>(),
            [unit]
        );
        assert_eq!(awaited_units(&a.clone(), root).len(), 1);
    }

    #[test]
    fn a_toplevel_binding_stays_when_an_export_or_an_effect_reaches_it() {
        assert_eq!(
            kept("", false),
            ["t"],
            "a cycle and a pure statement reach nothing"
        );
        assert_eq!(kept("g", false), ["t", "g"], "half of a group");
        assert_eq!(
            kept("f", false),
            ["t", "a", "f"],
            "through the value of a function"
        );
        assert_eq!(
            kept("", true),
            ["t", "g"],
            "through a statement with an effect"
        );
    }
}
