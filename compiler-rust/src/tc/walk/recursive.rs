//! `let rec` (CHECKER_REWRITE.md 10.22): the types the names have before the
//! bodies are typed, the uses that wait for their binding, and `Rec_check`, which
//! refuses a value that needs itself to be made.

use super::super::decl::predefined_index;
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, NONE, Node, Param, TUPLE, Ty};
use super::super::members::Run;
use super::super::pattern::{PatKind, REST, constructor};
use super::super::scope::{Binder, BinderKind, RECURSIVE, Resolved, ResolvedKind, WarningKind};
use super::super::unit::{Item, Items};
use super::super::{Declined, Stop};
use super::attributes::Messages;
use super::raw::raw_code;
use super::typetexp::arrow_params;
use super::{COPIED, ErrorKind, UNUSED, Walker, rules};
use crate::parse_arena::{CoreTypeIdx, ExprIdx, ModExprIdx, ParseArena, PatIdx};
use crate::parser::ast::{
    ArgLabel, CoreTypeDesc, DictEntry, ExpressionDesc, ModuleExprDesc, PatternDesc, RecFlag,
    SpreadElement, ValueBinding,
};
use crate::parser::parsetree_viewer::{boolean_match_arms, single_record_binding};

const OPTION: u32 = predefined_index("option");

/// Where the type of an expression that is approximated is written.
#[derive(Clone, Copy)]
enum Place {
    /// A slot of `Graph::lists`.
    List(u32),
    /// The result of an arrow.
    Result(Ty),
    /// A slot of `WalkState::values`.
    Value(u32),
}

/// What is left to do of an approximation, the next last.
#[derive(Clone, Copy)]
enum Approximate {
    Expression(ExprIdx, Place),
    Annotation(CoreTypeIdx, Place),
    /// The types of the expression and of the annotation of a node, in two slots
    /// from this one on, are unified; the second is the node's.
    Unify(ExprIdx, u32, Place),
}

/// How a value of the group is used (`Rec_context.access`,
/// compiler/ml/rec_check.ml:22-35), in the order of `Use.prec`: the greater of two
/// uses is that of both. OCaml keeps one for each name of the group. All it does to
/// them keeps the order, and it asks only whether some name is used so, hence the
/// greatest over all the names is enough.
const NOT_USED: u8 = 0;
const GUARDED: u8 = 1;
const UNGUARDED: u8 = 2;
const DEREFERENCED: u8 = 3;

/// What a context makes of the uses in it: two bits for each of the four.
#[derive(Clone, Copy)]
struct Context(u8);

impl Context {
    const fn of(guarded: u8, unguarded: u8, dereferenced: u8) -> Context {
        Context(guarded << 2 | unguarded << 4 | dereferenced << 6)
    }
    const SAME: Context = Context::of(GUARDED, UNGUARDED, DEREFERENCED);
    /// `guard` and `discard`.
    const GUARD: Context = Context::of(GUARDED, GUARDED, DEREFERENCED);
    const INSPECT: Context = Context::of(DEREFERENCED, DEREFERENCED, DEREFERENCED);
    const DELAY: Context = Context::of(GUARDED, GUARDED, GUARDED);

    const fn apply(self, access: u8) -> u8 {
        self.0 >> (2 * access) & 3
    }

    /// `inner` in this context.
    const fn then(self, inner: Context) -> Context {
        Context::of(
            self.apply(inner.apply(GUARDED)),
            self.apply(inner.apply(UNGUARDED)),
            self.apply(inner.apply(DEREFERENCED)),
        )
    }
}

/// What is left to do of a check, the next last. `into` is a slot of
/// [`Recursion::found`].
#[derive(Clone, Copy)]
enum Check {
    /// The uses in an expression are added to `into`.
    Expression {
        node: ExprIdx,
        context: Context,
        into: u32,
    },
    /// The bodies of the `let` at `node`, or what the `switch` there matches, have
    /// theirs in the slots from `found` on.
    Bound {
        node: ExprIdx,
        context: Context,
        into: u32,
        found: u32,
    },
}

/// Whether the module of a `let module` evaluates something. O(its items).
fn makes_values(arena: &ParseArena, module: ModExprIdx) -> bool {
    let ModuleExprDesc::Pmod_structure(items) = &arena.get_mod_expr(module).pmod_desc else {
        return false;
    };
    let items = Items::Implementation(items);
    (0..items.len()).any(|at| {
        matches!(
            items.item(arena, at),
            Item::Values(..)
                | Item::Evaluated(..)
                | Item::Derived(_)
                | Item::Module(_)
                | Item::ModuleType(_)
                | Item::Declined(_)
        )
    })
}

/// What `let rec` keeps for a worker.
#[derive(Default)]
pub struct Recursion {
    /// By binder, of a value with [`RECURSIVE`]: its row in `groups`. Grown to
    /// the last one; what others hold is not read.
    group_of: Vec<u32>,
    groups: Vec<Group>,
    /// For each variable of a `let rec` that was typed before, in the value of a
    /// polymorphic field: it, and the one made the time before. In the order made.
    earlier: Vec<(u32, u32)>,
    /// By binder: how what it is bound to uses the group that is checked. All
    /// [`NOT_USED`] between checks.
    access: Vec<u8>,
    /// The binders whose `access` was written.
    bound: Vec<u32>,
    found: Vec<u8>,
    checks: Vec<Check>,
    approximate: Vec<Approximate>,
    /// Scratch of [`Walker::bind_access`].
    patterns: Vec<u32>,
}

/// A `let rec` whose bodies are being typed.
#[derive(Clone, Copy)]
struct Group {
    /// The variable of the binding whose body is typed (`current_slot`,
    /// compiler/ml/typecore.ml:5003), or [`NONE`]. A pattern that is no variable is
    /// an error once the bodies are typed.
    current: u32,
    /// A body used a name of the group (`rec_needed`).
    needed: bool,
    /// The uses are followed: a name that is not used would warn.
    followed: bool,
}

impl Recursion {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Recursion {
            group_of: _,
            groups,
            earlier,
            access,
            bound,
            found,
            checks,
            approximate,
            patterns,
        } = self;
        for binder in bound.drain(..) {
            access[binder as usize] = NOT_USED;
        }
        groups.clear();
        earlier.clear();
        found.clear();
        checks.clear();
        approximate.clear();
        patterns.clear();
    }
}

impl<'a> Walker<'a> {
    // ----- The types before the bodies -----

    /// The pattern of each binding unified with an approximation of its body
    /// (compiler/ml/typecore.ml:4976-4991); one of polymorphic type with an instance
    /// of that. `base` is the first slot of the bindings, as
    /// `Walker::open_bindings` pushed them.
    ///
    /// Cost: [`Walker::approximate`] and one unification a binding.
    pub(super) fn approximate_bodies(
        &mut self,
        base: usize,
        bindings: &[ValueBinding],
    ) -> Result<(), Stop> {
        for (at, binding) in bindings.iter().enumerate() {
            let mark = self.w.values.len();
            let mut ty = self.pattern_type(base, at);
            if let Some(poly) = self.polymorphic(ty) {
                ty = self.instance_poly(false, poly);
            }
            let approximate = self.approximate(binding.pvb_expr)?;
            self.unify_pat(binding.pvb_pat, ty, approximate)?;
            self.w.values.truncate(mark);
        }
        Ok(())
    }

    /// `type_approx` (compiler/ml/typecore.ml:2205-2247): the arrows, tuples and
    /// annotated types that are seen without typing `root`, with new variables for
    /// the rest. A name of a type that is not found is a variable here; the
    /// annotation says that it is not when it is translated.
    ///
    /// Cost: 1 step for each expression and type visited: bodies, first cases,
    /// first branches, the parts of a tuple and of an annotation. No recursion.
    fn approximate(&mut self, root: ExprIdx) -> Result<Ty, Stop> {
        let arena = self.annot.arena;
        let slot = self.slot();
        let mut work = std::mem::take(&mut self.w.recursion.approximate);
        work.push(Approximate::Expression(root, Place::Value(slot)));
        while let Some(next) = work.pop() {
            #[cfg(test)]
            super::super::steps::tick();
            let (node, place) = match next {
                Approximate::Expression(node, place) => (node, place),
                Approximate::Annotation(node, place) => {
                    self.approximate_annotation(node, place, &mut work)?;
                    continue;
                }
                Approximate::Unify(node, slot, place) => {
                    let ty = Ty(self.w.values[slot as usize]);
                    let annotated = Ty(self.w.values[slot as usize + 1]);
                    if self.annot.c.unify(ty, annotated).is_err() {
                        let loc = self.location(node);
                        return Err(self.refuse(ErrorKind::ExprTypeClash, loc, NONE));
                    }
                    self.place(place, annotated);
                    continue;
                }
            };
            let below = match &arena.get_expanded_expr(node).pexp_desc {
                ExpressionDesc::Pexp_braces(braces) => braces.expr,
                ExpressionDesc::Pexp_let((_, _, below)) => *below,
                ExpressionDesc::Pexp_sequence(_, below) => *below,
                ExpressionDesc::Pexp_ifthenelse(parts) => parts.1,
                ExpressionDesc::Pexp_ternary(parts) => parts.1,
                ExpressionDesc::Pexp_try((body, _, _)) => *body,
                ExpressionDesc::Pexp_match((_, cases)) => match boolean_match_arms(arena, *cases) {
                    // It is an `if`, whichever case is written first.
                    Some((yes, _)) => yes,
                    None => match arena.case_list(*cases).first() {
                        Some(case) => case.pc_rhs,
                        None => {
                            self.place_variable(place);
                            continue;
                        }
                    },
                },
                ExpressionDesc::Pexp_fun(fun) => {
                    let params = arena.nary_fun_params(fun);
                    let labels = params.iter().map(|param| &param.p_lbl);
                    let arrow = self.approximate_arrow(labels);
                    self.place(place, arrow);
                    if fun.is_async {
                        self.place_variable(Place::Result(arrow));
                        continue;
                    }
                    let body = arena.nary_fun_body(fun);
                    work.push(Approximate::Expression(body, Place::Result(arrow)));
                    continue;
                }
                ExpressionDesc::Pexp_tuple(parts) => {
                    let parts = arena.expr_list(*parts);
                    let (ty, first) = self.approximate_parts(parts.len());
                    self.place(place, ty);
                    let places = (first..).map(Place::List);
                    let parts = parts.iter().zip(places);
                    let parts = parts.map(|(&part, place)| Approximate::Expression(part, place));
                    let mark = work.len();
                    work.extend(parts);
                    work[mark..].reverse();
                    continue;
                }
                ExpressionDesc::Pexp_constraint(parts) => {
                    let (slot, second) = (self.slot(), self.slot());
                    work.push(Approximate::Unify(node, slot, place));
                    work.push(Approximate::Annotation(parts.1, Place::Value(second)));
                    work.push(Approximate::Expression(parts.0, Place::Value(slot)));
                    continue;
                }
                ExpressionDesc::Pexp_coerce(parts) => {
                    // The type of the source is unified with a new variable.
                    let slot = self.slot();
                    work.push(Approximate::Annotation(parts.2, place));
                    work.push(Approximate::Expression(parts.0, Place::Value(slot)));
                    continue;
                }
                _ => {
                    self.place_variable(place);
                    continue;
                }
            };
            work.push(Approximate::Expression(below, place));
        }
        self.w.recursion.approximate = work;
        Ok(Ty(self.w.values[slot as usize]))
    }

    /// `approx_type` (2174-2203) of one node of an annotation, whose parts are left
    /// in `work`. O(parts), no step.
    fn approximate_annotation(
        &mut self,
        node: CoreTypeIdx,
        place: Place,
        work: &mut Vec<Approximate>,
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let core = arena.get_core_type(node);
        let (ty, first, parts) = match &core.ptyp_desc {
            CoreTypeDesc::Ptyp_arrow(parts) => {
                let params = arrow_params(arena, &parts.0);
                let arrow = self.approximate_arrow(params.iter().map(|param| &param.lbl));
                self.place(place, arrow);
                work.push(Approximate::Annotation(parts.1, Place::Result(arrow)));
                return Ok(());
            }
            CoreTypeDesc::Ptyp_poly(poly) => {
                work.push(Approximate::Annotation(poly.1, place));
                return Ok(());
            }
            CoreTypeDesc::Ptyp_tuple(parts) => {
                let parts = arena.type_list(*parts);
                let (ty, first) = self.approximate_parts(parts.len());
                (ty, first, parts)
            }
            CoreTypeDesc::Ptyp_constr((lid, arguments)) => {
                let arguments = arena.type_list(*arguments);
                let known = self.type_named(lid.txt, lid.loc.0)?;
                let known = known.filter(|&known| {
                    self.annot.c.types.info(known).arity as usize == arguments.len()
                });
                let Some(type_index) = known else {
                    self.place_variable(place);
                    return Ok(());
                };
                let g = &mut self.annot.c.g;
                let first = g.lists.len() as u32 + 1;
                g.lists.push(Ty(NONE));
                g.lists.extend(arguments.iter().map(|_| Ty(NONE)));
                let level = g.level;
                let ty = g.push(Node {
                    head: super::super::graph::CONSTR | (arguments.len() as u32) << 8,
                    level,
                    a: type_index,
                    b: first - 1,
                });
                (ty, first, arguments)
            }
            CoreTypeDesc::Ptyp_any
            | CoreTypeDesc::Ptyp_var(_)
            | CoreTypeDesc::Ptyp_object(_)
            | CoreTypeDesc::Ptyp_alias(_)
            | CoreTypeDesc::Ptyp_variant(_)
            | CoreTypeDesc::Ptyp_package(_)
            | CoreTypeDesc::Ptyp_extension(_) => {
                self.place_variable(place);
                return Ok(());
            }
        };
        self.place(place, ty);
        let mark = work.len();
        let places = (first..).map(Place::List);
        let parts = parts.iter().zip(places);
        work.extend(parts.map(|(&part, place)| Approximate::Annotation(part, place)));
        work[mark..].reverse();
        Ok(())
    }

    /// `Env.lookup_type` without a location: the type index, or `None` for a path
    /// that names nothing. The type is used; `@deprecated` is reported when the
    /// annotation is translated. The cost of `Annot::find_type`.
    fn type_named(
        &mut self,
        path: crate::parse_arena::LidentIdx,
        loc: u32,
    ) -> Result<Option<u32>, Stop> {
        let reported = self.annot.scopes.warnings.len();
        let found = self
            .annot
            .find_type(self.annot.arena.get_longident(path), loc);
        // Of a path there can be two, for the module and for the type.
        let warnings = &mut self.annot.scopes.warnings;
        let mut kept = reported;
        for at in reported..warnings.len() {
            if warnings[at].kind != WarningKind::Deprecated {
                warnings[kept] = warnings[at];
                kept += 1;
            }
        }
        warnings.truncate(kept);
        match found {
            Ok((_, type_index)) => Ok(Some(type_index)),
            Err(Stop::Error) => {
                self.annot.st.unbound = None;
                Ok(None)
            }
            Err(declined) => Err(declined),
        }
    }

    /// A slot of `WalkState::values` for a type to come. O(1).
    fn slot(&mut self) -> u32 {
        self.w.values.push(NONE);
        self.w.values.len() as u32 - 1
    }

    /// Write the type of `place`. A node written to was made by the approximation,
    /// so no speculation has to put it back. O(1).
    fn place(&mut self, place: Place, ty: Ty) {
        match place {
            Place::List(at) => self.annot.c.g.lists[at as usize] = ty,
            Place::Result(arrow) => self.annot.c.g.nodes[arrow.0 as usize].a = ty.0,
            Place::Value(at) => self.w.values[at as usize] = ty.0,
        }
    }

    fn place_variable(&mut self, place: Place) {
        let ty = super::super::decl::variable(&mut self.annot.c.g);
        self.place(place, ty);
    }

    /// A tuple of `count` parts to come, and the slot of the first. O(count).
    fn approximate_parts(&mut self, count: usize) -> (Ty, u32) {
        let g = &mut self.annot.c.g;
        let first = g.lists.len() as u32;
        g.lists.resize(first as usize + count, Ty(NONE));
        let level = g.level;
        let head = TUPLE | (count as u32) << 8;
        let node = Node {
            head,
            level,
            a: 0,
            b: first,
        };
        (g.push(node), first)
    }

    /// An arrow whose result is to come: a new variable a parameter, in an `option`
    /// when it is optional. O(parameters).
    fn approximate_arrow<'l>(&mut self, labels: impl Iterator<Item = &'l ArgLabel>) -> Ty {
        let b = self.annot.c.g.params.len() as u32;
        for label in labels {
            let (word, loc) = self.annot.label(label);
            let g = &mut self.annot.c.g;
            let mut ty = super::super::decl::variable(g);
            if label.is_optional() {
                ty = constructor(g, OPTION, &[ty]);
            }
            g.params.push(Param {
                ty,
                label: word,
                loc,
            });
        }
        let g = &mut self.annot.c.g;
        let (level, count) = (g.level, g.params.len() as u32 - b);
        g.push(Node {
            head: ARROW | count << 8,
            level,
            a: NONE,
            b,
        })
    }

    // ----- Uses in the bodies -----

    /// The variables from `mark` on are the names of a recursive group: they are in
    /// scope in the bodies, where a use of one waits ([`Walker::recursive_use`]).
    /// `followed`: the answer of `Walker::ask_warnings`.
    /// 2 steps a variable.
    pub(super) fn begin_group(&mut self, mark: u32, followed: bool) {
        let group = self.w.recursion.groups.len() as u32;
        self.w.recursion.groups.push(Group {
            current: NONE,
            needed: false,
            followed,
        });
        let binders = &mut self.annot.scopes.binders;
        let group_of = &mut self.w.recursion.group_of;
        for &Binder(binder) in &self.w.variables[mark as usize..] {
            #[cfg(test)]
            super::super::steps::tick();
            binders.used[binder as usize] |= RECURSIVE;
            if binder as usize >= group_of.len() {
                group_of.resize(binders.len() as usize, NONE);
            }
            group_of[binder as usize] = group;
        }
        self.bind_case(mark, self.w.variables.len() as u32);
    }

    /// The body of the binding with the pattern `pat` is typed next. O(1).
    pub(super) fn begin_body(&mut self, pat: u32) {
        let row = self.w.pats.rows[pat as usize];
        let named = matches!(row.kind, PatKind::Var | PatKind::Alias);
        let group = self.w.recursion.groups.last_mut();
        group.expect("the group is open").current = if named { row.a } else { NONE };
    }

    /// A use of a name of a group whose bodies are being typed: it counts when the
    /// binding it is in is used (compiler/ml/typecore.ml:5044-5055). 1 step.
    ///
    /// OCaml finds the names of a group by their text and place
    /// (`set_value_used_callback`, compiler/ml/env.ml:1238-1249). When the `let rec` is
    /// typed again, a use there is one of those made before too, whose group is
    /// closed: it uses them. A binary search and 1 step a time.
    #[cold]
    pub(super) fn recursive_use(&mut self, binder: Binder) {
        let group = self.w.recursion.group_of[binder.0 as usize];
        let group = &mut self.w.recursion.groups[group as usize];
        group.needed = true;
        if group.current != NONE {
            self.annot.scopes.use_when_used(group.current, binder);
        }
        let earlier = &self.w.recursion.earlier;
        let mut at = binder.0;
        while let Ok(row) = earlier.binary_search_by_key(&at, |row| row.0) {
            at = earlier[row].1;
            self.annot.scopes.mark_used(Binder(at));
        }
    }

    /// The variable of a pattern of a `let rec` that was typed before, or `None`. It is
    /// read before the pattern is typed again. O(1).
    pub(super) fn named_before(&self, pattern: PatIdx) -> Option<u32> {
        let row = self.w.rows.pats[pattern.0 as usize];
        self.named(row.pat)
    }

    /// The pattern `pat` of a `let rec` is typed: its variable stands at the place of
    /// `before`. O(1).
    pub(super) fn named_again(&mut self, before: Option<u32>, pat: u32) {
        if let (Some(before), Some(now)) = (before, self.named(pat)) {
            self.w.recursion.earlier.push((now, before));
        }
    }

    /// The variable that the whole of `pat` has, when there is such a pattern.
    fn named(&self, pat: u32) -> Option<u32> {
        let row = self.w.pats.rows.get(pat as usize)?;
        matches!(row.kind, PatKind::Var | PatKind::Alias).then_some(row.a)
    }

    /// The bodies are typed: a use of the variables from `mark` on is one from here
    /// on. Warning 39 at the first pattern when no body used any (5106-5114). 1 step
    /// a variable.
    ///
    /// A template made in a body is dropped: one of `'a. 'a => 'b` has the `'b` of the
    /// binding itself, which is generalized next, and is copied from then on.
    pub(super) fn end_group(&mut self, mark: u32, first: &ValueBinding) -> Result<(), Stop> {
        let group = self.w.recursion.groups.pop().expect("the group is open");
        for &Binder(binder) in &self.w.variables[mark as usize..] {
            #[cfg(test)]
            super::super::steps::tick();
            let binders = &mut self.annot.scopes.binders;
            binders.used[binder as usize] &= !RECURSIVE;
            let scheme = &mut self.w.schemes[binders.payload[binder as usize] as usize];
            if scheme.template != UNUSED {
                scheme.template = COPIED;
            }
        }
        // Asked outside of the binding, then in it (5105-5116). Uses that are not
        // followed (5021) need nothing.
        if !(group.needed && group.followed) && self.annot.scopes.warning_sets.on(39) {
            let loc = self.annot.arena.get_pat(first.pvb_pat).ppat_loc.0;
            self.annot
                .open_warnings(&first.pvb_attributes, Messages::Skip)?;
            self.warn(WarningKind::UnusedRecFlag, loc, NONE);
            self.annot.close_warnings(&first.pvb_attributes);
        }
        Ok(())
    }

    /// `Illegal_letrec_pat` (5157-5167): a pattern that is no variable, nor `_`
    /// with a name. O(bindings), no step.
    pub(super) fn check_recursive_patterns(
        &mut self,
        bindings: &[ValueBinding],
    ) -> Result<(), Stop> {
        for binding in bindings {
            let pat = self.w.rows.pats[binding.pvb_pat.0 as usize].pat;
            let row = self.w.pats.rows[pat as usize];
            let fine = match row.kind {
                PatKind::Var => true,
                PatKind::Alias => self.w.pats.rows[row.first as usize].kind == PatKind::Any,
                _ => false,
            };
            if !fine {
                let loc = self.w.pats.locs[pat as usize];
                return Err(self.refuse(ErrorKind::RecursivePattern, loc, NONE));
            }
        }
        Ok(())
    }

    // ----- Rec_check -----

    /// `Rec_check.check_recursive_bindings` (compiler/ml/rec_check.ml:494-506): a
    /// body that needs a name of the group before it is made is an error, and so is
    /// one that uses any and whose size is not known.
    ///
    /// A function literal, and a record of one field with one, are accepted unseen.
    /// Cost of any other: 1 step for each expression in it, and 1 a pattern
    /// of its `let`s and cases. No recursion.
    pub(super) fn check_recursive_bodies(&mut self, bindings: &[ValueBinding]) -> Result<(), Stop> {
        let mut marked = false;
        for binding in bindings {
            if self.is_function(binding.pvb_expr)? {
                continue;
            }
            if !marked {
                marked = true;
                for binding in bindings {
                    let pat = self.w.rows.pats[binding.pvb_pat.0 as usize].pat;
                    self.bind_access(pat, UNGUARDED);
                }
            }
            let access = self.uses_in(binding.pvb_expr)?;
            if access >= UNGUARDED || access != NOT_USED && self.is_dynamic(binding.pvb_expr) {
                let loc = self.typed_location(binding.pvb_expr);
                return Err(self.refuse(ErrorKind::RecursiveValue, loc, NONE));
            }
        }
        let Recursion { access, bound, .. } = &mut self.w.recursion;
        for binder in bound.drain(..) {
            access[binder as usize] = NOT_USED;
        }
        Ok(())
    }

    /// The bodies that are accepted unseen. One load, and for a record of one field
    /// an expansion of its type.
    fn is_function(&mut self, node: ExprIdx) -> Result<bool, Stop> {
        let arena = self.annot.arena;
        let node = self.unwrapped(node, true);
        let fields = match &arena.get_expanded_expr(node).pexp_desc {
            ExpressionDesc::Pexp_fun(_) => return Ok(true),
            ExpressionDesc::Pexp_record((fields, _)) => arena.expr_field_list(*fields),
            _ => return Ok(false),
        };
        let [field] = fields else {
            return Ok(false);
        };
        let value = arena.get_expanded_expr(self.unwrapped(field.expr, true));
        if !matches!(value.pexp_desc, ExpressionDesc::Pexp_fun(_)) {
            return Ok(false);
        }
        Ok(self.record_labels(node)? == 1)
    }

    /// How many fields the type of the record literal `node` has. One expansion.
    fn record_labels(&mut self, node: ExprIdx) -> Result<u32, Stop> {
        Ok(self.record_run(node)?.len)
    }

    /// The labels of the type of the record literal `node`. One expansion.
    fn record_run(&mut self, node: ExprIdx) -> Result<Run, Stop> {
        let ty = self.w.rows.expr(node).ty;
        let head = self
            .annot
            .c
            .expand_head(ty, ExpandMode::Safe)
            .map_err(|_clash| self.clash(node))?;
        let owner = self.annot.c.g.nodes[head.0 as usize].a;
        Ok(self.members_of(owner))
    }

    /// `Datarepr.constructor_is_unboxed` (compiler/ml/datarepr.ml:136-141) of the
    /// constructor of `node`, which has an argument: it is the only one of an
    /// `@unboxed` type. [`Walker::is_untagged`].
    fn constructs_unboxed(&mut self, node: ExprIdx) -> bool {
        let (owner, _) = self.owner(self.w.rows.expr(node).resolved);
        self.known_members(owner).len == 1 && self.is_untagged(owner)
    }

    /// `classify_expression` (170-196): whether the size of the value is not known.
    /// O(the `let`s and sequences around the value), no step.
    fn is_dynamic(&self, mut node: ExprIdx) -> bool {
        let arena = self.annot.arena;
        loop {
            node = self.unwrapped(node, true);
            node = match &arena.get_expanded_expr(node).pexp_desc {
                // One of a record is a `switch`.
                ExpressionDesc::Pexp_let((recursive, bindings, _))
                    if single_record_binding(arena, *recursive, *bindings).is_some() =>
                {
                    return true;
                }
                ExpressionDesc::Pexp_let((_, _, below)) => *below,
                ExpressionDesc::Pexp_sequence(_, below) => *below,
                ExpressionDesc::Pexp_letexception(parts) => parts.1,
                // The code of a `%raw` is called.
                ExpressionDesc::Pexp_letmodule(parts)
                    if raw_code(arena, parts).is_some() =>
                {
                    return true;
                }
                ExpressionDesc::Pexp_letmodule(parts) => parts.2,
                ExpressionDesc::Pexp_apply(apply) => return !self.makes_ref(apply.funct),
                ExpressionDesc::Pexp_match(_)
                | ExpressionDesc::Pexp_ifthenelse(_)
                | ExpressionDesc::Pexp_ternary(_)
                | ExpressionDesc::Pexp_object_get(_)
                | ExpressionDesc::Pexp_object_set(_)
                | ExpressionDesc::Pexp_field(..)
                | ExpressionDesc::Pexp_try(_)
                | ExpressionDesc::Pexp_dict(_)
                | ExpressionDesc::Pexp_spread(..)
                | ExpressionDesc::Pexp_assert(_)
                | ExpressionDesc::Pexp_template(_)
                | ExpressionDesc::Pexp_tagged_template(_)
                // A call of `unsafe_await`.
                | ExpressionDesc::Pexp_await(_) => return true,
                // Others were declined by `Walker::uses_in`.
                _ => return false,
            };
        }
    }

    /// `is_ref` (156-162): `callee` is an external `%makeref` of one parameter.
    fn makes_ref(&self, callee: ExprIdx) -> bool {
        let callee = self.unwrapped(callee, true);
        let ident = &self.annot.arena.get_expanded_expr(callee).pexp_desc;
        if !matches!(ident, ExpressionDesc::Pexp_ident(_)) {
            return false;
        }
        let scopes = &*self.annot.scopes;
        match Resolved(self.w.rows.expr(callee).resolved).kind() {
            ResolvedKind::Binder(binder) => {
                let scheme = scopes.binders.payload[binder.0 as usize];
                scopes.binders.kind[binder.0 as usize] == BinderKind::External
                    && self.w.rules.get(scheme as usize) == Some(&rules::MAKE_REF)
            }
            ResolvedKind::Import(row) => {
                let member = self.annot.st.foreign.values[row as usize].member;
                let (unit, value) = scopes.imported_value(member);
                rules::makes_ref(&scopes.units[unit as usize].segment, value)
            }
            ResolvedKind::Unit(_) => false,
        }
    }

    /// `expression` (compiler/ml/rec_check.ml:202-326): how `root` uses the names of
    /// the group. The context of an expression goes down with it, so an identifier
    /// adds its use to the slot of the body, the binding or the matched value it is
    /// in, and only that value is waited for.
    fn uses_in(&mut self, root: ExprIdx) -> Result<u8, Stop> {
        let mut work = std::mem::take(&mut self.w.recursion.checks);
        self.w.recursion.found.push(NOT_USED);
        work.push(Check::Expression {
            node: root,
            context: Context::SAME,
            into: 0,
        });
        while let Some(next) = work.pop() {
            #[cfg(test)]
            super::super::steps::tick();
            match next {
                Check::Expression {
                    node,
                    context,
                    into,
                } => self.check_uses(node, context, into, &mut work)?,
                Check::Bound {
                    node,
                    context,
                    into,
                    found,
                } => self.check_bound(node, context, into, found, &mut work),
            }
        }
        self.w.recursion.checks = work;
        let access = self.w.recursion.found.pop().expect("the slot of the root");
        debug_assert!(self.w.recursion.found.is_empty());
        Ok(access)
    }

    /// One expression: its own use, and its parts left in `work`. A construct that
    /// is not built declined when it was typed; the slice that builds it adds its
    /// arm.
    fn check_uses(
        &mut self,
        node: ExprIdx,
        context: Context,
        into: u32,
        work: &mut Vec<Check>,
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let mut part = |node: ExprIdx, inner: Context| {
            work.push(Check::Expression {
                node,
                context: context.then(inner),
                into,
            });
        };
        match &arena.get_expanded_expr(node).pexp_desc {
            ExpressionDesc::Pexp_braces(braces) => part(braces.expr, Context::SAME),
            ExpressionDesc::Pexp_constraint(parts) => part(parts.0, Context::SAME),
            ExpressionDesc::Pexp_coerce(parts) => part(parts.0, Context::SAME),
            ExpressionDesc::Pexp_constant(_) => {}
            ExpressionDesc::Pexp_ident(_) => {
                let resolved = Resolved(self.w.rows.expr(node).resolved);
                if let ResolvedKind::Binder(binder) = resolved.kind() {
                    let access = self.w.recursion.access.get(binder.0 as usize);
                    let access = context.apply(access.copied().unwrap_or(NOT_USED));
                    self.add_use(into, access);
                }
            }
            ExpressionDesc::Pexp_fun(fun) => {
                // The variables of the parameters are bound to nothing that is used.
                let delayed = context.then(Context::DELAY);
                // A use in a default is one in a `let` around the body.
                for param in arena.nary_fun_params(fun).iter() {
                    if let Some(default) = param.p_default {
                        work.push(Check::Expression {
                            node: default,
                            context: delayed,
                            into,
                        });
                    }
                }
                work.push(Check::Expression {
                    node: arena.nary_fun_body(fun),
                    context: delayed,
                    into,
                });
            }
            ExpressionDesc::Pexp_apply(apply) => {
                let args = arena.apply_args(apply.args);
                if let [(_, only)] = args
                    && self.makes_ref(apply.funct)
                {
                    part(*only, Context::GUARD);
                    return Ok(());
                }
                part(apply.funct, Context::INSPECT);
                for (_, argument) in args {
                    part(*argument, Context::INSPECT);
                }
            }
            ExpressionDesc::Pexp_tuple(parts) | ExpressionDesc::Pexp_array(parts) => {
                for &element in arena.expr_list(*parts) {
                    part(element, Context::GUARD);
                }
            }
            // The argument of an unboxed constructor is the value (288-291).
            ExpressionDesc::Pexp_construct(_, arguments) => {
                let arguments = arena.expr_list(arguments.txt);
                let inner = match arguments {
                    [_] if self.constructs_unboxed(node) => Context::SAME,
                    _ => Context::GUARD,
                };
                for &argument in arguments {
                    part(argument, inner);
                }
            }
            ExpressionDesc::Pexp_variant(tag) => {
                for &argument in arena.expr_list(tag.1.txt) {
                    part(argument, Context::GUARD);
                }
            }
            // 313-317: a value in an object literal counts as inspected.
            ExpressionDesc::Pexp_object_literal(fields) => {
                for field in fields.iter() {
                    part(field.1, Context::INSPECT);
                }
            }
            ExpressionDesc::Pexp_object_get(get) => part(get.0, Context::INSPECT),
            ExpressionDesc::Pexp_object_set(set) => {
                part(set.0, Context::INSPECT);
                part(set.2, Context::INSPECT);
            }
            // A spread whose every field is written too is dropped
            // (compiler/ml/typecore.ml:3172-3177).
            ExpressionDesc::Pexp_record((fields, spread)) => {
                let fields = arena.expr_field_list(*fields);
                // The field of an unboxed record is the value (293-301).
                let inner = match fields {
                    [_] if self.record_run(node)?.unboxed => Context::SAME,
                    _ => Context::GUARD,
                };
                for field in fields {
                    part(field.expr, inner);
                }
                if let Some(spread) = spread
                    && self.record_labels(node)? != fields.len() as u32
                {
                    part(*spread, Context::SAME);
                }
            }
            ExpressionDesc::Pexp_field(record, _) => part(*record, Context::INSPECT),
            ExpressionDesc::Pexp_setfield(parts) => {
                part(parts.0, Context::INSPECT);
                part(parts.2, Context::INSPECT);
            }
            ExpressionDesc::Pexp_ifthenelse(parts) => {
                part(parts.0, Context::INSPECT);
                part(parts.1, Context::SAME);
                if let Some(second) = parts.2 {
                    part(second, Context::SAME);
                }
            }
            ExpressionDesc::Pexp_ternary(parts) => {
                part(parts.0, Context::INSPECT);
                part(parts.1, Context::SAME);
                part(parts.2, Context::SAME);
            }
            ExpressionDesc::Pexp_sequence(first, second) => {
                part(*first, Context::GUARD);
                part(*second, Context::SAME);
            }
            ExpressionDesc::Pexp_let((_, bindings, _)) => {
                let found = self.w.recursion.found.len() as u32;
                work.push(Check::Bound {
                    node,
                    context,
                    into,
                    found,
                });
                for (binding, into) in arena.vb_list(*bindings).iter().zip(found..) {
                    self.w.recursion.found.push(NOT_USED);
                    work.push(Check::Expression {
                        node: binding.pvb_expr,
                        context: Context::SAME,
                        into,
                    });
                }
            }
            ExpressionDesc::Pexp_match((matched, cases)) => {
                if let Some((yes, no)) = boolean_match_arms(arena, *cases) {
                    part(*matched, Context::INSPECT);
                    part(yes, Context::SAME);
                    part(no, Context::SAME);
                    return Ok(());
                }
                let found = self.w.recursion.found.len() as u32;
                self.w.recursion.found.push(NOT_USED);
                work.push(Check::Bound {
                    node,
                    context,
                    into,
                    found,
                });
                work.push(Check::Expression {
                    node: *matched,
                    context: Context::SAME,
                    into: found,
                });
            }
            // The body of a loop runs, but what it gives is not used (228-256).
            ExpressionDesc::Pexp_while(condition, body) => {
                part(*condition, Context::INSPECT);
                part(*body, Context::GUARD);
            }
            ExpressionDesc::Pexp_for(parts) => {
                part(parts.1, Context::INSPECT);
                part(parts.2, Context::INSPECT);
                part(parts.4, Context::GUARD);
            }
            ExpressionDesc::Pexp_for_of(parts) | ExpressionDesc::Pexp_for_await_of(parts) => {
                part(parts.1, Context::INSPECT);
                part(parts.2, Context::GUARD);
            }
            ExpressionDesc::Pexp_break | ExpressionDesc::Pexp_continue => {}
            ExpressionDesc::Pexp_template(template) => {
                for &value in &template.values {
                    part(value, Context::GUARD);
                }
            }
            ExpressionDesc::Pexp_tagged_template(template) => {
                part(template.tag, Context::INSPECT);
                for &value in &template.values {
                    part(value, Context::INSPECT);
                }
            }
            ExpressionDesc::Pexp_dict(entries) => {
                for entry in entries.iter() {
                    let (DictEntry::Pdict_entry(_, value) | DictEntry::Pdict_spread(value)) = entry;
                    part(*value, Context::INSPECT);
                }
            }
            // The literals the items are grouped into are parts of a call.
            ExpressionDesc::Pexp_spread(_, elements) => {
                for element in arena.spread_element_list(*elements) {
                    let (SpreadElement::Pspread_item(value) | SpreadElement::Pspread(value)) =
                        element;
                    part(*value, Context::INSPECT);
                }
            }
            // `await e` is a call.
            ExpressionDesc::Pexp_assert(value) | ExpressionDesc::Pexp_await(value) => {
                part(*value, Context::INSPECT);
            }
            ExpressionDesc::Pexp_letexception(parts) => part(parts.1, Context::SAME),
            // "This is more permissive than the old check" (306-315): a guard is not
            // looked at.
            ExpressionDesc::Pexp_try((body, cases, finally)) => {
                part(*body, Context::SAME);
                for case in arena.case_list(*cases) {
                    part(case.pc_rhs, Context::SAME);
                }
                if let Some(finally) = finally {
                    part(*finally, Context::GUARD);
                }
            }
            ExpressionDesc::Pexp_open(parts) => part(parts.2, Context::SAME),
            // What a use of `M.x` is needs the use of the whole of `M` (`path`,
            // compiler/ml/rec_check.ml:368), which nothing keeps yet.
            ExpressionDesc::Pexp_letmodule(parts) => {
                if raw_code(arena, parts).is_some() {
                    return Ok(());
                }
                if makes_values(arena, parts.1) {
                    return Err(Stop::Declined(Declined::Module));
                }
                part(parts.2, Context::SAME);
            }
            _ => return Err(Stop::Declined(Declined::Expression)),
        }
        Ok(())
    }

    /// The names of a `let` or of the cases of a `switch` have the use of what they
    /// are bound to (`value_bindings`, 391-431; `case`, 378-389), which itself is
    /// not part of the value; then the expression below, or the bodies.
    fn check_bound(
        &mut self,
        node: ExprIdx,
        context: Context,
        into: u32,
        found: u32,
        work: &mut Vec<Check>,
    ) {
        let arena = self.annot.arena;
        let first = found as usize;
        let part = |node, inner| Check::Expression {
            node,
            context: context.then(inner),
            into,
        };
        match &arena.get_expanded_expr(node).pexp_desc {
            // One of a record is a `switch` (`single_record_binding`), and takes the
            // value apart in both.
            ExpressionDesc::Pexp_let((recursive, bindings, below)) => {
                let bindings = arena.vb_list(*bindings);
                let mut all = NOT_USED;
                for (at, binding) in bindings.iter().enumerate() {
                    let mut access = self.w.recursion.found[first + at];
                    let pat = self.w.rows.pats[binding.pvb_pat.0 as usize].pat;
                    if *recursive == RecFlag::Nonrecursive {
                        if !self.matches_all(pat) {
                            access = Context::INSPECT.apply(access);
                        }
                        self.bind_access(pat, access);
                    }
                    all = all.max(access);
                }
                if *recursive == RecFlag::Recursive {
                    for binding in bindings {
                        let pat = self.w.rows.pats[binding.pvb_pat.0 as usize].pat;
                        self.bind_access(pat, all);
                    }
                }
                self.add_use(into, context.then(Context::GUARD).apply(all));
                work.push(part(*below, Context::SAME));
            }
            ExpressionDesc::Pexp_match((_, cases)) => {
                let matched = self.w.recursion.found[first];
                for case in arena.case_list(*cases) {
                    let written = &arena.get_pat(case.pc_lhs).ppat_desc;
                    if matches!(written, PatternDesc::Ppat_exception(_)) {
                        // Its guard is not looked at (221).
                        work.push(part(case.pc_rhs, Context::SAME));
                        continue;
                    }
                    let pat = self.w.rows.pats[case.pc_lhs.0 as usize].pat;
                    let how = match self.takes_apart(pat) {
                        true => Context::INSPECT,
                        false => Context::GUARD,
                    };
                    let access = how.apply(matched);
                    self.bind_access(pat, access);
                    self.add_use(into, context.apply(access));
                    work.push(part(case.pc_rhs, Context::SAME));
                    if let Some(guard) = case.pc_guard {
                        work.push(part(guard, Context::INSPECT));
                    }
                }
            }
            _ => unreachable!("a let or a switch"),
        }
        self.w.recursion.found.truncate(first);
    }

    fn add_use(&mut self, into: u32, access: u8) {
        let slot = &mut self.w.recursion.found[into as usize];
        *slot = access.max(*slot);
    }

    /// `is_destructuring_pattern` (443-461) of a typed pattern. 1 step a pattern
    /// up to those that are none.
    fn takes_apart(&mut self, root: u32) -> bool {
        let mut work = std::mem::take(&mut self.w.recursion.patterns);
        work.push(root);
        let mut found = false;
        while let Some(pat) = work.pop() {
            #[cfg(test)]
            super::super::steps::tick();
            let row = self.w.pats.rows[pat as usize];
            match row.kind {
                PatKind::Any | PatKind::Var => {}
                PatKind::Alias => work.push(row.first),
                PatKind::Or => {
                    let (first, len) = self.w.pats.children(row);
                    work.extend_from_slice(&self.w.pats.lists[first..first + len]);
                }
                _ => {
                    found = true;
                    break;
                }
            }
        }
        work.clear();
        self.w.recursion.patterns = work;
        found
    }

    /// The variables of the typed pattern `root` (`pattern_variables`, 116-144) are
    /// bound to a value with `access`. Nothing for one that is not used, else 1 step
    /// a pattern in it.
    fn bind_access(&mut self, root: u32, access: u8) {
        if access == NOT_USED {
            return;
        }
        let Recursion {
            patterns,
            access: accesses,
            bound,
            ..
        } = &mut self.w.recursion;
        let pats = &self.w.pats;
        accesses.resize(self.annot.scopes.binders.len() as usize, NOT_USED);
        let mut bind = |binder: u32| {
            accesses[binder as usize] = access;
            bound.push(binder);
        };
        patterns.push(root);
        while let Some(pat) = patterns.pop() {
            #[cfg(test)]
            super::super::steps::tick();
            let row = pats.rows[pat as usize];
            let (first, len) = pats.children(row);
            // The words of a part, and which of them is its pattern.
            let (words, at) = match row.kind {
                PatKind::Any | PatKind::Constant | PatKind::Interval => continue,
                PatKind::Var => {
                    bind(row.a);
                    continue;
                }
                PatKind::Alias => {
                    bind(row.a);
                    patterns.push(row.first);
                    continue;
                }
                PatKind::Tuple
                | PatKind::Construct
                | PatKind::Variant
                | PatKind::Array
                | PatKind::Or => (1, 0),
                PatKind::Record => {
                    if row.flags & REST != 0 {
                        bind(pats.lists[first + 2 * len]);
                    }
                    (2, 1)
                }
                PatKind::Dict => (3, 2),
            };
            patterns.extend((0..len).map(|part| pats.lists[first + words * part + at]));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The composition of two contexts is one after the other, for every pair and
    /// every use, and each keeps the order of the uses.
    #[test]
    fn contexts_compose() {
        let all = [
            Context::SAME,
            Context::GUARD,
            Context::INSPECT,
            Context::DELAY,
        ];
        for outer in all {
            for inner in all {
                for access in NOT_USED..=DEREFERENCED {
                    let both = outer.then(inner).apply(access);
                    assert_eq!(both, outer.apply(inner.apply(access)));
                }
            }
            assert_eq!(outer.apply(NOT_USED), NOT_USED);
            for access in GUARDED..DEREFERENCED {
                assert!(outer.apply(access) != NOT_USED);
                assert!(outer.apply(access) <= outer.apply(access + 1));
            }
        }
    }

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Check>(), 16);
        assert_eq!(std::mem::size_of::<Approximate>(), 16);
    }
}
