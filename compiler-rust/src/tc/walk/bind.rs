//! `let` (CHECKER_REWRITE.md 10.22).

use super::super::decl::variable;
use super::super::exhaust::{Case, check_binding};
use super::super::graph::{NONE, Ty};
use super::super::report::read_deprecation;
use super::super::scope::BinderKind;
use super::super::unit::Item;
use super::super::{Declined, Stop};
use super::attributes::Messages;
use super::{DeprecatedLet, ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ExpressionDesc, RecFlag, ValueBinding};
use smallvec::SmallVec;
use std::ops::Range;

/// The bit of a binding's slot: its body is expansive.
const EXPANSIVE: u32 = 1 << 31;

/// What a `let` is part of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Expression,
    /// An item of the unit, whose variables will stand from here on in
    /// `WalkState::exports`.
    Unit(u32),
    /// An item of a module.
    Module,
}

impl<'a> Walker<'a> {
    /// `Pexp_let` (compiler/ml/typecore.ml:2700-2724).
    ///
    /// Slots: those of [`Walker::open_bindings`]. State `i` is the body of
    /// binding `i`, the state after the last one the expression below.
    ///
    /// Cost: that of [`Walker::open_bindings`] and
    /// [`Walker::close_bindings`]; 2 steps a variable, bound and taken back.
    pub(super) fn enter_let(
        &mut self,
        node: ExprIdx,
        recursive: RecFlag,
        bindings: &'a [ValueBinding],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Let, walk);
        let base = self.w.values.len();
        let followed = self.open_bindings(recursive, bindings, Owner::Expression)?;
        if recursive == RecFlag::Recursive {
            self.annot.scopes.enter();
            self.begin_group(self.w.values[base], followed);
            self.begin_body(self.w.values[base + 2]);
        }
        let ty = self.open_body(base, 0, &bindings[0])?;
        Ok(self.child(bindings[0].pvb_expr, walk.expect(ty)))
    }

    /// A binding's body or the expression below is typed.
    pub(super) fn resume_let(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let open = self.w.frames[frame];
        let ExpressionDesc::Pexp_let((recursive, bindings, below)) =
            &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of a let");
        };
        let recursive = *recursive == RecFlag::Recursive;
        let bindings = arena.vb_list(*bindings);
        let at = open.state as usize;
        let base = open.base as usize;
        if at == bindings.len() {
            // The type is that of the expression below, which was expected to
            // have the same. Its one slot says whether the bodies are expansive.
            self.leave_scope();
            if recursive {
                self.check_recursive_bodies(bindings)?;
            }
            let flags = child.flags & self.w.values[base];
            self.pop_frame();
            let ty = child.ty;
            return Ok(self.done(open.node, Typed { ty, flags }, NONE));
        }
        self.bound(base, at, bindings, child)?;
        self.w.frames[frame].state += 1;
        if let Some(next) = bindings.get(at + 1) {
            if recursive {
                self.begin_body(self.w.values[base + 3 + at]);
            }
            let ty = self.open_body(base, at + 1, next)?;
            return Ok(self.child(next.pvb_expr, open.walk.expect(ty)));
        }
        let variables = self.w.values[base];
        if recursive {
            self.end_group(variables, &bindings[0])?;
        }
        self.check_bindings(base, bindings)?;
        let flags = self.close_bindings(base, bindings.len());
        self.w.values.truncate(base);
        self.w.values.push(flags);
        if recursive {
            self.check_recursive_patterns(bindings)?;
            self.drop_variables(variables);
        } else {
            self.annot.scopes.enter();
            self.bind_variables(variables);
        }
        Ok(self.child(*below, open.walk.expect(open.walk.expected)))
    }

    /// `type_binding` (compiler/ml/typecore.ml:5164-5175): a `let` that is an
    /// item. Its variables are bound in the current scope, and
    /// `WalkState::weak` is set when one of its types is not closed. Slots and cost
    /// of [`Walker::enter_let`], and when a body is expansive one walk of the types of
    /// the item's patterns, each node once.
    pub(super) fn enter_bindings(
        &mut self,
        recursive: RecFlag,
        bindings: &'a [ValueBinding],
    ) -> Result<Flow, Stop> {
        self.w.rows.begin(self.annot.arena);
        self.annot.st.vars.reset(self.annot.c.g.level);
        let walk = self.w.frames.last().expect("the structure's").walk;
        self.push_frame(ExprIdx(NONE), FrameKind::Bindings, walk);
        let base = self.w.values.len();
        let owner = match self.in_unit() {
            true => Owner::Unit(self.w.exports.len() as u32),
            false => Owner::Module,
        };
        let followed = self.open_bindings(recursive, bindings, owner)?;
        if recursive == RecFlag::Recursive {
            self.begin_group(self.w.values[base], followed);
            self.begin_body(self.w.values[base + 2]);
        }
        let ty = self.open_body(base, 0, &bindings[0])?;
        Ok(self.child(bindings[0].pvb_expr, walk.expect(ty)))
    }

    /// The body of a binding of an item is typed.
    pub(super) fn resume_bindings(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let Item::Values(recursive, bindings) = self.item else {
            unreachable!("the frame of a let");
        };
        let recursive = recursive == RecFlag::Recursive;
        let open = self.w.frames[frame];
        let (at, base) = (open.state as usize, open.base as usize);
        self.bound(base, at, bindings, child)?;
        if let Some(next) = bindings.get(at + 1) {
            self.w.frames[frame].state += 1;
            if recursive {
                self.begin_body(self.w.values[base + 3 + at]);
            }
            let ty = self.open_body(base, at + 1, next)?;
            return Ok(self.child(next.pvb_expr, open.walk.expect(ty)));
        }
        let variables = self.w.values[base];
        if recursive {
            self.end_group(variables, &bindings[0])?;
        }
        self.check_bindings(base, bindings)?;
        let flags = self.close_bindings(base, bindings.len());
        // Every variable was generalized but those `generalize_expansive`
        // lowered, and those that only the type of a `...rest` has: it is no
        // pattern's (compiler/ml/typecore.ml:5144).
        let first = self.w.values[base + 1];
        let last = self.w.values[base + 1 + bindings.len()] & !EXPANSIVE;
        let rests = &self.w.pats.rests;
        let rests = &rests[rests.partition_point(|rest| rest[0] < first)..];
        let rests = &rests[..rests.partition_point(|rest| rest[0] <= last)];
        if flags & NONEXPANSIVE == 0 || !rests.is_empty() {
            let schemes = &self.w.schemes;
            let binders = &self.annot.scopes.binders;
            let types = self.w.pats.rows[first as usize..=last as usize].iter();
            let rests: Vec<Ty> = rests
                .iter()
                .map(|rest| schemes[binders.payload[rest[1] as usize] as usize].ty)
                .collect();
            let types = types.map(|pat| pat.ty).chain(rests.iter().copied());
            if !self.annot.c.closed_schema(types) {
                self.w.weak = true;
                // The items after this one are at a higher level (`init_def`,
                // compiler/ml/typemod.ml:1696), so none of them generalizes what it
                // leaves; a `let` in a function does.
                let level = self.annot.c.g.level;
                self.annot.c.lower_variables(rests, level);
            }
        }
        self.pop_frame();
        if self.in_unit() {
            for at in variables as usize..self.w.variables.len() {
                self.export(self.w.variables[at]);
            }
            self.w.item_ends.push(self.w.exports.len() as u32);
        }
        if recursive {
            self.drop_variables(variables);
            self.check_recursive_patterns(bindings)?;
            // compiler/ml/typemod.ml:1441.
            self.check_recursive_bodies(bindings)?;
        } else {
            self.bind_variables(variables);
        }
        self.end_bindings(flags)
    }

    /// `type_let` up to the bodies (compiler/ml/typecore.ml:4943-5062): one level
    /// more, then every pattern. The variables are made and armed, not bound.
    ///
    /// Slots pushed: the length of `WalkState::variables`, that of the pool,
    /// and a binding's pattern, to which [`Walker::bound`] adds
    /// [`EXPANSIVE`].
    ///
    /// The pattern of a recursive binding has a variable for its type, unified with
    /// an approximation of the body (4976-4991).
    ///
    /// Of an item of the unit the bindings that are `@deprecated` are kept, for its
    /// publication; of one of a module the text is, for the uses through the module
    /// (compiler/ml/typemod.ml:1441-1456).
    ///
    /// The answer is that of [`Walker::ask_warnings`].
    ///
    /// Cost: 1 step a binding, one comparison an attribute, and
    /// [`Walker::pattern`]; when recursive [`Walker::approximate_bodies`].
    fn open_bindings(
        &mut self,
        recursive: RecFlag,
        bindings: &[ValueBinding],
        owner: Owner,
    ) -> Result<bool, Stop> {
        // 4963.
        self.annot.c.g.begin_def();
        self.begin_patterns();
        let variables = self.w.variables.len() as u32;
        let base = self.w.values.len();
        self.w.values.push(variables);
        self.w.values.push(self.w.pats.rows.len() as u32);
        // The patterns that name tags, and theirs. Seldom more than one.
        let mut named: SmallVec<[(u32, Range<u32>); 2]> = SmallVec::new();
        for (at, binding) in bindings.iter().enumerate() {
            #[cfg(test)]
            super::super::steps::tick();
            let first = self.w.variables.len() as u32;
            let scope = &binding.pvb_attributes;
            self.annot.open_warnings(scope, Messages::Skip)?;
            if binding.pvb_jsx_component.is_some() {
                return Err(Stop::Declined(Declined::Jsx));
            }
            if self.annot.arena.value_constraint(binding.pvb_pat).is_some() {
                return Err(Stop::Declined(Declined::Newtype));
            }
            let ty = match recursive {
                RecFlag::Recursive => variable(&mut self.annot.c.g),
                RecFlag::Nonrecursive => Ty(NONE),
            };
            let again = recursive == RecFlag::Recursive && self.w.again_at != NONE;
            let before = if again { self.named_before(binding.pvb_pat) } else { None };
            let tags = self.w.pats.tags.len() as u32;
            let pat = self.pattern(binding.pvb_pat, ty, BinderKind::Let)?;
            let tags = tags..self.w.pats.tags.len() as u32;
            if !tags.is_empty() {
                named.push((pat, tags));
            }
            self.named_again(before, pat);
            self.w.values.push(pat);
            if owner == Owner::Expression {
                let own = &self.w.variables[first as usize..];
                self.annot.scopes.local_values(own);
            }
            self.arm_binding(first);
            self.annot.close_warnings(scope);
            let arena = self.annot.arena;
            let mut attributes = binding.pvb_attributes.iter();
            if owner == Owner::Expression
                || !attributes.any(|(name, _)| arena.get_string(name.txt) == "deprecated")
            {
                continue;
            }
            if let Owner::Unit(exported) = owner {
                self.w.deprecated.push(DeprecatedLet {
                    start: exported + first - variables,
                    end: exported + self.w.variables.len() as u32 - variables,
                    binding: at as u32,
                });
            } else {
                for variable in &self.w.variables[first as usize..] {
                    let scopes = &mut *self.annot.scopes;
                    read_deprecation(arena, scopes, *variable, &binding.pvb_attributes)?;
                }
            }
        }
        if recursive == RecFlag::Recursive {
            self.approximate_bodies(base, bindings)?;
        }
        // 4991-4998.
        for (pat, tags) in named {
            self.close_tags_of(pat, tags)?;
        }
        // 5000.
        let forced = self.annot.force();
        self.annotated(forced)?;
        if bindings.iter().any(|binding| !binding.pvb_attributes.is_empty()) {
            return self.ask_warnings(recursive, bindings, owner);
        }
        Ok(true)
    }

    /// The scopes that OCaml opens to ask whether a variable that nobody uses would
    /// warn, up to the first binding for which it would, and to arm the variables of
    /// each (5002-5051), here armed with their pattern: what an attribute without a list
    /// says in them. The answer is whether one would (`warn_about_unused_bindings`).
    /// The cost of the scopes.
    #[cold]
    fn ask_warnings(
        &mut self,
        recursive: RecFlag,
        bindings: &[ValueBinding],
        owner: Owner,
    ) -> Result<bool, Stop> {
        let unused: &[u8] = match (owner, recursive) {
            (Owner::Expression, RecFlag::Recursive) => &[26, 27, 39],
            (Owner::Expression, RecFlag::Nonrecursive) => &[26, 27],
            (_, RecFlag::Recursive) => &[32, 39],
            (_, RecFlag::Nonrecursive) => &[32],
        };
        let mut warns = false;
        for binding in bindings {
            self.annot
                .open_warnings(&binding.pvb_attributes, Messages::Skip)?;
            let sets = &self.annot.scopes.warning_sets;
            warns = unused.iter().any(|&number| sets.on(number));
            self.annot.close_warnings(&binding.pvb_attributes);
            if warns {
                break;
            }
        }
        for binding in bindings {
            self.annot
                .open_warnings(&binding.pvb_attributes, Messages::Skip)?;
            self.annot.close_warnings(&binding.pvb_attributes);
        }
        Ok(warns)
    }

    /// The body of binding `at` of the bindings whose slots start at `base` is
    /// typed. A pattern that is a variable or `_` has its type: OCaml unifies
    /// the body's with the variable it made for the pattern, at this level
    /// (decision 79). Any other was the type expected of the body; of a polymorphic
    /// one the variables must still be general (`check_univars`, 5100). O(1) and
    /// the lowering, or the walks over the body's type.
    fn bound(
        &mut self,
        base: usize,
        at: usize,
        bindings: &[ValueBinding],
        body: Typed,
    ) -> Result<(), Stop> {
        let binding = &bindings[at];
        self.annot.close_warnings(&binding.pvb_attributes);
        let slot = base + 2 + at;
        let pat = self.w.values[slot];
        if self.w.pats.rows[pat as usize].ty.0 == NONE {
            self.lower(binding.pvb_expr, body.ty)?;
            self.settle_pattern(binding.pvb_pat, pat, body.ty);
        } else if self.polymorphic(self.pattern_type(base, at)).is_some() {
            // 5100-5101.
            self.annot.c.g.end_def();
            if body.flags & NONEXPANSIVE == 0 {
                self.annot.c.generalize_expansive(body.ty);
            }
            let vars = base + 2 + bindings.len();
            if !self.stay_general(vars) {
                let loc = self.typed_location(binding.pvb_expr);
                return Err(self.refuse(ErrorKind::LessGeneral, loc, NONE));
            }
            self.w.values.truncate(vars);
        }
        if body.flags & NONEXPANSIVE == 0 {
            self.w.values[slot] |= EXPANSIVE;
        }
        Ok(())
    }

    /// The type the pattern of binding `at` has before its body is typed:
    /// `Ty(NONE)` for a variable. O(1).
    pub(super) fn pattern_type(&self, base: usize, at: usize) -> Ty {
        self.w.pats.rows[self.w.values[base + 2 + at] as usize].ty
    }

    /// The type expected of the body of binding `at`. When the pattern has a
    /// polymorphic type (5096-5098) it is an instance, one level up, whose
    /// variables are pushed as slots until [`Walker::bound`], which closes the scope
    /// of the warnings of `binding` too. O(1), and for a polymorphic one
    /// `Checker::instance_poly`.
    fn open_body(&mut self, base: usize, at: usize, binding: &ValueBinding) -> Result<Ty, Stop> {
        let ty = self.pattern_type(base, at);
        let ty = match self.polymorphic(ty) {
            None => ty,
            Some(poly) => {
                self.annot.c.g.begin_def();
                self.instance_poly(true, poly)
            }
        };
        self.annot
            .open_warnings(&binding.pvb_attributes, Messages::Say)?;
        Ok(ty)
    }

    /// The end of the `let` of a default (`Walker::open_default`), whose slots start at
    /// `base` and whose body is typed. [`Walker::check_pattern`] and
    /// [`Walker::close_bindings`].
    ///
    /// Whether the default is expansive does not matter: what is generalized here is a
    /// variable that the parameter's type does not hold, an argument that an
    /// abbreviation drops. Its variance says so, and OCaml generalizes it either way.
    pub(super) fn close_default(&mut self, base: usize) -> Result<(), Stop> {
        self.check_pattern(base, 0)?;
        self.close_bindings(base, 1);
        Ok(())
    }

    /// `check_binding` of each pattern that is no variable (5118-5137), at the
    /// pattern. O(1) for a variable, whose value matches.
    fn check_bindings(&mut self, base: usize, bindings: &[ValueBinding]) -> Result<(), Stop> {
        for (at, binding) in bindings.iter().enumerate() {
            self.annot
                .open_warnings(&binding.pvb_attributes, Messages::Skip)?;
            self.check_pattern(base, at)?;
            self.annot.close_warnings(&binding.pvb_attributes);
        }
        Ok(())
    }

    /// [`Walker::check_bindings`] of the pattern `at`.
    fn check_pattern(&mut self, base: usize, at: usize) -> Result<(), Stop> {
        let pat = self.w.values[base + 2 + at] & !EXPANSIVE;
        if self.matches_all(pat) {
            return Ok(());
        }
        let loc = self.w.pats.locs[pat as usize];
        let first = self.w.cases.len() as u32;
        self.w.cases.push(Case {
            pat,
            guard: NONE,
            loc,
        });
        let ty = self.w.pats.rows[pat as usize].ty;
        check_binding(self, ty, loc, first)?;
        Ok(())
    }

    /// `type_let` after the bodies (compiler/ml/typecore.ml:5138-5145): the level
    /// is left, `generalize_expansive` of the patterns whose body is expansive,
    /// then `generalize` of all. Whether every body is [`NONEXPANSIVE`].
    ///
    /// Cost: the walks over the types, a node of several patterns once; no step of
    /// its own.
    fn close_bindings(&mut self, base: usize, count: usize) -> u32 {
        self.annot.c.g.end_def();
        let first = self.w.values[base + 1];
        let mut flags = NONEXPANSIVE;
        let mut start = first;
        let generation = self.annot.c.begin_expansive();
        for at in base + 2..base + 2 + count {
            let end = (self.w.values[at] & !EXPANSIVE) + 1;
            if self.w.values[at] & EXPANSIVE != 0 {
                flags = 0;
                for pat in start..end {
                    let ty = self.w.pats.rows[pat as usize].ty;
                    self.annot.c.generalize_expansive_in(generation, ty);
                }
            }
            start = end;
        }
        for pat in first..start {
            let ty = self.w.pats.rows[pat as usize].ty;
            self.annot.c.generalize(ty);
        }
        flags
    }
}
