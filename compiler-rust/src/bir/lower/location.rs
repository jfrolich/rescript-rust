//! C: source_loc_of_lam / with_block_source_loc. Only source-map runs allocate
//! this dense cache. A located NONE handle stops the search before filtering,
//! exactly as the legacy source walker does.
use super::*;
use crate::lambda::LamLoc;

#[derive(Clone, Copy, Default)]
pub(super) struct Fact {
    loc: Option<LamLoc>,
    ready: bool,
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// Whether `loc` is a real source position of the unit's location
    /// table: present, not ghost, at a non-negative offset. False without a
    /// table. Cost: O(1), one row read of the table; no allocation.
    pub(super) fn is_located(&self, loc: LamLoc) -> bool {
        self.locations
            .as_deref()
            .and_then(|locations| locations.get(loc))
            .is_some_and(|loc| !loc.loc_ghost && loc.loc_start.cnum >= 0)
    }

    /// O(newly visited source nodes), amortized across all clauses. There is no
    /// recursion, including a source-map-enabled chain of 10,000 switches.
    pub(super) fn switch_location(&mut self, root: NodeId) -> Option<LamLoc> {
        self.locations.as_deref()?;
        self.switch_locations
            .resize(self.source.nodes.len(), Fact::default());
        let mut work = std::mem::take(&mut self.location_work);
        work.push((root, false));
        while let Some((node, done)) = work.pop() {
            if self.switch_locations[node.index()].ready {
                continue;
            }
            let view = self.source.view(node);
            if !done {
                work.push((node, true));
                self.location_children(view, |child| work.push((child, false)));
                continue;
            }
            self.location_steps += 1;
            let loc = match view {
                View::Apply { info, .. } => Some(self.arena.pools.apply[info.index()].loc),
                View::Prim { primitive, .. } => Some(self.arena.primitive(primitive).loc),
                View::Fun { header, .. } => Some(self.arena.function(header).loc),
                _ => {
                    let mut first = None;
                    self.location_children(view, |child| {
                        first = first.or(self.switch_locations[child.index()].loc);
                    });
                    first
                }
            };
            self.switch_locations[node.index()] = Fact { loc, ready: true };
        }
        self.location_work = work;
        self.switch_locations[root.index()]
            .loc
            .filter(|&loc| self.is_located(loc))
    }

    /// C: source_loc_of_lam's search order. O(1), at most two candidates.
    fn location_children(&self, view: View<'_>, mut visit: impl FnMut(NodeId)) {
        match view {
            View::Let { value, body, .. } => {
                if let Some(value) = value {
                    visit(value);
                }
                visit(body);
            }
            View::LetRec { body, .. }
            | View::Catch { body, .. }
            | View::Try { body, .. }
            | View::TryFinally { body, .. }
            | View::While { body, .. }
            | View::ForOf { body, .. }
            | View::ForAwaitOf { body, .. } => visit(body),
            View::Seq { second, .. } => visit(second),
            View::If { then_, .. } => visit(then_),
            // The first arm there is, located or not (lam_compile.ml:47-58):
            // the constants, then the blocks, then the default.
            View::StrSwitch {
                actions, header, ..
            }
            | View::Switch {
                actions, header, ..
            } => {
                let h = self.arena.switch(header);
                if !h.keys.is_empty() || h.has_default {
                    visit(actions[0]);
                }
            }
            View::Exit { args, .. } => {
                if let Some(&first) = args.first() {
                    visit(first);
                }
            }
            View::For { parts, .. } => visit(*parts.last().unwrap()),
            View::Assign { value, .. } => visit(value),
            // Located nodes stop the search; unlocated leaves contribute none.
            View::Apply { .. }
            | View::Prim { .. }
            | View::Fun { .. }
            | View::Var { .. }
            | View::Global { .. }
            | View::Const { .. }
            | View::Break
            | View::Continue => {}
            _ => unreachable!("source location lookup on an L node"),
        }
    }

    /// C: with_block_source_loc. O(first live slot + new location nodes). Keep
    /// an existing statement location; do not overwrite its comment.
    pub(super) fn locate_switch_run(&mut self, source: NodeId, run: Span) {
        if self.locations.is_none() {
            return;
        }
        if let Some(slot) = self.statements.first_slot(run)
            && !self.js.stmt_located(&self.arena, self.statements.head(slot))
            && let Some(loc) = self.switch_location(source)
        {
            self.js.locate_stmt(&mut self.arena, self.statements.head_mut(slot), loc);
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn location_cache_and_walk_sizes() {
        assert_eq!(std::mem::size_of::<super::Fact>(), 8);
        assert_eq!(std::mem::size_of::<(super::NodeId, bool)>(), 8);
    }
}

#[cfg(test)]
mod oracle_tests {
    use super::*;
    use crate::lambda::{
        SwitchDispatch, SwitchKey, arena::LamArena, lam_constant::Constant,
        lam_primitive::Primitive as P,
    };
    use crate::types::{
        VariantBlock, VariantBlockType, VariantConstructorCase as Case,
        VariantLiteralTag as Literal, VariantMatchingFacts, VariantTag,
    };
    #[test]
    fn ten_thousand_nested_location_searches_are_memoized() {
        let mut a = LamArena::new();
        let mut locations = crate::lambda::LamLocTable::located(Default::default());
        let loc = locations.intern(crate::location::Location::new(Default::default(), 1, 8));
        let mut root = a.prim_raw(P::PinitMod, &[], loc);
        let header = a.add_switch(
            true,
            [SwitchKey::Int(0)],
            true,
            [],
            false,
            SwitchDispatch::Direct,
        );
        for _ in 0..10_000 {
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let bodies = a.add_list(&[root]);
            root = a.switch_raw(x, bodies, header);
        }
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        state.locations = Some(&mut locations);
        assert_eq!(state.switch_location(root), Some(loc));
        assert_eq!(state.location_steps, 10_001);
        assert_eq!(state.switch_location(root), Some(loc));
        assert_eq!(state.location_steps, 10_001);
    }

    /// `n` located calls in a sequence, nested to the right or to the left.
    fn located_sequence(
        a: &mut LamArena,
        locations: &mut crate::lambda::LamLocTable,
        at: usize,
        n: usize,
        right: bool,
    ) -> crate::lambda::arena::Lam {
        let mut call = |a: &mut LamArena, i: usize| {
            let start = at + i * 10;
            let loc = crate::location::Location::new(Default::default(), start, start + 5);
            let value = a.const_(Constant::Int { i: start as i32, comment: None });
            a.prim_raw(P::PinitMod, &[value], locations.intern(loc))
        };
        let mut root = call(a, 0);
        for i in 1..n {
            let part = call(a, i);
            root = if right { a.seq_raw(part, root) } else { a.seq_raw(root, part) };
        }
        root
    }

    /// `typeof` has its own location and its operand keeps its own
    /// (js_exp_make.ml:297).
    #[test]
    fn a_typeof_and_its_operand_are_both_mapped() {
        for operand_located in [false, true] {
            let mut a = LamArena::new();
            let mut locations = crate::lambda::LamLocTable::located(Default::default());
            let operand = if operand_located {
                located_sequence(&mut a, &mut locations, 1, 1, true)
            } else {
                a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE))
            };
            let own = crate::location::Location::new(Default::default(), 50, 60);
            let root = a.prim_raw(P::Ptypeof, &[operand], locations.intern(own));
            super::super::oracle_tests::compare_mapped(a, root, &locations);
        }
    }

    /// An object primitive has no location (lam_compile.ml:1883-1945),
    /// another primitive its own.
    #[test]
    fn an_object_primitive_is_not_mapped() {
        use crate::lambda::lam_primitive::{Attr, Label, ObjParam};
        let field = ObjParam {
            obj_arg_type: Attr::Nothing,
            obj_arg_label: Label::ObjLabel { name: "a".into() },
        };
        for (primitive, operands) in [
            (P::PjsObjectCreate(vec![field]), 1),
            (P::PjsObjectGet("a".into()), 1),
            (P::PjsObjectSet("a".into()), 2),
            (P::Parrayrefu, 2),
        ] {
            let mut a = LamArena::new();
            let mut locations = crate::lambda::LamLocTable::located(Default::default());
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let own = crate::location::Location::new(Default::default(), 50, 60);
            let root = a.prim_raw(primitive, &[x, x][..operands], locations.intern(own));
            super::super::oracle_tests::compare_mapped(a, root, &locations);
        }
    }

    /// An element of an array literal has the location of the read, unless
    /// it has its own (js_exp_make.ml:530).
    #[test]
    fn an_element_of_a_literal_has_the_location_of_the_read() {
        for located in [false, true] {
            let mut a = LamArena::new();
            let mut locations = crate::lambda::LamLocTable::located(Default::default());
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let x = if located {
                let own = crate::location::Location::new(Default::default(), 5, 6);
                a.prim_raw(P::Pobjtag, &[x], locations.intern(own))
            } else {
                x
            };
            let array = a.prim_raw(P::Pmakearray, &[x], crate::lambda::LamLoc::NONE);
            let zero = a.const_(crate::lambda::Constant::Int {
                i: 0,
                comment: None,
            });
            let own = crate::location::Location::new(Default::default(), 50, 60);
            let root = a.prim_raw(P::Parrayrefu, &[array, zero], locations.intern(own));
            super::super::oracle_tests::compare_mapped(a, root, &locations);
        }
    }

    /// `await` stands where its operand does, which keeps its own mapping; its
    /// own location is not used (lam_compile_primitive.ml:615).
    #[test]
    fn an_await_is_mapped_to_its_operand() {
        for operand_located in [false, true] {
            let mut a = LamArena::new();
            let mut locations = crate::lambda::LamLocTable::located(Default::default());
            let operand = if operand_located {
                located_sequence(&mut a, &mut locations, 1, 1, true)
            } else {
                a.var(Ident::new("promise", 10, crate::ident::IdentFlags::NONE))
            };
            let own = crate::location::Location::new(Default::default(), 50, 60);
            let root = a.prim_raw(P::Pawait, &[operand], locations.intern(own));
            super::super::oracle_tests::compare_mapped(a, root, &locations);
        }
    }

    /// Branches of one, two and three expressions: the sequences are joined,
    /// so an `if` folds the same branches and keeps the same locations.
    #[test]
    fn sequence_branches_and_defaults_have_the_mappings_of_legacy() {
        for cases in 1..=3 {
            for sizes in 0..27 {
                for right in [false, true] {
                    let mut a = LamArena::new();
                    let mut locations = crate::lambda::LamLocTable::located(Default::default());
                    let bodies: Vec<_> = [sizes % 3, sizes / 3 % 3, sizes / 9, 1]
                        .into_iter()
                        .take(cases + 1)
                        .enumerate()
                        .map(|(i, n)| {
                            located_sequence(&mut a, &mut locations, 100 * i, n + 1, right)
                        })
                        .collect();
                    let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                    let keys = ["a", "b", "c"];
                    let refs: Vec<_> = keys.into_iter().zip(bodies.iter().copied()).take(cases).collect();
                    let root = a.string_switch(x, &refs, Some(bodies[cases]));
                    super::super::oracle_tests::compare_mapped(a, root, &locations);
                }
            }
        }
    }

    /// The parts of a branch are joined in one step each, whatever their
    /// nesting, and stay one statement.
    #[test]
    fn the_sequence_of_a_branch_is_joined_in_linear_steps() {
        let steps = |n: usize, right: bool| {
            let mut a = LamArena::new();
            let mut locations = crate::lambda::LamLocTable::located(Default::default());
            let body = located_sequence(&mut a, &mut locations, 0, n, right);
            let default = located_sequence(&mut a, &mut locations, 5, n, right);
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let root = a.string_switch(x, &[("a", body)], Some(default));
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            state.probe(Cx::effect(), root).unwrap();
            (state.source_steps, state.statements.pushed)
        };
        for right in [false, true] {
            let (source, pushed) = steps(1_000, right);
            let (source10, pushed10) = steps(10_000, right);
            assert!(source10 <= 10 * source, "{source} to {source10} source steps");
            assert!(pushed10 <= 10 * pushed, "{pushed} to {pushed10} statements");
        }
    }

    /// lam_compile.ml:47-58: the first arm there is decides, so an arm
    /// without a location hides the arms after it.
    #[test]
    fn an_unlocated_first_arm_hides_the_arms_after_it() {
        for direct in [false, true] {
            for located in [false, true] {
                let mut a = LamArena::new();
                let mut locations = crate::lambda::LamLocTable::located(Default::default());
                let call = located_sequence(&mut a, &mut locations, 1, 1, true);
                let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                let first = if located { call } else { x };
                let inner = if direct {
                    let header = a.add_switch(false, [SwitchKey::Int(0)], true, [], true, SwitchDispatch::Direct);
                    let bodies = a.add_list(&[first, call]);
                    a.switch_raw(x, bodies, header)
                } else {
                    a.string_switch(x, &[("a", first)], Some(call))
                };
                let mut compiler = crate::lambda::lam_compile::LambdaCompiler::new();
                compiler.set_source_map_enabled(true);
                compiler.set_lam_locs(locations.clone());
                assert_eq!(compiler.source_loc_of_lam(&a, inner).is_some(), located);
                let input = crate::bir::bridge::import_lambda(&a, inner).unwrap();
                let root = input.root;
                let mut state = State::new(input);
                state.locations = Some(&mut locations);
                assert_eq!(state.switch_location(root).is_some(), located);
            }
        }
    }

    /// A sequence that ends in a conditional: with a pure arm that becomes a
    /// statement, which must follow the head of the sequence.
    #[test]
    fn a_conditional_that_ends_a_branch_follows_its_head() {
        for arms in 0..4 {
            for branch in [false, true] {
                let mut a = LamArena::new();
                let mut locations = crate::lambda::LamLocTable::located(Default::default());
                let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                let mut arm = |a: &mut LamArena, at: usize, effect: bool| {
                    if effect {
                        located_sequence(a, &mut locations, at, 1, true)
                    } else {
                        a.const_(Constant::Int { i: 1, comment: None })
                    }
                };
                let then_ = arm(&mut a, 100, arms & 1 != 0);
                let else_ = arm(&mut a, 200, arms & 2 != 0);
                let head = arm(&mut a, 0, true);
                let default = arm(&mut a, 300, true);
                let conditional = a.if_raw(x, then_, else_);
                let mut root = a.seq_raw(head, conditional);
                if branch {
                    root = a.string_switch(x, &[("a", root)], Some(default));
                }
                super::super::oracle_tests::compare_mapped(a, root, &locations);
            }
        }
    }

    /// Two and three catches in one table, with located, equal and sequence
    /// handlers: the clauses of the dispatch follow the rule of a switch.
    #[test]
    fn the_handlers_of_a_catch_table_have_the_mappings_of_legacy() {
        for catches in 1..=3 {
            for sizes in 0..8 {
                for equal in [false, true] {
                    let mut a = LamArena::new();
                    let mut locations = crate::lambda::LamLocTable::located(Default::default());
                    let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                    let raises: Vec<_> = (0..catches).map(|i| a.static_raise(i as i32 + 1, &[])).collect();
                    let keys = ["a", "b", "c"];
                    let refs: Vec<_> = keys.into_iter().zip(raises).collect();
                    let last = located_sequence(&mut a, &mut locations, 900, 1, true);
                    let mut root = a.string_switch(x, &refs, Some(last));
                    for i in 0..catches {
                        let at = if equal { 0 } else { 100 * i };
                        let handler = located_sequence(&mut a, &mut locations, at, 1 + (sizes >> i & 1), true);
                        root = a.static_catch(root, i as i32 + 1, &[], handler);
                    }
                    super::super::oracle_tests::compare_mapped(a, root, &locations);
                }
            }
        }
    }

    #[test]
    fn switch_clause_and_fallthrough_mappings_match_legacy() {
        for kind in 0..4 {
            for count in 0..=4 {
                for fallback in [false, true] {
                    let mut a = LamArena::new();
                    let mut locations = crate::lambda::LamLocTable::located(Default::default());
                    let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                    let blocks = if kind == 3 { 2 } else { 0 };
                    let bodies: Vec<_> = (0..count + blocks + usize::from(fallback))
                        .map(|i| {
                            let value = a.const_(Constant::Int {
                                i: (i / 2) as i32,
                                comment: None,
                            });
                            let loc = locations.intern(crate::location::Location::new(
                                Default::default(),
                                i * 10,
                                i * 10 + 5,
                            ));
                            a.prim_raw(P::PinitMod, &[value], loc)
                        })
                        .collect();
                    let root = if kind == 1 {
                        let cases = (0..count)
                            .map(|i| (format!("C{i}"), bodies[i]))
                            .collect::<Vec<_>>();
                        let refs = cases
                            .iter()
                            .map(|(k, v)| (k.as_str(), *v))
                            .collect::<Vec<_>>();
                        a.string_switch(x, &refs, fallback.then(|| bodies[count]))
                    } else {
                        let tag = |i| VariantTag {
                            name: crate::name::Name::new(&format!("C{i}")),
                            literal: Literal::String(format!("C{i}")),
                        };
                        let constants = (0..count)
                            .map(|i| {
                                if kind == 0 {
                                    SwitchKey::Int(i as i32)
                                } else {
                                    SwitchKey::Constructor(Case::Constant(tag(i)))
                                }
                            })
                            .collect::<Vec<_>>();
                        let block_types = if kind == 3 {
                            vec![VariantBlockType::Number, VariantBlockType::String]
                        } else {
                            vec![]
                        };
                        let blocks = block_types
                            .iter()
                            .enumerate()
                            .map(|(i, t)| {
                                SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                                    tag: tag(i + count),
                                    block_type: t.clone(),
                                }))
                            })
                            .collect::<Vec<_>>();
                        let dispatch = if kind == 0 {
                            SwitchDispatch::Direct
                        } else {
                            SwitchDispatch::Variant(VariantMatchingFacts {
                                tag_name: None,
                                literal_tags: (0..count).map(|i| tag(i).literal).collect(),
                                block_types,
                            })
                        };
                        let header = a.add_switch(
                            !fallback, constants, !fallback, blocks, fallback, dispatch,
                        );
                        let bodies = a.add_list(&bodies);
                        a.switch_raw(x, bodies, header)
                    };
                    super::super::oracle_tests::compare_mapped(a, root, &locations);
                }
            }
        }
    }
}
