//! Locally abstract types: `(type a, x: a) => ..` and `let f: type a. t = ..`
//! (CHECKER_REWRITE 10.29, decisions 352 and 353). (R6c)

use super::super::Stop;
use super::super::decl::{ABSTRACT, DeclRow, NO_DECL, bind_declaration, variable};
use super::super::expand::{LOCAL, NEWTYPE, Newtype, PLAIN_PARAMS, TypeInfo};
use super::super::graph::NONE;
use super::super::scope::{Binder, BinderKind, Key, Namespace, USED};
use super::{Flow, FrameKind, NEWTYPES_ENTERED, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{Attributes, ExpressionDesc, StringLoc};

/// The state of a frame that is a function's, and not that of a `Pexp_newtype`.
const FUNCTION: u32 = 1;

/// The slots of a frame: the type index of its first name, those of the others
/// following it, then for each name the variable that stands for it outside.
const VARIABLES: usize = 1;

impl<'a> Walker<'a> {
    /// `Pexp_fun` with names (compiler/ml/typecore.ml:2721-2740): the function
    /// without them is typed inside all their scopes, with nothing expected.
    ///
    /// Cost: that of [`Walker::bind_newtype`] a name.
    pub(super) fn enter_function_newtypes(
        &mut self,
        node: ExprIdx,
        names: &'a [(StringLoc, Attributes)],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        for (_, attributes) in names {
            self.no_warning_scope(attributes)?;
        }
        self.push_newtypes(node, FUNCTION, walk);
        let loc = self.location(node);
        for (name, _) in names {
            self.bind_newtype(name, loc);
        }
        let flags = NEWTYPES_ENTERED;
        Ok(self.child(
            node,
            Walk {
                flags,
                ..walk.infer()
            },
        ))
    }

    /// `Pexp_newtype`, and those directly in it: the arena makes one for each name
    /// of a `let` (`ParseArena::set_value_constraint`).
    pub(super) fn enter_newtype(
        &mut self,
        node: ExprIdx,
        parts: &'a (StringLoc, ExprIdx),
        walk: Walk,
    ) -> Flow {
        self.push_newtypes(node, 0, walk);
        let loc = self.location(node);
        self.bind_newtype(&parts.0, loc);
        let mut body = parts.1;
        while let ExpressionDesc::Pexp_newtype(parts) =
            &self.annot.arena.get_expanded_expr(body).pexp_desc
        {
            let loc = self.location(body);
            self.bind_newtype(&parts.0, loc);
            body = parts.1;
        }
        self.child(body, walk.infer())
    }

    /// The frame of names that are about to be bound. O(1).
    fn push_newtypes(&mut self, node: ExprIdx, state: u32, walk: Walk) {
        self.push_frame(node, FrameKind::Newtype, walk);
        self.w.frames.last_mut().expect("pushed above").state = state;
        self.w.values.push(self.annot.c.types.rows.len() as u32);
    }

    /// The first half of `type_newtype` (compiler/ml/typecore.ml:3838-3863): one
    /// level more, and in a scope of its own an abstract type that cannot leave that
    /// level, which warns when it is not used (`Env.enter_type`,
    /// compiler/ml/env.ml:1801-1806, 1958). 3 steps: the name looked up, the binder
    /// pushed and bound.
    fn bind_newtype(&mut self, name: &StringLoc, loc: u32) {
        let text = self.name(name.txt);
        let c = &mut *self.annot.c;
        let ty = variable(&mut c.g);
        c.g.begin_def();
        let level = c.g.level;
        let type_index = c.types.rows.len() as u32;
        let newtype = c.types.newtypes.len() as u32;
        c.types.newtypes.push(Newtype {
            level,
            expansion_level: level,
        });
        let scope = c.types.add_scope(level);
        c.types.rows.push(TypeInfo {
            manifest: NONE,
            scope,
            newtype,
            arity: 0,
            flags: NEWTYPE | LOCAL,
            reserved: PLAIN_PARAMS,
        });
        self.decls.rows.resize(type_index as usize, NO_DECL);
        self.decls.rows.push(DeclRow {
            kind: ABSTRACT,
            name: text,
            loc,
            members: self.decls.members.len() as u32,
            ..NO_DECL
        });
        let scopes = &mut *self.annot.scopes;
        let key = Key::new(text, Namespace::Type);
        // OCaml counts the uses by name and place: of `type a a` a use of one is a
        // use of both (`check_usage`, compiler/ml/env.ml:1562-1576).
        let outer = scopes.head(key);
        if outer != NONE && scopes.binders.loc[outer as usize] == loc {
            scopes.mark(Binder(outer), USED);
        }
        scopes.enter();
        let binder = scopes.binders.push(key, type_index, loc, BinderKind::Type);
        bind_declaration(self.annot.arena, scopes, binder);
        self.w.values.push(ty.0);
        self.set_environment();
    }

    /// The expression inside the names is typed: the second half of `type_newtype`
    /// (3865-3882) for all of them at once, then `rue`. OCaml copies the type once a
    /// name; what an inner copy leaves for the next is only the level of a
    /// variable, which the last line lowers. Without an expected type OCaml unifies
    /// with a new variable, which lowers too.
    ///
    /// Cost: `Checker::without_types`, one unification or the lowering, and the scope
    /// of each name left.
    pub(super) fn resume_newtype(&mut self, child: Typed) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("the frame resumed");
        let base = frame.base as usize;
        let first = self.w.values[base];
        let variables = &self.w.values[base + VARIABLES..];
        let ty = self.annot.c.without_types(child.ty, first, variables);
        for _ in 0..variables.len() {
            self.annot.scopes.leave();
            self.annot.c.g.end_def();
        }
        self.set_environment();
        self.pop_frame();
        if frame.walk.expected.0 == NONE {
            self.lower(frame.node, ty)?;
        }
        // The function wrote the row of this node, with its parameters. It is taken back,
        // so that writing it again does not look like a node in two places.
        let resolved = match frame.state {
            FUNCTION => self.w.rows.take_expr(frame.node).resolved,
            _ => NONE,
        };
        self.result(frame.node, frame.walk, Typed { ty, ..child }, resolved)
    }
}
