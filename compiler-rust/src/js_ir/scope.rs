//! A check that every identifier a program uses is declared around the use.
//! Run on each unit in debug builds and with `RESCRIPT_BACKEND=check`.

use super::arena::*;
use super::walk::each_child;
use crate::ident::Ident;
use ahash::AHashMap;

enum Work {
    /// The statements of a braced block: a scope of its own.
    Block(StmtList),
    Statement(Stmt),
    Expression(Expr),
    /// End of the scope whose first declaration is at this index.
    Leave(usize),
}

#[derive(Default)]
struct Scope {
    work: Vec<Work>,
    declared: Vec<Ident>,
    /// How many of `declared` each identifier is.
    visible: AHashMap<Ident, u32>,
}

impl Scope {
    fn declare(&mut self, ident: Ident) {
        self.declared.push(ident);
        *self.visible.entry(ident).or_insert(0) += 1;
    }

    fn open(&mut self) {
        self.work.push(Work::Leave(self.declared.len()));
    }

    /// Declares what the statements of one block declare, before any of them
    /// is looked at: a function may use a variable that is declared below it.
    /// A block among them is printed without braces (js_dump.ml:1262).
    fn enter(&mut self, a: &JsArena, block: &[Stmt]) {
        let mut pending = vec![block.iter()];
        while let Some(statements) = pending.last_mut() {
            let Some(&statement) = statements.next() else {
                pending.pop();
                continue;
            };
            match a.sk(statement) {
                StmtKind::Block(inner) => pending.push(a.stmts(inner).iter()),
                StmtKind::Variable(id) => {
                    let declaration = a.var(id);
                    self.declare(declaration.ident);
                    if let Some(ExprKind::RecordRest(fields, _)) = declaration.value.map(|e| a.ek(e)) {
                        for field in a.rest(fields).iter().filter_map(|field| field.ident) {
                            self.declare(field);
                        }
                    }
                    self.work.extend(declaration.value.map(Work::Expression));
                }
                _ => self.work.push(Work::Statement(statement)),
            }
        }
    }

    fn statement(&mut self, a: &JsArena, statement: Stmt) {
        let blocks = &mut self.work;
        match a.sk(statement) {
            StmtKind::Block(_) | StmtKind::Variable(_) => unreachable!("taken by `enter`"),
            StmtKind::Exp(e) | StmtKind::Return(e) | StmtKind::Throw(e) => blocks.push(Work::Expression(e)),
            StmtKind::If(condition, then_, else_) => {
                blocks.extend([Work::Expression(condition), Work::Block(then_), Work::Block(else_)])
            }
            StmtKind::While(_, condition, body) => {
                blocks.extend([Work::Expression(condition), Work::Block(body)])
            }
            StmtKind::ForRange(id) => {
                let info = a.for_range(id);
                blocks.extend(info.init.map(Work::Expression));
                blocks.push(Work::Expression(info.end));
                self.open();
                self.declare(a.ident(info.ident));
                self.work.push(Work::Block(info.body));
            }
            StmtKind::ForOf(id) | StmtKind::ForAwaitOf(id) => {
                let info = a.for_of(id);
                blocks.push(Work::Expression(info.iterable));
                self.open();
                self.declare(a.ident(info.ident));
                self.work.push(Work::Block(info.body));
            }
            StmtKind::IntSwitch(scrutinee, id) => {
                let info = a.int_switch(id);
                blocks.push(Work::Expression(scrutinee));
                blocks.extend(info.clauses.iter().map(|(_, clause)| Work::Block(clause.body)));
                blocks.extend(info.default.map(Work::Block));
            }
            StmtKind::StringSwitch(scrutinee, id) => {
                let info = a.string_switch(id);
                blocks.push(Work::Expression(scrutinee));
                blocks.extend(info.clauses.iter().map(|clause| Work::Block(clause.clause.body)));
                blocks.extend(info.default.map(Work::Block));
            }
            StmtKind::Try(id) => {
                let info = a.try_info(id);
                blocks.push(Work::Block(info.body));
                blocks.extend(info.finally.map(Work::Block));
                if let Some((exception, handler)) = info.catch {
                    self.open();
                    self.declare(a.ident(exception));
                    self.work.push(Work::Block(handler));
                }
            }
            StmtKind::Continue(_) | StmtKind::Break(_) | StmtKind::Debugger => {}
        }
    }
}

/// The name of an identifier that `program` uses where nothing declares it:
/// not a variable or parameter in scope, an import or a JavaScript global.
/// Raw JavaScript is not read.
///
/// One step per node, on a work list; one table operation per declaration
/// and per use.
pub(crate) fn undeclared(program: &JsProgram) -> Option<String> {
    let a = &program.arena;
    let mut scope = Scope::default();
    scope.enter(a, &program.block);
    if let Some(export) = program.exports.iter().find(|id| !scope.visible.contains_key(id)) {
        return Some(export.name().to_owned());
    }
    while let Some(work) = scope.work.pop() {
        match work {
            Work::Leave(start) => {
                for ident in scope.declared.drain(start..) {
                    *scope.visible.get_mut(&ident).expect("a declared identifier") -= 1;
                }
            }
            Work::Block(block) => {
                scope.open();
                scope.enter(a, a.stmts(block));
            }
            Work::Statement(statement) => scope.statement(a, statement),
            Work::Expression(e) => match a.ek(e) {
                ExprKind::Var(id) => {
                    let ident = a.ident(id);
                    if !is_raw_js_name(&ident) && scope.visible.get(&ident).is_none_or(|&n| n == 0) {
                        return Some(ident.name().to_owned());
                    }
                }
                ExprKind::Fun(f) => {
                    let f = a.fun(f);
                    scope.open();
                    for &parameter in a.ident_slice(f.params) {
                        scope.declare(parameter);
                    }
                    scope.work.push(Work::Block(f.body));
                }
                _ => each_child(a, e, |child| scope.work.push(Work::Expression(child))),
            },
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js_ir::build::{exp as JE, stmt as JS};
    use crate::js_ir::ForDirection;
    use crate::js_ir::op::Property;

    fn check(j: JsArena, block: Vec<Stmt>) -> Option<String> {
        undeclared(&JsProgram::new_in(block, Vec::new(), j))
    }

    fn function(j: &mut JsArena, params: &[Ident], body: &[Stmt]) -> Expr {
        let info = FunInfo {
            is_method: false,
            params: j.ident_list(params),
            loop_params: None,
            body: j.stmt_list(body),
            return_unit: false,
            async_: false,
            directive: None,
        };
        let f = j.fun_id(info);
        JE::new(ExprKind::Fun(f), j)
    }

    #[test]
    fn a_use_without_a_declaration_is_found_in_a_function() {
        for declared in [false, true] {
            let mut j = JsArena::new();
            let k = Ident::create_local("k");
            let read = JE::var(k, &mut j);
            let body = JS::return_(read, &mut j);
            let params = [k];
            let f = function(&mut j, &params[..usize::from(declared)], &[body]);
            let block = vec![JS::return_(f, &mut j)];
            assert_eq!(check(j, block), (!declared).then(|| "k".to_owned()));
        }
    }

    /// The scope of a block ends with it; a declaration covers the functions
    /// above it.
    #[test]
    fn a_declaration_covers_its_block() {
        for inside in [false, true] {
            let mut j = JsArena::new();
            let x = Ident::create_local("x");
            let one = JE::int(1, &mut j);
            let declaration = JS::define(x, Some(one), Property::Strict, &mut j);
            let read = JE::var(x, &mut j);
            let read = JS::return_(read, &mut j);
            let f = function(&mut j, &[], &[read]);
            let f = JS::return_(f, &mut j);
            let test = JE::bool(true, &mut j);
            let block = if inside {
                vec![JS::raw_if(test, &[f, declaration], &[], &mut j)]
            } else {
                vec![JS::raw_if(test, &[declaration], &[], &mut j), f]
            };
            assert_eq!(check(j, block), (!inside).then(|| "x".to_owned()));
        }
    }

    #[test]
    fn a_loop_variable_and_an_exception_end_with_their_blocks() {
        for case in 0..4 {
            let mut j = JsArena::new();
            let x = Ident::create_local("x");
            let read = JE::var(x, &mut j);
            let read = JS::return_(read, &mut j);
            let one = JE::int(1, &mut j);
            let uses = [read];
            let (body, after): (&[Stmt], &[Stmt]) =
                if case % 2 == 0 { (&uses, &[]) } else { (&[], &uses) };
            let first = if case < 2 {
                JS::for_range(None, Some(one), one, x, ForDirection::Upto, body, &mut j)
            } else {
                JS::try_(&[], Some((x, body)), None, &mut j)
            };
            let mut block = vec![first];
            block.extend(after);
            assert_eq!(check(j, block).is_some(), case % 2 == 1, "case {case}");
        }
    }
}
