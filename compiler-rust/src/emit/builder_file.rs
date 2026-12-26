//! The file a unit of the builder is printed as (THREE_TREES 11.4, "T6d:
//! statements, functions, JSX and the program"): the directives, the comment
//! that says it is generated, the imports, the statements, the exports in the
//! form of the module system, and the comment that says whether the module has
//! effects. The text around the tree is that of `emit/program.rs`.
use super::builder::{Builder, List};
use super::program::{Tail, preamble, push_comment, write};
use super::{Unsupported, literal, raw, sourcemap};
use crate::js_ir::printer::js_export_name_cow;
use oxc_allocator::{Box as ArenaBox, GetAllocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_semantic::{Reference, Scoping};
use oxc_span::{SPAN, SourceType};
use oxc_syntax::{
    node::NodeId,
    operator::AssignmentOperator,
    reference::ReferenceFlags,
    symbol::{SymbolFlags, SymbolId},
};
use std::fmt::Write;

/// One module the file imports.
pub(crate) struct Import<'f> {
    /// The variable of the module, or of its default export.
    pub variable: u32,
    pub path: &'f str,
    pub default: bool,
    /// The attributes after `with`, in source order.
    pub attributes: &'f [(String, String)],
}

/// One value the file exports.
pub(crate) struct Export<'f> {
    pub variable: u32,
    /// Its name in the source.
    pub name: &'f str,
}

/// What a file has beside its statements.
#[derive(Default)]
pub(crate) struct File<'f> {
    pub directives: &'f [String],
    pub header: bool,
    pub commonjs: bool,
    pub imports: &'f [Import<'f>],
    pub exports: &'f [Export<'f>],
    pub side_effect: Option<&'f str>,
}

impl<'a> Builder<'a> {
    /// A string literal without a row. O(length).
    pub(super) fn text_literal(&self, text: &str) -> StringLiteral<'a> {
        StringLiteral::new(SPAN, literal::arena_string(text, self.ast.allocator()), None, &self.ast)
    }

    /// The import of a module: `import * as name from "path"`, or `import name
    /// from "path"` of a default export, with its attributes. O(bytes).
    fn import(&self, import: &Import<'_>) -> Statement<'a> {
        let binding = self.binding(import.variable);
        let specifier = if import.default {
            ImportDeclarationSpecifier::new_import_default_specifier(SPAN, binding, &self.ast)
        } else {
            ImportDeclarationSpecifier::new_import_namespace_specifier(SPAN, binding, &self.ast)
        };
        let attributes = (!import.attributes.is_empty()).then(|| {
            let mut entries = ArenaVec::with_capacity_in(import.attributes.len(), &self.ast);
            entries.extend(import.attributes.iter().map(|(key, value)| {
                let key = ImportAttributeKey::StringLiteral(self.text_literal(key));
                ImportAttribute::new(SPAN, key, self.text_literal(value), &self.ast)
            }));
            WithClause::boxed(SPAN, WithClauseKeyword::With, entries, &self.ast)
        });
        let mut specifiers = ArenaVec::with_capacity_in(1, &self.ast);
        specifiers.push(specifier);
        Statement::new_import_declaration(
            SPAN,
            Some(specifiers),
            self.text_literal(import.path),
            None,
            attributes,
            ImportOrExportKind::Value,
            &self.ast,
        )
    }

    /// `let name = require("path");`, with `.default` for a default export
    /// (OCaml `js_dump_import_export.ml:111`). O(bytes).
    fn require(&self, import: &Import<'_>) -> Statement<'a> {
        let require = Expression::new_identifier(SPAN, "require", &self.ast);
        let mut arguments = ArenaVec::with_capacity_in(1, &self.ast);
        arguments.push(Argument::StringLiteral(ArenaBox::new_in(self.text_literal(import.path), &self.ast)));
        let mut value = Expression::new_call_expression(SPAN, require, None, arguments, false, &self.ast);
        if import.default {
            value = self.member(value, "default");
        }
        let mut declarations = ArenaVec::with_capacity_in(1, &self.ast);
        declarations.push(self.declarator(import.variable, Some(value)));
        Statement::new_variable_declaration(SPAN, VariableDeclarationKind::Let, declarations, false, &self.ast)
    }

    /// `exports.name = value;`. O(length of the name).
    fn set_export(&self, name: &str, value: Expression<'a>) -> Statement<'a> {
        let exports = Expression::new_identifier(SPAN, "exports", &self.ast);
        let target = match self.member(exports, name) {
            Expression::StaticMemberExpression(node) => AssignmentTarget::StaticMemberExpression(node),
            Expression::ComputedMemberExpression(node) => AssignmentTarget::ComputedMemberExpression(node),
            _ => unreachable!("a member"),
        };
        let value = Expression::new_assignment_expression(SPAN, AssignmentOperator::Assign, target, value, &self.ast);
        Statement::new_expression_statement(SPAN, value, &self.ast)
    }

    /// The program of the statements of `body`, in print form, between the
    /// imports and the exports of `file`. Comments of raw JavaScript that lead
    /// the body stand before all of it (OCaml `js_dump_program.ml:154`): they
    /// are written to `text`, since a directive of the tree is printed first.
    /// One step per statement, import, attribute of an import and export, and
    /// the bytes of the names of an import and an export.
    pub fn program(&mut self, body: List, file: &File<'_>, text: &mut String, mut audit: Option<&mut Vec<raw::RawSegment>>) -> Program<'a> {
        let mut statements = self.statements_of(body);
        self.steps += (file.imports.iter().map(|import| 1 + import.attributes.len()).sum::<usize>() + file.exports.len()) as u64;
        let comments = statements.iter().map_while(|statement| self.comment(statement)).map(|comment| push_comment(text, comment, audit.as_deref_mut())).count();
        statements.drain(..comments);
        let exports = if file.commonjs { file.exports.len() + 1 } else { 1 };
        let mut all = ArenaVec::with_capacity_in(statements.len() + file.imports.len() + exports, &self.ast);
        all.extend(file.imports.iter().map(|import| if file.commonjs { self.require(import) } else { self.import(import) }));
        all.extend(statements);
        let mut directives = ArenaVec::new_in(&self.ast);
        if file.commonjs {
            directives.push(Directive::new(SPAN, self.text_literal("use strict"), "use strict", &self.ast));
            for export in file.exports {
                let value = Expression::Identifier(ArenaBox::new_in(self.occurrence(export.variable), &self.ast));
                all.push(self.set_export(&js_export_name_cow(export.name), value));
                // OCaml `js_dump_import_export.ml:51`.
                if export.name == "default" {
                    all.push(self.set_export("__esModule", Expression::new_boolean_literal(SPAN, true, &self.ast)));
                }
            }
        } else if !file.exports.is_empty() {
            let mut specifiers = ArenaVec::with_capacity_in(file.exports.len(), &self.ast);
            specifiers.extend(file.exports.iter().map(|export| {
                let local = ModuleExportName::IdentifierReference(self.occurrence(export.variable));
                let name = self.ast.allocator().alloc_str(&js_export_name_cow(export.name));
                let exported = ModuleExportName::IdentifierName(IdentifierName::new(SPAN, name, &self.ast));
                ExportSpecifier::new(SPAN, local, exported, ImportOrExportKind::Value, &self.ast)
            }));
            all.push(Statement::new_export_named_declaration(SPAN, specifiers, ImportOrExportKind::Value, &self.ast));
        }
        Program::new(SPAN, SourceType::mjs(), "", ArenaVec::new_in(&self.ast), None, directives, all, &self.ast)
    }

    /// The names of the variables, by index, as `oxc_codegen` reads them: a
    /// symbol and a reference to it per variable, so that a binder and a
    /// reference hold the index and no text. O(variables and the bytes of
    /// their names).
    pub fn scoping<'n>(names: impl ExactSizeIterator<Item = &'n str>) -> Scoping {
        let mut scoping = Scoping::default();
        scoping.reserve(names.len(), names.len(), 1);
        let scope = scoping.add_scope(None, NodeId::DUMMY, oxc_syntax::scope::ScopeFlags::Top);
        for name in names {
            let symbol = scoping.create_symbol(SPAN, name.into(), SymbolFlags::empty(), scope, NodeId::DUMMY);
            let reference = Reference::new_with_symbol_id(NodeId::DUMMY, symbol, scope, ReferenceFlags::Read);
            scoping.create_reference(reference);
        }
        scoping
    }

    /// [`Builder::print`] of a file without a source map.
    pub fn paper<'n>(&mut self, body: List, file: &File<'_>, names: impl ExactSizeIterator<Item = &'n str>) -> Result<String, Unsupported> {
        self.print(body, file, names, None, None).map(|(text, _)| text)
    }

    /// The text of the file of `body`, whose statements are in print form,
    /// with the name of each variable by its index, and its source map when
    /// `source_map` gives the spans the nodes were located with. A name is
    /// empty for a variable that is not printed, which a debug build asserts,
    /// and for the variable of raw JavaScript, whose name is chosen here: a
    /// hole, by [`Builder::hole`]. `Err` for raw JavaScript in a file with a source
    /// map, whose columns it would move. O(size of the unit).
    pub(super) fn print<'n>(
        &mut self,
        body: List,
        file: &File<'_>,
        names: impl ExactSizeIterator<Item = &'n str>,
        source_map: Option<&sourcemap::Options<'_>>,
        mut audit: Option<&mut Vec<raw::RawSegment>>,
    ) -> Result<(String, Option<String>), Unsupported> {
        let mut text = preamble(file.directives, file.header);
        let mut program = self.program(body, file, &mut text, audit.as_deref_mut());
        // Beside the imports, and what there is one of per export.
        let exports = if file.commonjs { file.exports.len() } else { usize::from(!file.exports.is_empty()) };
        let tail = Tail {
            statements: program.body.len() > file.imports.len() + exports,
            exports: exports > 0,
            side_effect: file.side_effect,
        };
        let source_map = match source_map {
            None => None,
            Some(options) => {
                let mut spans = sourcemap::Spans::new(options.locations.clone(), options.source);
                super::start::place(&mut program, &mut spans, self);
                if !spans.fits() {
                    return Err(Unsupported("source map: span capacity"));
                }
                program.source_text = self.ast.allocator().alloc_str(&spans.source_text());
                Some((options, spans))
            }
        };
        let mark = self.hole();
        // A variable without a name is printed as a hole of none: the naming pass
        // and the seal decide apart what is printed, and this finds them at odds.
        let unnamed = format!("{mark}$");
        let mut scoping = Self::scoping(names.map(|name| if name.is_empty() { &unnamed } else { name }));
        for (index, raw) in self.raws.iter().enumerate().filter(|(_, raw)| raw.own.is_none()) {
            self.text.clear();
            write!(self.text, "{mark}{index}$").expect("writing a String cannot fail");
            scoping.set_symbol_name(SymbolId::from_usize(raw.variable as usize), self.text.as_str().into());
        }
        let mut seen = std::mem::take(&mut self.seen);
        seen.clear();
        seen.resize(self.raws.len(), false);
        // A piece that is not seen was dropped with what it stood in.
        let file = write(&program, scoping, text, tail, source_map, |code, text, moves| {
            assert!(!code.contains(&unnamed), "a variable without a name is printed");
            raw::fill(code, &mark, |index| self.piece(index), &mut seen, text, audit, moves)
        });
        self.seen = seen;
        Ok(file)
    }
}

#[cfg(test)]
#[path = "builder_file_tests.rs"]
pub(crate) mod tests;
