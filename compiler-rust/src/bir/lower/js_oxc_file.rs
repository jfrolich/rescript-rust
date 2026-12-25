//! A unit lowered on the builder over oxc nodes, as the text of its file: the
//! names of the replay by the builder's variables, the seal and the print
//! (THREE_TREES 11.4, "T6v: the builder behind the interface, design", decision
//! 6). For the tests and check mode until the flip.
use super::Lowered;
use super::names::ScopeId;
use super::js_oxc::{Oxc, Subject, Variables};
use crate::bir::{Bir, FuncId, JsId, JsPayload, StrId, SwitchId};
use crate::emit::Unsupported;
use crate::emit::builder::Builder;
use crate::emit::builder_equal::Shared;
use crate::emit::builder_file::{Export, File};
use crate::emit::builder_seal::Unit;
use crate::emit::program::{empty, imported, preamble};
use crate::js_ir::{ModuleFormat, ModulePathResolver};
use crate::emit::sourcemap;
use crate::lambda::{LamLoc, TagInfo};
use oxc_allocator::Allocator;
use oxc_span::Span;

/// How a unit is printed.
#[derive(Clone, Copy, Default)]
pub(crate) struct Style {
    pub debug: bool,
    pub jsx_preserve: bool,
}

impl<'a> Oxc<'a> {
    /// For a unit in the arena of `allocator`, without a source map (T6y).
    /// Cost: that of `Builder::reusing`.
    pub(crate) fn new(allocator: &'a Allocator, style: Style) -> Self {
        let mut b = Builder::reusing(allocator, Default::default());
        (b.debug, b.preserve) = (style.debug, style.jsx_preserve);
        Self::over(b)
    }
}

/// The names of a unit and what the seal reads of it.
struct Names<'u> {
    a: &'u Bir,
    variables: &'u Variables,
    names: Vec<String>,
    /// [`Oxc::locations`].
    locations: &'u [LamLoc],
}
impl Names<'_> {
    /// Cost: O(1).
    fn keys(&self, info: u32) -> &[crate::bir::PropertyKey] {
        match self.a.javascript(JsId(info)) {
            JsPayload::Object(keys) => self.a.property_keys(*keys),
            JsPayload::Jsx(header) => self.a.property_keys(header.props),
            _ => unreachable!("the keys of an object"),
        }
    }
}
impl Unit for Names<'_> {
    /// Cost: O(1).
    fn name(&self, variable: u32) -> &str {
        &self.names[variable as usize]
    }
    /// Cost: O(1).
    fn label(&self, label: u32) -> &str {
        self.a.text(StrId(label))
    }
    /// Cost: O(1).
    fn is_full_call(&self, info: u32) -> bool {
        let JsPayload::Call(info) = self.a.javascript(JsId(info)) else { unreachable!("the information of a call") };
        matches!(info.kind, crate::js_ir::CallKind::MlCall | crate::js_ir::CallKind::BuiltinRuntime)
    }
    /// Cost: O(1).
    fn this(&self, header: u32) -> Option<u32> {
        let function = FuncId(header);
        let names = &self.a.js_scope.as_ref().expect("lowering scope").names;
        let is_read = names.scope(function).is_some_and(|scope| names.rows[scope.0 as usize].flags & super::names::ScopeRow::FIRST_READ != 0);
        if is_read { self.variables.met(self.a.function_parameter(function, 0)) } else { None }
    }
    /// Cost: O(1): the length of `::`.
    fn is_cons(&self, info: u32) -> bool {
        matches!(self.a.block_tag(JsId(info)), TagInfo::Constructor(constructor) if constructor.name == "::")
    }
    /// A span starts at the index of its location plus one ([`Oxc::at`]).
    /// Cost: O(1).
    fn is_one_position(&self, left: Span, right: Span) -> bool {
        let of = |span: Span| span.start.checked_sub(1).map(|at| self.locations[at as usize]);
        of(left) == of(right)
    }
    /// Cost: O(1) for one id; else one comparison of what the two name: a tag,
    /// a text, or one step per key, field or clause.
    fn is_one(&self, what: Shared, left: u32, right: u32) -> bool {
        let a = self.a;
        left == right
            || match what {
                Shared::Call => match (a.javascript(JsId(left)), a.javascript(JsId(right))) {
                    (JsPayload::Call(l), JsPayload::Call(r)) => l.kind == r.kind,
                    _ => unreachable!("the information of a call"),
                },
                Shared::Tag => a.block_tag(JsId(left)) == a.block_tag(JsId(right)),
                Shared::This => {
                    let this = |header| a.vars.j_origin[a.function_parameter(FuncId(header), 0).0 as usize];
                    this(left) == this(right)
                }
                Shared::Keys => self.keys(left) == self.keys(right),
                Shared::Fields => match (a.javascript(JsId(left)), a.javascript(JsId(right))) {
                    (&JsPayload::Rest(l), &JsPayload::Rest(r)) => a.rest_fields(l).iter().map(|field| field.name).eq(a.rest_fields(r).iter().map(|field| field.name)),
                    _ => unreachable!("the fields of a rest"),
                },
                Shared::Json | Shared::Comment => a.text(StrId(left)) == a.text(StrId(right)),
                Shared::Clauses => {
                    let comments = |id| a.switch(SwitchId(id)).clauses.iter().map(|clause| clause.comment.map(|comment| a.text(comment)));
                    comments(left).eq(comments(right))
                }
            }
    }
}

/// The text of the file of `lowered`, `Err` with the first reason for which the
/// builder gives it up (decision 7), and for a unit that wants a source map. O(size of the unit), and one search among
/// the variables per export.
pub(crate) fn text(lowered: Lowered<Oxc<'_>>, resolver: &ModulePathResolver, directives: &[String], side_effect: Option<&str>, source_map: Option<&sourcemap::Options<'_>>) -> Result<String, Unsupported> {
    // The spans here are indices of `Oxc::locations`, those of `emit/sourcemap.rs`
    // rows of its own: nothing converts them yet (THREE_TREES 11.4, "T6v").
    if source_map.is_some() {
        return Err(Unsupported("source map: the positions of the lowering are not connected"));
    }
    let Lowered { mut js, mut root, program, exports: exported, modules, printed, .. } = lowered;
    let a = &program.arena;
    let named = &a.pools.j_modules;
    let scope = a.js_scope.as_ref().expect("lowering scope");
    let entry = &scope.printed_import;
    let module = |import: usize| {
        let of = |import: usize| printed.modules.get(import).copied().flatten();
        let name = of(import).or_else(|| of(entry.get(import)?.0 as usize));
        name.map_or_else(|| named[import].id.name().to_string(), |name| name.to_string())
    };
    let mut names: Vec<String> = js
        .variables
        .subjects()
        .iter()
        .map(|subject| match *subject {
            Subject::Var(variable) => {
                let at = variable.0 as usize;
                let ident = program.idents[a.vars.j_origin[at].0 as usize];
                match a.vars.printed.get(at).copied().flatten() {
                    Some(name) if ident.stamp() != 0 => name.to_string(),
                    _ if ident.stamp() == 0 => ident.name().to_string(),
                    // A name the unit does not bind prints as it is.
                    _ if scope.names.home(variable) == ScopeId::NONE => ident.name().to_string(),
                    _ => String::new(),
                }
            }
            Subject::Import(import) => module(import.0 as usize),
            Subject::Options => modules
                .iter()
                .find(|import| named[import.0 as usize].id.name() == "Primitive_option")
                .map_or_else(|| "Primitive_option".into(), |import| module(import.0 as usize)),
            Subject::Hole | Subject::Finish => String::new(),
        })
        .collect();
    for (variable, name) in &js.finishes {
        names[*variable as usize] = name.to_string();
    }
    let paths: Vec<_> = modules
        .iter()
        .filter(|import| !named[import.0 as usize].dynamic_import)
        .filter_map(|import| Some((*import, resolver.resolve_module_path(&named[import.0 as usize])?)))
        .collect();
    let mut imports = Vec::with_capacity(paths.len());
    for (import, path) in &paths {
        // A module that is imported for its effect has no reference.
        let variable = js.variables.of_import(*import);
        if names.len() <= variable as usize {
            names.push(module(import.0 as usize));
        }
        imports.push(imported(variable, &named[import.0 as usize], path));
    }
    let exports: Vec<_> = exported
        .iter()
        .map(|id| {
            let variable = program.idents.iter().position(|ident| ident == id).and_then(|at| js.variables.met(crate::bir::VarId(at as u32)));
            Export { variable: variable.expect("an exported variable is declared"), name: id.name() }
        })
        .collect();
    let body = js.b.take_body(&mut root, 0);
    if modules.is_empty() && body.is_empty() && exports.is_empty() && side_effect.is_none() {
        return Ok(empty(preamble(directives, false), None).0);
    }
    let unit = Names { a, variables: &js.variables, names, locations: &js.locations };
    let body = js.b.seal(body, &unit);
    let commonjs = resolver.module_format() == ModuleFormat::CommonJs;
    let file = File { directives, commonjs, imports: &imports, exports: &exports, side_effect, ..File::default() };
    js.b.paper(body, &file, unit.names.iter().map(String::as_str))
}
