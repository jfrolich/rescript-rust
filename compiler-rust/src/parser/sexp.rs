//! S-expression printer for AST, after OCaml's res_ast_debugger.ml
//!
//! The `res_parser -print sexp` debugging output. It is not compared with the
//! OCaml parser's.
//!
//! Uses the same Doc-based pretty printing algorithm as OCaml's Res_doc module.

use crate::parse_arena::ParseArena;
use crate::parser::ast::*;
use crate::parser::longident::Longident;
use std::io::Write;

const WIDTH: i32 = 80;

/// Document type matching OCaml's Res_doc.t
/// Text borrows from the `Sexp` being printed.
#[derive(Clone)]
enum Doc<'a> {
    Text(&'a str),
    Concat(Vec<Doc<'a>>),
    Indent(Box<Doc<'a>>),
    Line, // Becomes space if group fits, newline otherwise
    Group(Box<Doc<'a>>),
}

/// Mode for rendering: Flat (lines become spaces) or Break (lines become newlines)
#[derive(Clone, Copy, PartialEq, Debug)]
enum Mode {
    Flat,
    Break,
}

impl<'a> Doc<'a> {
    fn text(s: &'a str) -> Doc<'a> {
        Doc::Text(s)
    }

    fn concat(docs: Vec<Doc<'a>>) -> Doc<'a> {
        Doc::Concat(docs)
    }

    fn indent(doc: Doc<'a>) -> Doc<'a> {
        Doc::Indent(Box::new(doc))
    }

    fn group(doc: Doc<'a>) -> Doc<'a> {
        Doc::Group(Box::new(doc))
    }

    fn join(sep: Doc<'a>, docs: Vec<Doc<'a>>) -> Doc<'a> {
        let mut result = Vec::new();
        for (i, doc) in docs.into_iter().enumerate() {
            if i > 0 {
                result.push(sep.clone());
            }
            result.push(doc);
        }
        Doc::Concat(result)
    }

    /// Check whether `first`, followed by the pending render `stack` (top
    /// first), fits within the remaining width. Matches OCaml's `fits`.
    /// The stack is read lazily from the top, so a group check never copies it.
    fn fits(mut width: i32, first: (i32, Mode, &Doc<'a>), stack: &[(i32, Mode, &Doc<'a>)]) -> bool {
        // Work stack processed in order: children of a Concat are pushed in
        // reverse, and the outer stack is only consulted once it is empty.
        let mut work: Vec<(i32, Mode, &Doc<'a>)> = vec![first];
        let mut pending = stack.iter().rev();

        while let Some((indent, mode, doc)) = work.pop().or_else(|| pending.next().copied()) {
            if width < 0 {
                return false;
            }

            match doc {
                Doc::Text(s) => {
                    // Use char count to match OCaml's String.length behavior.
                    // With Latin-1 encoding, each original byte becomes one char,
                    // so chars().count() gives the original byte count.
                    width -= s.chars().count() as i32;
                }
                Doc::Concat(docs) => {
                    // Push children in reverse order so first child is processed first
                    for d in docs.iter().rev() {
                        work.push((indent, mode, d));
                    }
                }
                Doc::Indent(d) => {
                    work.push((indent + 2, mode, d.as_ref()));
                }
                Doc::Line => {
                    match mode {
                        Mode::Flat => width -= 1,
                        Mode::Break => return true, // Line break = we fit
                    }
                }
                Doc::Group(d) => {
                    // Groups inherit the current mode in fits check
                    work.push((indent, mode, d.as_ref()));
                }
            }
        }

        width >= 0
    }

    /// Convert to string with pretty printing using stack-based algorithm
    /// This matches OCaml's Res_doc.to_string algorithm
    fn render(&self) -> String {
        let mut out = String::new();
        let mut col: i32 = 0;

        // Stack of (indent, mode, doc)
        let mut stack: Vec<(i32, Mode, &Doc<'a>)> = vec![(0, Mode::Break, self)];

        while let Some((indent, mode, doc)) = stack.pop() {
            match doc {
                Doc::Text(s) => {
                    out.push_str(s);
                    // Use char count to match OCaml's String.length behavior.
                    // With Latin-1 encoding, each original byte becomes one char.
                    col += s.chars().count() as i32;
                }
                Doc::Concat(docs) => {
                    // Push in reverse order so first element is processed first
                    for d in docs.iter().rev() {
                        stack.push((indent, mode, d));
                    }
                }
                Doc::Indent(d) => {
                    stack.push((indent + 2, mode, d));
                }
                Doc::Line => match mode {
                    Mode::Flat => {
                        out.push(' ');
                        col += 1;
                    }
                    Mode::Break => {
                        // res_minibuffer.ml `flush_newline`: drop the spaces
                        // before the newline (an atom such as `" ~ "` can end
                        // in one).
                        out.truncate(out.trim_end_matches(' ').len());
                        out.push('\n');
                        for _ in 0..indent {
                            out.push(' ');
                        }
                        col = indent;
                    }
                },
                Doc::Group(d) => {
                    // Check if the group, in flat mode, fits WITH the rest of the stack.
                    let remaining = WIDTH - col;
                    let does_fit = Self::fits(remaining, (indent, Mode::Flat, d.as_ref()), &stack);

                    if does_fit {
                        // Fits: render in flat mode
                        stack.push((indent, Mode::Flat, d));
                    } else {
                        // Doesn't fit: render in break mode
                        stack.push((indent, Mode::Break, d));
                    }
                }
            }
        }

        out
    }
}

/// Pretty-printed sexp with proper indentation (matches OCaml Res_doc output)
#[derive(Clone)]
pub enum Sexp {
    /// A bare atom.
    Atom(String),
    /// A parenthesized list.
    List(Vec<Sexp>),
}

impl std::fmt::Display for Sexp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_doc().render())
    }
}

impl Sexp {
    /// An atom with the given text.
    pub fn atom(s: &str) -> Sexp {
        Sexp::Atom(s.to_string())
    }

    /// A list of the given items.
    pub fn list(items: Vec<Sexp>) -> Sexp {
        Sexp::List(items)
    }

    /// Convert Sexp to Doc, matching OCaml's res_ast_debugger to_doc function
    fn to_doc(&self) -> Doc<'_> {
        match self {
            Sexp::Atom(s) => Doc::text(s),
            Sexp::List(items) if items.is_empty() => Doc::text("()"),
            Sexp::List(items) if items.len() == 1 => {
                Doc::concat(vec![Doc::text("("), items[0].to_doc(), Doc::text(")")])
            }
            Sexp::List(items) => {
                let head = items[0].to_doc();
                let tail: Vec<Doc<'_>> = items[1..].iter().map(|s| s.to_doc()).collect();
                Doc::group(Doc::concat(vec![
                    Doc::text("("),
                    head,
                    Doc::indent(Doc::concat(vec![Doc::Line, Doc::join(Doc::Line, tail)])),
                    Doc::text(")"),
                ]))
            }
        }
    }
}

/// Unwrap an uppercase exotic identifier encoding.
/// `\"Uident"` becomes `Uident`; other strings pass through unchanged.
/// Matches OCaml's `Ext_ident.unwrap_uppercase_exotic`.
pub(crate) fn unwrap_uppercase_exotic(s: &str) -> &str {
    let bytes = s.as_bytes();
    if bytes.len() >= 3 && bytes[0] == b'\\' && bytes[1] == b'"' && bytes[bytes.len() - 1] == b'"' {
        &s[2..s.len() - 1]
    } else {
        s
    }
}

pub(crate) fn quote_string_literal(s: &str) -> String {
    let mut result = String::with_capacity(s.len() + 2);
    result.push('"');
    result.push_str(s);
    result.push('"');
    result
}

pub(crate) fn quote_string(s: &str) -> String {
    quote_string_literal(unwrap_uppercase_exotic(s))
}

/// The constructor name of a `spread_kind`.
pub(crate) fn spread_kind(kind: SpreadKind) -> &'static str {
    match kind {
        SpreadKind::Spread_array => "Spread_array",
        SpreadKind::Spread_list => "Spread_list",
    }
}

pub(crate) fn map_empty<T, F>(items: &[T], f: F) -> Vec<Sexp>
where
    F: Fn(&T) -> Sexp,
{
    if items.is_empty() {
        vec![Sexp::list(vec![])]
    } else {
        items.iter().map(f).collect()
    }
}

// ============================================================================
// Longident
// ============================================================================

pub(crate) fn longident_inner(arena: &crate::parse_arena::ParseArena, lid: &Longident) -> Sexp {
    match lid {
        Longident::Lident(name_idx) => {
            let name = arena.get_string(*name_idx);
            Sexp::list(vec![Sexp::atom("Lident"), Sexp::atom(&quote_string(name))])
        }
        Longident::Ldot(prefix, name_idx) => {
            let name = arena.get_string(*name_idx);
            Sexp::list(vec![
                Sexp::atom("Ldot"),
                longident_inner(arena, prefix),
                Sexp::atom(&quote_string(name)),
            ])
        }
        Longident::Lapply(l1, l2) => Sexp::list(vec![
            Sexp::atom("Lapply"),
            longident_inner(arena, l1),
            longident_inner(arena, l2),
        ]),
    }
}

pub(crate) fn longident(arena: &crate::parse_arena::ParseArena, lid: &Longident) -> Sexp {
    Sexp::list(vec![Sexp::atom("longident"), longident_inner(arena, lid)])
}

pub(crate) fn longident_idx(arena: &ParseArena, idx: crate::parse_arena::LidentIdx) -> Sexp {
    longident(arena, arena.get_longident(idx))
}

// ============================================================================
// Flags
// ============================================================================

pub(crate) fn rec_flag(flag: &RecFlag) -> Sexp {
    Sexp::atom(match flag {
        RecFlag::Recursive => "Recursive",
        RecFlag::Nonrecursive => "Nonrecursive",
    })
}

pub(crate) fn closed_flag(flag: &ClosedFlag) -> Sexp {
    Sexp::atom(match flag {
        ClosedFlag::Closed => "Closed",
        ClosedFlag::Open => "Open",
    })
}

pub(crate) fn direction_flag(flag: &DirectionFlag) -> Sexp {
    Sexp::atom(match flag {
        DirectionFlag::Upto => "Upto",
        DirectionFlag::Downto => "Downto",
    })
}

pub(crate) fn override_flag(flag: &OverrideFlag) -> Sexp {
    Sexp::atom(match flag {
        OverrideFlag::Override => "Override",
        OverrideFlag::Fresh => "Fresh",
    })
}

pub(crate) fn private_flag(flag: &PrivateFlag) -> Sexp {
    Sexp::atom(match flag {
        PrivateFlag::Private => "Private",
        PrivateFlag::Public => "Public",
    })
}

pub(crate) fn mutable_flag(flag: &MutableFlag) -> Sexp {
    Sexp::atom(match flag {
        MutableFlag::Mutable => "Mutable",
        MutableFlag::Immutable => "Immutable",
    })
}

pub(crate) fn variance(v: &Variance) -> Sexp {
    Sexp::atom(match v {
        Variance::Covariant => "Covariant",
        Variance::Contravariant => "Contravariant",
        Variance::Invariant => "Invariant",
    })
}

fn arg_label(arena: &ParseArena, lbl: &ArgLabel) -> Sexp {
    match lbl {
        ArgLabel::Nolabel => Sexp::atom("Nolabel"),
        ArgLabel::Labelled(s) => Sexp::list(vec![
            Sexp::atom("Labelled"),
            Sexp::atom(&quote_string(arena.get_string(s.txt))),
        ]),
        ArgLabel::Optional(s) => Sexp::list(vec![
            Sexp::atom("Optional"),
            Sexp::atom(&quote_string(arena.get_string(s.txt))),
        ]),
    }
}

// ============================================================================
// Constants
// ============================================================================

fn opt_char(oc: &Option<char>) -> Sexp {
    match oc {
        None => Sexp::atom("None"),
        Some(c) => Sexp::list(vec![Sexp::atom("Some"), Sexp::atom(&format!("'{}'", c))]),
    }
}

fn constant_inner(c: &Constant, arena: &ParseArena) -> Sexp {
    match c {
        Constant::Integer(txt, tag) => Sexp::list(vec![
            Sexp::atom("Pconst_integer"),
            Sexp::atom(&quote_string(arena.get_string(*txt))),
            opt_char(tag),
        ]),
        Constant::Char { source, semantic } => Sexp::list(vec![
            Sexp::atom("Pconst_char"),
            Sexp::atom(&quote_string(arena.get_string(*source))),
            Sexp::atom(&semantic.to_string()),
        ]),
        Constant::String(payload) => Sexp::list(vec![
            Sexp::atom("Pconst_string"),
            Sexp::atom(&quote_string(payload.source(arena))),
            Sexp::atom(&quote_string(payload.semantic(arena))),
        ]),
        Constant::Float(txt, tag) => Sexp::list(vec![
            Sexp::atom("Pconst_float"),
            Sexp::atom(&quote_string(arena.get_string(*txt))),
            opt_char(tag),
        ]),
    }
}

fn constant(c: &Constant, arena: &ParseArena) -> Sexp {
    Sexp::list(vec![Sexp::atom("constant"), constant_inner(c, arena)])
}

// ============================================================================
// Attributes
// ============================================================================

fn payload(arena: &ParseArena, p: &Payload) -> Sexp {
    match p {
        Payload::PStr(items) => {
            let mut parts = vec![Sexp::atom("PStr")];
            parts.extend(map_empty(items, |si| structure_item(arena, si)));
            Sexp::list(parts)
        }
        Payload::PSig(items) => Sexp::list(vec![Sexp::atom("PSig"), signature_inner(arena, items)]),
        Payload::PTyp(ct) => Sexp::list(vec![
            Sexp::atom("PTyp"),
            core_type(arena, arena.get_core_type(*ct)),
        ]),
        Payload::PPat(inner) => {
            let (ref pat, ref opt_expr) = **inner;
            Sexp::list(vec![
                Sexp::atom("PPat"),
                pattern(arena, arena.get_pat(*pat)),
                match opt_expr {
                    Some(e) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        expression(arena, arena.get_expr(*e)),
                    ]),
                    None => Sexp::atom("None"),
                },
            ])
        }
    }
}

fn attribute(arena: &ParseArena, attr: &Attribute) -> Sexp {
    let (name, p) = attr;
    Sexp::list(vec![
        Sexp::atom("attribute"),
        Sexp::atom(arena.get_string(name.txt)),
        payload(arena, p),
    ])
}

fn extension(arena: &ParseArena, ext: &Extension) -> Sexp {
    let (name, p) = ext;
    Sexp::list(vec![
        Sexp::atom("extension"),
        Sexp::atom(arena.get_string(name.txt)),
        payload(arena, p),
    ])
}

fn attributes(arena: &ParseArena, attrs: &[Attribute]) -> Sexp {
    let mut parts = vec![Sexp::atom("attributes")];
    parts.extend(map_empty(attrs, |a| attribute(arena, a)));
    Sexp::list(parts)
}

// ============================================================================
// Types
// ============================================================================

fn core_type(arena: &ParseArena, typ: &CoreType) -> Sexp {
    let desc = match &typ.ptyp_desc {
        CoreTypeDesc::Ptyp_any => Sexp::atom("Ptyp_any"),
        CoreTypeDesc::Ptyp_var(var) => Sexp::list(vec![
            Sexp::atom("Ptyp_var"),
            Sexp::atom(&quote_string(arena.get_string(*var))),
        ]),
        CoreTypeDesc::Ptyp_arrow(inner) => {
            let (arg, ret, arity) = &**inner;
            let params = arena
                .nary_arrow_args(arg, *arity)
                .iter()
                .map(|param| match &param.fixed {
                    None => Sexp::list(vec![
                        arg_label(arena, &param.lbl),
                        core_type(arena, arena.get_core_type(param.typ)),
                    ]),
                    Some(fixed) => Sexp::list(vec![
                        Sexp::atom("Parg_fixed"),
                        arg_label(arena, &param.lbl),
                        fixed_value(arena, &fixed.value),
                    ]),
                })
                .collect();
            Sexp::list(vec![
                Sexp::atom("Ptyp_arrow"),
                Sexp::list(params),
                core_type(arena, arena.get_core_type(*ret)),
            ])
        }
        CoreTypeDesc::Ptyp_tuple(types) => Sexp::list(vec![
            Sexp::atom("Ptyp_tuple"),
            Sexp::list(map_empty(arena.type_list(*types), |t| {
                core_type(arena, arena.get_core_type(*t))
            })),
        ]),
        CoreTypeDesc::Ptyp_constr(inner) => {
            let (ref lid, ref types) = *inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_constr"),
                longident_idx(arena, lid.txt),
                Sexp::list(map_empty(arena.type_list(*types), |t| {
                    core_type(arena, arena.get_core_type(*t))
                })),
            ])
        }
        CoreTypeDesc::Ptyp_object(inner) => {
            let (ref fields, ref flag) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_object"),
                closed_flag(flag),
                Sexp::list(map_empty(fields, |f| object_field(arena, f))),
            ])
        }
        CoreTypeDesc::Ptyp_alias(inner) => {
            let (ref t, ref alias) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_alias"),
                core_type(arena, arena.get_core_type(*t)),
                Sexp::atom(&quote_string(alias)),
            ])
        }
        CoreTypeDesc::Ptyp_variant(inner) => {
            let (ref rows, ref flag, ref opt_labels) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_variant"),
                Sexp::list(map_empty(rows, |r| row_field(arena, r))),
                closed_flag(flag),
                match opt_labels {
                    None => Sexp::atom("None"),
                    Some(lbls) => Sexp::list(map_empty(lbls, |s| Sexp::atom(&quote_string(s)))),
                },
            ])
        }
        CoreTypeDesc::Ptyp_poly(inner) => {
            let (ref lbls, ref t) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_poly"),
                Sexp::list(map_empty(lbls, |l| {
                    Sexp::atom(&quote_string(arena.get_string(l.txt)))
                })),
                core_type(arena, arena.get_core_type(*t)),
            ])
        }
        CoreTypeDesc::Ptyp_package(pkg_inner) => {
            let (ref mod_name, ref constraints) = **pkg_inner;
            Sexp::list(vec![
                Sexp::atom("Ptyp_package"),
                package_type(arena, mod_name, constraints),
            ])
        }
        CoreTypeDesc::Ptyp_extension(ext) => {
            Sexp::list(vec![Sexp::atom("Ptyp_extension"), extension(arena, ext)])
        }
    };
    Sexp::list(vec![Sexp::atom("core_type"), desc])
}

fn object_field(arena: &ParseArena, field: &ObjectField) -> Sexp {
    match field {
        ObjectField::Otag(lbl, attrs, t) => Sexp::list(vec![
            Sexp::atom("Otag"),
            Sexp::atom(&quote_string(arena.get_string(lbl.txt))),
            attributes(arena, attrs),
            core_type(arena, arena.get_core_type(*t)),
        ]),
        ObjectField::Oinherit(t) => Sexp::list(vec![
            Sexp::atom("Oinherit"),
            core_type(arena, arena.get_core_type(*t)),
        ]),
    }
}

fn row_field(arena: &ParseArena, field: &RowField) -> Sexp {
    match field {
        RowField::Rtag(lbl, attrs, empty, types) => Sexp::list(vec![
            Sexp::atom("Rtag"),
            Sexp::atom(&quote_string(&lbl.txt)),
            attributes(arena, attrs),
            Sexp::atom(if *empty { "true" } else { "false" }),
            Sexp::list(map_empty(types, |group| {
                Sexp::list(map_empty(&group.txt, |t| {
                    core_type(arena, arena.get_core_type(*t))
                }))
            })),
        ]),
        RowField::Rinherit(t) => Sexp::list(vec![
            Sexp::atom("Rinherit"),
            core_type(arena, arena.get_core_type(*t)),
        ]),
    }
}

fn package_type(
    arena: &ParseArena,
    mod_name: &Loc<crate::parse_arena::LidentIdx>,
    constraints: &[(
        Loc<crate::parse_arena::LidentIdx>,
        crate::parse_arena::CoreTypeIdx,
    )],
) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("package_type"),
        longident_idx(arena, mod_name.txt),
        Sexp::list(map_empty(constraints, |(lid, t)| {
            Sexp::list(vec![
                longident_idx(arena, lid.txt),
                core_type(arena, arena.get_core_type(*t)),
            ])
        })),
    ])
}

// ============================================================================
// Patterns
// ============================================================================

fn pattern(arena: &ParseArena, p: &Pattern) -> Sexp {
    let descr = match &p.ppat_desc {
        PatternDesc::Ppat_any => Sexp::atom("Ppat_any"),
        PatternDesc::Ppat_var(var) => Sexp::list(vec![
            Sexp::atom("Ppat_var"),
            Sexp::atom(&quote_string(arena.get_string(var.txt))),
        ]),
        PatternDesc::Ppat_alias(pat, alias) => Sexp::list(vec![
            Sexp::atom("Ppat_alias"),
            pattern(arena, arena.get_pat(*pat)),
            Sexp::atom(&quote_string(arena.get_string(alias.txt))),
        ]),
        PatternDesc::Ppat_constant(c) => {
            Sexp::list(vec![Sexp::atom("Ppat_constant"), constant(c, arena)])
        }
        PatternDesc::Ppat_interval(inner) => {
            let (ref lo, ref hi) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ppat_interval"),
                constant(lo, arena),
                constant(hi, arena),
            ])
        }
        PatternDesc::Ppat_tuple(pats) => Sexp::list(vec![
            Sexp::atom("Ppat_tuple"),
            Sexp::list(map_empty(arena.pat_list(*pats), |p| {
                pattern(arena, arena.get_pat(*p))
            })),
        ]),
        PatternDesc::Ppat_construct(lid, opt_pat) => Sexp::list(vec![
            Sexp::atom("Ppat_construct"),
            longident_idx(arena, lid.txt),
            Sexp::list(map_empty(arena.pat_list(opt_pat.txt), |p| {
                pattern(arena, arena.get_pat(*p))
            })),
        ]),
        PatternDesc::Ppat_variant(inner) => {
            let (ref lbl, ref opt_pat) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ppat_variant"),
                Sexp::atom(&quote_string(lbl)),
                Sexp::list(map_empty(arena.pat_list(opt_pat.txt), |p| {
                    pattern(arena, arena.get_pat(*p))
                })),
            ])
        }
        PatternDesc::Ppat_record(inner) => {
            let (ref fields, ref flag, ref record_rest) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ppat_record"),
                closed_flag(flag),
                Sexp::list(map_empty(arena.pat_field_list(*fields), |f| {
                    Sexp::list(vec![
                        longident_idx(arena, f.lid.txt),
                        pattern(arena, arena.get_pat(f.pat)),
                    ])
                })),
                match record_rest.as_ref() {
                    None => Sexp::atom("None"),
                    Some(rest) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        Sexp::list(vec![
                            Sexp::atom(arena.get_string(rest.rest_name.txt)),
                            match rest.rest_type {
                                None => Sexp::atom("None"),
                                Some(ty) => Sexp::list(vec![
                                    Sexp::atom("Some"),
                                    core_type(arena, arena.get_core_type(ty)),
                                ]),
                            },
                        ]),
                    ]),
                },
            ])
        }
        PatternDesc::Ppat_array(pats) => Sexp::list(vec![
            Sexp::atom("Ppat_array"),
            Sexp::list(map_empty(arena.pat_list(*pats), |p| {
                pattern(arena, arena.get_pat(*p))
            })),
        ]),
        PatternDesc::Ppat_dict(entries) => Sexp::list(vec![
            Sexp::atom("Ppat_dict"),
            Sexp::list(map_empty(entries, |entry| {
                Sexp::list(vec![
                    Sexp::atom(&quote_string(arena.get_string(entry.pdp_key.txt))),
                    Sexp::atom(if entry.pdp_optional {
                        "optional"
                    } else {
                        "required"
                    }),
                    pattern(arena, arena.get_pat(entry.pdp_pattern)),
                ])
            })),
        ]),
        PatternDesc::Ppat_or(p1, p2) => Sexp::list(vec![
            Sexp::atom("Ppat_or"),
            pattern(arena, arena.get_pat(*p1)),
            pattern(arena, arena.get_pat(*p2)),
        ]),
        PatternDesc::Ppat_constraint(inner) => {
            let (ref pat, ref t) = **inner;
            Sexp::list(vec![
                Sexp::atom("Ppat_constraint"),
                pattern(arena, arena.get_pat(*pat)),
                core_type(arena, arena.get_core_type(*t)),
            ])
        }
        PatternDesc::Ppat_type(lid) => {
            Sexp::list(vec![Sexp::atom("Ppat_type"), longident_idx(arena, lid.txt)])
        }
        PatternDesc::Ppat_variant_spread(lid) => Sexp::list(vec![
            Sexp::atom("Ppat_variant_spread"),
            longident_idx(arena, lid.txt),
        ]),
        PatternDesc::Ppat_unpack(name) => Sexp::list(vec![
            Sexp::atom("Ppat_unpack"),
            Sexp::atom(&quote_string(arena.get_string(name.txt))),
        ]),
        PatternDesc::Ppat_exception(pat) => Sexp::list(vec![
            Sexp::atom("Ppat_exception"),
            pattern(arena, arena.get_pat(*pat)),
        ]),
        PatternDesc::Ppat_extension(ext) => {
            Sexp::list(vec![Sexp::atom("Ppat_extension"), extension(arena, ext)])
        }
    };
    Sexp::list(vec![Sexp::atom("pattern"), descr])
}

// ============================================================================
// Expressions
// ============================================================================

fn expression(arena: &ParseArena, expr: &Expression) -> Sexp {
    let desc = match &expr.pexp_desc {
        ExpressionDesc::Pexp_braces(braces) => Sexp::list(vec![
            Sexp::atom("Pexp_braces"),
            Sexp::list(vec![
                Sexp::atom("braces_loc"),
                Sexp::atom(&arena.loc_start(braces.braces_loc).cnum.to_string()),
                Sexp::atom(&arena.loc_end(braces.braces_loc).cnum.to_string()),
            ]),
            expression(arena, arena.get_expr(braces.expr)),
        ]),
        ExpressionDesc::Pexp_ident(lid) => Sexp::list(vec![
            Sexp::atom("Pexp_ident"),
            longident_idx(arena, lid.txt),
        ]),
        ExpressionDesc::Pexp_constant(c) => {
            Sexp::list(vec![Sexp::atom("Pexp_constant"), constant(c, arena)])
        }
        ExpressionDesc::Pexp_let(inner) => {
            let (ref flag, ref vbs, ref body) = *inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_let"),
                rec_flag(flag),
                Sexp::list(map_empty(arena.vb_list(*vbs), |vb| {
                    value_binding(arena, vb)
                })),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_fun(inner) => {
            let params: Vec<Sexp> = arena
                .nary_fun_params(inner)
                .iter()
                .map(|param| {
                    Sexp::list(vec![
                        arg_label(arena, &param.p_lbl),
                        match param.p_default {
                            None => Sexp::atom("None"),
                            Some(default) => Sexp::list(vec![
                                Sexp::atom("Some"),
                                expression(arena, arena.get_expr(default)),
                            ]),
                        },
                        pattern(arena, arena.get_pat(param.p_pat)),
                    ])
                })
                .collect();
            Sexp::list(vec![
                Sexp::atom("Pexp_fun"),
                Sexp::list(map_empty(
                    arena.nary_fun_newtypes(inner),
                    |(name, attrs)| {
                        Sexp::list(vec![
                            Sexp::atom("newtype"),
                            Sexp::atom(&quote_string(arena.get_string(name.txt))),
                            attributes(arena, attrs),
                        ])
                    },
                )),
                Sexp::list(if params.is_empty() {
                    vec![Sexp::list(vec![])]
                } else {
                    params
                }),
                expression(arena, arena.get_expr(arena.nary_fun_body(inner))),
            ])
        }
        ExpressionDesc::Pexp_apply(inner) => {
            let PexpApply { ref funct, .. } = *inner;
            let args = arena.apply_args(inner.args);
            Sexp::list(vec![
                Sexp::atom("Pexp_apply"),
                expression(arena, arena.get_expr(*funct)),
                Sexp::list(map_empty(args, |(lbl, e)| {
                    Sexp::list(vec![
                        arg_label(arena, lbl),
                        expression(arena, arena.get_expr(*e)),
                    ])
                })),
            ])
        }
        ExpressionDesc::Pexp_match(inner) => {
            let (ref scrutinee, ref cases) = *inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_match"),
                expression(arena, arena.get_expr(*scrutinee)),
                Sexp::list(map_empty(arena.case_list(*cases), |c| case(arena, c))),
            ])
        }
        ExpressionDesc::Pexp_try(inner) => {
            let (ref body, ref cases, ref finally) = *inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_try"),
                expression(arena, arena.get_expr(*body)),
                Sexp::list(map_empty(arena.case_list(*cases), |c| case(arena, c))),
                match finally {
                    None => Sexp::atom("None"),
                    Some(e) => {
                        Sexp::list(vec![Sexp::atom("Some"), expression(arena, arena.get_expr(*e))])
                    }
                },
            ])
        }
        ExpressionDesc::Pexp_tuple(exprs) => Sexp::list(vec![
            Sexp::atom("Pexp_tuple"),
            Sexp::list(map_empty(arena.expr_list(*exprs), |e| {
                expression(arena, arena.get_expr(*e))
            })),
        ]),
        ExpressionDesc::Pexp_construct(lid, opt_expr) => Sexp::list(vec![
            Sexp::atom("Pexp_construct"),
            longident_idx(arena, lid.txt),
            Sexp::list(map_empty(arena.expr_list(opt_expr.txt), |e| {
                expression(arena, arena.get_expr(*e))
            })),
        ]),
        ExpressionDesc::Pexp_variant(inner) => {
            let (ref lbl, ref opt_expr) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_variant"),
                Sexp::atom(&quote_string(lbl)),
                Sexp::list(map_empty(arena.expr_list(opt_expr.txt), |e| {
                    expression(arena, arena.get_expr(*e))
                })),
            ])
        }
        ExpressionDesc::Pexp_record(inner) => {
            let (ref fields, ref opt_base) = *inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_record"),
                Sexp::list(map_empty(arena.expr_field_list(*fields), |f| {
                    Sexp::list(vec![
                        longident_idx(arena, f.lid.txt),
                        expression(arena, arena.get_expr(f.expr)),
                    ])
                })),
                match opt_base {
                    None => Sexp::atom("None"),
                    Some(e) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        expression(arena, arena.get_expr(*e)),
                    ]),
                },
            ])
        }
        ExpressionDesc::Pexp_field(e, lid) => Sexp::list(vec![
            Sexp::atom("Pexp_field"),
            expression(arena, arena.get_expr(*e)),
            longident_idx(arena, lid.txt),
        ]),
        ExpressionDesc::Pexp_setfield(inner) => {
            let (ref e1, ref lid, ref e2) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_setfield"),
                expression(arena, arena.get_expr(*e1)),
                longident_idx(arena, lid.txt),
                expression(arena, arena.get_expr(*e2)),
            ])
        }
        ExpressionDesc::Pexp_array(exprs) => Sexp::list(vec![
            Sexp::atom("Pexp_array"),
            Sexp::list(map_empty(arena.expr_list(*exprs), |e| {
                expression(arena, arena.get_expr(*e))
            })),
        ]),
        ExpressionDesc::Pexp_dict(entries) => Sexp::list(vec![
            Sexp::atom("Pexp_dict"),
            Sexp::list(map_empty(entries, |entry| match entry {
                DictEntry::Pdict_entry(key, e) => Sexp::list(vec![
                    Sexp::atom("Pdict_entry"),
                    Sexp::atom(&quote_string(arena.get_string(key.txt))),
                    expression(arena, arena.get_expr(*e)),
                ]),
                DictEntry::Pdict_spread(e) => Sexp::list(vec![
                    Sexp::atom("Pdict_spread"),
                    expression(arena, arena.get_expr(*e)),
                ]),
            })),
        ]),
        ExpressionDesc::Pexp_spread(kind, elements) => Sexp::list(vec![
            Sexp::atom("Pexp_spread"),
            Sexp::atom(spread_kind(*kind)),
            Sexp::list(map_empty(
                arena.spread_element_list(*elements),
                |element| match element {
                    SpreadElement::Pspread_item(e) => Sexp::list(vec![
                        Sexp::atom("Pspread_item"),
                        expression(arena, arena.get_expr(*e)),
                    ]),
                    SpreadElement::Pspread(e) => Sexp::list(vec![
                        Sexp::atom("Pspread"),
                        expression(arena, arena.get_expr(*e)),
                    ]),
                },
            )),
        ]),
        ExpressionDesc::Pexp_ifthenelse(inner) => {
            let (ref cond, ref then_e, ref opt_else) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_ifthenelse"),
                expression(arena, arena.get_expr(*cond)),
                expression(arena, arena.get_expr(*then_e)),
                match opt_else {
                    None => Sexp::atom("None"),
                    Some(e) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        expression(arena, arena.get_expr(*e)),
                    ]),
                },
            ])
        }
        ExpressionDesc::Pexp_ternary(inner) => {
            let (cond, consequent, alternate) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_ternary"),
                expression(arena, arena.get_expr(cond)),
                expression(arena, arena.get_expr(consequent)),
                expression(arena, arena.get_expr(alternate)),
            ])
        }
        ExpressionDesc::Pexp_sequence(e1, e2) => Sexp::list(vec![
            Sexp::atom("Pexp_sequence"),
            expression(arena, arena.get_expr(*e1)),
            expression(arena, arena.get_expr(*e2)),
        ]),
        ExpressionDesc::Pexp_break => Sexp::atom("Pexp_break"),
        ExpressionDesc::Pexp_continue => Sexp::atom("Pexp_continue"),
        ExpressionDesc::Pexp_while(cond, body) => Sexp::list(vec![
            Sexp::atom("Pexp_while"),
            expression(arena, arena.get_expr(*cond)),
            expression(arena, arena.get_expr(*body)),
        ]),
        ExpressionDesc::Pexp_for(inner) => {
            let (ref pat, ref e1, ref e2, ref flag, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_for"),
                pattern(arena, arena.get_pat(*pat)),
                expression(arena, arena.get_expr(*e1)),
                expression(arena, arena.get_expr(*e2)),
                direction_flag(flag),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_for_of(inner) => {
            let (ref pat, ref iterable, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_for_of"),
                pattern(arena, arena.get_pat(*pat)),
                expression(arena, arena.get_expr(*iterable)),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_for_await_of(inner) => {
            let (ref pat, ref iterable, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_for_await_of"),
                pattern(arena, arena.get_pat(*pat)),
                expression(arena, arena.get_expr(*iterable)),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_constraint(inner) => {
            let (ref e, ref t) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_constraint"),
                expression(arena, arena.get_expr(*e)),
                core_type(arena, arena.get_core_type(*t)),
            ])
        }
        ExpressionDesc::Pexp_coerce(inner) => {
            let (ref e, ref _t1, ref t2) = **inner;
            // OCaml doesn't include t1 in coerce sexp
            Sexp::list(vec![
                Sexp::atom("Pexp_coerce"),
                expression(arena, arena.get_expr(*e)),
                core_type(arena, arena.get_core_type(*t2)),
            ])
        }
        ExpressionDesc::Pexp_object_get(inner) => {
            let (ref obj, ref method_name) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_object_get"),
                Sexp::atom(&quote_string(&method_name.txt)),
                expression(arena, arena.get_expr(*obj)),
            ])
        }
        ExpressionDesc::Pexp_object_set(inner) => {
            let (ref obj, ref name, ref value) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_object_set"),
                Sexp::atom(&quote_string(&name.txt)),
                expression(arena, arena.get_expr(*obj)),
                expression(arena, arena.get_expr(*value)),
            ])
        }
        ExpressionDesc::Pexp_object_literal(fields) => Sexp::list(vec![
            Sexp::atom("Pexp_object_literal"),
            Sexp::list(if fields.is_empty() {
                vec![Sexp::list(vec![])]
            } else {
                fields
                    .iter()
                    .map(|(name, e)| {
                        Sexp::list(vec![
                            Sexp::atom(&name.txt),
                            expression(arena, arena.get_expr(*e)),
                        ])
                    })
                    .collect()
            }),
        ]),
        ExpressionDesc::Pexp_letmodule(inner) => {
            let (ref name, ref me, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_letmodule"),
                Sexp::atom(&quote_string(arena.get_string(name.txt))),
                module_expression(arena, arena.get_mod_expr(*me)),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_letexception(inner) => {
            let (ref ec, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_letexception"),
                extension_constructor(arena, ec),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_assert(e) => Sexp::list(vec![
            Sexp::atom("Pexp_assert"),
            expression(arena, arena.get_expr(*e)),
        ]),
        ExpressionDesc::Pexp_newtype(inner) => {
            let (ref name, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_newtype"),
                Sexp::atom(&quote_string(arena.get_string(name.txt))),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_pack(me) => Sexp::list(vec![
            Sexp::atom("Pexp_pack"),
            module_expression(arena, arena.get_mod_expr(*me)),
        ]),
        ExpressionDesc::Pexp_open(inner) => {
            let (ref flag, ref lid, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pexp_open"),
                override_flag(flag),
                longident_idx(arena, lid.txt),
                expression(arena, arena.get_expr(*body)),
            ])
        }
        ExpressionDesc::Pexp_regexp(regexp) => Sexp::list(vec![
            Sexp::atom("Pexp_regexp"),
            Sexp::atom(&quote_string(&regexp.pattern)),
            Sexp::atom(&quote_string(&regexp.flags)),
        ]),
        ExpressionDesc::Pexp_extension(ext) => {
            Sexp::list(vec![Sexp::atom("Pexp_extension"), extension(arena, ext)])
        }
        ExpressionDesc::Pexp_raw(raw) => Sexp::list(vec![
            Sexp::atom("Pexp_raw"),
            raw_kind(raw.kind),
            raw_source(arena, &raw.source),
        ]),
        // res_ast_debugger.ml: `name_loc` is left out, as for `Pexp_raw`.
        ExpressionDesc::Pexp_todo(todo) => Sexp::list(vec![
            Sexp::atom("Pexp_todo"),
            match todo.message {
                None => Sexp::atom("None"),
                Some(message) => Sexp::list(vec![
                    Sexp::atom("Some"),
                    expression(arena, arena.get_expr(message)),
                ]),
            },
        ]),
        ExpressionDesc::Pexp_template(template) => Sexp::list(vec![
            Sexp::atom("Pexp_template"),
            Sexp::list(
                template
                    .source_segments
                    .iter()
                    .map(|seg| Sexp::atom(&quote_string(arena.get_string(seg.txt))))
                    .collect(),
            ),
            Sexp::list(
                template
                    .values
                    .iter()
                    .map(|v| expression(arena, arena.get_expr(*v)))
                    .collect(),
            ),
        ]),
        ExpressionDesc::Pexp_tagged_template(template) => Sexp::list(vec![
            Sexp::atom("Pexp_tagged_template"),
            expression(arena, arena.get_expr(template.tag)),
            Sexp::list(
                template
                    .raw_sources
                    .iter()
                    .map(|seg| Sexp::atom(&quote_string(arena.get_string(seg.txt))))
                    .collect(),
            ),
            Sexp::list(
                template
                    .values
                    .iter()
                    .map(|v| expression(arena, arena.get_expr(*v)))
                    .collect(),
            ),
        ]),
        ExpressionDesc::Pexp_await(e) => Sexp::list(vec![
            Sexp::atom("Pexp_await"),
            expression(arena, arena.get_expr(*e)),
        ]),
        ExpressionDesc::Pexp_jsx_element(jsx) => jsx_element(arena, jsx),
    };
    Sexp::list(vec![Sexp::atom("expression"), desc])
}

fn jsx_element(arena: &ParseArena, jsx: &JsxElement) -> Sexp {
    match jsx {
        JsxElement::Fragment(frag) => Sexp::list(vec![
            Sexp::atom("Pexp_jsx_fragment"),
            Sexp::list(map_empty(&frag.children, |e| {
                expression(arena, arena.get_expr(*e))
            })),
        ]),
        JsxElement::Unary(elem) => Sexp::list(vec![
            Sexp::atom("Pexp_jsx_unary_element"),
            Sexp::list(map_empty(&elem.props, |p| jsx_prop(arena, p))),
        ]),
        JsxElement::Container(elem) => Sexp::list(vec![
            Sexp::atom("Pexp_jsx_container_element"),
            Sexp::list(map_empty(&elem.props, |p| jsx_prop(arena, p))),
            Sexp::list(map_empty(&elem.children, |e| {
                expression(arena, arena.get_expr(*e))
            })),
        ]),
    }
}

fn jsx_prop(arena: &ParseArena, prop: &JsxProp) -> Sexp {
    match prop {
        JsxProp::Punning { name, .. } => Sexp::atom(arena.get_string(name.txt)),
        JsxProp::Value { name, value, .. } => Sexp::list(vec![
            Sexp::atom(arena.get_string(name.txt)),
            expression(arena, arena.get_expr(*value)),
        ]),
        JsxProp::Spreading { expr, .. } => expression(arena, arena.get_expr(*expr)),
    }
}

fn case(arena: &ParseArena, c: &Case) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("case"),
        Sexp::list(vec![
            Sexp::atom("pc_lhs"),
            pattern(arena, arena.get_pat(c.pc_lhs)),
        ]),
        Sexp::list(vec![
            Sexp::atom("pc_guard"),
            match &c.pc_guard {
                None => Sexp::atom("None"),
                Some(e) => Sexp::list(vec![
                    Sexp::atom("Some"),
                    expression(arena, arena.get_expr(*e)),
                ]),
            },
        ]),
        Sexp::list(vec![
            Sexp::atom("pc_rhs"),
            expression(arena, arena.get_expr(c.pc_rhs)),
        ]),
    ])
}

fn value_binding(arena: &ParseArena, vb: &ValueBinding) -> Sexp {
    let constraint = arena.value_constraint(vb.pvb_pat).map_or_else(
        || Sexp::atom("None"),
        |constraint| {
            Sexp::list(vec![
                Sexp::atom("Some"),
                Sexp::list(
                    constraint
                        .pvc_newtypes
                        .iter()
                        .map(|name| Sexp::atom(&quote_string(arena.get_string(name.txt))))
                        .collect(),
                ),
                core_type(arena, arena.get_core_type(constraint.pvc_type)),
            ])
        },
    );
    Sexp::list(
        vec![
            Sexp::atom("value_binding"),
            pattern(arena, arena.get_pat(vb.pvb_pat)),
            constraint,
            expression(arena, arena.get_expr(vb.pvb_expr)),
            attributes(arena, &vb.pvb_attributes),
        ]
        .into_iter()
        .chain(jsx_component(arena, vb.pvb_jsx_component.as_deref()))
        .collect(),
    )
}

// ============================================================================
// Type declarations
// ============================================================================

fn type_declaration(arena: &ParseArena, td: &TypeDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("type_declaration"),
        Sexp::atom(&quote_string(arena.get_string(td.ptype_name.txt))),
        Sexp::list(vec![
            Sexp::atom("ptype_params"),
            Sexp::list(map_empty(&td.ptype_params, |(t, v)| {
                Sexp::list(vec![core_type(arena, arena.get_core_type(*t)), variance(v)])
            })),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptype_cstrs"),
            Sexp::list(map_empty(&td.ptype_cstrs, |(t1, t2, _)| {
                Sexp::list(vec![
                    core_type(arena, arena.get_core_type(*t1)),
                    core_type(arena, arena.get_core_type(*t2)),
                ])
            })),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptype_kind"),
            type_kind(arena, &td.ptype_kind),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptype_manifest"),
            match &td.ptype_manifest {
                None => Sexp::atom("None"),
                Some(t) => Sexp::list(vec![
                    Sexp::atom("Some"),
                    core_type(arena, arena.get_core_type(*t)),
                ]),
            },
        ]),
        Sexp::list(vec![
            Sexp::atom("ptype_private"),
            private_flag(&td.ptype_private),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptype_origin"),
            Sexp::atom(match td.ptype_origin {
                TypeDeclarationOrigin::Declared => "Declared",
                TypeDeclarationOrigin::Inline_record_definition => "Inline_record_definition",
            }),
        ]),
        attributes(arena, &td.ptype_attributes),
    ])
}

fn type_kind(arena: &ParseArena, kind: &TypeKind) -> Sexp {
    match kind {
        TypeKind::Ptype_abstract => Sexp::atom("Ptype_abstract"),
        TypeKind::Ptype_variant(ctors) => Sexp::list(vec![
            Sexp::atom("Ptype_variant"),
            Sexp::list(map_empty(ctors, |cd| constructor_declaration(arena, cd))),
        ]),
        TypeKind::Ptype_record(fields) => Sexp::list(vec![
            Sexp::atom("Ptype_record"),
            Sexp::list(map_empty(fields, |ld| label_declaration(arena, ld))),
        ]),
        TypeKind::Ptype_open => Sexp::atom("Ptype_open"),
    }
}

fn constructor_declaration(arena: &ParseArena, cd: &ConstructorDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("constructor_declaration"),
        Sexp::atom(&quote_string(arena.get_string(cd.pcd_name.txt))),
        Sexp::list(vec![
            Sexp::atom("pcd_args"),
            constructor_arguments(arena, &cd.pcd_args),
        ]),
        Sexp::list(vec![
            Sexp::atom("pcd_res"),
            match &cd.pcd_res {
                None => Sexp::atom("None"),
                Some(t) => Sexp::list(vec![
                    Sexp::atom("Some"),
                    core_type(arena, arena.get_core_type(*t)),
                ]),
            },
        ]),
        attributes(
            arena,
            &crate::ast_helper_type::constructor_attributes(arena, cd),
        ),
    ])
}

fn constructor_arguments(arena: &ParseArena, args: &ConstructorArguments) -> Sexp {
    match args {
        ConstructorArguments::Pcstr_tuple(types) => Sexp::list(vec![
            Sexp::atom("Pcstr_tuple"),
            Sexp::list(map_empty(types, |t| {
                core_type(arena, arena.get_core_type(*t))
            })),
        ]),
        ConstructorArguments::Pcstr_record(fields) => Sexp::list(vec![
            Sexp::atom("Pcstr_record"),
            Sexp::list(map_empty(fields, |ld| label_declaration(arena, ld))),
        ]),
    }
}

fn label_declaration(arena: &ParseArena, ld: &LabelDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("label_declaration"),
        Sexp::atom(&quote_string(arena.get_string(ld.pld_name.txt))),
        mutable_flag(&ld.pld_mutable),
        core_type(arena, arena.get_core_type(ld.pld_type)),
        attributes(arena, &ld.pld_attributes),
    ])
}

fn extension_constructor(arena: &ParseArena, ec: &ExtensionConstructor) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("extension_constructor"),
        Sexp::atom(&quote_string(arena.get_string(ec.pext_name.txt))),
        extension_constructor_kind(arena, &ec.pext_kind),
        attributes(arena, &ec.pext_attributes),
    ])
}

fn extension_constructor_kind(arena: &ParseArena, kind: &ExtensionConstructorKind) -> Sexp {
    match kind {
        ExtensionConstructorKind::Pext_decl(args, opt_res) => Sexp::list(vec![
            Sexp::atom("Pext_decl"),
            constructor_arguments(arena, args),
            match opt_res {
                None => Sexp::atom("None"),
                Some(t) => Sexp::list(vec![
                    Sexp::atom("Some"),
                    core_type(arena, arena.get_core_type(*t)),
                ]),
            },
        ]),
        ExtensionConstructorKind::Pext_rebind(lid) => Sexp::list(vec![
            Sexp::atom("Pext_rebind"),
            longident_idx(arena, lid.txt),
        ]),
    }
}

fn type_extension(arena: &ParseArena, te: &TypeExtension) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("type_extension"),
        Sexp::list(vec![
            Sexp::atom("ptyext_path"),
            longident_idx(arena, te.ptyext_path.txt),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptyext_parms"),
            Sexp::list(map_empty(&te.ptyext_params, |(t, v)| {
                Sexp::list(vec![core_type(arena, arena.get_core_type(*t)), variance(v)])
            })),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptyext_constructors"),
            Sexp::list(map_empty(&te.ptyext_constructors, |ec| {
                extension_constructor(arena, ec)
            })),
        ]),
        Sexp::list(vec![
            Sexp::atom("ptyext_private"),
            private_flag(&te.ptyext_private),
        ]),
        attributes(arena, &te.ptyext_attributes),
    ])
}

// ============================================================================
// Value descriptions
// ============================================================================

fn value_description(arena: &ParseArena, vd: &ValueDescription) -> Sexp {
    Sexp::list(
        vec![
            Sexp::atom("value_description"),
            Sexp::atom(&quote_string(arena.get_string(vd.pval_name.txt))),
            core_type(arena, arena.get_core_type(vd.pval_type)),
            // res_ast_debugger.ml `Sexp_ast.value_description` (lines 412-422):
            // a plain list, so a non-external prints `()`. Only the parsetree0
            // printer (line 1491) uses `map_empty`.
            Sexp::list(
                match &vd.pval_prim {
                    None => vec![],
                    Some(PrimitiveRepr::PrimName(s) | PrimitiveRepr::PrimRefused { name: s, .. }) => {
                        vec![arena.get_string(*s).to_string()]
                    }
                    Some(PrimitiveRepr::PrimFfi { name, .. }) => {
                        vec![name.clone(), "<ffi spec>".to_string()]
                    }
                    Some(PrimitiveRepr::PrimInlineConst(_)) => vec!["<inline const>".to_string()],
                }
                .iter()
                .map(|s| Sexp::atom(&quote_string(s)))
                .collect(),
            ),
            attributes(arena, &vd.pval_attributes),
        ]
        .into_iter()
        .chain(jsx_component(arena, vd.pval_jsx_component.as_deref()))
        .collect(),
    )
}

// ============================================================================
// Modules
// ============================================================================

fn module_expression(arena: &ParseArena, me: &ModuleExpr) -> Sexp {
    let desc = match &me.pmod_desc {
        ModuleExprDesc::Pmod_ident(lid) => Sexp::list(vec![
            Sexp::atom("Pmod_ident"),
            longident_idx(arena, lid.txt),
        ]),
        ModuleExprDesc::Pmod_structure(items) => Sexp::list(vec![
            Sexp::atom("Pmod_structure"),
            structure_inner(arena, items),
        ]),
        ModuleExprDesc::Pmod_functor(inner) => {
            let (ref name, ref opt_mt, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pmod_functor"),
                Sexp::atom(&quote_string(arena.get_string(name.txt))),
                match opt_mt {
                    None => Sexp::atom("None"),
                    Some(mt) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        module_type(arena, arena.get_mod_type(*mt)),
                    ]),
                },
                module_expression(arena, arena.get_mod_expr(*body)),
            ])
        }
        ModuleExprDesc::Pmod_apply(me1, me2) => Sexp::list(vec![
            Sexp::atom("Pmod_apply"),
            module_expression(arena, arena.get_mod_expr(*me1)),
            module_expression(arena, arena.get_mod_expr(*me2)),
        ]),
        ModuleExprDesc::Pmod_constraint(me, mt) => Sexp::list(vec![
            Sexp::atom("Pmod_constraint"),
            module_expression(arena, arena.get_mod_expr(*me)),
            module_type(arena, arena.get_mod_type(*mt)),
        ]),
        ModuleExprDesc::Pmod_unpack(e) => Sexp::list(vec![
            Sexp::atom("Pmod_unpack"),
            expression(arena, arena.get_expr(*e)),
        ]),
        ModuleExprDesc::Pmod_extension(ext) => {
            Sexp::list(vec![Sexp::atom("Pmod_extension"), extension(arena, ext)])
        }
        ModuleExprDesc::Pmod_await(m) => Sexp::list(vec![
            Sexp::atom("Pmod_await"),
            module_expression(arena, arena.get_mod_expr(*m)),
        ]),
    };
    Sexp::list(vec![
        Sexp::atom("module_expr"),
        desc,
        attributes(arena, &me.pmod_attributes),
    ])
}

fn module_type(arena: &ParseArena, mt: &ModuleType) -> Sexp {
    let desc = match &mt.pmty_desc {
        ModuleTypeDesc::Pmty_ident(lid) => Sexp::list(vec![
            Sexp::atom("Pmty_ident"),
            longident_idx(arena, lid.txt),
        ]),
        ModuleTypeDesc::Pmty_signature(items) => Sexp::list(vec![
            Sexp::atom("Pmty_signature"),
            signature_inner(arena, items),
        ]),
        ModuleTypeDesc::Pmty_functor(inner) => {
            let (ref name, ref opt_mt, ref body) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pmty_functor"),
                Sexp::atom(&quote_string(arena.get_string(name.txt))),
                match opt_mt {
                    None => Sexp::atom("None"),
                    Some(mt) => Sexp::list(vec![
                        Sexp::atom("Some"),
                        module_type(arena, arena.get_mod_type(*mt)),
                    ]),
                },
                module_type(arena, arena.get_mod_type(*body)),
            ])
        }
        ModuleTypeDesc::Pmty_with(inner) => {
            let (ref mt, ref constraints) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pmty_with"),
                module_type(arena, arena.get_mod_type(*mt)),
                Sexp::list(map_empty(constraints, |wc| with_constraint(arena, wc))),
            ])
        }
        ModuleTypeDesc::Pmty_typeof(me) => Sexp::list(vec![
            Sexp::atom("Pmty_typeof"),
            module_expression(arena, arena.get_mod_expr(*me)),
        ]),
        ModuleTypeDesc::Pmty_extension(ext) => {
            Sexp::list(vec![Sexp::atom("Pmty_extension"), extension(arena, ext)])
        }
        ModuleTypeDesc::Pmty_alias(lid) => Sexp::list(vec![
            Sexp::atom("Pmty_alias"),
            longident_idx(arena, lid.txt),
        ]),
    };
    Sexp::list(vec![
        Sexp::atom("module_type"),
        desc,
        attributes(arena, &mt.pmty_attributes),
    ])
}

fn with_constraint(arena: &ParseArena, wc: &WithConstraint) -> Sexp {
    match wc {
        WithConstraint::Pwith_type(lid, td) => Sexp::list(vec![
            Sexp::atom("Pmty_with"),
            longident_idx(arena, lid.txt),
            type_declaration(arena, td),
        ]),
        WithConstraint::Pwith_module(l1, l2) => Sexp::list(vec![
            Sexp::atom("Pwith_module"),
            longident_idx(arena, l1.txt),
            longident_idx(arena, l2.txt),
        ]),
        WithConstraint::Pwith_typesubst(lid, td) => Sexp::list(vec![
            Sexp::atom("Pwith_typesubst"),
            longident_idx(arena, lid.txt),
            type_declaration(arena, td),
        ]),
        WithConstraint::Pwith_modsubst(l1, l2) => Sexp::list(vec![
            Sexp::atom("Pwith_modsubst"),
            longident_idx(arena, l1.txt),
            longident_idx(arena, l2.txt),
        ]),
    }
}

fn module_binding(arena: &ParseArena, mb: &ModuleBinding) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("module_binding"),
        Sexp::atom(&quote_string(arena.get_string(mb.pmb_name.txt))),
        module_expression(arena, arena.get_mod_expr(mb.pmb_expr)),
        attributes(arena, &mb.pmb_attributes),
    ])
}

fn module_declaration(arena: &ParseArena, md: &ModuleDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("module_declaration"),
        Sexp::atom(&quote_string(arena.get_string(md.pmd_name.txt))),
        module_type(arena, arena.get_mod_type(md.pmd_type)),
        attributes(arena, &md.pmd_attributes),
    ])
}

fn module_type_declaration(arena: &ParseArena, mtd: &ModuleTypeDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("module_type_declaration"),
        Sexp::atom(&quote_string(arena.get_string(mtd.pmtd_name.txt))),
        match &mtd.pmtd_type {
            None => Sexp::atom("None"),
            Some(mt) => Sexp::list(vec![
                Sexp::atom("Some"),
                module_type(arena, arena.get_mod_type(*mt)),
            ]),
        },
        attributes(arena, &mtd.pmtd_attributes),
    ])
}

fn open_description(arena: &ParseArena, od: &OpenDescription) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("open_description"),
        longident_idx(arena, od.popen_lid.txt),
        attributes(arena, &od.popen_attributes),
    ])
}

fn include_declaration(arena: &ParseArena, id: &IncludeDeclaration) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("include_declaration"),
        module_expression(arena, arena.get_mod_expr(id.pincl_mod)),
        attributes(arena, &id.pincl_attributes),
    ])
}

fn include_description(arena: &ParseArena, id: &IncludeDescription) -> Sexp {
    Sexp::list(vec![
        Sexp::atom("include_description"),
        module_type(arena, arena.get_mod_type(id.pincl_mod)),
        attributes(arena, &id.pincl_attributes),
    ])
}

// ============================================================================
// Structure
// ============================================================================

/// The sexp of an implementation's structure.
pub fn structure(arena: &ParseArena, items: &[StructureItem]) -> Sexp {
    structure_inner(arena, items)
}

fn structure_inner(arena: &ParseArena, items: &[StructureItem]) -> Sexp {
    let mut parts = vec![Sexp::atom("structure")];
    parts.extend(items.iter().map(|i| structure_item(arena, i)));
    Sexp::list(parts)
}

fn structure_item(arena: &ParseArena, si: &StructureItem) -> Sexp {
    let desc = match &si.pstr_desc {
        StructureItemDesc::Pstr_derived(_) => {
            unreachable!("{}", crate::binary_ast::derive::NO_SYNTAX)
        }
        StructureItemDesc::Pstr_eval(inner) => {
            let (ref e, ref attrs) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pstr_eval"),
                expression(arena, arena.get_expr(*e)),
                attributes(arena, attrs),
            ])
        }
        StructureItemDesc::Pstr_value(inner) => {
            let (ref flag, ref vbs) = *inner;
            Sexp::list(vec![
                Sexp::atom("Pstr_value"),
                rec_flag(flag),
                Sexp::list(map_empty(arena.vb_list(*vbs), |vb| {
                    value_binding(arena, vb)
                })),
            ])
        }
        StructureItemDesc::Pstr_primitive(vd) => Sexp::list(vec![
            Sexp::atom("Pstr_primitive"),
            value_description(arena, vd),
        ]),
        StructureItemDesc::Pstr_type(inner) => {
            let (ref flag, ref tds) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pstr_type"),
                rec_flag(flag),
                Sexp::list(map_empty(tds, |td| type_declaration(arena, td))),
            ])
        }
        StructureItemDesc::Pstr_typext(te) => {
            // OCaml outputs "Pstr_type" for type extensions (not "Pstr_typext")
            Sexp::list(vec![Sexp::atom("Pstr_type"), type_extension(arena, te)])
        }
        StructureItemDesc::Pstr_exception(ec) => Sexp::list(vec![
            Sexp::atom("Pstr_exception"),
            extension_constructor(arena, ec),
        ]),
        StructureItemDesc::Pstr_module(mb) => {
            Sexp::list(vec![Sexp::atom("Pstr_module"), module_binding(arena, mb)])
        }
        StructureItemDesc::Pstr_recmodule(mbs) => Sexp::list(vec![
            Sexp::atom("Pstr_recmodule"),
            Sexp::list(map_empty(mbs, |mb| module_binding(arena, mb))),
        ]),
        StructureItemDesc::Pstr_modtype(mtd) => Sexp::list(vec![
            Sexp::atom("Pstr_modtype"),
            module_type_declaration(arena, mtd),
        ]),
        StructureItemDesc::Pstr_open(od) => {
            Sexp::list(vec![Sexp::atom("Pstr_open"), open_description(arena, od)])
        }
        StructureItemDesc::Pstr_include(id) => Sexp::list(vec![
            Sexp::atom("Pstr_include"),
            include_declaration(arena, id),
        ]),
        StructureItemDesc::Pstr_attribute(attr) => {
            Sexp::list(vec![Sexp::atom("Pstr_attribute"), attribute(arena, attr)])
        }
        StructureItemDesc::Pstr_raw(raw) => Sexp::list(vec![
            Sexp::atom("Pstr_raw"),
            raw_source(arena, &raw.source),
            attributes(arena, &raw.attrs),
        ]),
        StructureItemDesc::Pstr_extension(inner) => {
            let (ref ext, ref attrs) = **inner;
            Sexp::list(vec![
                Sexp::atom("Pstr_extension"),
                extension(arena, ext),
                attributes(arena, attrs),
            ])
        }
    };
    Sexp::list(vec![Sexp::atom("structure_item"), desc])
}

// ============================================================================
// Signature
// ============================================================================

/// The sexp of an interface's signature.
pub fn signature(arena: &ParseArena, items: &[SignatureItem]) -> Sexp {
    signature_inner(arena, items)
}

fn signature_inner(arena: &ParseArena, items: &[SignatureItem]) -> Sexp {
    let mut parts = vec![Sexp::atom("signature")];
    parts.extend(items.iter().map(|si| signature_item(arena, si)));
    Sexp::list(parts)
}

fn signature_item(arena: &ParseArena, si: &SignatureItem) -> Sexp {
    let desc = match &si.psig_desc {
        SignatureItemDesc::Psig_value(vd) => {
            Sexp::list(vec![Sexp::atom("Psig_value"), value_description(arena, vd)])
        }
        SignatureItemDesc::Psig_type(inner) => {
            let (ref flag, ref tds) = **inner;
            Sexp::list(vec![
                Sexp::atom("Psig_type"),
                rec_flag(flag),
                Sexp::list(map_empty(tds, |td| type_declaration(arena, td))),
            ])
        }
        SignatureItemDesc::Psig_typext(te) => {
            Sexp::list(vec![Sexp::atom("Psig_typext"), type_extension(arena, te)])
        }
        SignatureItemDesc::Psig_exception(ec) => Sexp::list(vec![
            Sexp::atom("Psig_exception"),
            extension_constructor(arena, ec),
        ]),
        SignatureItemDesc::Psig_module(md) => Sexp::list(vec![
            Sexp::atom("Psig_module"),
            module_declaration(arena, md),
        ]),
        SignatureItemDesc::Psig_recmodule(mds) => Sexp::list(vec![
            Sexp::atom("Psig_recmodule"),
            Sexp::list(map_empty(mds, |md| module_declaration(arena, md))),
        ]),
        SignatureItemDesc::Psig_modtype(mtd) => Sexp::list(vec![
            Sexp::atom("Psig_modtype"),
            module_type_declaration(arena, mtd),
        ]),
        SignatureItemDesc::Psig_open(od) => {
            Sexp::list(vec![Sexp::atom("Psig_open"), open_description(arena, od)])
        }
        SignatureItemDesc::Psig_include(id) => Sexp::list(vec![
            Sexp::atom("Psig_include"),
            include_description(arena, id),
        ]),
        SignatureItemDesc::Psig_attribute(attr) => {
            Sexp::list(vec![Sexp::atom("Psig_attribute"), attribute(arena, attr)])
        }
        SignatureItemDesc::Psig_extension(inner) => {
            let (ref ext, ref attrs) = **inner;
            Sexp::list(vec![
                Sexp::atom("Psig_extension"),
                extension(arena, ext),
                attributes(arena, attrs),
            ])
        }
    };
    Sexp::list(vec![Sexp::atom("signature_item"), desc])
}

// ============================================================================
// Public API
// ============================================================================

/// Convert a String to bytes using Latin-1 encoding (each char becomes a byte).
/// This matches OCaml's behavior where strings are byte sequences.
/// All chars in the string should have code points 0-255 (from Latin-1 file reading).
pub fn string_to_latin1_bytes(s: &str) -> Vec<u8> {
    s.chars().map(|c| c as u8).collect()
}

/// Write the sexp of a structure to `out` (`res_parser -print sexp`).
pub fn print_structure(arena: &ParseArena, items: &[StructureItem], out: &mut impl Write) {
    let sexp = structure(arena, items);
    // Output as Latin-1 bytes to match OCaml's byte-based string handling
    let _ = out.write_all(&string_to_latin1_bytes(&sexp.to_string()));
}

/// Write the sexp of a signature to `out` (`res_parser -print sexp`).
pub fn print_signature(arena: &ParseArena, items: &[SignatureItem], out: &mut impl Write) {
    let sexp = signature(arena, items);
    // Output as Latin-1 bytes to match OCaml's byte-based string handling
    let _ = out.write_all(&string_to_latin1_bytes(&sexp.to_string()));
}

/// res_ast_debugger.ml `Sexp_ast.fixed_value`.
fn fixed_value(arena: &ParseArena, value: &crate::parser::ast::FixedValue) -> Sexp {
    use crate::parser::ast::FixedValue;
    let source = |name: &str, txt: crate::parse_arena::StrIdx| {
        Sexp::list(vec![
            Sexp::atom(name),
            Sexp::atom(&quote_string(arena.get_string(txt))),
        ])
    };
    match value {
        FixedValue::Int(s) => source("Pfixed_int", s.txt),
        FixedValue::String(payload) => Sexp::list(vec![
            Sexp::atom("Pfixed_string"),
            Sexp::atom(&quote_string(payload.source())),
            Sexp::atom(&quote_string(payload.semantic())),
        ]),
        FixedValue::Template(s) => source("Pfixed_template", s.txt),
        FixedValue::Json(s) => source("Pfixed_json", s.txt),
    }
}

/// res_ast_debugger.ml `Sexp_ast.raw_kind`.
pub(crate) fn raw_kind(kind: RawKind) -> Sexp {
    Sexp::atom(match kind {
        RawKind::Expression => "Raw_expression",
        RawKind::Function => "Raw_function",
    })
}

/// res_ast_debugger.ml `Sexp_ast.raw_source`.
fn raw_source(arena: &ParseArena, source: &RawSource) -> Sexp {
    let (name, s) = match source {
        RawSource::String(s) => ("Raw_string", s),
        RawSource::Template(s) => ("Raw_template", s),
    };
    Sexp::list(vec![
        Sexp::atom(name),
        Sexp::atom(&quote_string(arena.get_string(s.txt))),
    ])
}

/// res_ast_debugger.ml `Sexp_ast.jsx_component`.
fn jsx_component(arena: &ParseArena, component: Option<&JsxComponent>) -> Option<Sexp> {
    let component = component?;
    Some(Sexp::list(vec![
        Sexp::atom("jsx_component"),
        jsx_component_kind(&component.pjc_kind, |t| {
            core_type(arena, arena.get_core_type(t))
        }),
        jsx_component_namespace(component.pjc_namespace),
    ]))
}

pub(crate) fn jsx_component_kind(
    kind: &JsxComponentKind,
    core_type: impl Fn(crate::parse_arena::CoreTypeIdx) -> Sexp,
) -> Sexp {
    match kind {
        JsxComponentKind::Labelled(None) => Sexp::atom("Pjc_labelled"),
        JsxComponentKind::Labelled(Some(t)) => {
            Sexp::list(vec![Sexp::atom("Pjc_labelled"), core_type(*t)])
        }
        JsxComponentKind::WithProps => Sexp::atom("Pjc_with_props"),
    }
}

pub(crate) fn jsx_component_namespace(namespace: JsxComponentNamespace) -> Sexp {
    Sexp::atom(match namespace {
        JsxComponentNamespace::React => "Pjc_react",
        JsxComponentNamespace::Jsx => "Pjc_jsx",
    })
}
