//! The warnings of a checked unit as the driver prints them (R5b-5,
//! CHECKER_REWRITE.md 10.22, decision 118): the rows of `Scopes::warnings`, with
//! the text OCaml has. A unit without a warning costs nothing here.

use super::decl::{EXN, LABEL_WARNING, LabelOrigin, NOT_LOCAL, PREDEFINED};
use super::exhaust::check::Found;
use super::foreign::ForeignType;
use super::name_table::Name;
use super::pattern::{FIELD_OPTIONAL, LONG};
use super::publication::{WrittenConstructor, declaration_of, written_constructor};
use super::scope::{
    Binder, BinderKind, Deprecation, Key, LOCAL_VALUE, NONE, Namespace, PATTERN, PRIVATIZE,
    Resolved, ResolvedKind, Scopes, WarningKind,
};
use super::segment::{AttributePayloadRow, ExportKind, Range, Segment, SemanticStringValue};
use super::unit::{Checked, Unit, Worker};
use super::{Declined, Stop};
use crate::attribute_payload::AttributePayload;
use crate::diagnostics::Warning;
use crate::location::Location;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{Attribute, ConstructorDeclaration, TypeKind};

/// A warning of a unit, in the order printed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reported {
    /// A `locations` handle of the unit, or `NONE`: OCaml prints only the file, as for
    /// a deprecated constructor of a case that a match misses.
    pub loc: u32,
    /// When the place is in another unit: that of a constructor a spread gives. (R6e)
    pub elsewhere: Option<Elsewhere>,
    /// It is configured as an error.
    pub error: bool,
    pub warning: Warning,
}

/// A place in another unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elsewhere {
    /// The handle of the unit, and its row of `locations`.
    pub unit: u32,
    pub row: u32,
    /// Where it starts and ends there; `None` when the unit does not say it.
    pub offsets: Option<[i32; 2]>,
}

/// A warning of the unit has a text that is not built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unprinted;

/// The text of a `@deprecated`, and whether it has a template to migrate with.
type Reason<'a> = (&'a str, bool);

impl Checked<'_> {
    /// What the driver prints for the unit, in order. `unit` is what was checked.
    /// `Err` for a warning whose text is not built: 41 and 109, which print types, 4 of
    /// a type of another unit, which prints its path; and for a `@deprecated` whose text does not decode,
    /// which only a PPX writes.
    ///
    /// Cost: O(the text), and for a warning on a member one binary search of the
    /// unit's types; for the first warning 4 [`Scopes::module_around`]. Nothing without
    /// a warning.
    pub fn report(&self, unit: &Unit<'_>) -> Result<Vec<Reported>, Unprinted> {
        report(self, unit)
    }
}

/// [`Checked::report`] of the unit in `worker`.
pub(super) fn report(worker: &Worker, unit: &Unit<'_>) -> Result<Vec<Reported>, Unprinted> {
    let scopes = &worker.scopes;
    let name = |name: Name| scopes.names.text(name).to_string();
    let mut out = Vec::with_capacity(scopes.warnings.len());
    let modules = std::cell::OnceCell::new();
    for row in &scopes.warnings {
        let (mut loc, mut elsewhere) = (row.loc, None);
        let warning = match row.kind {
            WarningKind::Deprecated => worker.deprecated(row.a, row.b)?,
            WarningKind::DeprecatedMember => worker.deprecated_member(unit, row.a, row.b)?,
            WarningKind::OpenShadows => {
                let key = Key(row.a);
                let (kind, member) = namespace_text(key);
                let (kind, name) = (kind.to_string(), name(key.name()));
                match member {
                    true => Warning::OpenShadowLabelConstructor { kind, name },
                    false => Warning::OpenShadowIdentifier { kind, name },
                }
            }
            WarningKind::Unused => scopes.unused(Binder(row.a)),
            WarningKind::UnusedOpen => Warning::UnusedOpen {
                name: scopes.path_text(scopes.opens[row.a as usize].path),
            },
            WarningKind::PartialApplication => Warning::PartialApplication,
            WarningKind::UnusedArgument => Warning::UnusedArgument,
            WarningKind::NonreturningStatement => Warning::NonreturningStatement,
            WarningKind::UnusedRecFlag => Warning::UnusedRecFlag,
            WarningKind::NonoptionalLabel => Warning::NonoptionalLabel {
                name: name(Name(row.a >> 1)),
            },
            WarningKind::MissingFields => Warning::NonClosedRecordPattern {
                fields: worker.missing_fields(row.a, row.b),
            },
            WarningKind::UselessSpread => Warning::UselessRecordWith,
            WarningKind::WildcardOfConstant => Warning::WildcardArgToConstantConstr,
            WarningKind::FragileLiteral => Warning::FragileLiteralPattern,
            WarningKind::PrivateMutation => Warning::BsPrivateRecordMutation {
                field_name: name(Name(row.a)),
            },
            WarningKind::RestOverlap => {
                let overlaps = &worker.w.pats.overlaps[row.a as usize..];
                let names = &overlaps[1..=overlaps[0] as usize];
                Warning::BsRecordRestOptionalOverlap {
                    fields: names.iter().map(|&at| name(Name(at))).collect(),
                }
            }
            WarningKind::DuplicateMember => {
                let twice = worker.decls.warnings[row.a as usize];
                let owner = |index: u32| name(worker.decls.row_of(index).name);
                let kind = match twice.second & LABEL_WARNING {
                    0 => "constructor",
                    _ => "label",
                };
                match twice.origin {
                    // `Unknown`, which is written nowhere.
                    LabelOrigin::Own(owner, _) if (owner as usize) < PREDEFINED.len() => {
                        loc = unit.arena.none_loc().0;
                    }
                    LabelOrigin::Own(owner, at) => {
                        let tree = declaration_of(&worker.w.groups, unit, owner);
                        let TypeKind::Ptype_variant(constructors) = &tree.ptype_kind else {
                            unreachable!("only a constructor has another place")
                        };
                        loc = constructors[at as usize].pcd_loc.0;
                    }
                    LabelOrigin::Published(at, constructor) => {
                        let pools = &scopes.units[at as usize].segment.signature;
                        let row = pools.constructors[constructor as usize].loc;
                        let place = pools.locations[row as usize];
                        elsewhere = Some(Elsewhere {
                            unit: at,
                            row,
                            offsets: (place.start.filename != NONE)
                                .then_some([place.start.offset, place.end.offset]),
                        });
                    }
                    LabelOrigin::Written(_) | LabelOrigin::Kept(_) | LabelOrigin::Inline(..) => {}
                }
                Warning::DuplicateDefinitions {
                    kind: kind.to_string(),
                    name: name(twice.name),
                    type1: owner(twice.first),
                    type2: owner(twice.second & !LABEL_WARNING),
                }
            }
            WarningKind::ConstraintOnGadt => Warning::ConstraintOnGadt,
            WarningKind::Match => worker.of_match(&worker.w.found[row.a as usize], &modules)?,
            WarningKind::External => worker.w.external[row.a as usize].warning.clone(),
            WarningKind::IllegalPayload => Warning::AttributePayload {
                attr: if row.b == 0 { "warning" } else { "warnerror" }.to_string(),
                message: match row.a {
                    0 => "Ill-formed list of warnings",
                    _ => "A single string literal is expected",
                }
                .to_string(),
            },
            WarningKind::Preprocessor => Warning::Preprocessor {
                message: scopes.messages[row.a as usize].clone(),
            },
            // The text of an inclusion has two places and comes with the tree of a unit
            // with an interface.
            WarningKind::DeprecatedInclusion
            | WarningKind::AmbiguousName
            | WarningKind::ToplevelExpression => {
                return Err(Unprinted);
            }
        };
        out.push(Reported {
            loc,
            elsewhere,
            error: row.error,
            warning,
        });
    }
    Ok(out)
}

/// The `@deprecated` of a value or a type of this unit
/// (`deprecated_of_attrs_with_migrate`, compiler/ml/builtin_attributes.ml:68),
/// kept for its uses: `None` when it has none, or a record without a `reason`.
/// O(attributes) and the payload.
pub(super) fn read_deprecation(
    arena: &ParseArena,
    scopes: &mut Scopes,
    binder: Binder,
    attributes: &[Attribute],
) -> Result<(), Stop> {
    let Some(attribute) = attributes
        .iter()
        .find(|(name, _)| arena.get_string(name.txt) == "deprecated")
    else {
        return Ok(());
    };
    let payload = crate::attribute_payload::read(arena, attribute, |loc| loc);
    let Ok(reason) = payload.deprecated_with_migrate() else {
        return Err(Stop::Declined(Declined::UnreadAttribute));
    };
    match reason {
        Some((text, migrates)) => scopes.deprecate(binder, text, migrates),
        None => scopes.quiet_deprecations.push(binder),
    }
    Ok(())
}

/// What the `@deprecated` among `attributes` says, and whether it has a template:
/// `None` for a record without a `reason`. O(attributes) and the payload.
pub(super) fn reason_of(
    arena: &ParseArena,
    attributes: &[Attribute],
) -> Result<Option<(Box<str>, bool)>, Stop> {
    let attribute = attributes
        .iter()
        .find(|(name, _)| arena.get_string(name.txt) == "deprecated")
        .expect("`MEMBER_WARNS`");
    match crate::attribute_payload::read(arena, attribute, |loc| loc).deprecated_with_migrate() {
        Ok(reason) => Ok(reason.map(|(text, migrates)| (text.into(), migrates))),
        Err(_) => Err(Stop::Declined(Declined::UnreadAttribute)),
    }
}

/// The `@deprecated` of a module of this unit (`deprecated_of_attrs`,
/// compiler/ml/builtin_attributes.ml:60): a record says nothing, and warns.
pub(super) fn read_module_deprecation(
    arena: &ParseArena,
    scopes: &mut Scopes,
    binder: Binder,
    attributes: &[Attribute],
) -> Result<(), Stop> {
    let mut attributes = attributes.iter();
    if let Some(attribute) = attributes.find(|(name, _)| arena.get_string(name.txt) == "deprecated")
    {
        let payload = crate::attribute_payload::read(arena, attribute, |loc| loc);
        let text = match &payload {
            AttributePayload::Deprecated { .. } => Ok(""),
            payload => payload.deprecated_string_of_opt_payload(),
        };
        let text = text.map_err(|_| Stop::Declined(Declined::UnreadAttribute))?;
        scopes.deprecate(binder, text, false);
    }
    Ok(())
}

/// Whether the `@deprecated` of a constructor warns, as [`read_deprecation`]
/// says it of a value.
pub(super) fn reads_a_reason(
    arena: &ParseArena,
    constructor: &ConstructorDeclaration,
) -> Result<bool, Stop> {
    let attribute = constructor
        .pcd_attributes
        .iter()
        .find(|(name, _)| arena.get_string(name.txt) == "deprecated")
        .expect("`MEMBER_WARNS`");
    match crate::attribute_payload::read(arena, attribute, |loc| loc).deprecated_with_migrate() {
        Ok(reason) => Ok(reason.is_some()),
        Err(_) => Err(Stop::Declined(Declined::UnreadAttribute)),
    }
}

impl Scopes {
    /// The text of a row of `Scopes::paths`. O(its bytes).
    pub(super) fn path_text(&self, path: u32) -> String {
        let mut names = Vec::new();
        let mut at = path;
        while at != NONE {
            let row = self.paths[at as usize];
            names.push(self.names.text(row.name));
            at = row.parent;
        }
        names.reverse();
        names.join(".")
    }

    /// By binder: the module that has it as a type or a module, else [`NONE`]. 1 step a
    /// binder and a member of a module.
    #[cold]
    fn module_around(&self) -> Vec<u32> {
        let mut around = vec![NONE; self.binders.len() as usize];
        for at in 0..around.len() {
            #[cfg(test)]
            super::steps::tick();
            let table = self.binders.payload[at];
            if self.binders.kind[at] != BinderKind::Module || table == NONE {
                continue;
            }
            let row = self.tables[table as usize];
            for member in &self.members[row.first as usize..(row.first + row.len) as usize] {
                #[cfg(test)]
                super::steps::tick();
                let target = member.target as usize;
                if let BinderKind::Type | BinderKind::Module = self.binders.kind[target] {
                    around[target] = at as u32;
                }
            }
        }
        around
    }

    /// The path of the type `binder` where the unit had `count` binders: with the modules
    /// that had ended (`Path.name`; inside `M` its type is `t`, after it `M.t`). `around`
    /// is [`Scopes::module_around`]. 1 step a module.
    fn type_path_at(&self, binder: u32, count: u32, around: &[u32]) -> String {
        let name = |at: u32| self.names.text(Key(self.binders.key[at as usize]).name());
        let mut names = vec![name(binder)];
        let mut module = around[binder as usize];
        while module < count {
            #[cfg(test)]
            super::steps::tick();
            names.push(name(module));
            module = around[module as usize];
        }
        names.reverse();
        names.join(".")
    }

    /// The warning of a binder nobody uses, as [`Scopes::warning_number`] counts
    /// it.
    fn unused(&self, binder: Binder) -> Warning {
        let at = binder.0 as usize;
        let name = self
            .names
            .text(Key(self.binders.key[at]).name())
            .to_string();
        let used = self.binders.used[at];
        let used_in_pattern = used & PATTERN != 0;
        let is_private = used & PRIVATIZE != 0;
        match self.binders.kind[at] {
            BinderKind::Let if used & LOCAL_VALUE != 0 => match self.unused_local(binder) {
                26 => Warning::UnusedVariable { name },
                _ => Warning::UnusedVariableStrict { name },
            },
            BinderKind::Let | BinderKind::External | BinderKind::RelativeExternal => {
                Warning::UnusedValueDeclaration { name }
            }
            BinderKind::Alias => Warning::UnusedVariable { name },
            BinderKind::Variable => Warning::UnusedVariableStrict { name },
            BinderKind::Type => Warning::UnusedTypeDeclaration { name },
            BinderKind::Index => Warning::UnusedForIndex { name },
            BinderKind::Constructor => Warning::UnusedConstructor {
                name,
                used_in_pattern,
                is_private,
            },
            BinderKind::Extension => Warning::UnusedExtension {
                name,
                is_exception: true,
                used_in_pattern,
                is_private,
            },
            BinderKind::Module | BinderKind::ModuleAlias => Warning::UnusedModule { name },
            BinderKind::Label
            | BinderKind::ExtensionName
            | BinderKind::FunctorParameter
            | BinderKind::ModuleType
            | BinderKind::ModuleTypeName => {
                unreachable!("never armed")
            }
        }
    }
}

impl Worker {
    /// Warning 3 of an item used by the path `path`.
    fn deprecated(&self, item: u32, path: u32) -> Result<Warning, Unprinted> {
        let scopes = &self.scopes;
        let name = scopes.path_text(path);
        let (module, reason) = match Resolved(item).kind() {
            ResolvedKind::Binder(binder) => {
                let found = scopes
                    .deprecations
                    .binary_search_by_key(&binder.0, |row| row.binder.0);
                let Deprecation { text, migrates, .. } =
                    &scopes.deprecations[found.expect("written with its bit")];
                let key = Key(scopes.binders.key[binder.0 as usize]);
                let module = key.namespace() == Namespace::Module as u32;
                (module, (&**text, *migrates))
            }
            ResolvedKind::Import(row) => {
                let (segment, item) = scopes.item(row);
                let pools = &segment.signature;
                let attributes = match item.kind {
                    ExportKind::Value => pools.values[item.payload as usize].attributes,
                    ExportKind::Type => pools.type_details[item.payload as usize].attributes,
                    ExportKind::Module | ExportKind::ModuleType => {
                        pools.modules[item.payload as usize].attributes
                    }
                    ExportKind::Constructor | ExportKind::Label => {
                        unreachable!("`DeprecatedMember`")
                    }
                };
                let module = item.kind == ExportKind::Module;
                let reason = published_reason(segment, attributes)?;
                // `deprecated_of_attrs`: a record says nothing of a module.
                let record = matches!(
                    published_payload(segment, attributes),
                    AttributePayloadRow::Deprecated(_)
                );
                (
                    module,
                    if module && record {
                        ("", false)
                    } else {
                        reason
                    },
                )
            }
            ResolvedKind::Unit(unit) => {
                let segment = &*scopes.units[unit as usize].segment;
                let row = segment.signature.unit.expect("a unit that is deprecated");
                (true, (segment.text(row.deprecated), false))
            }
        };
        Ok(match module {
            true => module_deprecated(&name, reason.0),
            false => item_deprecated(&name, reason),
        })
    }

    /// Warning 3 of a constructor or an exception, by its name alone.
    fn deprecated_member(
        &self,
        unit: &Unit<'_>,
        member: u32,
        owner: u32,
    ) -> Result<Warning, Unprinted> {
        let name = self
            .scopes
            .names
            .text(self.decls.members[member as usize].name);
        if owner == EXN {
            if let Some(exception) = self.st.foreign.exception_of(member) {
                let segment = &*self.scopes.units[exception.unit as usize].segment;
                let row = segment.signature.extensions[exception.extension as usize];
                return Ok(item_deprecated(
                    name,
                    published_reason(segment, row.attributes)?,
                ));
            }
            let rows = &self.decls.deprecated_exceptions;
            let found = rows.binary_search_by_key(&member, |row| row.member);
            let row = &rows[found.expect("`MEMBER_WARNS`")];
            return Ok(item_deprecated(name, (&row.text, row.migrates)));
        }
        let (first, foreign) = self.members_run(owner);
        let position = (member - first) as usize;
        if let Some(row) = foreign {
            let segment = &*self.scopes.units[row.unit as usize].segment;
            let declared = segment.type_declarations[row.declaration as usize];
            let args = segment.members[declared.members as usize + position].args;
            let attributes = segment.signature.constructors[args as usize].attributes;
            return Ok(item_deprecated(
                name,
                published_reason(segment, attributes)?,
            ));
        }
        let owner = self.st.foreign.own.declared(owner);
        let declaration = declaration_of(&self.w.groups, unit, owner);
        let place = (owner, position as u32);
        let groups = &self.w.groups;
        let written =
            written_constructor(&self.decls, &self.scopes, groups, unit, declaration, place);
        let constructor = match written {
            WrittenConstructor::Here(_, constructor) => constructor,
            WrittenConstructor::Published(segment, row) => {
                let reason = published_reason(segment, row.attributes)?;
                return Ok(item_deprecated(name, reason));
            }
            WrittenConstructor::Predefined => unreachable!("it has no attributes"),
        };
        let attribute = constructor
            .pcd_attributes
            .iter()
            .find(|(name, _)| unit.arena.get_string(name.txt) == "deprecated")
            .expect("`MEMBER_WARNS`");
        let payload = crate::attribute_payload::read(unit.arena, attribute, |loc| loc);
        match payload.deprecated_with_migrate() {
            Ok(Some(reason)) => Ok(item_deprecated(name, reason)),
            Ok(None) | Err(_) => unreachable!("`reads_a_reason`"),
        }
    }

    /// Warnings 4, 8, 11, 12, 56 and 57. Warning 4 of a type of another unit
    /// needs its path, which is not built; it is off unless it is asked for.
    /// `modules` is [`Scopes::module_around`] once it was asked for.
    fn of_match(
        &self,
        found: &Found,
        modules: &std::cell::OnceCell<Vec<u32>>,
    ) -> Result<Warning, Unprinted> {
        Ok(match found {
            Found::Fragile(owner, count) => {
                let row = self.decls.row_of(*owner);
                if row.kind == NOT_LOCAL {
                    return Err(Unprinted);
                }
                let around = modules.get_or_init(|| self.scopes.module_around());
                let binder = self.decls.uses.binders[*owner as usize][0];
                Warning::FragileMatch {
                    typ: self.scopes.type_path_at(binder, *count, around),
                }
            }
            Found::Partial(example) => Warning::PartialMatch {
                example: example.clone(),
            },
            Found::UnusedMatch(reason) => Warning::UnusedMatch {
                reason: reason.clone(),
            },
            Found::UnusedPattern(reason) => Warning::UnusedPat {
                reason: reason.clone(),
            },
            Found::AllGuarded => Warning::AllClausesGuarded,
            Found::Unreachable => Warning::UnreachableCase,
            Found::Ambiguous(names) => Warning::AmbiguousPattern {
                vars: names.clone(),
            },
        })
    }

    /// The labels a record pattern does not have, in the order declared
    /// (compiler/ml/typecore.ml:1113-1122). `pat` is its row, `owner` its type.
    fn missing_fields(&self, pat: u32, owner: u32) -> String {
        let (first, foreign) = self.members_run(owner);
        let pats = &self.w.pats;
        let row = pats.rows[pat as usize];
        let fields = row.first as usize;
        let count = match row.len {
            LONG => pats.lists[fields - 1] as usize,
            len => len as usize,
        };
        // In the order of the declaration, two words a field. Two fields can be
        // written by two spellings of the type, whose rows are apart.
        let mut written = pats.lists[fields..fields + 2 * count]
            .iter()
            .step_by(2)
            .map(|word| self.decls.place_of(&self.c.g, word & !FIELD_OPTIONAL).1)
            .peekable();
        let len = match foreign {
            None => self.decls.known_members(owner).len,
            Some(row) => {
                let segment = &*self.scopes.units[row.unit as usize].segment;
                segment.type_declarations[row.declaration as usize].member_len
            }
        };
        let mut missing = Vec::new();
        for position in 0..len {
            if written.next_if_eq(&position).is_some() {
                continue;
            }
            missing.push(match foreign {
                None => {
                    let member = self.decls.members[(first + position) as usize];
                    self.scopes.names.text(member.name)
                }
                Some(row) => {
                    let segment = &*self.scopes.units[row.unit as usize].segment;
                    let declared = segment.type_declarations[row.declaration as usize];
                    let member = segment.members[(declared.members + position) as usize];
                    segment.text(member.name)
                }
            });
        }
        missing.join(", ")
    }

    /// The first member of a type in `Decls::members`, and for a type of another
    /// unit its row (`Walker::members_of`, whose run a use has made).
    fn members_run(&self, owner: u32) -> (u32, Option<ForeignType>) {
        let row = self.decls.row_of(owner);
        if row.kind != NOT_LOCAL {
            return (row.members, None);
        }
        let run = self.decls.uses.runs[owner as usize];
        let row = (run.row != NONE).then(|| self.st.foreign.rows[run.row as usize]);
        (run.first, row)
    }
}

/// The word of a namespace in warnings 44 and 45, and whether it is 45.
fn namespace_text(key: Key) -> (&'static str, bool) {
    let namespaces = [
        (Namespace::Value, "value", false),
        (Namespace::Type, "type", false),
        (Namespace::Module, "module", false),
        (Namespace::ModuleType, "module type", false),
        (Namespace::Constructor, "constructor", true),
        (Namespace::Label, "label", true),
    ];
    let found = namespaces
        .iter()
        .find(|(namespace, ..)| *namespace as u32 == key.namespace());
    let &(_, text, member) = found.expect("a namespace");
    (text, member)
}

/// The payload of the `@deprecated` among attributes of another unit that has
/// one.
fn published_payload(segment: &Segment, attributes: Range) -> AttributePayloadRow {
    let pools = &segment.signature;
    let range = attributes.start as usize..(attributes.start + attributes.len) as usize;
    let attribute = pools.attributes[range]
        .iter()
        .find(|attribute| segment.text(attribute.name) == "deprecated")
        .expect("`MEMBER_DEPRECATED`");
    pools.attribute_payloads[attribute.payload as usize]
}

/// What it says, and whether it has a template.
fn published_reason(segment: &Segment, attributes: Range) -> Result<Reason<'_>, Unprinted> {
    let pools = &segment.signature;
    let (value, migrates) = match published_payload(segment, attributes) {
        AttributePayloadRow::Str(text) => (SemanticStringValue::Valid(text), false),
        AttributePayloadRow::SemanticString(row) => {
            (pools.semantic_strings[row as usize].value, false)
        }
        AttributePayloadRow::Deprecated(row) => {
            let row = pools.deprecations[row as usize];
            (row.reason, row.can_be_automigrated)
        }
        _ => (SemanticStringValue::Missing, false),
    };
    match value {
        SemanticStringValue::Valid(text) => Ok((segment.text(text), migrates)),
        SemanticStringValue::Missing => Ok(("", migrates)),
        SemanticStringValue::Invalid(_) => Err(Unprinted),
    }
}

/// `Location.deprecated` of `cat name text` (compiler/ml/builtin_attributes.ml:
/// 55-58, 114-124).
fn item_deprecated(name: &str, (text, migrates): Reason<'_>) -> Warning {
    let message = match text {
        "" => name.to_string(),
        _ => format!("{name}\n  {text}"),
    };
    deprecation(message, migrates)
}

/// `report_deprecated` (compiler/ml/env.ml:1077-1082). `text` is that of
/// `deprecated_of_attrs`, for which a record has none.
fn module_deprecated(name: &str, text: &str) -> Warning {
    deprecation(
        match text {
            "" => format!("module {name}"),
            _ => format!("module {name}\n{text}"),
        },
        false,
    )
}

fn deprecation(message: String, can_be_automigrated: bool) -> Warning {
    Warning::Deprecated {
        message,
        def_loc: Location::none(),
        use_loc: Location::none(),
        can_be_automigrated,
    }
}
