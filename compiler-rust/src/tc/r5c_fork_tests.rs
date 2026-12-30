//! The fork of the driver (R5c, CHECKER_REWRITE.md 10.24, decisions 160 to 165): a unit
//! compiled from what the new checker made of it against the same unit compiled by
//! today's.

use super::bridge::forms::{Missing, pattern};
use super::bridge::from_old::published_segment;
use super::canonical::exact_signature;
use super::decl_oracle::{
    self, Group, Library, generate, generate_abbreviations, generate_mutual,
    generate_mutual_variants, generate_optional, generate_records, generate_ring, generate_signs,
    generate_variants, generate_wild,
};
use super::member_oracle::PROMISES;
use super::report_tests::{OLD, PROGRAMS, RAISED};
use super::shared_nodes::{merged_fingerprint, without_shared_names};
use super::steps;
use crate::cmi::item_deps::ItemKey;
use crate::cmi::persistent_env::{
    CmjPackageInfo, CmjPackageModuleSystem, InMemoryModuleInfo, ModuleRegistry,
};
use crate::cmi::portable_types::{
    HashGraph, PortableRowField, PortableSignature, PortableTypeDesc, PortableTypeEntry,
    SignatureRefMap, remap_signature_refs, signature_fingerprint,
};
use crate::context::IdGenerator;
use crate::driver::checker_probe::{
    Answer, ask_node_types, compiled, kept, last, node_types, read,
};
use crate::driver::{
    CheckerChoice, CompilerOptions, compile_source_in_process,
    typecheck_interface_source_in_process,
};
use crate::js_ir::ModuleFormat;
use crate::js_ir::source_map::SourceMapMode;
use crate::parser::ast::{ExpressionDesc, StructureItemDesc};
use crate::parser::code_frame::without_styles;
use crate::types::VariantLayoutRef;
use crate::types::context::TypeContext;
use crate::types::node_types::{MADE_NONE, NodeTypes};
use crate::types::thread_store::stores_made;
use crate::types::type_expr::TypeExprRef;
use std::collections::BTreeSet;
use std::sync::Arc;

/// What a build reads of a compiled unit.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Outcome {
    /// `exact_signature` of what the unit publishes.
    pub signature: String,
    pub fingerprint: u64,
    pub javascript: String,
    pub warnings: String,
    /// The units loaded of which no item is read: a build records those as read whole, and
    /// asks of the others only the items (`written_interface`, rewatch/src/build/incremental.rs).
    /// A road may load a unit the other does not when both read an item of it.
    whole: Vec<String>,
    reads: BTreeSet<String>,
    /// What the build stores of them: of a unit read whole nothing else (`written_interface`,
    /// rewatch/src/build/incremental.rs).
    stored: BTreeSet<String>,
    /// What GenType makes of the unit and says of it, when `CompilerOptions` asks.
    gentype: String,
    /// The types of the nodes of the typed tree, those GenType reads apart.
    types: NodeTypes,
}

impl Outcome {
    /// Without the generated file and the types of the nodes, which it is made from.
    pub(super) fn but_for_gentype(self) -> Outcome {
        Outcome {
            gentype: String::new(),
            types: NodeTypes::default(),
            ..self
        }
    }

    /// The JavaScript, the warnings, the reads, and the signature without its attributes.
    pub(super) fn but_for_attributes(&self) -> impl PartialEq + use<> {
        let lines = self.signature.lines();
        let kept = lines.filter(|line| {
            let line = line.trim_start();
            !line.starts_with("attribute ") && !line.starts_with("@genType")
        });
        (
            kept.map(str::to_string).collect::<Vec<_>>(),
            self.javascript.clone(),
            self.warnings.clone(),
            self.reads.clone(),
            self.stored.clone(),
        )
    }
}

/// Every reference of a published graph, by index of its node.
fn references(desc: &mut PortableTypeDesc) -> Vec<&mut usize> {
    match desc {
        PortableTypeDesc::Tvar(_) | PortableTypeDesc::Tunivar(_) | PortableTypeDesc::Tnil => {
            Vec::new()
        }
        PortableTypeDesc::Tarrow { args, ret } => {
            args.iter_mut().map(|arg| &mut arg.1).chain([ret]).collect()
        }
        PortableTypeDesc::Ttuple(args)
        | PortableTypeDesc::Tconstr { args, .. }
        | PortableTypeDesc::Tpackage { args, .. } => args.iter_mut().collect(),
        PortableTypeDesc::Tlink(to) | PortableTypeDesc::Tsubst(to) => vec![to],
        PortableTypeDesc::Tpoly { body, vars } => vars.iter_mut().chain([body]).collect(),
        PortableTypeDesc::Tvariant(row) => {
            let fields = row
                .row_fields
                .iter_mut()
                .flat_map(|(_, field)| match field {
                    PortableRowField::Rpresent(ty) => ty.as_mut_slice().iter_mut(),
                    PortableRowField::Reither { types, .. } => types.iter_mut(),
                    PortableRowField::Rabsent => [].iter_mut(),
                });
            let name = row.row_name.iter_mut().flat_map(|name| &mut name.1);
            fields.chain([&mut row.row_more]).chain(name).collect()
        }
        PortableTypeDesc::Tobject { fields } => vec![fields],
        PortableTypeDesc::Tfield { typ, rest, .. } => vec![typ, rest],
    }
}

/// A node by the node its links lead to.
struct Followed(Vec<usize>);

impl SignatureRefMap for Followed {
    fn ty(&self, r: TypeExprRef) -> TypeExprRef {
        TypeExprRef::from_usize(self.0[r.index()])
    }
    fn layout(&self, r: VariantLayoutRef) -> VariantLayoutRef {
        r
    }
}

/// The fingerprint `published` has when every reference to a `Tlink` names what the link
/// leads to, `None` without a link: the same nodes, shared as they were, in the order of
/// their first visit.
fn followed_fingerprint(mut published: PortableSignature, fingerprint: u64) -> Option<u64> {
    let graph = &mut published.type_graph;
    // What is computed here is the fingerprint of the unit.
    let whole = signature_fingerprint(&HashGraph::of(graph), &published.ps_sig);
    assert_eq!(whole, fingerprint);
    let links = |entry: &PortableTypeEntry| matches!(entry.desc, PortableTypeDesc::Tlink(_));
    if !graph.entries.iter().any(links) {
        return None;
    }
    let ends = (0..graph.entries.len()).map(|mut at| {
        while let PortableTypeDesc::Tlink(to) = graph.entries[at].desc {
            at = to;
        }
        at
    });
    let ends = Followed(ends.collect());
    for entry in &mut graph.entries {
        for to in references(&mut entry.desc) {
            *to = ends.0[*to];
        }
    }
    remap_signature_refs(&mut published.ps_sig, &ends);
    Some(signature_fingerprint(
        &HashGraph::of(&published.type_graph),
        &published.ps_sig,
    ))
}

/// What a unit publishes, for a comparison that is not exact.
pub(super) struct Published {
    /// [`followed_fingerprint`].
    followed: Option<u64>,
    signature: PortableSignature,
}

/// Compile a unit on one road; the error is the text a user sees. And what it publishes.
pub(super) fn outcome(
    registry: &ModuleRegistry,
    options: &CompilerOptions,
    interface: bool,
    text: &str,
) -> Result<(Outcome, Published), String> {
    ask_node_types();
    let (unit, javascript, warnings, loaded, reads, gentype) = if interface {
        let done =
            typecheck_interface_source_in_process(text, "Case.resi", "Case", options, registry);
        let done = done.map_err(|error| error.to_string())?;
        let js = String::new();
        (
            done.pers_struct,
            js,
            done.warnings,
            done.loaded_units,
            done.unit_reads,
            format!("{:#?}", done.gentype),
        )
    } else {
        let done =
            compile_source_in_process(text, "Case.res", "Case", options, registry, false, None);
        let done = done.map_err(|error| error.to_string())?;
        let (loaded, reads) = read();
        (
            done.pers_struct,
            done.js_output,
            done.warnings,
            loaded,
            reads,
            format!("{:#?}", done.gentype),
        )
    };
    let unit = unit.expect("published");
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    let segment = published_segment(&unit, &ctx)?;
    let published = unit.with_published_graph(&ctx, |published| published.portable())?;
    let followed = followed_fingerprint(published.clone(), unit.fingerprint);
    let read = registry.resolve_signature_reads(reads.clone());
    let outcome = Outcome {
        signature: exact_signature(&segment),
        fingerprint: unit.fingerprint,
        javascript,
        warnings,
        whole: (loaded.into_iter())
            .filter(|unit| !read.contains_key(&crate::name::Name::new(unit)))
            .collect(),
        reads: reads.iter().map(|read| format!("{read:?}")).collect(),
        stored: (read.iter())
            .flat_map(|(unit, keys)| {
                let whole = keys.contains(&ItemKey::Whole);
                let keys = keys
                    .iter()
                    .filter(move |key| !whole || **key == ItemKey::Whole);
                keys.map(move |key| format!("{unit} {}", key.to_key_string()))
            })
            .collect(),
        gentype,
        types: node_types().expect("the types of an accepted unit"),
    };
    let published = Published {
        followed,
        signature: published,
    };
    Ok((outcome, published))
}

pub(super) fn options(checker: CheckerChoice, opens: &[&str], warnings: &str) -> CompilerOptions {
    CompilerOptions {
        checker,
        nopervasives: true,
        collect_unit_reads: true,
        open_modules: opens.iter().map(|name| name.to_string()).collect(),
        warning_specs: vec![warnings.to_string()],
        // Of a package, as the units it uses (`Library::new`).
        package_name: Some("case".into()),
        // Without it an import has no path, and the printer leaves it out.
        source_filename: Some("Case.res".into()),
        output_module_format: Some(ModuleFormat::EsModule),
        ..Default::default()
    }
}

/// The road a unit offered to the new checker took. `Unlinked`: the new one, and its
/// fingerprint is that of today's publication without the links.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Road {
    Old,
    New,
    Unlinked,
}

/// What a unit has on both roads.
pub(super) struct Same {
    pub road: Road,
    /// What the new checker answered.
    pub answer: Option<Answer>,
    /// The text of its error, `None` when it compiled.
    pub error: Option<String>,
    /// Whether the roads differ in which nodes of a listed name are one node. Only
    /// [`both_but_for_sharing`] lets that through.
    pub sharing: bool,
}

/// The road of a unit that has one outcome on both and is meant to compile, or to end with
/// an error that has `expected` in it.
fn compared(
    registry: &ModuleRegistry,
    options: CompilerOptions,
    interface: bool,
    text: &str,
    expected: Option<&str>,
) -> Result<Road, String> {
    let Same { road, error, .. } = both_or_refused(registry, options, interface, text)?;
    match (&error, expected) {
        (None, None) => Ok(road),
        (Some(error), Some(expected)) if error.contains(expected) => Ok(road),
        _ => Err(format!(
            "{text}\n--- interface: {interface}, expected {expected:?}, both roads\n{error:?}"
        )),
    }
}

/// The road of a unit that compiles on both to the same, or what differs. Two equal errors
/// compare nothing, so they are a failure here: a unit that is meant to be refused goes
/// with its error to [`compared`], a generated one to [`both_or_refused`].
pub(super) fn both(
    registry: &ModuleRegistry,
    options: CompilerOptions,
    interface: bool,
    text: &str,
) -> Result<Same, String> {
    let same = both_or_refused(registry, options, interface, text)?;
    match &same.error {
        None => Ok(same),
        Some(error) => Err(format!("{text}\n--- refused on both roads\n{error}")),
    }
}

/// What is the same, also an error, or what differs. The caller counts the refused.
///
/// The parameters of a type in an interface are links on today's road, which its
/// fingerprint counts as nodes; the new road publishes none (decision 163). The
/// fingerprint of such a unit is compared with the links followed.
///
/// The JavaScript has its source map in it: a place that differs is a difference.
pub(super) fn both_or_refused(
    registry: &ModuleRegistry,
    options: CompilerOptions,
    interface: bool,
    text: &str,
) -> Result<Same, String> {
    both_but_for_sharing(registry, options, interface, text, &[])
}

/// [`both_or_refused`], and when the two differ, once more without the sharing of the nodes
/// of `names`, which are abbreviations without arguments (CHECKER_DEPARTURES.md, Z-1 and
/// Z-2). With no names it is exact. The caller counts those, as
/// this does not say why two nodes are one: the operand of an operator and a step of
/// today's checker are known.
pub(super) fn both_but_for_sharing(
    registry: &ModuleRegistry,
    mut options: CompilerOptions,
    interface: bool,
    text: &str,
    names: &[&str],
) -> Result<Same, String> {
    options.source_map = SourceMapMode::Inline;
    options.checker = CheckerChoice::Old;
    let mut old = outcome(registry, &options, interface, text);
    let _ = (compiled(), last());
    options.checker = CheckerChoice::New;
    let mut new = outcome(registry, &options, interface, text);
    let mut road = match compiled() {
        true => Road::New,
        false => Road::Old,
    };
    if let (Ok((old, was)), Ok((_, now))) = (&mut old, &new)
        && let (Some(followed), None) = (was.followed, now.followed)
    {
        assert!(interface && road == Road::New, "{text}");
        old.fingerprint = followed;
        road = Road::Unlinked;
    }
    let mut sharing = false;
    if let (Ok((old, was)), Ok((new, now))) = (&mut old, &mut new)
        && old != new
        && !names.is_empty()
    {
        let exact = [&*old, &*new].map(|of| (of.signature.clone(), of.fingerprint));
        for (of, published) in [(&mut *old, was), (&mut *new, now)] {
            of.signature = without_shared_names(&of.signature, names);
            of.fingerprint = merged_fingerprint(published.signature.clone(), names);
        }
        sharing = old == new;
        if !sharing {
            // What is told is what they are.
            for (of, (signature, fingerprint)) in [old, new].into_iter().zip(exact) {
                (of.signature, of.fingerprint) = (signature, fingerprint);
            }
        }
    }
    let (mut old, mut new) = (old.map(|old| old.0), new.map(|new| new.0));
    // Whether a message has styles is a setting of the process (`COLOR_SETUP`), which a
    // test beside this one can change between the two.
    if let (Err(old), Err(new)) = (&mut old, &mut new)
        && old.contains('\x1b') != new.contains('\x1b')
    {
        *old = without_styles(old);
        *new = without_styles(new);
    }
    // In place of an alias of the unit the new road has what it stands for
    // (`Publisher::module_components`), so it reads by name what today's reads with the
    // whole target. No read may be missing, and what is stored is compared as it is.
    if let (Ok(old), Ok(new)) = (&old, &mut new)
        && old.reads.is_subset(&new.reads)
        && old.stored == new.stored
    {
        println!(
            "reads by name of the new road alone: {}",
            new.reads.len() - old.reads.len()
        );
        new.reads.clone_from(&old.reads);
    }
    if old != new {
        return Err(format!("{text}\n--- old\n{old:#?}\n--- new\n{new:#?}"));
    }
    Ok(Same {
        road,
        answer: last(),
        error: new.err(),
        sharing,
    })
}

/// How the units of a generator ended on both roads.
#[derive(Debug, Default)]
pub(super) struct Ended {
    /// By the new road, `Unlinked` among them.
    pub new: u32,
    /// Compiled by today's checker.
    pub old: u32,
    /// Refused after the new checker was asked.
    pub refused: u32,
    /// Refused before a checker was asked: most often a fault of the generator.
    pub unasked: u32,
    /// Of those by the new road, the ones that are equal but for the sharing of nodes.
    pub sharing: u32,
}

impl Ended {
    pub fn count(&mut self, same: &Same) {
        *match (&same.error, &same.answer) {
            (None, _) if same.road == Road::Old => &mut self.old,
            (None, _) => &mut self.new,
            (Some(_), Some(_)) => &mut self.refused,
            (Some(_), None) => &mut self.unasked,
        } += 1;
        self.sharing += u32::from(same.sharing);
    }
}

/// The two smallest programs whose roads share other nodes, and which. OCaml's `.cmi`,
/// read node by node, has two nodes in both: the new checker departs in the first and
/// today's in the second (CHECKER_DEPARTURES.md, Z-1).
#[test]
fn equal_names_are_shared_otherwise() {
    let mut library = named_units();
    let plain = options(CheckerChoice::Old, &[], "-a");
    (library.add("Pervasives", OPERATORS, &plain)).expect("a library");
    let options = options(CheckerChoice::Old, &["Pervasives"], "-a");
    let registry = &library.registry;
    for (text, apart, shared, departs) in [
        (
            "let f = (y: Op.In.num, p) => switch 0 { | 1 => 0 + (try y catch { | Failure(_) => y | _ => p }) | _ => y }",
            "value f: &0((&1(Op.In.num), &2(Op.In.num)) => &3(Op.In.num))\n",
            "value f: &0((&1(Op.In.num), &2(Op.In.num)) => @2)\n",
            CheckerChoice::New,
        ),
        (
            "@val external show: int => unit = \"show\"\nlet f = p => switch [((x): Op.In.num => p)(p), (p: Op.num)] { | [y] => {show(p); y} | _ => 0 }",
            "value f: &0((&1(Op.In.num)) => &2(Op.In.num))\n",
            "value f: &0((&1(Op.In.num)) => @1)\n",
            CheckerChoice::Old,
        ),
    ] {
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            let on = CompilerOptions {
                checker,
                ..options.clone()
            };
            let unit = outcome(registry, &on, false, text).expect(text).0;
            let expected = if checker == departs { shared } else { apart };
            assert!(unit.signature.contains(expected), "{}", unit.signature);
        }
        let same = both_but_for_sharing(registry, options.clone(), false, text, &["Op.In.num"]);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        assert_eq!(
            (same.road, same.sharing, same.error),
            (Road::New, true, None)
        );
        assert!(
            both(registry, options.clone(), false, text).is_err(),
            "{text}"
        );
    }
}

/// The type of `r` has no instances here: one node for all who read it. OCaml copies it with
/// the signature of the module (compiler/ml/subst.ml:127-160) and has two nodes in the first
/// two, read from its `.cmi`, and one in the third (CHECKER_DEPARTURES.md, Z-1). A type that
/// still has a variable is refused.
#[test]
fn a_type_that_is_not_generalized_is_one_node_through_a_module() {
    let library = Library::new(&[]);
    let one = "value v: &0(tuple(&1(array<&2(int)>), &3(array<@2>)))\n";
    let two = "value v: &0(tuple(&1(array<&2(int)>), &3(array<&4(int)>)))\n";
    for (inside, v, after, today) in [
        ("put(r, 1)", "(M.r, M.K.p)", "", two),
        ("put(r, 1)", "(M.r, M.r)", "", one),
        ("", "(M.r, M.K.p)", "put(M.r, 1)", one),
    ] {
        let text = format!(
            "@val external make: unit => array<'a> = \"make\"\n@val external put: (array<'a>, 'a) => unit = \"put\"\nmodule M = {{\n  let r = make()\n  {inside}\n  module K = {{\n    let p = r\n  }}\n}}\nlet v = {v}\n{after}"
        );
        for (checker, nodes) in [(CheckerChoice::Old, today), (CheckerChoice::New, one)] {
            let on = options(checker, &[], "-a");
            let unit = outcome(&library.registry, &on, false, &text)
                .expect(&text)
                .0;
            assert_eq!(compiled(), checker == CheckerChoice::New, "{text}");
            assert!(unit.signature.contains(nodes), "{text}\n{}", unit.signature);
        }
        let plain = options(CheckerChoice::Old, &[], "-a");
        let same = both_but_for_sharing(&library.registry, plain, false, &text, &["int"]);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        assert_eq!((same.sharing, same.error), (today == two, None), "{text}");
    }
    for left in ["make()", "id([#a])", "id((x: [< #a | #b]) => x)"] {
        let text = format!(
            "@val external make: unit => array<'a> = \"make\"\n@val external id: 'a => 'a = \"id\"\nmodule M = {{\n  let r = {left}\n}}\nlet v = (M.r, M.r)"
        );
        let plain = options(CheckerChoice::Old, &[], "-a");
        let refused = both_or_refused(&library.registry, plain, false, &text);
        let refused = refused.unwrap_or_else(|difference| panic!("{difference}"));
        let error = refused.error.expect(&text);
        assert!(error.contains("generalized"), "{error}");
    }
}

/// `f` with a parameter and a result that are one node, and with two equal ones.
const ONE_NODE: &str = "value f: &0((&1(Json.t)) => @1)\n";
const TWO_NODES: &str = "value f: &0((&1(Json.t)) => &2(Json.t))\n";

/// A library whose `Enc.string` answers a name without arguments that is an abbreviation,
/// and functions that take a function before such an answer.
fn encoders(options: &CompilerOptions) -> Library {
    let mut library = Library::new(&[
        ("Real", "type t = Null | Text(string)"),
        ("Json", "type t = Real.t"),
    ]);
    let enc = "external string: string => Json.t = \"%identity\"
external run: (string => unit) => unit = \"r\"
let same = (a: 'a, b: 'a) => ()
type opt = {x?: int}
type v = A | B
external then: (string => unit, 'a) => 'a = \"a\"
external with: (string => unit, 'b, 'a) => 'a = \"b\"
external option: (string => unit, option<int>, 'a) => 'a = \"c\"
external list: (string => unit, list<int>, 'a) => 'a = \"d\"
external record: (string => unit, opt, 'a) => 'a = \"e\"
external constant: (string => unit, v, 'a) => 'a = \"f\"
external after: ('b, 'a) => 'a = \"g\"
external o: option<int> = \"h\"";
    library.add("Enc", enc, options).expect("a library");
    library
}

/// Where OCaml's own steps expand equal types and so forget a name that the new checker
/// keeps (CHECKER_DEPARTURES.md, Z-2): the check of a match, in the scope of its patterns
/// (compiler/ml/parmatch.ml:198), and the `option` that a function makes a second time
/// (typecore.ml:4000-4003). OCaml's nodes are read from its `.cmi`.
#[test]
fn a_match_and_an_optional_parameter_keep_a_name() {
    let options = options(CheckerChoice::Old, &[], "-a");
    let library = encoders(&options);
    let registry = &library.registry;
    let body = "Enc.same(a, Enc.string(\"\"))";
    for (first, departs) in [
        (
            format!("switch Enc.o {{ | Some(x) => {body} | None => () }}"),
            true,
        ),
        (
            format!("switch Enc.o {{ | Some(_) => {body} | None => () }}"),
            false,
        ),
        (
            format!("switch Enc.o {{ | Some(_) => {{ let w = 1; {body} }} | None => () }}"),
            true,
        ),
        (
            format!("switch Enc.o {{ | Some(x) => {body} | _ => () }}"),
            false,
        ),
        (format!("(~k=1) => {body}"), true),
        (format!("(~k=?) => {body}"), true),
        (format!("(~k) => {body}"), false),
    ] {
        let text = format!("let f = a => Enc.after({first}, Enc.string(\"\"))");
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            let on = CompilerOptions {
                checker,
                ..options.clone()
            };
            let unit = outcome(registry, &on, false, &text).expect(&text).0;
            let two = departs && checker == CheckerChoice::Old;
            let nodes = if two { TWO_NODES } else { ONE_NODE };
            assert!(unit.signature.contains(nodes), "{text}\n{}", unit.signature);
        }
        let same = both_but_for_sharing(registry, options.clone(), false, &text, &["Json.t"]);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        assert_eq!(
            (same.road, same.sharing, same.error),
            (Road::New, departs, None),
            "{text}"
        );
    }
}

/// The other way round: OCaml makes an external of a relative path as another external and a
/// value of its name that is that one. To bind the value expands the type it is of, and the
/// name found is one node in the instance after it. Here it is one value
/// (CHECKER_DEPARTURES.md, Z-2).
#[test]
fn an_external_of_a_relative_path_keeps_no_name() {
    let options = options(CheckerChoice::Old, &[], "-a");
    let mut library = Library::new(&[]);
    let far =
        "type mine = int\ntype u<'x, 'y> = {x: 'x, y: 'y}\nlet same: u<mine, mine> = {x: 1, y: 2}";
    library.add("Far", far, &options).expect("a library");
    for (path, departs) in [("./m", true), ("m", false)] {
        let text = format!(
            "type u<'a> = Far.mine\n@module(\"{path}\") external e: u<int> => int = \"e\"\n\
             let x = Far.same"
        );
        for (checker, shares) in [(CheckerChoice::Old, departs), (CheckerChoice::New, false)] {
            let on = CompilerOptions {
                checker,
                ..options.clone()
            };
            let unit = outcome(&library.registry, &on, false, &text)
                .expect(&text)
                .0;
            let nodes = match shares {
                true => "value x: &0(Far.u<&1(Far.mine), @1>)",
                false => "value x: &0(Far.u<&1(Far.mine), &2(Far.mine)>)",
            };
            assert!(unit.signature.contains(nodes), "{text}\n{}", unit.signature);
        }
        let same = both_but_for_sharing(
            &library.registry,
            options.clone(),
            false,
            &text,
            &["Far.mine"],
        );
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        assert_eq!((same.road, same.sharing), (Road::New, departs), "{text}");
    }
}

/// Which names are one node after a function that has a scope of its own: an instance
/// links to the node the expansion memo holds (compiler/ml/ctype.ml:779), and OCaml
/// forgets that at the next expansion in another environment (1163), also where there is
/// nothing to expand. Whether the two `t` are one is read from OCaml's `.cmi`.
///
/// Wrong bodies: `Walker::leave_statement`, `Walker::construct_types` and, for `{}`,
/// `Walker::enter_record` without `Checker::check_env`, and `Walker::raw` without
/// `Checker::forget_simple_memo`.
#[test]
fn a_scope_that_is_left_shares_no_name() {
    let options = options(CheckerChoice::Old, &[], "-a");
    let library = encoders(&options);
    let same = "e => Enc.same(a, Enc.string(e))";
    let end = "Enc.string(\"\")";
    for (body, shared) in [
        // A statement.
        (format!("{{ Enc.run({same}); {end} }}"), false),
        (
            format!("{{ Enc.run({same}); Enc.run({same}); {end} }}"),
            false,
        ),
        (
            format!("{{ while false {{ Enc.run({same}) }}; {end} }}"),
            false,
        ),
        (
            format!("{{ for _ in 0 to 1 {{ Enc.run({same}) }}; {end} }}"),
            false,
        ),
        (format!("{{ Enc.same(a, Enc.string(\"\")); {end} }}"), true),
        // An argument between them.
        (format!("Enc.then({same}, {end})"), true),
        (format!("Enc.with({same}, 1, {end})"), true),
        (format!("Enc.constant({same}, A, {end})"), true),
        (format!("Enc.option({same}, None, {end})"), false),
        (format!("Enc.option({same}, Some(1), {end})"), false),
        (format!("Enc.list({same}, list{{}}, {end})"), false),
        (format!("Enc.record({same}, {{}}, {end})"), false),
        (format!("Enc.with({same}, %raw(\"1\"), {end})"), false),
    ] {
        let text = format!("let f = a => {body}");
        let same = both(&library.registry, options.clone(), false, &text);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        assert_eq!(same.road, Road::New, "{text}");
        let unit = outcome(&library.registry, &options, false, &text)
            .expect("compiled")
            .0;
        let ocaml = if shared { ONE_NODE } else { TWO_NODES };
        assert!(unit.signature.contains(ocaml), "{text}\n{}", unit.signature);
    }
}

/// Two equal errors are no comparison (`both`), and one that is not the expected neither.
#[test]
fn a_unit_that_is_refused_on_both_roads_is_not_the_same() {
    let library = Library::new(&[]);
    let options = || options(CheckerChoice::Old, &[], "-a");
    let mut ended = Ended::default();
    // The checkers refuse the first, the parser the second.
    for text in ["let x = no", "let x = ("] {
        let same = both(&library.registry, options(), false, text);
        let error = same.err().expect("two errors are no comparison");
        assert!(error.contains("refused on both roads"), "{error}");
        for expected in [None, Some("another error")] {
            let road = compared(&library.registry, options(), false, text, expected);
            assert!(road.is_err(), "{text}: {expected:?}");
        }
        ended.count(&both_or_refused(&library.registry, options(), false, text).expect(text));
    }
    assert_eq!((ended.refused, ended.unasked), (1, 1), "{ended:?}");
}

/// All that differ are told at once.
pub(super) fn none_differs(wrong: &[String]) {
    let count = wrong.len();
    assert!(count == 0, "{count} differ:\n{}", wrong.join("\n\n"));
}

/// Every one of `texts` with values goes by the new road, in both kinds of module, and
/// gives what today's gives. All that differ are told.
pub(super) fn compile_as_todays(library: &Library, opens: &[&[&str]], texts: &[&str]) {
    let mut wrong = Vec::new();
    for text in texts {
        for opens in opens {
            for format in [ModuleFormat::EsModule, ModuleFormat::CommonJs] {
                let mut options = options(CheckerChoice::Old, opens, "-a");
                options.output_module_format = Some(format);
                match compared(&library.registry, options, false, text, None) {
                    Ok(Road::New) => {}
                    Ok(_) => wrong.push(format!("{text}\n--- by the old road")),
                    Err(difference) => wrong.push(difference),
                }
            }
        }
    }
    none_differs(&wrong);
}

/// The modules in `W: S`, whose type is a named module type, and paths to them.
fn behind_a_module_type() -> Library {
    Library::new(&[
        (
            "Low",
            "module M = {\ntype t = A | B(int)\ntype r = {x: int}\nexception Bad(t)\nlet v = A\nlet one = 1\nmodule N = {type u = Up(int)}\n}",
        ),
        (
            "Mid",
            "module type S = {module I = Low.M\nmodule J: {type t = C}}\nmodule W: S = {module I = Low.M\nmodule J = {type t = C}}\nmodule K = W.I\nmodule L = {module K = W.J}",
        ),
        (
            "Aside",
            "module Top = {type o = O\nmodule In = {type t = T(o)\nlet v = T(O)}}\n\
             module type S = {module I = Top.In\nmodule M: {type o = O\nmodule In: {type t = T(o)\nlet v: t}}\nmodule N = M\nmodule J = N.In}\n\
             module W: S = {module I = Top.In\nmodule M = {type o = O\nmodule In = {type t = T(o)\nlet v = T(O)}}\nmodule N = M\nmodule J = N.In}\n\
             module K = W.I\nmodule J = W.J\nmodule N = W.N.In",
        ),
    ])
}

/// Every module of type `S` has the items `S` declares, so what is read through one is not
/// named by the item found: it is `Mid.W.I.t` and no `Mid.I.t`, also when the unit opens the
/// module or gives it a name, whatever kind of item it reads.
#[test]
fn what_is_behind_a_named_module_type_compiles_as_todays() {
    let library = behind_a_module_type();
    let mut wrong = Vec::new();
    for text in [
        "let a = Mid.W.I.A",
        "let a = Mid.W.J.C",
        "let a = Mid.W.I.N.Up(1)",
        "let a = {Mid.W.I.x: 1}",
        "let f = (r: Low.M.r) => r.Mid.W.I.x",
        "let f = x => switch x { | Mid.W.I.A => 1 | Mid.W.I.B(n) => n }",
        "let f = x => switch x { | {Mid.W.I.x: n} => n }",
        "let a = Mid.W.I.Bad(Low.M.A)",
        "let a = Mid.W.I.v",
        "let a = (x: Mid.W.I.t) => x",
        "open Mid.W.I\nlet a = A",
        "open Mid.W.I.N\nlet a = Up(1)",
        "open Mid\nlet a = W.J.C",
        "let f = () => {open Mid.W.J\nC}",
        "module X = Mid.W.I\nlet a = X.A",
        "module X = Mid.W.I.N\nlet a = X.Up(1)",
        // An alias in `S` of a module of `S`, and an alias of it outside.
        "let a = Mid.L.K.C",
        "open Mid.L\nlet a = K.C",
        "let a = Aside.J.v",
        "let a = Aside.N.v",
    ] {
        let options = options(CheckerChoice::Old, &[], "-a");
        let same = both(&library.registry, options, false, text);
        match same.map(|same| (same.road == Road::New, same.answer)) {
            Ok((true, Some(Ok(Ok(()))))) => {}
            Ok((new, answer)) => wrong.push(format!("{text}\n--- new road {new}, {answer:?}")),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    // A module of an expression has no form.
    by_the_old_road(
        &library,
        false,
        &["let f = () => {module X = Mid.W.I\nX.one}"],
    );
}

/// An alias in the module type that leads out of it is a module with a path of its own.
#[test]
fn an_alias_of_what_is_behind_a_named_module_type_compiles_as_todays() {
    let texts = [
        "let a = Mid.K.A",
        "let a = (Mid.K.N.Up(1), {Mid.K.x: 1}, Mid.K.v)",
        "let f = x => switch x { | Mid.K.A => 1 | Mid.K.B(n) => n }",
        "let a = (Aside.K.v, Aside.K.T(Aside.Top.O))",
    ];
    let library = behind_a_module_type();
    compile_as_todays(&library, &[&[]], &texts);
}

/// A signature leaves a hidden module out while its items still name it (`rescript_hide`,
/// compiler/ml/typemod.ml:58). OCaml compiles each of these units and their readers; a debug
/// build asks what an unbound name of a signature is (`published_names::unbound_paths`).
#[test]
fn a_unit_whose_items_name_a_hidden_module_compiles_as_todays() {
    const HIDDEN: &str = "@internal.local module A = ";
    let mut wrong = Vec::new();
    for (inside, unit, reader, new) in [
        (
            "{let x = 1}",
            "module B = A\nlet y = 2",
            "let z = Far.y",
            true,
        ),
        (
            "{let x = 1}",
            "module M = {module B = A\nlet y = 2}",
            "let z = Far.M.y",
            true,
        ),
        ("{type t = T}", "let y = A.T", "let z = Far.y", false),
        (
            "{type t = T}",
            "type u = A.t\nlet y: u = A.T",
            "let z: Far.u = Far.y",
            false,
        ),
        (
            "{module C = {type t = T}}",
            "module B = A.C\nlet y = A.C.T",
            "let z = Far.y",
            false,
        ),
        (
            "{module type S = {let x: int}}",
            "module B: A.S = {let x = 1}\nlet y = 1",
            "let z = Far.y",
            false,
        ),
    ] {
        let hidden = format!("{HIDDEN}{inside}\n{unit}");
        let plain = |checker| options(checker, &[], "-a");
        let mut library = Library::new(&[]);
        let same = both(&library.registry, plain(CheckerChoice::Old), false, &hidden);
        match same.map(|same| same.road == Road::New) {
            Ok(road) if road == new => {}
            Ok(road) => wrong.push(format!("{hidden}\n--- new road {road}")),
            Err(difference) => wrong.push(difference),
        }
        library
            .add("Far", &hidden, &plain(CheckerChoice::New))
            .expect(&hidden);
        // A reader takes the name along in the type of `z`, and so does its reader.
        for (name, text) in [("Mid", reader), ("Again", "let again = Mid.z")] {
            let same = both(&library.registry, plain(CheckerChoice::Old), false, text);
            wrong.extend(same.err());
            library
                .add(name, text, &plain(CheckerChoice::New))
                .expect(text);
        }
    }
    none_differs(&wrong);
}

/// What the typed tree has no form for yet, in an expression, a pattern, a declaration, or
/// only in the type of a value of another unit. The new checker accepts each, and the unit
/// goes by the old road, for the reason named.
#[test]
fn a_unit_with_a_form_that_has_no_tree_goes_by_the_old_road() {
    use Missing::{HiddenModule, LocalModule, Module, PatternSpread};
    let library = Library::new(&[
        (
            "Far",
            "let tag = x => switch x { | #a(n) => n | #b => 1 }\nlet o = {\"x\": 1}\ntype t = [#a | #b]",
        ),
        ("Primitive_promise", PROMISES),
        // What the JavaScript of the programs imports.
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
        ("Primitive_array", "let spread = (a: array<'a>) => a"),
    ]);
    let texts = [
        (
            "type s = A | B\nlet f = (x: s) => switch x { | ...s => 1 }",
            PatternSpread,
        ),
        (
            "type s = A | B\nlet f = (x: s) => switch x { | ...s as y => y }",
            PatternSpread,
        ),
        (
            "type s = A\nlet f = (x: s) => switch x { | ...s => 1 }",
            PatternSpread,
        ),
        // In a module, at any depth.
        (
            "module M = {module N = {type s = A | B\nlet f = (x: s) => switch x { | ...s => 1 }}\nlet y = 1}",
            PatternSpread,
        ),
        // Below an open, of either kind.
        (
            "type s = A | B\nopen Far\nlet f = (x: s) => switch x { | ...s => o }",
            PatternSpread,
        ),
        (
            "type s = A | B\nlet f = () => {open Far\n(x: s) => switch x { | ...s => o }}",
            PatternSpread,
        ),
        ("let f = () => {module M = {let x = 1}\nM.x}", LocalModule),
        // These have a tree, what is in them has none.
        (
            "type s = A | B\nlet f = (x: s) => `a${switch x { | ...s => \"b\" }}`",
            PatternSpread,
        ),
        (
            "type s = A | B\nlet f = (x: s) => [1, ...(switch x { | ...s => [2] })]",
            PatternSpread,
        ),
        (
            "type s = A | B\nlet f = async (x: s) => assert(switch x { | ...s => true })",
            PatternSpread,
        ),
        (
            "type s = A | B\nlet f = (x: s) => (switch x { | ...s => [#a] } :> array<[#a | #b]>)",
            PatternSpread,
        ),
        // An alias publishes nothing, a local one neither.
        ("let f = () => {module M = Far\n1}", LocalModule),
        ("module type S = {let x: int}\nlet y = 1", Module),
        ("@internal.local module A = Far", HiddenModule),
        (
            "@internal.local module A = {type t = B}\nlet y = 1",
            HiddenModule,
        ),
        (
            "module M = {@internal.local module A = {module B = {let x = 1}}\nlet y = A.B.x}",
            HiddenModule,
        ),
        ("module M = {module type S = {}}\nlet y = 1", Module),
    ];
    let interfaces = [
        ("module type S = {let x: int}", Module),
        ("module type S", Module),
    ];
    let texts = texts.map(|(text, missing)| (false, text, missing));
    let interfaces = interfaces.map(|(text, missing)| (true, text, missing));
    for (interface, text, missing) in texts.into_iter().chain(interfaces) {
        let _ = kept();
        let options = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, options, interface, text, None) {
            Ok(road) => assert!(road == Road::Old, "{text}"),
            Err(difference) => panic!("{difference}"),
        }
        assert_eq!(kept(), Some(missing), "{text}");
    }
}

/// The arena keeps the types of `let f: type a. ..` beside the pattern, and `value_constraint`
/// is all that says so. The checker declines them today, so the forms are asked directly.
#[test]
fn a_let_with_a_type_of_its_own_has_no_form() {
    let item = |text: &str| {
        let (arena, structure) = decl_oracle::parsed(text);
        let unit = decl_oracle::unit_of(&arena, &structure);
        super::bridge::forms::item(&arena, unit.items.item(&arena, 0)).err()
    };
    let inner = |text: &str| {
        let (arena, structure) = decl_oracle::parsed(text);
        let StructureItemDesc::Pstr_eval(evaluated) = &structure[0].pstr_desc else {
            panic!("{text} is an expression");
        };
        let mut desc = &arena.get_expanded_expr(evaluated.0).pexp_desc;
        if let ExpressionDesc::Pexp_braces(braces) = desc {
            desc = &arena.get_expanded_expr(braces.expr).pexp_desc;
        }
        assert!(matches!(desc, ExpressionDesc::Pexp_let(_)), "{text}");
        super::bridge::forms::expression(&arena, desc).err()
    };
    let own = Some(Missing::LocallyAbstractType);
    assert_eq!(item("let f: type a. a => a = x => x"), own);
    assert_eq!(item("let g = 1 and f: type a. a => a = x => x"), own);
    assert_eq!(item("let f: int => int = x => x"), None);
    assert_eq!(inner("{let f: type a. a => a = x => x\nf(1)}"), own);
    assert_eq!(inner("{let f: int => int = x => x\nf(1)}"), None);
}

/// A mark on a pattern that nobody has given a tree, one of no meaning yet too.
#[test]
fn a_mark_the_tree_does_not_know_has_no_form() {
    use super::pattern::{EXTENSION, FROM_SPREAD, IMPLICIT_OPTION, Pat, PatKind, REST};
    use super::pattern::{TAGGED, TYPE_SPREAD};
    let own = [
        (PatKind::Record, REST),
        (PatKind::Construct, EXTENSION),
        (PatKind::Variant, TAGGED),
    ];
    let of = |kind, flags| {
        let ty = super::graph::Ty(0);
        pattern(Pat {
            kind,
            flags,
            len: 0,
            a: 0,
            first: 0,
            ty,
        })
        .err()
    };
    let marked = |flags| of(PatKind::Any, flags);
    let known = IMPLICIT_OPTION | FROM_SPREAD | TYPE_SPREAD;
    // A `...rest` has a tree at a record only, an exception where a constructor is, the
    // mark of a tag at one.
    for (kind, flag) in own {
        for bit in (0..8).map(|at| 1u8 << at) {
            let tree = bit == IMPLICIT_OPTION || bit == flag;
            assert_eq!(of(kind, bit).is_none(), tree, "{kind:?} {bit}");
        }
    }
    assert_eq!((marked(0), marked(IMPLICIT_OPTION)), (None, None));
    for bit in (0..8).map(|at| 1u8 << at) {
        assert_eq!(marked(bit).is_some(), bit != IMPLICIT_OPTION, "{bit}");
        assert_eq!(
            marked(bit) == Some(Missing::PatternMark),
            bit & known == 0,
            "{bit}"
        );
    }
}

/// Every class of declarations, as a unit and as an interface.
#[test]
fn a_unit_of_declarations_compiles_as_todays() {
    let registry = ModuleRegistry::new();
    let classes: [(&str, &dyn Fn(u64) -> Group); 10] = [
        ("any", &generate),
        ("abbreviations", &generate_abbreviations),
        ("wild", &generate_wild),
        ("records", &generate_records),
        ("optional fields", &generate_optional),
        ("variants", &generate_variants),
        ("mutual", &generate_mutual),
        ("mutual variants", &generate_mutual_variants),
        ("rings", &generate_ring),
        ("signs", &generate_signs),
    ];
    let (mut all_unlinked, mut wrong) = (0, Vec::new());
    for (class, make) in classes {
        let (mut taken, mut unlinked, mut refused) = (0, 0, 0);
        for seed in 0..200 {
            let text = decl_oracle::source(&make(seed));
            let interface = seed % 2 == 1;
            let options = options(CheckerChoice::Old, &[], "-a");
            match both_or_refused(&registry, options, interface, &text) {
                Ok(Same {
                    answer: Some(Ok(Ok(()))),
                    error: Some(error),
                    ..
                }) => wrong.push(format!(
                    "{text}\n--- accepted, and does not compile\n{error}"
                )),
                Ok(Same { road, error, .. }) => {
                    taken += usize::from(road != Road::Old);
                    unlinked += usize::from(road == Road::Unlinked);
                    refused += usize::from(error.is_some());
                }
                Err(difference) => wrong.push(difference),
            }
        }
        println!(
            "{class}: {taken} of 200 by the new road, {unlinked} with links followed, {refused} refused"
        );
        assert!(taken >= 60 && refused >= 20, "{class}: {taken}, {refused}");
        all_unlinked += unlinked;
    }
    none_differs(&wrong);
    // Every other unit has exactly the fingerprint of today's.
    println!("with links followed: {all_unlinked}");
    assert!((250..=320).contains(&all_unlinked), "{all_unlinked}");
}

/// Externals, values of an interface, hidden values, types of other units through every
/// spelling, attributes.
const WRITTEN: [&str; 16] = [
    "@module(\"m\") external f: Low.t => int = \"f\"\n@val external g: int = \"g\"\n@send external h: (Low.t, ~a: int=?) => int = \"h\"",
    "@module(\"./m\") external f: Low.t => int = \"f\"\ntype t = int",
    "",
    "type t = int",
    "@@doc(\"x\")\ntype t = Low.t\ntype u = Mid.L.t",
    "external f: Low.t => Mid.K.u = \"%identity\"",
    "external f: int => int = \"%identity\"\nexternal f: Low.M.u => Low.M.u = \"%identity\"",
    "type t<'a> = {x: 'a, mutable y?: Low.M.N.v<'a>}\nexternal get: t<int> => int = \"%identity\"",
    "type rec t = A | B(u, Low.t) and u = {t: t}\ntype v = Mid.K.N.v<t>",
    "external f: (~x: Low.t, ~y: int=?, 'a) => array<'a> = \"%f\"",
    "type e<'a> = array<'a>\ntype p<'a, 'b> = ('a, 'b)\ntype q = e<p<Low.t, Mid.K.u>>",
    "@@config({flags: [\"-open\", \"Low\"]})\ntype a = t\ntype b = M.u",
    "type t = Low.t = A",
    "type low = Low.t\ntype t = option<low>",
    "@deprecated(\"no\") external f: Low.t => int = \"%f\"",
    "type a = int\nexternal a: a = \"%a\"\ntype b = a",
];

/// Every form of an expression and of a pattern the walk types, hidden values, and values
/// of another unit.
const EXPRESSIONS: &[&str] = &[
    "let x = 1\nlet y = x\nlet x = \"a\"\nlet z = (x, y, 'c', 1.5, 12n, -3)",
    "let f = x => x\nlet g = (x, _) => f(x)\nlet h = ((a, b), {contents: c}) => (a, b, c)",
    "let f = (~a, ~b=1, ~c=?, d) => (a, b, c, d)\nlet g = f(~a=1, 2)\nlet h = f(~c=3, ~a=1, 2)\nlet i = (o: option<int>) => f(~b=?o, ~a=1, ~c=?o, 2)",
    "let f = (~a=1, ~b=a, ()) => (a, b)\nlet x = f()\nlet p = f(~b=2, ...)",
    "let f = (~a=?, ~b=?) => (a, b)\nlet x: (option<int>, option<int>) = f()",
    "let f = (~x as (a, b)=(1, 2), ~y as {contents: z}={contents: 3}, w) => (a, b, z, w)",
    "let f = (a, b, c) => (a, b, c)\nlet g = f(1, ...)\nlet h = g(2, 3)",
    "let f = (a: int): int => {\n  let b: int = a\n  let (c, d) = (b, a)\n  if c < d { c } else { d }\n}",
    "let rec f = x => switch x { | list{} => 0 | list{_, ...rest} => f(rest) }",
    "let rec even = x => x ? odd(false) : true and odd = x => x ? even(false) : false",
    "type t = A | B(int) | C(int, string) | D((int, int))\nlet a = [A, B(1), C(1, \"a\"), D((1, 2)), D(1, 2)]\nlet f = x => switch x { | A => 0 | B(n) if n > 1 => n | B(1 | 2) => 3 | B(n) => n | C(_, \"a\") => 4 | C(n, _) => n | D((a, _)) => a }",
    "type r<'a> = {a: int, mutable b: 'a, c?: string}\nlet x = {b: 1, a: 2}\nlet y = {...x, b: \"s\"}\nlet z = {a: 1, b: x.b, c: \"c\"}\nlet w = {a: 1, b: 2, c: ?z.c}\nlet f = r => r.b = r.b\nlet g = ({a, c: ?d, _}) => (a, d)",
    "type o = {a?: int, b?: int}\nlet e: o = {}\nlet f = ({?a, ?b}: o) => (a, b)\nlet g = o => switch o { | {a: 1} => 1 | {b} => b | _ => 0 }",
    "let f = r => {\n  let {contents: x} = r\n  let {contents: y} as z = r\n  (x, y, z)\n}",
    "external id: 'a => 'a = \"%identity\"\nexternal add: (int, int) => int = \"%addint\"\nlet f = id\nlet x = add(id(1), 2)\nexternal id: int => int = \"%negint\"\nlet y = id(1)",
    "let x = Low.one\nlet y = Low.M.two(x)\nlet z = Mid.K.two(Mid.L.one)\nlet f = Low.M.two\nlet u: Low.t = A",
    "let f = x => switch x { | Low.A => Low.one }\nlet g = (r: Low.r) => {...r, x: r.x}",
    "let f = x => switch x { | (1 as a | a, 'a' .. 'f') => a | (a, _) as b => {\n  let (c, _) = b\n  c + a\n} }",
    "let f = x => switch x { | true => 1 | false => 2 }\nlet g = x => switch x { | Some(Some(y)) => y | Some(None) | None => 0 }\nlet h = x => { x > 1 }",
    "let f = x => switch x { | [] => 0 | [a] => a | [a, b] if a > b => b | _ => 1 }\nlet g = x => switch x { | \"a\" => 1 | \"b\" | \"c\" => 2 | _ => 3 }\nlet h = (x: float) => switch x { | 1. => 1 | _ => 2 }",
    "let f = () => ()\nlet g = () => f()\nlet _ = g()\nlet () = f()",
    "@val external f: int => int = \"f\"\nlet x = f(1)\nlet g = f\nlet h = y => f(y)\n@val external v: string = \"v\"\nlet w = v",
    "@module(\"m\") external f: (~a: int=?, int) => string = \"f\"\n@send external g: (string, int) => int = \"g\"\n@new external n: int => string = \"N\"\n@get external p: string => int = \"p\"\n@set external q: (string, int) => unit = \"q\"\nlet x = f(1)\nlet y = f(~a=2, 3)\nlet z = g(x, p(n(1)))\nlet r = () => q(x, z)\nlet s = (o, t) => f(~a=?o, t)",
    "@variadic @module(\"m\") @scope(\"s\") external j: array<string> => string = \"j\"\nlet x = j([\"a\", \"b\"])\nlet f = y => j(y)\n@val external j: int => int = \"k\"\nlet z = j(1)\n@return(nullable) @val external n: int => option<int> = \"n\"\nlet o = n(1)",
    "@module(\"./m\") external f: int => int = \"f\"\nlet x = f(1)\nlet g = f\nlet h = y => f(y)\n@module(\"./m\") external f: (string, ~a: int=?) => string = \"f\"\nlet z = f(\"a\", ~a=1)\n@module(\"./m\") external v: int = \"v\"\nlet w = v",
    // Externals that are not published: each use is at its external in the source map.
    "@module(\"./m\") external f: int = \"default\"\nlet g = [f, f]\nlet f = 3",
    "@module(\"./m\") external f: int => int = \"f\"\nlet x = f(1)\n@module(\"./n\") external f: int => int = \"f\"\nlet y = () => f(1)\nlet f = 3",
    "type t = {a: int}\n@module(\"./m\") external mk: (~a: int=?, int) => t = \"mk\"\nlet x = mk(~a=1, 2).a\nlet y = mk(2)\nlet z = mk\nlet mk = 1",
    "let f = 1\n@module(\"./m\") external f: unit => int = \"f\"\n@module(\"./n\") external default: Low.t => int = \"default\"\nlet x = f()\n@module(\"n\") external f: unit => int = \"f\"\nlet y = f()\n@module(\"./m\") @new external c: int => string = \"C\"\nlet d = c(1)",
    "@inline let a = 1\n@inline let b = \"b\"\nlet c = (a, b, true)",
    "@inline let f = x => x\nlet g = @inline (x => x)\nlet h = {@inline x => x}",
];

/// [`EXPRESSIONS`] on both roads: the same JavaScript, publication and reads.
#[test]
fn an_expression_compiles_as_todays() {
    let library = Library::new(&[
        ("Pervasives", OPERATORS),
        (
            "Low",
            "type t = A\ntype r = {x: int, y: t}\nlet one = 1\nmodule M = {\n  let two = x => x\n}",
        ),
        ("Mid", "module L = Low\nmodule K = Low.M"),
    ]);
    let opens = [&["Pervasives"][..], &["Pervasives", "Low"][..]];
    compile_as_todays(&library, &opens, EXPRESSIONS);
    // What is compared has the import of a unit it uses.
    for (format, import) in [
        (ModuleFormat::EsModule, "import * as Low from"),
        (ModuleFormat::CommonJs, "let Low = require("),
    ] {
        let mut options = options(CheckerChoice::New, opens[0], "-a");
        options.output_module_format = Some(format);
        let unit = outcome(&library.registry, &options, false, "let y = Low.M.two(1)");
        assert!(compiled(), "by the old road");
        let javascript = unit.expect("compiles").0.javascript;
        assert!(javascript.contains(import), "{javascript}");
    }
}

/// The body of a case or a function has the type of the whole, whichever of two equal names
/// its own type has (compiler/ml/typecore.ml:4906, 4169), and a `try` that of its body
/// (2933).
const EQUAL_NAMES: &[&str] = &[
    "let f = c => switch c { | 1 => 1 | 2 => (2: Op.num) | _ => (3: Op.In.num) }",
    "let f = (c, p: Op.num) => switch c { | 1 => p | 2 => (p: Op.In.num) | _ => 3 }",
    "let f = (g, p: Op.num) => try p catch { | _ if g() => (1: Op.In.num) | _ => 2 }",
    "let f = (g, p: Op.num) => switch g() { | exception _ => (1: Op.In.num) | 1 => p | n => n }",
    "let f = (c, p: Op.num) => [switch c { | 1 => p | _ => { let x: Op.In.num = 1; x } }, 2]",
    "let f = (g, p: Op.In.num): Op.num => try p catch { | _ if g() => (1: Op.In.num) | _ => 2 }",
    "let f = (g, p: Op.In.num) => ({try p catch { | _ => g }}: Op.num)",
    // No braces around the open, which give the type once more.
    "let f = (c, p: Op.num) => switch c { | 1 => p | _ => open Op.In\n(p: num) }",
    "let f = (r: ref<int>): Op.num => { let {contents} = r\n(contents: Op.In.num) }",
    // Functions: with a result, below a written type, for an abbreviation, and one in one.
    "let f = (x): Op.num => (x: Op.In.num)",
    "let f: int => Op.num = x => (x: Op.In.num)",
    "let f: Op.fn = x => (x: Op.In.num)",
    "let f = (c, g: Op.fn) => c ? g : x => (x: Op.In.num)",
    "let f = (g: (int => Op.num) => int) => g(x => (x: Op.In.num))",
    // One that is an argument has the abbreviation (4361): of a call, a constructor, a field.
    "let f = (g: Op.fn => int) => g(x => (x: Op.In.num))",
    "let f = (g: (~a: Op.fn=?, Op.fn) => int) => (g(~a=x => x, x => x), g(~a={x => { let y = x\ny }}, { let y = 1\nx => x + y }))",
    "let f = (c, g: Op.fn => int) => g(c ? x => x : y => y)",
    "let f = (g: (Op.fn, int => int) => int, h: int => int) => g(h, h)",
    "type t = A(Op.fn) | B(Op.fn, int => int)\nlet f = () => (A(x => x), B(x => x, x => x))",
    "type t = {mutable a: Op.fn, b?: Op.fn}\nlet f = r => { r.a = x => x; ({a: x => x, b: x => x}, {...r, a: y => y}) }",
    "let f: int => int => Op.num = x => y => switch x { | 1 => (y: Op.In.num) | _ => x }",
    "let f: 'a. ('a, int) => Op.num = (_, x) => (x: Op.In.num)",
    // What is around the body has the type, not what is in it.
    "let f = (g, p): Op.num => { g()\n(p: Op.In.num) }",
    "let f: int => Op.num = p => { open Op.In\n(p: num) }",
    "let f: int => Op.num = p => { exception E\nlet q: Op.In.num = p\nq }",
    "let f: int => Op.num = p => {{(p: Op.In.num)}}",
    // Defaults.
    "let f = (~a: Op.num={(1: Op.In.num)}, ()) => a",
    "let f = (~a={(1: Op.In.num)}, ~b: Op.num=a, ()): Op.num => a > b ? a : b",
];

/// Units with types to name: `num` in two modules, and an abbreviation without its argument.
fn named_units() -> Library {
    Library::new(&[
        (
            "Op",
            "type num = int\ntype fn = int => num\ntype drop<'a> = string\nmodule In = {type num = int}",
        ),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
        ("Primitive_promise", PROMISES),
    ])
}

#[test]
fn a_body_has_the_type_of_the_whole() {
    let mut library = named_units();
    let plain = options(CheckerChoice::Old, &[], "-a");
    (library.add("Pervasives", OPERATORS, &plain)).expect("a library");
    compile_as_todays(&library, &[&["Pervasives"]], EQUAL_NAMES);
    // By whichever road the checker lets them go.
    for text in [
        "type rec t<'a> = I(int): t<int> | S(string): t<string>\nlet f = (x: t<int>): Op.num => switch x { | I(n) => (n: Op.In.num) }",
        "let f = async (x): Op.num => (x: Op.In.num)",
        "type rec t<'a> = I(int): t<int> | S(string): t<string>\nlet f: t<int> => Op.num = (I(n)) => (n: Op.In.num)",
    ] {
        let same = both(&library.registry, plain.clone(), false, text);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        println!("{:?} {:?}: {text}", same.road, same.answer);
    }
}

/// `Op.num` and `Op.In.num`, each written once, in every place a type is written in.
const NAMED: &[(&str, Road)] = &[
    // Two for one expression, whose node has one type in the end.
    ("let f = g => g(({(0: Op.In.num)}: Op.num))", Road::New),
    (
        "let f = (g, p) => g(({(p: Op.In.num)}: Op.num), 1)",
        Road::New,
    ),
    ("let x = ({(0: Op.num)}: Op.In.num)", Road::New),
    (
        "let f = () => { let _ = ({({(0: Op.In.num)}: Op.num)}: int); 1 }",
        Road::New,
    ),
    ("let x: Op.num = ({(1: Op.In.num)}: int)", Road::New),
    (
        "let f = () => { open Op.In\n({ open Op\n(1: num) }: num) }",
        Road::New,
    ),
    (
        "let f = (c, p: Op.num) => switch c { | 1 => p | 2 => ({(p: Op.In.num)}: int) | _ => 3 }",
        Road::New,
    ),
    // Parameters, results, defaults and patterns.
    ("let f = (): Op.num => {(1: Op.In.num)}", Road::New),
    ("let f = (~a: Op.In.num=({(1: Op.num)})) => a", Road::New),
    ("let f = (p: Op.num): Op.In.num => p", Road::New),
    (
        "let g = ((x: Op.In.num, y): (Op.num, int)) => (x, y)",
        Road::New,
    ),
    (
        "let f = (c: Op.num) => switch c { | (1: Op.In.num) => 2 | _ => 3 }",
        Road::New,
    ),
    (
        "let f = ((Some(_: Op.In.num) | None): option<Op.num>) => 1",
        Road::New,
    ),
    ("let x: Op.num = { let (y: Op.In.num) = 1\ny }", Road::New),
    (
        "let f: 'a. ('a, Op.num) => Op.In.num = (_, n) => n",
        Road::New,
    ),
    // An argument that the abbreviation leaves out, alone and below another type.
    (
        "let f = (x: Op.drop<Op.In.num>, y: Op.num) => (x, y)",
        Road::New,
    ),
    (
        "let f = g => g(({(\"a\": Op.drop<(Op.num, array<Op.In.num>)>)}: string))",
        Road::New,
    ),
    // Declarations and externals.
    (
        "type t = {a: Op.num, b: Op.drop<Op.In.num>}\nlet f = x => x.a",
        Road::New,
    ),
    (
        "type t<'a> = A(Op.num) | B('a) constraint 'a = Op.In.num\nlet x = 1",
        Road::New,
    ),
    (
        "external f: Op.num => Op.In.num = \"f\"\nlet g = f",
        Road::New,
    ),
    (
        "@val external f: Op.drop<Op.num> => array<Op.In.num> = \"f\"\nlet x = 1",
        Road::New,
    ),
    ("exception E(Op.num, Op.In.num)", Road::New),
    (
        "let f = () => { exception E(Op.num, Op.In.num)\n1 }",
        Road::New,
    ),
    ("let f = (x: Op.num) => (x :> Op.In.num)", Road::New),
    ("let f = x => (x: Op.num :> Op.In.num)", Road::New),
    // The written type of a coercion that no node has in the end.
    (
        "let f = (x: int) => ({(x :> Op.In.num)}: Op.num)",
        Road::New,
    ),
    (
        "let f = (x: string, y: Op.num) => ((x :> Op.drop<Op.In.num>), y)",
        Road::New,
    ),
    // These have no tree yet: today's road reads them.
    (
        "let f = () => { module M = {type t = (Op.num, Op.In.num)}\n1 }",
        Road::Old,
    ),
    (
        "let f = (type a, x: a, y: Op.num): Op.In.num => y",
        Road::Old,
    ),
    (
        "module type S = {type t}\nlet f = (x: module(S with type t = Op.In.num), y: Op.num) => (x, y)",
        Road::Old,
    ),
];

/// A build compiles a unit again when a type it names is another one, so the unit reads each
/// type that is written, also one that no node of the tree has in the end.
#[test]
fn every_type_that_is_written_is_read() {
    let library = named_units();
    let mut wrong = Vec::new();
    for &(text, road) in NAMED {
        let mut options = options(CheckerChoice::Old, &[], "-a");
        match both(&library.registry, options.clone(), false, text) {
            Ok(same) if same.road == road => {}
            Ok(same) => wrong.push(format!("{text}\n--- {:?} {:?}", same.road, same.answer)),
            Err(difference) => wrong.push(difference),
        }
        // Of today's road too, so that the two do not leave out the same.
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            options.checker = checker;
            let Ok((unit, _)) = outcome(&library.registry, &options, false, text) else {
                continue;
            };
            for name in [
                "segs: [\"num\"], kind: Type",
                "segs: [\"In\", \"num\"], kind: Type",
            ] {
                if !unit.reads.iter().any(|read| read.contains(name)) {
                    wrong.push(format!("{text}\n--- {name} is not read"));
                }
            }
        }
    }
    none_differs(&wrong);
}

/// Only the `None` made for an argument that is left out is compared without its type: one
/// that is written has it, as an argument beside such a one and anywhere else.
#[test]
fn a_none_that_is_written_is_compared_with_its_type() {
    let library = Library::new(&[]);
    let text = "let f = (~a: option<int>=?, ~b: option<string>=?, x: int) => (a, b, x)\n\
                let y = f(~a=?None, 1)\n\
                let z = f(~b=?None, 2)\n\
                let w: option<bool> = None";
    let options = options(CheckerChoice::Old, &[], "-a");
    let same = both(&library.registry, options.clone(), false, text);
    let same = same.unwrap_or_else(|difference| panic!("{difference}"));
    assert!(same.road == Road::New);
    for checker in [CheckerChoice::Old, CheckerChoice::New] {
        let options = CompilerOptions {
            checker,
            ..options.clone()
        };
        let unit = outcome(&library.registry, &options, false, text).expect(text);
        let nones = unit.0.types.other.iter().map(String::as_str);
        let nones: Vec<&str> = nones
            .filter(|line| *line == MADE_NONE || line.starts_with("Texp_construct"))
            .collect();
        let expected = [
            "Texp_construct: option(int(),)",
            MADE_NONE,
            MADE_NONE,
            "Texp_construct: option(string(),)",
            "Texp_construct: option(bool(),)",
        ];
        assert_eq!(nones, expected);
    }
}

/// Tags with nothing, one and several arguments, below and above the other forms; matched
/// open and closed, by the type of the value and by one an annotation, a type of the unit
/// or one of another unit gives; rows that grow, that are fixed, and that a constraint has.
const TAGS: &[&str] = &[
    "let a = #a\nlet b = #b(1)\nlet c = #c(1, \"x\")\nlet d = #c((1, \"x\"))\nlet e = #\"a-b\"\nlet n = (#1, #2(\"y\"))",
    "let a = () => [#a, #b(1), #c(#a, [#d])]\nlet f = x => (x, #e(x))\nlet g = () => f(#z)",
    "let f = x => switch x { | #a => 0 | #b(n) => n | #c(n, _) => n }\nlet x = f(#b(1))\nlet y = f(#c(1, \"s\"))",
    "let f = x => switch x { | #a => 0 | #b(1) => 1 | #b(n) => n | _ => 2 }\nlet g = x => switch x { | #a as y => (y, 1) | y => (y, 2) }",
    "let f = x => switch x { | #a | #b => 1 | #c(#a | #d) => 2 | #c(_) => 3 }",
    "let f = x => switch x { | (#a, #a) => 1 | (#a, _) => 2 | (_, #a) => 3 | (#b(x), #b(y)) => x + y }",
    "type t = [#a | #b(int) | #c(int, string)]\nlet x: t = #a\nlet y: t = #c(1, \"a\")\nlet f = (x: t) => switch x { | #a => 1 | #b(n) => n | #c(n, _) => n }",
    "type t = [#a | #b]\ntype u = [t | #c(t)]\nlet f = (x: t): u => switch x { | #a => #c(#a) | #b => #b }\nlet g = (x: u) => switch x { | #a => 1 | #b => 2 | #c(#a) => 3 | #c(#b) => 4 }",
    "type rec t = [#nil | #cons(int, t)]\nlet rec f = (x: t) => switch x { | #nil => 0 | #cons(n, r) => n + f(r) }\nlet x = f(#cons(1, #cons(2, #nil)))",
    "let f = (x: [< #a | #b(int) > #a]) => switch x { | #a => 1 | #b(n) => n }\nlet x = f(#a)\nlet g: [< #a | #b] => int = x => switch x { | #a => 1 | #b => 2 }",
    "let f = (x: [> #a]) => switch x { | #a => 1 | _ => 2 }\nlet x = f(#z(1))",
    "let f = x => switch x { | Some(#a) => 1 | Some(#b(Some(n))) => n | Some(#b(None)) | None => 0 }",
    "type r = {k: [#a | #b], mutable v?: [#x(int)]}\nlet x = {k: #a}\nlet y = {...x, v: #x(1)}\nlet f = r => switch r { | {k: #a, v: #x(n)} => n | {k: #b} => 1 | _ => 2 }\nlet g = r => r.v = Some(#x(2))",
    "let f = (~k=#a, ~v: option<[#x | #y]>=?, ()) => (k, v)\nlet x = f()\nlet y = f(~k=#b, ~v=#x, ())",
    "let f = x => switch x { | #a if x == #a => 1 | #a => 2 | #b => 3 }\nlet g = (x: [#a | #b], y) => (x == y, x < y)\nlet h = (x: [#a(int) | #b], y) => x == y",
    "let f = (x: Far.t) => switch x { | #a => 1 | #b(n) => n }\nlet x = Far.tag(#a)\nlet y = Far.tag\nlet z = Far.make(1)\nlet g = () => switch Far.make(1) { | #a => 1 | #b(n) => n }",
    "type t = [Far.t | #c]\nlet f = (x: t) => switch x { | #a | #c => 1 | #b(n) => n }\nlet g = (x: Far.t): t => (x :> t)",
    "type t = [Far.t | #c]\nlet f = (x: t) => switch x { | #a | #c => 1 | #b(n) => n }",
    // Taken in where the type is no part of a declaration, and with an argument no tag has.
    "let f = (x: [Far.t | #c]) => switch x { | #a | #c => 1 | #b(n) => n }\nexternal g: [#z | Far.t] => int = \"g\"",
    "type t = [Far.ph<Far.u> | #c]\nlet x: t = #c",
    "type p<'a> = [#a('a)]\ntype q = [#b | p<int>]\ntype r = [p<int> | p<int>]\ntype s = [p<int>]\nlet f = (x: q, y: r, z: s) => (x, y, z)",
    "type t = private [> #a]\ntype u<'a> = private [< #a | #b('a)]\nlet f = (x: t) => x\nlet g = (x: u<int>, y: t) => (x, y)",
    "type rec t = private [> #a(u)] and u = private [> #b(t)] and v = A(t, u)\nlet f = x => switch x { | A(t, u) => (t, u) }",
    "let f = (x: Far.p) => switch x { | #a => 1 | _ => 2 }\nlet x = Far.p",
    "@module(\"m\") external f: ([#a | #b], ~k: [#x(int)]=?) => [#r] = \"f\"\nlet x = f(#a, ~k=#x(1))\nlet g = f(#b, ...)",
    "@val external f: (@as(\"x\") _, @int [#a | @as(4) #b | #c], @string [@as(\"q\") #d | #e]) => unit = \"f\"\nlet () = f(#b, #d)\nlet g = (x, y) => f(x, y)",
    "@val external on: (string, @unwrap [#s(string) | #n(int)]) => unit = \"on\"\nlet () = on(\"a\", #s(\"b\"))\nlet () = on(\"a\", #n(1))",
    "type t<'a> = C('b) constraint 'a = [#a('b)]\nlet f = (C(x): t<[#a(int)]>) => x\nlet y: t<[#a(string)]> = C(\"s\")",
    "type e = [#a | #b]\nlet all: array<e> = [#a, #b]\nlet name = (e: e) => switch e { | #a => \"a\" | #b => \"b\" }\nlet f = o => switch o { | (#a, 1) | (#b, 2) => true | (_, _) => false }",
];

/// `#...t`: of one tag, of several, with arguments, in an or-pattern, below `as` and another
/// form, of a type with a parameter, of a part of the type matched.
const TYPE_PATTERNS: &[&str] = &[
    "type t = [#a]\nlet f = x => switch x { | #...t => 1 | _ => 2 }",
    "type t = [#a(int)]\nlet f = x => switch x { | #...t => 1 | _ => 2 }",
    "type t = [#a | #b(int) | #c(int, string) | #d]\nlet f = x => switch x { | #...t => 1 | #e => 2 | _ => 3 }",
    "type t = [#a | #b(int)]\ntype u = [t | #c | #d]\nlet g = (x: t) => switch x { | #a => 1 | #b(n) => n }\nlet f = (x: u) => switch x { | #...t as y => g(y) | #c | #d => 0 }",
    "type t = [#b | #a]\nlet f = x => switch x { | #...t | #z => 1 | _ => 2 }",
    "type t = [#b | #a]\nlet f = x => switch x { | #z | #...t | #y(1) => 1 | #y(n) => n }",
    "type t = [#b | #a]\nlet f = x => switch x { | (#...t, Some(#...Far.t)) => 1 | (#...t, _) => 2 | _ => 3 }",
    "let f = (x: Far.t) => switch x { | #...Far.t => 1 }\nlet g = (x: [Far.t | #z]) => switch x { | #...Far.t as y => Far.tag(y) | #z => 0 }",
    "type p<'a> = [#a('a) | #b]\nlet f = x => switch x { | #...p as y => (y, 1) | _ => (#b, 2) }",
    "module M = {type t = [#a | #b]}\nlet f = x => switch x { | #...M.t => 1 | #c => 2 }",
];

/// A private row in each of two modules, one of them deeper, beside one of the unit: three
/// `t#row`, told apart by their declarations.
const PRIVATE_ROWS: &[&str] = &[
    "module M = {type t = private [> #a]\nlet f = (x: t) => x}\nmodule N = {type t = private [> #b]\nlet f = (x: t) => x}\nlet f = M.f\nlet g = N.f\nlet h = (x: M.t, y: N.t) => (x, y)",
    "type t = private [> #z]\nmodule M = {type t = private [> #a]\nmodule N = {type t = private [> #b(int)]\nlet f = (x: t) => x}\nlet f = (x: t, y: N.t) => (x, y)}\nlet f = (x: t, y: M.t, z: M.N.t) => (x, y, z)",
    "module M = {type rec t = private [> #a(u)] and u = private [> #b(t)]}\nmodule N = {type t<'a> = private [> #a('a)]}\nlet f = (x: M.t, y: M.u, z: N.t<int>) => (x, y, z)",
    "module M = {type t = private [> #a]}\nmodule A = M\nlet f = (x: A.t): M.t => x",
    "let f = (x: Rows.M.t, y: Rows.N.In.t) => switch (x, y) { | (#a, #b(n)) => n | _ => 0 }\nlet g = Rows.m\nlet h = Rows.N.In.v\nlet i = Rows.both",
];

#[test]
fn a_pattern_of_a_type_and_private_rows_compile_as_todays() {
    let library = Library::new(&[
        (
            "Far",
            "type t = [#a | #b(int)]\nlet tag = x => switch x { | #a => 1 | #b(n) => n }",
        ),
        (
            "Rows",
            "module M = {type t = private [> #a]}\nmodule N = {module In = {type t = private [> #b(int)]\nexternal v: t = \"v\"}}\nexternal m: M.t = \"m\"\nlet both = (x: M.t, y: N.In.t) => (x, y)",
        ),
    ]);
    compile_as_todays(&library, &[&[]], TYPE_PATTERNS);
    compile_as_todays(&library, &[&[]], PRIVATE_ROWS);
}

/// A row costs a unit what it reads of it: one value of a type of `n` tags, one tag matched,
/// one operand compared.
#[test]
fn a_type_of_many_tags_costs_what_is_read() {
    let cost = |n: usize, text: &str| {
        let tags: String = (0..n).map(|at| format!("| #t{at}(int)\n")).collect();
        let unit = format!(
            "type t = [\n{tags}]\nexternal v: t = \"v\"\nexternal o: option<t> = \"o\"\nexternal w: [\n{tags}] = \"w\"\ntype tuple = ({})\nexternal p: tuple = \"p\"",
            "int, ".repeat(n)
        );
        let library = Library::new(&[
            (
                "Pervasives",
                "external \\\"==\": ('a, 'a) => bool = \"%equal\"",
            ),
            ("Far", &unit),
        ]);
        [CheckerChoice::Old, CheckerChoice::New].map(|road| {
            let on = options(road, &["Pervasives"], "-a");
            let compile = || {
                let registry = &library.registry;
                compile_source_in_process(text, "Case.res", "Case", &on, registry, false, None)
                    .unwrap();
            };
            // The first unit reads the other one.
            compile();
            steps::scope(compile)
        })
    };
    // The most steps of the new road a tag. A row that has a name costs what the checker's
    // import of any declaration costs, 8 a part as the tuple shows, and a tag 2 more for its
    // row: `bridge::types` converts the name alone. A row without a name is converted.
    for (text, most) in [
        ("let x = 1", 0),
        ("let x = Far.p", 8),
        ("let x = Far.v", 10),
        ("let f = (x: Far.t) => x", 10),
        ("let f = x => x == Far.v", 10),
        ("let f = () => (Far.o, 1)", 8),
        (
            "let f = (x: Far.t) => switch x { | #t1(n) => n | _ => 0 }",
            18,
        ),
        ("let x = Far.w", 17),
        ("let f = () => (Far.w, 1)", 17),
        ("let f = x => x == Far.w", 18),
    ] {
        let [[_, small], [old, large]] = [10, 1_000].map(|n| cost(n, text));
        println!("[{small}, {large}], today {old}: {text}");
        assert!(large <= small + most * 990, "{text}: {small} {large}");
    }
}

/// Two shapes whose cost is not linear, in OCaml and on both roads: each private row walks
/// the list of the expansions memorized before it (`TypeContext::scan_abbrev_chain`), and
/// each tag of an array makes the chain of its row one longer, which `row_repr` walks
/// (compiler/ml/btype.ml:126). The new road's steps grow no faster than today's.
#[test]
fn private_rows_and_tags_of_an_array_cost_no_more_than_today() {
    // Both roads go down the row of an array tag by tag: 8 MB for 10,000 in a debug build.
    let run = || {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(quadratic_shapes)
    };
    run().unwrap().join().unwrap();
}

fn quadratic_shapes() {
    let private = |n: usize| -> String {
        (0..n)
            .map(|at| format!("type t{at} = private [> #a]\n"))
            .collect()
    };
    let array = |n: usize| -> String {
        let tags: String = (0..n).map(|at| format!("#a{at}, ")).collect();
        format!("let f = () => [{tags}]")
    };
    let library = Library::new(&[]);
    for (shape, text) in [
        ("private rows", &private as &dyn Fn(usize) -> String),
        ("tags of an array", &array),
    ] {
        let [small, large] = [1_000, 3_000].map(|n| {
            let text = text(n);
            [CheckerChoice::Old, CheckerChoice::New].map(|road| {
                let on = options(road, &[], "-a");
                let registry = &library.registry;
                steps::scope(|| {
                    compile_source_in_process(
                        &text, "Case.res", "Case", &on, registry, false, None,
                    )
                    .unwrap();
                })
            })
        });
        println!("{shape}, today and new: {small:?} {large:?}");
        // large[1] / small[1] <= 1.1 * large[0] / small[0]
        assert!(
            10 * large[1] * small[0] <= 11 * large[0] * small[1],
            "{shape}: {small:?} {large:?}"
        );
    }
}

/// The name of an open row is a read of its type (`unit_reads::Collector::ty`), and here
/// nothing else names `Far.t`.
#[test]
fn the_name_of_a_row_is_read() {
    let mut library = Library::new(&[("Far", "type t = [#a | #b(int)]\ntype p<'a> = [#c('a)]")]);
    let mid = "external w: [> Far.t] = \"w\"\nexternal q: [> Far.p<int>] = \"q\"";
    library
        .add("Mid", mid, &options(CheckerChoice::Old, &[], "-a"))
        .expect("Mid");
    let texts = [
        "let f = () => Mid.w",
        "let f = () => (Mid.q, 1)",
        "let f = x => switch (x, Mid.w) { | (#a, #a) => 1 | _ => 2 }",
    ];
    compile_as_todays(&library, &[&[]], &texts);
    for text in texts {
        let new = options(CheckerChoice::New, &[], "-a");
        let (outcome, _) = outcome(&library.registry, &new, false, text).expect(text);
        let name = if text.contains(".q") {
            "\"p\""
        } else {
            "\"t\""
        };
        assert!(
            outcome
                .reads
                .iter()
                .any(|read| read.contains("Far") && read.contains(name)),
            "{text}: {:?}",
            outcome.reads
        );
    }
}

#[test]
fn a_tag_compiles_as_todays() {
    let library = Library::new(&[
        (
            "Pervasives",
            &format!("{OPERATORS}\nexternal \\\"==\": ('a, 'a) => bool = \"%equal\""),
        ),
        (
            "Far",
            "type t = [#a | #b(int)]\nlet tag = x => switch x { | #a => 1 | #b(n) => n }\nlet make = (n): t => #b(n)\ntype p = private [> #a]\nexternal p: p = \"p\"\ntype ph<'a> = [#a]\ntype u = int",
        ),
    ]);
    // One of them has a coercion, which has no tree.
    let (coerced, tags): (Vec<&str>, Vec<&str>) =
        TAGS.iter().copied().partition(|text| text.contains(":>"));
    assert_eq!(coerced.len(), 1);
    let opens = [&["Pervasives"][..], &["Pervasives", "Far"][..]];
    compile_as_todays(&library, &opens, &tags);
}

/// Externals of another unit: named by its unit, through an alias, and after an `-open` of
/// either; called, given on, and with fewer arguments.
#[test]
fn an_external_of_another_unit_compiles_as_todays() {
    let library = Library::new(&[
        ("Pervasives", OPERATORS),
        (
            "Low",
            "type u = unit\nexternal same: 'a => 'a = \"%identity\"\nexternal less: ('a, 'a) => bool = \"%lessthan\"\n@val external v: string = \"v\"\n@val external done: int => unit = \"done\"\n@val external also: int => u = \"also\"\n@module(\"m\") external f: (~a: int=?, int) => string = \"f\"\n@send external g: (string, int) => int = \"g\"\n@set external q: (string, int) => unit = \"q\"\n@variadic @module(\"m\") @scope(\"s\") external j: array<string> => string = \"j\"\n@return(nullable) @val external n: int => option<int> = \"n\"\n@inline let i = 3\nmodule M = {\n  let one = 1\n  @module(\"./near\") external near: int => int = \"near\"\n  external id: 'a => 'a = \"%identity\"\n}",
        ),
        ("Mid", "module L = Low\nmodule K = Low.M"),
    ]);
    let written = [
        "let r_x = {L}same(1)\nlet r_f = {L}same\nlet r_y = {L}less(1, 2)\nlet r_z = {L}less(\"a\", \"b\")\nlet r_l = {L}less",
        "let r_x = {L}v\nlet r_f = x => {L}done(x)\nlet r_g = {L}done\nlet r_h = x => {L}also(x)\nlet r_i = {L}i\nlet () = {L}also(1)",
        "let r_x = {L}f(1)\nlet r_y = {L}f(~a=2, 3)\nlet r_f = {L}f(~a=1, ...)\nlet r_g = {L}f\nlet r_z = {L}g(r_x, 1)\nlet r_s = (o, t) => {L}f(~a=?o, t)\nlet r_q = () => {L}q(r_x, r_z)",
        "let r_x = {L}j([\"a\"])\nlet r_f = y => {L}j(y)\nlet r_o = {L}n(1)\nlet r_g = {L}n",
        "let r_x = {K}near(1)\nlet r_f = {K}near\nlet r_y = {K}id({K}one)\nlet r_a = [{K}one, {K}one]",
    ];
    for (opens, unit, module) in [
        (&["Pervasives"][..], "Low.", "Low.M."),
        (&["Pervasives"][..], "Mid.L.", "Mid.K."),
        (&["Pervasives", "Low"][..], "", "M."),
        (&["Pervasives", "Mid"][..], "L.", "K."),
        (&["Pervasives", "Mid.L", "Mid.K"][..], "", ""),
        // `K` is found through the open before it.
        (&["Pervasives", "Mid", "K"][..], "L.", ""),
    ] {
        let texts = written.map(|text| text.replace("{L}", unit).replace("{K}", module));
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        compile_as_todays(&library, &[opens], &texts);
    }
}

/// The lowering expands the type of a function again, for a parameter that is `unit` is not
/// written (compiler/ml/translcore.ml:1015). The arguments of the name are generic where the
/// function is not, so the expansion lowers them: `unit` has to be bound before that level.
#[test]
fn a_function_behind_a_name_with_arguments_compiles_as_todays() {
    let library = Library::new(&[(
        "Low",
        "type back<'a, 'b> = 'a => 'b\ntype same<'f> = 'f\n@module(\"m\") external keep: back<'a, 'b> => back<'a, 'b> = \"keep\"\n@module(\"m\") external once: back<'a, 'b> => int = \"once\"\n@module(\"m\") external all: same<'f> => same<'f> = \"all\"\nlet own = (f: back<'a, 'b>) => f",
    )]);
    let texts = [
        "let a = Low.keep(() => 1)\nlet b = Low.own(() => ())\nlet c = Low.once(() => 1)",
        "let a = Low.all(() => \"a\")\nlet b = Low.all(x => (x: int))\nlet c = Low.all((~a=1, ()) => a)",
        "let f = () => {\n  let g = Low.keep(() => {\n    let h = Low.own(() => [1])\n    h()\n  })\n  g()\n}",
        "type t = A(int)\ntype back<'a> = unit => 'a\nlet keep = (f: back<'a>) => f\nlet a = keep(() => A(1))\nlet b = Low.keep((x: t) => x)\nlet c = Low.keep(() => A(1))",
        "module M = {\n  type u = unit\n  let a = Low.keep((_: u) => 1)\n  let b = Low.keep(() => (() => 1))\n}\nlet a = Low.keep(() => M.a())",
    ];
    compile_as_todays(&library, &[&[]], &texts);
}

/// Function literals given to what takes a function by a name with arguments: a function, an
/// external or a constructor, of the unit or of another, one name deep or two. The body of a
/// literal is again one of these, so they stand below each other's functions.
struct Named {
    rng: decl_oracle::Rng,
}

/// The names of a function and what takes one, in `Low` and in each unit. `u` is `unit`.
const FUNCTION_NAMES: &str = "type u = unit
type back<'a, 'b> = 'a => 'b
type back2<'a, 'b> = back<'a, 'b>
type later<'a, 'b> = 'a => promise<'b>
type later2<'a, 'b> = later<'a, 'b>
type maybe<'a, 'b> = (~o: 'a=?, unit) => 'b
type maybe2<'a, 'b> = maybe<'a, 'b>
";

impl Named {
    fn pick(&mut self, texts: &[&'static str]) -> &'static str {
        texts[self.rng.below(texts.len() as u64) as usize]
    }

    /// [`FUNCTION_NAMES`], and for each name `f_`, `e_` and the constructor `C_` with it.
    fn declarations() -> String {
        let mut out = FUNCTION_NAMES.to_string();
        for name in ["back", "back2", "later", "later2", "maybe", "maybe2"] {
            out.push_str(&format!(
                "let f_{name} = (f: {name}<'a, 'b>) => f\n\
                 @module(\"m\") external e_{name}: {name}<'a, 'b> => {name}<'a, 'b> = \"e_{name}\"\n\
                 type t_{name}<'a, 'b> = C_{name}({name}<'a, 'b>)\n"
            ));
        }
        out
    }

    /// An `int`.
    fn int(&mut self, depth: u32) -> String {
        if depth == 0 {
            return self.rng.below(9).to_string();
        }
        let (name, given) = self.literal(depth - 1);
        let unit = self.pick(&["", "Low."]);
        let made = match self.rng.below(4) {
            0 => format!("switch {unit}C_{name}({given}) {{ | {unit}C_{name}(f) => f }}"),
            1 => format!("{unit}f_{name}({given})"),
            2 => format!("{unit}e_{name}({given})"),
            _ => {
                let other = self.pick(&["f_", "Low.f_", "e_", "Low.e_"]);
                format!("{other}{name}({unit}e_{name}({given}))")
            }
        };
        match name.starts_with("later") {
            true => format!("{{ let g = {made}\nlet _ = g()\n{} }}", self.rng.below(9)),
            false => format!("{{ let g = {made}\ng() }}"),
        }
    }

    /// One of the names, and a literal of its type.
    fn literal(&mut self, depth: u32) -> (&'static str, String) {
        let body = self.int(depth);
        let name = self.pick(&["back", "back2", "later", "later2", "maybe", "maybe2"]);
        let head = match name {
            "maybe" | "maybe2" => self.pick(&[
                "(~o=1, ())",
                "(~o: option<int>=?, ())",
                "(~o: option<int>=?, _: u)",
                "(~o=2, _: Low.u)",
            ]),
            _ => self.pick(&["()", "()", "(_: unit)", "(_: u)", "(_: Low.u)", "(x: unit)"]),
        };
        let kind = if name.starts_with("later") {
            "async "
        } else {
            ""
        };
        (name, format!("{kind}{head} => {{ {body} }}"))
    }

    fn program(seed: u64) -> String {
        let mut of = Named {
            rng: decl_oracle::Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
        };
        let mut out = Named::declarations();
        for at in 0..2 {
            let depth = of.rng.below(4) as u32;
            let (name, given) = of.literal(depth);
            let to = of.pick(&["f_", "e_", "C_", "Low.f_", "Low.e_", "Low.C_"]);
            out.push_str(&format!("let v{at} = {to}{name}({given})\n"));
            let body = of.int(depth);
            out.push_str(&format!("let h{at} = () => () => {{ {body} }}\n"));
        }
        out
    }
}

/// Of a build without [`super::bridge::types`]' base of the levels the literals have a
/// parameter `param`.
#[test]
fn generated_functions_behind_names_compile_as_todays() {
    let low = Named::declarations();
    let units = runtime();
    let mut texts = units
        .each_ref()
        .map(|(name, text)| (*name, text.as_str()))
        .to_vec();
    texts.push(("Low", &low));
    let library = Library::new(&texts);
    let (mut taken, mut wrong) = (Vec::new(), Vec::new());
    for seed in 0..2_000 {
        let text = Named::program(seed);
        let options = options(CheckerChoice::Old, &["Pervasives"], "-a");
        match both(&library.registry, options, false, &text) {
            Ok(same) if same.road == Road::New => taken.push(text),
            Ok(same) => wrong.push(format!("{text}\n--- old road: {:?}", same.answer)),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    let declared = Named::declarations().len();
    for kind in ["f_", "e_", "C_", "Low.f_", "Low.e_", "Low.C_"] {
        for name in ["back(", "back2(", "later(", "later2(", "maybe(", "maybe2("] {
            let form = format!("{kind}{name}");
            let with = taken
                .iter()
                .filter(|text| text[declared..].contains(&form))
                .count();
            println!("{form}: {with}");
            assert!(with >= 100, "{form}: {with}");
        }
    }
}

/// Units whose tags are not in the order of their names, and not in that of today's table
/// either: `#x | #y | #z | #w` is `#z | #w | #y | #x` in it.
const ORDERS: &[&str] = &[
    "let v: [#Linear | #Exponential | #z]",
    "let v: [#x | #y | #z | #w]\nlet w: ([#1 | #2 | #3], array<[#z | #b | #a]>)",
    "let f: ([#x(int) | #y | #z(string, int) | #w]) => [> #q | #c]",
    "let f: ([< #x | #y | #z | #w > #y] as 'a) => 'a",
    "type t = [#z | #b | #a]\nlet v: [t | #y | #q]\nlet w: t",
    "type r = {a: [#z | #b | #a]}\ntype c = A([#q | #c])\nexception E([#x | #y | #w])\nlet v: (r, c, [#x | #w])",
    "@val external v: [#Linear | #Exponential | #z] => int = \"v\"",
    "let v: {\"z\": int, \"b\": string, \"a\": [#z | #b | #a]}\ntype t = {\"z\": int, \"b\": int}",
    "let f: ({..@set \"z\": int, \"b\": string, \"a\": int} as 'a) => 'a",
    "module M: {\n  type t = [#z | #b | #a]\n  let v: t\n  let w: [#x | #w]\n}\nmodule A = M\nlet w: [A.t | #y]",
];

/// An interface is not normalized (compiler/ml/typemod.ml:1865), its values neither: the
/// published signature and its digest are today's, tag for tag.
#[test]
fn an_interface_keeps_the_order_of_its_tags() {
    let library = Library::new(&[]);
    let mut wrong = Vec::new();
    for text in ORDERS {
        let options = options(CheckerChoice::Old, &[], "-a");
        match both(&library.registry, options, true, text) {
            Ok(same) if same.road != Road::Old => {}
            Ok(same) => wrong.push(format!("{text}\n--- by the old road: {:?}", same.answer)),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    // The old road alone has a module type in an interface yet: the form that brings
    // one moves its text to [`ORDERS`].
    by_the_old_road(
        &library,
        true,
        &[
            "module type S = {\n  let v: [#z | #b | #a]\n}\nmodule M: S\nmodule F: (X: S) => {\n  let w: [#x | #y | #w]\n}",
        ],
    );
}

fn by_the_old_road(library: &Library, interface: bool, texts: &[&str]) {
    for text in texts {
        let options = options(CheckerChoice::Old, &[], "-a");
        match both(&library.registry, options, interface, text) {
            Ok(same) => assert_eq!(same.road, Road::Old, "{text}"),
            Err(difference) => panic!("{difference}"),
        }
    }
}

/// An implementation is: the values of the unit and of its modules, and no declaration
/// (compiler/ml/typemod.ml:1732).
#[test]
fn an_implementation_has_the_tags_of_its_values_by_name() {
    let library = Library::new(&[]);
    let texts = [
        "let v: [#Linear | #Exponential | #z] = #z\nlet f = (x: [#x | #y | #z | #w]) => x",
        "module M = {\n  type t = [#z | #b | #a]\n  let v: [#z | #b | #a] = #b\n  let w = (x: [t | #y | #q]) => x\n  module N = {\n    let v: array<[#x | #w]> = [#x]\n  }\n}\nmodule A = M\nlet v = (M.v, A.N.v)",
        "type r = {a: [#z | #b | #a]}\ntype c = A([#q | #c])\nexception E([#x | #y | #w])\nlet f = r => r.a\nlet g = x => switch x { | A(y) => y }\nlet h = E(#w)",
        "@val external v: [#Linear | #Exponential | #z] => int = \"v\"\nlet g = v",
        "type t = {\"z\": int, \"b\": int, \"a\": int}\nlet f = (x: {\"z\": int, \"b\": int, \"a\": int}) => x",
    ];
    compile_as_todays(&library, &[&[]], &texts);
    // `normalize_modtype` leaves a module type and the parameter of a functor as they are. The
    // new road has neither in an implementation yet: the form that brings one moves its text
    // to `texts`.
    by_the_old_road(
        &library,
        false,
        &[
            "module type S = {\n  let v: [#z | #b | #a]\n}\nlet v: [#z | #b | #a] = #b",
            "module F = (X: {let v: [#z | #b | #a]}) => {\n  let w: [#z | #b | #a] = X.v\n}",
        ],
    );
}

/// Warning 8 names the missing tags in the order the other unit publishes them.
#[test]
fn a_reader_is_warned_of_the_tags_in_the_order_of_the_interface() {
    for row in ["#Linear | #Exponential | #z", "#x | #y | #z | #w"] {
        warned_as_todays(row);
    }
}

fn warned_as_todays(row: &str) {
    let first = row.split(" | ").next().expect("a tag");
    let row = format!("[{row}]");
    let reader = format!(
        "let f = () => switch Shown.v {{ | {first} => 1 }}\nlet g = () => switch Shown.r.a {{ | {first} => 1 }}"
    );
    for (interface, text) in [
        (
            true,
            format!("type r = {{a: {row}}}\nlet v: {row}\nlet r: r"),
        ),
        (
            false,
            format!("type r = {{a: {row}}}\nlet v: {row} = {first}\nlet r: r = {{a: {first}}}"),
        ),
    ] {
        let mut said = Vec::new();
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            let on = options(checker, &[], "+8");
            let mut library = Library::new(&[]);
            if interface {
                library.add_interface("Shown", &text, &on).expect(&text);
            } else {
                library.add("Shown", &text, &on).expect(&text);
            }
            assert_eq!(compiled(), checker == CheckerChoice::New, "{text}");
            let (read, _) = outcome(&library.registry, &on, false, &reader).expect(&reader);
            assert!(read.warnings.contains("| #z"), "{}", read.warnings);
            said.push(read.warnings);
        }
        assert_eq!(said[0], said[1], "{text}");
    }
}

/// A build follows the modules the opens resolved to, in an interface as well: `K` is
/// `Mid.K`, found through the open before it, and the unit's own name is passed over.
#[test]
fn an_open_found_through_another_is_read_as_todays() {
    let library = Library::new(&[
        ("Low", "module M = {type a = int}"),
        ("Mid", "module K = Low.M\nmodule L = Low"),
        ("Top", "module Q = Mid"),
    ]);
    for opens in [
        &["Mid", "K"][..],
        &["Mid.K"],
        &["Top", "Q", "K"],
        &["Top.Q", "L.M"],
        &["Case", "Mid", "Case", "L", "M"],
    ] {
        for interface in [false, true] {
            let options = options(CheckerChoice::Old, opens, "-a");
            let road = compared(&library.registry, options, interface, "type t = int", None);
            let road = road.unwrap_or_else(|error| panic!("{opens:?}: {error}"));
            assert!(road != Road::Old, "{opens:?} by the old road");
        }
    }
}

/// The values a unit exports, in order, for each form of a pattern that binds several
/// names. The order is OCaml's (`bound_idents`, compiler/ml/typedtree.ml:494-513), which
/// was asked for each: it is the order of `export {..}`. Only the rest of a record is
/// not where it is typed.
#[test]
fn the_names_of_a_let_are_exported_in_ocamls_order() {
    const TYPES: &str = "type ta = {a: int, b: int, c: int, d: array<int>}
type t = {b: int, c: int, d: array<int>}
type n = {c: int, d: array<int>}
type o = {x: t, y: int, z: t}
type u = {y: int, z: t}
type v = K(int, int)
type vr = R(t, int)
type ww = {o: o, k: int}
type wk = {k: int}
type s<'a> = One('a)
";
    let library = Library::new(&[]);
    let mut wrong = Vec::new();
    for (pattern, value, order) in [
        ("{d, c, b}: t", "%T", "b c d"),
        ("{b, c, d: _} as w: t", "%T", "b c w"),
        ("(p, q) as w", "(1, 2)", "p q w"),
        ("((p as p1, q) as w) as w1", "(1, 2)", "p p1 q w w1"),
        ("K(p, q) as w", "K(1, 2)", "p q w"),
        ("{b, ...n as r}: t", "%T", "r b"),
        (
            "{b, a, ...n as r}: ta",
            "{a: 0, b: 1, c: 2, d: [3]}",
            "r a b",
        ),
        ("{b, ...n as r} as w: t", "%T", "r b w"),
        ("({b: (b: int), ...n as r}: t) as w", "%T", "r b w"),
        ("R({b, ...n as r}, q) as w", "R(%T, 1)", "r b q w"),
        ("One({b, ...n as r}) as w", "One(%T)", "r b w"),
        ("{x: {b, ...n as r}, ...u as s}: o", "%O", "s r b"),
        (
            "{o: {x: {b, ...n as r}, ...u as s} as w, ...wk as m}: ww",
            "{o: %O, k: 1}",
            "m s r b w",
        ),
        (
            "{x: {b, ...n as r}, y, z: {b: b2, ...n as r2}}: o",
            "%O",
            "r b y r2 b2",
        ),
        (
            "(p, {b, ...n as r}, {c, d: e, b: f} as w)",
            "(1, %T, %T)",
            "p r b f c e w",
        ),
        (
            "((p, {b, ...n as r}) | (p, {b, ...n as r})) as w",
            "(1, %T)",
            "p r b w",
        ),
        ("{b, ...n as r}: t = %T and (p, q)", "(1, 2)", "r b p q"),
    ] {
        let text = format!("let {pattern} = {value}")
            .replace("%O", "{x: %T, y: 4, z: %T}")
            .replace("%T", "{b: 1, c: 2, d: [3]}");
        let text = format!("{TYPES}{text}");
        let old = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, old, false, &text, None) {
            Ok(Road::New) => {}
            Ok(_) => wrong.push(format!("{text}\n--- by the old road")),
            Err(difference) => wrong.push(difference),
        }
        let new = options(CheckerChoice::New, &[], "-a");
        let unit = outcome(&library.registry, &new, false, &text);
        let signature = unit.expect("compiles").0.signature;
        let mut names = Vec::new();
        let items = signature.split("== exports\n").next();
        for line in items.expect("the items").lines() {
            if let Some(value) = line.strip_prefix("value ") {
                let end = value.find(|c: char| !c.is_ascii_alphanumeric());
                names.push(&value[..end.expect("a type follows")]);
            }
        }
        if names.join(" ") != order {
            wrong.push(format!("{text}\n--- {names:?}, OCaml {order}"));
        }
    }
    none_differs(&wrong);
}

/// Parameters with defaults, whose variable `<l>Opt` nobody wrote: where its number stands
/// among those of the others, and its name beside others of the same text.
const DEFAULTS: &[&str] = &[
    "let f = (~a=1, ~b=2) => (a, b)",
    "let f = (~a=1, ~b=a, ~c=(a, b), d) => (a, b, c, d)",
    "let f = (x, ~a=x, y, ~b=(a, y), z) => (x, a, y, b, z)",
    "let f = (~a=1, b) => (~c=(a, b), d) => (~e=(c, d), ()) => (a, b, c, d, e)",
    "let f = (~a=1, b) => {\n  let g = (~a=(a, b), c) => (a, b, c)\n  let h = (~a=g(b), ~b=a, ()) => (a, b)\n  (g(~a=(2, b), 3), h())\n}",
    "let f = (~a=(~a=1, ()) => a, b) => (a(), a(~a=b, ()))",
    "let f = (~a=1, aOpt) => (a, aOpt)",
    "let aOpt = 1\nlet f = (~a=aOpt, ~b=aOpt, ()) => (a, b, aOpt)",
    "let f = (~aOpt=1, ~a=aOpt, ()) => (a, aOpt)",
    "let f = (~opt=1, ~optOpt=opt, x) => {\n  let g = (~opt=optOpt, ()) => (opt, optOpt)\n  (opt, g(), x)\n}",
    "let f = (~a=1, ~b=2, xs) => {\n  let rec g = xs => switch xs { | list{} => (a, b) | list{_, ...ys} => g(ys) }\n  g(xs)\n}",
    "let f = (~a=1, ~b=2, xs) => {\n  let rec g = (xs, n) => switch xs { | list{} => list{} | list{x, ...ys} => {\n    let h = () => (a, x, b, n)\n    list{h, ...g(ys, x)}\n  } }\n  g(xs, a)\n}",
    "let f = (~a=(1, 2), ~b=(3, 4), c) => switch (a, b, c) { | ((x, 1), (y, _), _) | ((_, x), (_, y), 1) => (x, y) | ((x, y), _, z) => (z, x + y) }",
    "let f = (~a as (x, y)=(1, 2), ~b as {contents: z}={contents: x}, ()) => (x, y, z)",
    "let f = (~a=1, ~b=?, ~c=a, d) => (a, b, c, d)\nlet g = f(~c=2, 3)\nlet h = f(~b=1, ...)\nlet i = f(~a=?None, ~b=?Some(1), 4)",
    "let f = (~g=x => x, ~h=(~k=1, y) => (k, y), x) => (g(x), h(x), h(~k=2, g(x)))",
    "let rec f = (~n=3, ~acc=list{}, ()) => n > 0 ? f(~n=n + -1, ~acc=list{n, ...acc}, ()) : acc",
];

#[test]
fn a_parameter_with_a_default_compiles_as_todays() {
    let library = Library::new(&[("Pervasives", OPERATORS)]);
    compile_as_todays(&library, &[&["Pervasives"]], DEFAULTS);
}

/// Inline records, of this unit and of another, and spreads of records and variants
/// (CHECKER_REWRITE 10.25, decisions 192 to 196).
const MEMBERS: &[&str] = &[
    "@unboxed type t = A({x: int})\nlet f = (v: t) => switch v { | A(r) => r.x }\nlet g = A({x: 1})",
    "type r = {y: int}\ntype t = A({x: int, y: int}) | B\nlet f = v => switch v { | A({x: _, ...r as rest}) => rest.y | B => 0 }",
    "type r = {y: int}\n@tag(\"k\") type t = A({x: int, y: int}) | B\nlet f = v => switch v { | A({x: _, ...r as rest}) => rest | B => {y: 0} }",
    "type r = {y: int}\n@unboxed type t = A({x: int, y: int}) | S(string)\nlet f = v => switch v { | A({x: _, ...r as rest}) => rest | S(_) => {y: 0} }",
    "type r = {x: int, y: int}\ntype t = A({x: int, y: int}) | B\nlet f = v => switch v { | A({...r as rest}) => rest | B => {x: 1, y: 0} }",
    "type t = A({mutable a: int, @as(\"k\") b?: string}) | B\nlet x = A({a: 1})\nlet y = A({a: 1, b: \"s\"})\nlet f = x => switch x { | A({a, ?b}) => (a, b) | B => (0, None) }",
    "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => {\n  let () = r.a = 2\n  A({...r, b: \"c\"})\n} | B => B }\nlet g = x => switch x { | A(r) => A(r) | B => B }",
    "@unboxed type t = A({x: int, y: string}) | S(string)\nlet f = x => switch x { | A({x, y}) => (x, y) | S(y) => (0, y) }\nlet v = [A({x: 1, y: \"\"}), S(\"a\")]",
    "@tag(\"k\") type t<'a> = | @as(1) A({x: 'a}) | @as(\"z\") B({x: array<'a>}) | C\nlet f = x => switch x { | A({x}) => [x] | B({x}) => x | C => [] }",
    "type t = {x: {y: int, z: {w: string}}}\nlet v = {x: {y: 1, z: {w: \"a\"}}}\nlet f = v => v.x.z.w",
    "let f = (v: Low.t<int>) => switch v { | A({x, ?z}) => (x, z) | B(_) => (1, None) }\nlet v = Low.A({x: 1, y: [\"\"]})\nlet g = v => switch v { | Low.A(r) => Low.A({...r, x: 2}) | v => v }",
    "type a = | @as(1) A | @as(\"z\") B({x: int, @as(\"q\") y: string}) | C(int, string)\ntype b = | ...a | D\ntype c = | E | ...b\nlet v: array<c> = [A, B({x: 1, y: \"\"}), C(1, \"a\"), D, E]\nlet f = (v: c) => switch v { | A => 1 | B({x}) => x | C(x, _) => x | D | E => 2 }",
    "@unboxed type a = A(int) | S(string)\n@unboxed type b = | ...a | F(bool)\nlet v: b = A(1)\nlet f = (v: b) => switch v { | A(_) => 1 | S(_) => 2 | F(_) => 3 }",
    "type b = | ...Low.t2 | D\nlet v: array<b> = [P, Q({z: 1}), D]\nlet f = (v: b) => switch v { | P | D => 0 | Q({z}) => z }",
    // Of a unit that is read for something else too.
    "type b = | ...Low.t2 | D\nlet v: b = P\nlet one = Low.one",
    // `Error(_) as e` is of the type whose constructor is in scope.
    "let f = (v: Low.res<int, string>) => switch v { | Error(_) as e => e | Ok(n) => Ok([n]) }\nlet g = (v: Low.res<int, string>) => switch v { | Low.Error(_) as e => e | Ok(n) => Ok([n]) }",
];

const SPREAD_RECORDS: &[&str] = &[
    "type a = {x: int, @as(\"k\") y?: string}\ntype b<'a> = {...a, z: 'a}\ntype c = {...b<int>, w: b<string>}\nlet v = {x: 1, z: 2, w: {x: 1, y: \"b\", z: \"\"}}\nlet f = v => (v.w.y, v.z)",
    "type b = {...Low.r<int>, more: string}\nlet v = {a: 1, more: \"\"}\nlet f = v => v.a",
    // A label that a spread gives has nodes of its own: in a module of the unit, in every
    // constructor, and below a module that is copied, which keeps the variables a field
    // binds.
    "module M = {\ntype a = {x: int}\ntype b = {...a, y: int}\n}",
    "type a = {x: int, f: 'z. 'z => int}\ntype v = One({...a}) | Two({...a, y: int})\nmodule M = {\nexception E({...a})\ntype b = {...a}\n}",
    "module W = {\ntype a = {f: 'z. 'z => int}\nmodule M = {\nexception E({...a})\ntype b = {...a}\n}\n}",
    // Two labels with one argument have its node in common, and those of their copy have not.
    "type r<'a> = {x: 'a, y: array<'a>, z: 'a}\nmodule M = {\ntype b = {...r<array<int>>}\ntype c = {...b}\ntype v = One({...c}) | Two({...b})\n}",
    // Also the nodes without a parameter, with arguments.
    "type v = One({...Low.r<int>}) | Two({...Low.r<int>})",
    "type r<'a> = {x: 'a, a: [#x | #y(int)], c: {\"m\": int, \"n\": 'a}, d: (int, string), e: int => 'a, f: 'z. 'z => 'a}\ntype v<'q> = One({...r<int>}) | Two({...r<int>}) | Three({...r<'q>})\nmodule M = {\ntype s<'a> = {...r<'a>, y: int}\ntype u = {...s<int>, z: int}\n}",
    "type r<_> = {x: int}\ntype v = One({...r<int>}) | Two({...r<int>})",
    // A type that contains itself is copied to one that does.
    "type rec s = {x: [#A(int) | #B('a)] as 'a}\ntype t = {...s, z: int}\nlet f = (v: t) => switch v.x { | #A(n) => n | #B(_) => v.z }",
    "type s = {x: {\"a\": option<'a>} as 'a}\ntype t = {...s, z: int}\nlet f = (v: t) => v.x[\"a\"]",
    "type s<'b> = {x: {\"a\": option<'a>, \"b\": 'b} as 'a, y: 'b}\ntype t<'b> = {...s<array<'b>>, z: int}\nlet f = (v: t<int>): array<int> => v.x[\"b\"]\nlet g = (v: t<string>): array<string> => v.x[\"b\"]",
    "type s<'b> = {x: {\"m\": {\"n\": option<'i>, \"o\": array<'a>, \"p\": 'b} as 'i} as 'a}\ntype u<'b> = {...s<('b, int)>, k: 'b}\nmodule M = {\ntype v<'b> = One({...u<'b>}) | Two({...s<int>, z: 'b})\nexception E({...u<string>})\n}\nlet f = (v: M.v<int>) => switch v { | One({x}) => Some(x[\"m\"][\"p\"]) | Two(_) => None }",
    // The row of a binder that its second use narrows: `#B` is gone behind a link, or has
    // two types.
    "type s<'a> = {f: 'z. (([< #A | #B('a)] as 'z), ([< #A] as 'z)) => 'a}\ntype t<'a> = {...s<array<'a>>, z: int}\nlet h = (v: t<int>) => v.f\nlet g = (v: t<int>) => v.f(#A, #A)",
    "type s<'a> = {f: 'z. (([< #A | #B(array<int>)] as 'z), ([< #A | #B('a)] as 'z)) => int}\ntype t<'a> = {...s<array<'a>>, z: int}\nlet h = (v: t<string>) => v.f\nlet g = (v: t<int>) => v.f(#B([1]), #A)",
];

#[test]
fn members_compile_as_todays() {
    let library = Library::new(&[(
        "Low",
        "type t<'a> = A({x: 'a, y: array<string>, @as(\"k\") z?: int}) | B('a)\ntype r<'a> = {@as(\"q\") a: 'a}\ntype t2 = | @as(3) P | Q({mutable z: int})\nlet one = 1\ntype res<'a, 'b> = result<'a, 'b> = Ok('a) | Error('b)",
    )]);
    compile_as_todays(&library, &[&[]], MEMBERS);
    compile_as_todays(&library, &[&[]], SPREAD_RECORDS);
}

/// A label that a spread gives is copied for itself, and its variables are the arguments,
/// which nothing copies: what several labels say of a variable they say of one, also those
/// of two spreads, below an object, a row or a binder, and for a reader in another unit.
#[test]
fn the_labels_of_a_spread_have_their_variables_in_common() {
    let library = Library::new(&[(
        "Shapes",
        "type one<'a> = {a: 'a, b: array<'a>}
type two<'a> = {o: {\"m\": 'a, \"n\": int}, r: [#One | #Two('a)], f: 'z. ('z, 'a) => 'a}
type both<'q> = {...one<'q>, ...two<'q>}
type v<'q> = One({...both<'q>}) | Two({...one<'q>})
type again<'q> = {...both<'q>, last: 'q}",
    )]);
    let reads = |ty: &str, value: &str| {
        format!(
            "let f = (v: Shapes.{ty}<int>, w: Shapes.{ty}<string>) => {{
let {{a, b, o, r, f}} = v
let {{a: a2, b: b2, o: o2, r: r2, f: f2}} = w
let first: (array<int>, {{\"m\": int, \"n\": int}}, [#One | #Two(int)], int) = ([a, ...b], o, r, f(\"\", a))
let second: (array<string>, {{\"m\": string, \"n\": int}}, [#One | #Two(string)], string) = ([a2, ...b2], o2, r2, f2(1, a2))
(first, second, {value})
}}"
        )
    };
    let accepted = [
        reads("both", "1"),
        reads("again", "((v.last: int), (w.last: string))"),
    ];
    let matched = "let f = (v: Shapes.v<int>, w: Shapes.v<string>) => switch (v, w) {
| (One({a, b, r}), Two({a: a2, b: b2})) => Some(([a, ...b], r, [a2, ...b2]))
| _ => None
}
let g = (v: Shapes.v<int>) => switch v { | One({o, f}) => [o[\"m\"], f((), 1)] | Two({a}) => [a] }";
    let texts: Vec<_> = accepted
        .iter()
        .map(String::as_str)
        .chain([matched])
        .collect();
    compile_as_todays(&library, &[&[]], &texts);
    // The variable of one label is that of the others.
    for wrong in [
        "let v: Shapes.one<_> = {a: 1, b: [\"\"]}",
        "let f = (v: Shapes.both<int>) => {...v, b: [\"\"]}",
        "let f = (v: Shapes.both<int>) => v.f(1, \"\")",
        "let f = (v: Shapes.v<int>) => switch v { | One({o}) => o[\"m\"] | _ => \"\" }",
    ] {
        let options = options(CheckerChoice::Old, &[], "-a");
        let same = both_or_refused(&library.registry, options, false, wrong).expect(wrong);
        assert!(same.error.is_some(), "{wrong}");
    }
}

/// What an `async` function and an `await` are rewritten to in OCaml has a tree when it is
/// written: a call. (R5b-6)
#[test]
fn a_written_promise_compiles_as_todays() {
    let library = Library::new(&[("Primitive_promise", PROMISES)]);
    let texts = [
        "let f = e => Primitive_promise.unsafe_async(e)",
        "let f: int => promise<int> = e => Primitive_promise.unsafe_async(e)",
        "let f = (e: promise<int>) => Primitive_promise.unsafe_async(e)",
        "let f = Primitive_promise.unsafe_async\nlet r = f(1)",
        "let f = (p: promise<int>) => Primitive_promise.unsafe_await(p)",
        "let f = e => Primitive_promise.unsafe_await(Primitive_promise.unsafe_async(e))",
        "let f = (b, e) => b ? Primitive_promise.unsafe_async(Some(e)) : Primitive_promise.unsafe_async(None)",
    ];
    compile_as_todays(&library, &[&[]], &texts);
}

/// `async` and `await`.
const ASYNC: &[&str] = &[
    "let f = async p => await p",
    "let f = async () => 1",
    "let f = async (a, b) => (a, b)",
    "let f = async (~a, ~b=1, ~c=?, d) => (a, b, c, d)\nlet g = async () => await f(~a=1, 2)",
    // The first parameter, where the call of the body stands: a pattern, with a default.
    "let f = async ((a, b)) => (await a, b)",
    "let f = async ({contents: x}) => await x",
    "let f = async (~a=1, ~b=a, ()) => (a, b)",
    "let f = async (~a as (x, y)=(1, 2), ()) => (x, y)",
    "let f = async (~p, ~n=await p, ()) => n",
    "let f = async (a: promise<int>): int => await a",
    "let f: int => promise<int> = async x => x",
    "type t<'a> = int => promise<'a>\nlet f: t<string> = async _ => \"\"",
    // Every place an expression has.
    "let f = async (g, p) => g(await p, ~l=await p, ~m=?await p)",
    "let f = async (g, p) => (await g)(await p)",
    "let f = async p => if await p { 1 } else { 2 }",
    "let f = async (c, p, q) => c ? await p : await q",
    "let f = async (p, q) => switch await p { | Some(x) if await q(x) => await x | Some(_) => 1 | None => (await p, 1) > (None, 0) ? 1 : 2 }",
    "let f = async p => switch await p { | true => 1 | false => 2 }",
    "type r = {a: int, b?: int}\nlet f = async (p, q) => {a: await p, b: await q}\nlet g = async (p, r) => {...await r, a: await p}\nlet h = async (p, q) => {a: await p, b: ?(await q)}",
    "type r = {mutable a: int}\nlet f = async (r: promise<r>, p) => { (await r).a = await p; (await r).a }",
    "let f = async (p, q) => [await p, await q]\nlet g = async (p, q) => (await p, Some(await q))",
    "let f = async (p, g) => (await p)->g\nlet h = async (p, g) => await p->g\nlet i = async (p, g) => await (p->g)",
    "let f = async (p, q) => await p + await q",
    "let f = async p => { let x = await p; let {contents: y} = await x; let (z, _) = await y; z }",
    "let f = async p => { let _ = await p; await p; ignore(await p); await p }",
    "let f = async (p: promise<promise<int>>) => await (await p)",
    "let f = async p => await {await p}",
    "let f = async p => @a await @b p",
    "let f = async p => @a ((await (p: promise<int>)) + 1)",
    // One in another, and one that is given.
    "let f = async p => async q => (await p, await q)",
    "let f = async xs => { let g = async x => await x; await g(await g(xs)) }",
    "let f = g => g(async x => await x)\nlet h = (g, p) => g(async () => await p, ~l=async (a, b) => (a, await b))",
    "let f = async p => x => (x, p)\nlet g = async p => { let h = await p; h(1, 2) }",
    "let rec f = async n => n > 0 ? await f(n + -1) : 0",
    "let rec f = async n => n > 0 ? await g(n + -1) : 0\nand g = async n => await f(n)",
    "let rec f = (n, p) => n > 0 ? h(n + -1, p) : p\nand h = async (n, p) => { let g = () => (n, p); ignore(g); await f(n, p) }",
    "let f = async (n, p) => { let rec g = async n => n > 0 ? await g(n + -1) : await p; await g(n) }",
    // At the top.
    "external p: promise<int> = \"p\"\nlet x = await p\nlet y = await p + x\nignore(await p)",
    "external p: promise<int> = \"p\"\n(await p)->ignore\nlet (a, b) = (await p, async () => await p)",
    // Below an `open`, and with one as the operand.
    "open Primitive_promise\nlet f = async p => await p\nlet g = async p => { open Primitive_promise\nawait unsafe_async(await p) }",
    "let f = async p => await {open Primitive_promise\np}",
    // Below a node that nobody wrote, whose place is the operand's: the `Some` of an
    // optional field and of an optional argument, the tuple of a constructor, a default.
    "type r = {a: int, b?: int}\nlet f = async (p, q) => {a: await p, b: await (await q)}\nlet g = async (r, q) => {...await r, b: await q}\nlet h = async (p, q) => {a: 1, b: {ignore(await p)\nawait q}}\nlet i = async q => {a: 1, b: (await q: int)}\nlet j = async (c, q) => {a: 1, b: c ? await q : await q}",
    "type r = {f?: int => promise<int>}\nlet f = () => {f: async x => x}\nlet g = async p => {f: await p}",
    "let g = (~x=?, ~y=?, z) => (x, y, z)\nlet f = async (p, q) => g(~y=await p, ~x=await (await q), await p)\nlet h = async p => g(~x={await p}, ~y=(await p: int), 1)\nlet i = async p => g(~x=?await p, ~y=?Some(await p), 1)\nlet j = () => g(~x=async y => await y, 1)",
    "type t = A((int, int)) | B(int, int) | C(option<int>)\nlet f = async (p, q) => (A(await p, await q), B(await p, await q), C(Some(await p)))",
    "let f = async (p, q) => { let g = async (~x=await p, ~y=await (await q), z) => (x, y, z); await g(1) }",
    // Beside a call of the externals that is written, and one of a result that is no value.
    "let f = async p => await Primitive_promise.unsafe_async(await p)",
    "let f = async g => await g()\nlet h = async g => { await g(); () }",
    "let f = async () => ()\nlet g = async () => await f()\nlet h = f",
    "@inline let f = async x => x\nlet g = () => f(1)\nlet h = async () => { let y = await f(2); y }",
    "let f = @directive(\"'use server'\") async x => await x",
    "let f = async (. x) => await x",
    // With the loops, `try` and exceptions.
    "let f = async (p, c) => { while c() { await p }; 1 }",
    "let f = async (p, g) => { for i in await p to await g(1) { ignore(await g(i)) }; for i of [await g(2)] { if i > 1 { break }; ignore(await g(i)) } }",
    "let f = async p => try await p catch { | Not_found => await p | _ => 1 }",
    "let f = async (p, q) => switch await p { | exception _ => await q | x => x }",
    "let f = async p => { exception E(int)\np->ignore\nE(await p) }",
    "let f = async p => dict{\"a\": await p}",
    // With templates, spreads, assertions and raw code.
    "let f = async (p, q) => `a${await p}b${await (await q)}`\nlet g = async p => `${await p}`",
    "let f = async (tag, p, q) => tag`a${await p}b${await q}`\nlet g = async (t, p) => { let t = await t; t`x${await p}y` }",
    "let f = async (p, g) => { let s = `${await g(`n${await p}`)}`; (await g(s), `${s}`) }",
    "let f = async (p, q) => [await p, ...await q, await p]\nlet g = async (p, q) => [...await p, ...[await (await q)]]",
    "let f = async (p, q) => list{await p, ...await q}\nlet g = async (p, q) => list{...await q, await p, ...await q}",
    "let f = async (xs, g) => [...xs, async p => await p, async p => `${await g(p)}`]",
    "let f = async p => { assert(await p); assert(false) }",
    "let f = async (p, g) => { let h = %raw(`(x) => x`); g(h(await p)); %raw(`1`) + await p }",
    "let f: promise<string> => promise<string> = async p => `${await p}`\nlet g = async (~a=[...[1]], ~b=`${\"x\"}`, ()) => (a, b)",
    "let f = async (g, h, xs) => { for await x of xs { if await g(x) { break }; for await _ of await h(x) { continue } } }",
    // In a module, through it and through an alias of it.
    "module M = {let f = async x => x\nlet g = async p => await f(await p)}\nlet h = async p => await M.g(p)",
    "module M = {module N = {let f = async (x, y) => (await x, y)}\nlet g = N.f}\nmodule A = M\nlet h = async p => await A.N.f(p, await A.g(p, 1))",
    "module M = {exception E(int)\nlet x = 1\nlet f = async p => switch await p { | exception E(n) => n | y => y + x }}\nmodule A = M\nlet g = async p => try await M.f(p) catch { | A.E(n) => n }",
];

/// The runtime's operators, references, promises, exceptions and spreads.
pub(super) fn runtime() -> [(&'static str, String); 5] {
    let ignore = "external ignore: 'a => unit = \"%ignore\"";
    [
        ("Pervasives", format!("{OPERATORS}\n{ignore}")),
        ("Primitive_promise", PROMISES.to_string()),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name"
                .to_string(),
        ),
        (
            "Primitive_array",
            "let spread = (a: array<array<'a>>) => a".to_string(),
        ),
        (
            "Primitive_list",
            "let spread = (a: array<list<'a>>) => a".to_string(),
        ),
    ]
}

#[test]
fn a_promise_compiles_as_todays() {
    let units = runtime();
    let library = Library::new(&units.each_ref().map(|(name, text)| (*name, text.as_str())));
    compile_as_todays(&library, &[&["Pervasives"]], ASYNC);
}

/// The call around the body of an `async` function has the type expected of it
/// (compiler/ml/typecore.ml:4906) and the body its own; an `await` is a promise of what its
/// operand is one of. `Op.num` and `Op.In.num` are two names of one type.
const NAMED_PROMISES: &[&str] = &[
    "let f = async (x): Op.num => (x: Op.In.num)",
    "let f: int => promise<Op.num> = async x => (x: Op.In.num)",
    "let f: int => Op.p = async x => (x: Op.In.num)",
    "let f: Op.afn = async x => (x: Op.In.num)",
    "let f: Op.afn = async x => x",
    "let f = (g: Op.afn => int) => g(async x => (x: Op.In.num))",
    "let f = (c, g: Op.afn) => c ? g : async x => (x: Op.In.num)",
    "let f: 'a. ('a, int) => promise<('a, Op.num)> = async (a, x) => (a, (x: Op.In.num))",
    // Nothing is expected of it.
    "let f = async x => (x: Op.In.num)",
    "let f = async x => switch x { | 1 => (x: Op.num) | _ => (x: Op.In.num) }",
    // An `await` as the body, and as the operand of one.
    "let f: Op.p => Op.p = async p => await (p: Op.In.p)",
    "let f = async (p: Op.In.p): Op.num => await p",
    "let f = async (p: Op.p) => await p",
    "let f = async (p: promise<Op.p>): Op.num => await (await p)",
    "let f = async (p: Op.p) => ({await p}: Op.In.num)",
    "let f = async (p: Op.p) => { let x: Op.In.num = await p\nx }",
    "let f: Op.p => Op.p = async p => {{await p}}",
    // One in another.
    "let f: int => promise<Op.afn> = async _ => async x => (x: Op.In.num)",
    "let f: Op.afn = async x => { let g: Op.afn = async y => (y: Op.In.num)\nawait g(x) }",
    "let f: Op.afn => Op.afn = g => async x => await g((x: Op.In.num))",
    "let f = (g: (Op.afn, Op.afn) => int, h: int => promise<int>) => g(async x => await h(x), h)",
    "let f: int => promise<Op.fn> = async _ => x => (x: Op.In.num)",
    // Defaults, which stand around the call.
    "let f = async (~a: Op.num=(1: Op.In.num), ()): Op.num => (a: Op.In.num)",
    "let f: (~a: Op.num=?, int) => Op.p = async (~a=(1: Op.In.num), x) => (a + x: Op.In.num)",
    "let f = async (p: Op.p, ~a: Op.num=await p, ()): Op.In.num => a",
    // What is around the body has the type, not what is in it.
    "let f: Op.afn = async x => { ignore(x)\n(x: Op.In.num) }",
    "let f: Op.afn = async x => switch x { | 1 => (2: Op.In.num) | _ => x }",
    "let rec f: Op.afn = async n => n > 0 ? await g(n + -1) : (0: Op.In.num)\nand g: Op.afn = async n => await f(n)",
];

/// Every program compiles, by the new road, and has the types of today's nodes; with an
/// annotation also what GenType writes.
#[test]
fn a_promise_has_the_type_expected_of_it() {
    let units = runtime();
    let names = "type num = int\ntype fn = int => num\ntype p = promise<num>\ntype afn = int => promise<num>\n\
                 module In = {type num = int\ntype p = promise<num>}";
    let mut library = Library::new(&units.each_ref().map(|(name, text)| (*name, text.as_str())));
    let mut wrong = Vec::new();
    for gentype in [false, true] {
        let options = match gentype {
            false => options(CheckerChoice::Old, &["Pervasives"], "-a"),
            true => super::r5c_gentype_tests::gentyped(&["Pervasives"]),
        };
        library.add("Op", names, &options).expect("a library");
        for text in NAMED_PROMISES {
            let text = match gentype {
                false => text.to_string(),
                true => format!("@genType {text}"),
            };
            match both(&library.registry, options.clone(), false, &text) {
                Ok(Same {
                    error: Some(error), ..
                }) => wrong.push(format!("{text}\n--- refused\n{error}")),
                Ok(same) if same.road != Road::New => {
                    wrong.push(format!("{text}\n--- by the old road"));
                }
                Ok(_) => {}
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}

/// A unit of the name of the runtime's whose values are no externals: the tree has only
/// calls of externals.
#[test]
fn a_promise_without_the_runtime_goes_by_the_old_road() {
    let values = "external magic: 'a => 'b = \"%identity\"\n\
                  let unsafe_async: 'a => promise<'a> = x => magic(x)\n\
                  let unsafe_await: promise<'a> => 'a = x => magic(x)";
    let library = Library::new(&[("Primitive_promise", values)]);
    for text in ["let f = async x => x", "let f = async p => await p"] {
        let _ = kept();
        let options = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, options, false, text, None) {
            Ok(road) => assert!(road == Road::Old, "{text}"),
            Err(difference) => panic!("{difference}"),
        }
        assert_eq!(kept(), Some(Missing::Async), "{text}");
    }
}

/// `e; e`. The first three are of the series of R5b-6.
const SEQUENCES: &[&str] = &[
    "let f = g => { g(); g(); 1 }",
    "let f = g => { let _ = g(1); g(2); let x = g(3); x }",
    "let f = (g, c) => { if c { g() }; { g(); () }; (g(), 2) }",
    // In every place an expression has: an argument, a condition, a guard, a body, a field.
    "let f = (g, h) => h({ g(); 1 }, ~a={ g(); 2 })",
    "let f = (g, c) => if { g(); c } { g(); 1 } else { g(); 2 }",
    "let f = (g, x) => switch { g(); x } { | Some(y) if { g(); y > 1 } => { g(); y } | _ => { g(); 0 } }",
    "type t = {mutable a: int, b: int}\nlet f = (g, r) => { r.a = { g(); 1 }; r.a = r.b; {...r, b: { g(); r.a }} }",
    "let f = g => [{ g(); 1 }, { g(); 2 }]\nlet h = g => ({ g(); 1 }, Some({ g(); 2 }))",
    // The variable of a statement, the binder of one, and what is shadowed after it.
    "let f = x => { let y = x + 1; ignore(y); let x = y; ignore(x); x + y }",
    "let f = (g, x) => { ignore(x => x); let h = (~a=1, ()) => { g(a); a }; ignore(h()); h(~a=x, ()) }",
    "let r = ref(0)\nr := 1\nlet f = () => { r := r.contents + 1; r.contents }",
    "let f = g => { @a g(1); @b { g(2); 3 } }",
    "{ ignore(1); ignore(2) }",
    "let rec f = (n, g) => { g(n); if n > 0 { g(n); f(n - 1, g) } }",
];

#[test]
fn a_sequence_compiles_as_todays() {
    let library = Library::new(&[(
        "Pervasives",
        &format!(
            "{OPERATORS}\n\
             external ignore: 'a => unit = \"%ignore\"\n\
             external \\\"-\": ('a, 'a) => 'a = \"%sub\"\n\
             external ref: 'a => ref<'a> = \"%makeref\"\n\
             external \\\":=\": (ref<'a>, 'a) => unit = \"%refset\""
        ),
    )]);
    compile_as_todays(&library, &[&["Pervasives"]], SEQUENCES);
}

/// `open`, as an item and in an expression.
const OPENS: &[&str] = &[
    "open Low\nlet x = a",
    "open Low\nlet x = 1",
    "open! Low\nlet y = (A, {p: 1}, f(~l=2, 3))",
    "open Low.In\nlet x = (deep, D(1))",
    "open Low\nopen In\nlet x = (a, deep)",
    // One hides what the other has, and the unit both.
    "open Low\nopen High\nlet x = a\nlet a = 1\nlet y = a",
    "open High\nopen Low\nlet x = a\nopen High\nlet y = a",
    // Aliases: one in a unit, one of a unit, one through a unit.
    "open High.Same\nlet x = a",
    "open High\nopen Same\nlet x = a\nlet y: t = B(2)",
    "open High.Inner\nlet x = deep\nlet f = x => switch x { | D(n) => n | E => 0 }",
    // Types and patterns, declarations and externals.
    "open Low\ntype u = {t: t, r: r}\nlet f = (u: u) => switch u.t { | A => u.r.p | B(n) => n }",
    "open Low\nexternal g: t => r = \"g\"\nlet x = g(A).p\nlet h = r => {...r, p: 2}",
    "@@a(\"b\")\n@c open Low\nlet x = a",
    // In an expression, and the scope after it.
    "let f = () => {open Low\na}\nlet a = 2\nlet g = () => a",
    "let f = a => {let b = a\nopen Low\n(a, b)}",
    "let f = a => {let g = () => {open Low\na}\n(g(), a)}",
    "let f = () => {open Low\nopen In\n(a, deep)}\nlet g = () => {open! Low\nopen High\na}",
    "let f = () => {open High\nopen Same\nf(~l=1, a)}",
    "let f = x => {open Low\nswitch x { | A => {open In\ndeep} | B(n) => n }}",
    "let f = (~x=1) => {open Low\nx}\nlet g = (~x={open Low\na}, ()) => x",
    "let f = () => {open Low\nlet a = 1\na}\nopen High\nlet y = a",
    "let f = () => ({open Low\na}, @u {open High\na})",
    "let f = () => {open Low\n(a: int)}\nlet g = (): Low.t => {open Low\nA}",
    "let f = () => {let {p} = {open Low\nmake()}\np}",
    "let f = g => {g()\nopen Low\ng()\na}",
    // Typed twice.
    "let f = x => {let r = {...{open Low\nmake()}, p: 1}\nr.p + x}\nlet y = Low.f(~l={open Low\na}, 1)",
    "let rec g = n => {open Low\nif n > a { g(a) } else { n }}",
];

/// Modules of the unit, on the units of [`opened_units`].
const MODULES: &[&str] = &[
    "module M = {let x = 1}",
    "module M = {let x = 1}\nlet y = M.x",
    "module M = {}\nlet y = 1",
    // The places of what is in one: types and externals have none.
    "module M = {type t = A | B(int)\nlet a = B(1)\nexternal id: 'a => 'a = \"%identity\"\nmodule N = {let b = id(2)\nlet c = (a, b)}\nlet d = N.c\nlet e = N.b}\nlet y = (M.N.c, M.e, M.id(M.d), M.a)",
    // From inside, from beside and from below.
    "let x = 1\nmodule M = {let y = x\nlet x = y\nmodule N = {let z = (x, y)}\nlet f = () => N.z}\nlet z = (x, M.x, M.N.z, M.f())",
    "module M = {module N = {module O = {let x = 1\nlet f = y => (x, y)}\nlet g = O.f}\nlet h = N.O.f(2)}\nlet i = M.N.O.x",
    // Two of one name, and a value of the name of one in another.
    "module M = {let x = 1}\nlet a = M.x\nmodule N = {module M = {let x = 2}\nlet b = M.x}\nlet c = (M.x, N.M.x)",
    "module A = {let x = 1}\nmodule B = {let x = A.x\nlet y = x}\nlet x = (A.x, B.x, B.y)",
    // Types, their members and patterns.
    "module M = {type r = {mutable p: int, q?: string}\ntype t = A(r) | C\nlet mk = p => A({p: p})}\nlet f = (x: M.t) => switch x { | A({p}) => p | C => 0 }\nlet g = (r: M.r) => {...r, p: 2}\nlet h = (r: M.r) => { r.p = 3\nr.q }\nlet i = f(M.mk(1))",
    "module T = {type t = int\ntype u<'a> = {v: 'a, w: t}\nmodule S = {type t = u<string>\nlet s: t = {v: \"\", w: 1}}}\nlet y: T.S.t = {...T.S.s, w: 2}\ntype z = T.u<T.t>",
    "module M = {@unboxed type t = I(int) | S(string)\n@as(\"x\") type u = @as(1) X | @as(\"y\") Y\nlet a = (I(1), X)}\nlet f = x => switch x { | M.I(n) => n | S(_) => 0 }",
    // Externals, `@inline`, functions.
    "module M = {@module(\"./m\") external f: (~a: int=?, int) => int = \"f\"\n@val external v: int = \"v\"\n@inline let c = 7\n@inline let i = x => (x, x)\nlet g = f(~a=1, v)}\nlet y = M.f(2)\nlet z = (M.v, M.c, M.i(3), M.f)",
    "external ignore: 'a => unit = \"%ignore\"\nmodule M = {let rec f = x => g(x)\nand g = x => f(x)\nlet (a, b) = (1, 2)\nlet _ = f\nlet () = ignore(a)\nignore(b)}\nlet h = (M.f, M.g, M.a, M.b)",
    "module M = {let f = (~a, ~b=1, ()) => (a, b)}\nlet g = M.f(~a=2, ())\nlet h = M.f(~b=2, ...)",
    // What is never read, and what has effects.
    "type r = {mutable v: int}\nmodule M = {let x = {v: 1}\nx.v = 2}\nmodule N = {let f = () => M.x.v}",
    "@a module M = @b {@@c\n@d let x = 1}\n@@e",
    // Opened.
    "module M = {type t = A | B\nlet a = 1\nmodule N = {let deep = A}}\nopen M\nlet x = (a, A)\nopen N\nlet y = deep\nlet f = () => {open M.N\ndeep}",
    "module M = {module N = {let a = 1}\nopen N\nlet b = a\nlet f = () => {open N\na}}\nlet c = {open M\n(b, f())}",
    "open Low\nmodule M = {open In\nlet x = (a, deep)\ntype v = t}\nlet y: M.v = A",
    // Aliases: of a unit, of a module of one, and of one's own; types through each.
    "module L = Low",
    "module L = Low\nlet x = L.a\nlet y = L.In.deep\nlet f = (r: L.r) => r.p\nlet z: L.t = B(1)",
    "module I = Low.In\nlet x = (I.deep, I.D(1))\nlet f = x => switch x { | I.D(n) => n | E => 0 }",
    "module H = High\nlet x = (H.Same.a, H.Inner.deep)\nmodule S = H.Same\nlet y: S.t = S.A",
    "module M = {module L = Low\nmodule I = L.In\nlet x = I.deep}\nlet y = (M.L.a, M.I.deep, M.x)\nmodule N = M.L\nlet z = N.make().p",
    "module M = {type t = A\nlet x = A\nmodule K = {let k = 1}}\nmodule N = M\nlet y: N.t = N.x\nmodule O = N.K\nlet z = (O.k, N.K.k)",
    "module L = Low\nopen L\nlet x = a\nlet f = () => {open L.In\ndeep}",
    // Written paths, for what the unit reads: in a declaration, an external, around an
    // expression and a pattern, at a parameter and a result, through each kind of alias.
    "module L = Low\ntype a = L.r\ntype b = {c: L.t, d: L.In.u}\nexternal g: L.In.u => L.t = \"g\"\nlet f = (x: L.t): L.In.u => switch x { | A => D(1) | B(_) => E }",
    "module H = High\ntype a = H.Same.t\nlet x: H.Inner.u = E\nlet f = x => switch x { | (y: H.Same.r) => y.p }",
    "module M = {module I = High.Inner\ntype t = I.u\nmodule N = {type v = array<I.u>\nlet x: v = []}}\ntype w = M.I.u\nlet y: M.N.v = [M.I.E]\nlet z = (M.I.D(1): M.t)",
    "module M = {module S = High.Same}\nmodule N = M.S\nlet x: N.t = N.A\nlet f = (r: N.r) => r.p\nlet g = () => {let y: M.S.t = A\ny}",
    "module M = {type t = Low.t\ntype r = High.Same.r}\nlet x: M.t = Low.A\nlet f = (r: M.r) => {...r, p: 1}",
    "module M = {open Low\ntype v = In.u\nlet x: t = A}\nlet y: M.v = Low.In.E",
    // No value is read through it: whether the unit is imported.
    "module L = Low\ntype t = L.t",
    // Two written types around one expression, the inner one lost with its node.
    "module L = Low\nmodule M = {type t = L.t}\nlet x = ({(A: L.t)}: M.t)\nmodule I = L.In\nlet y = ({(E: I.u)}: Low.In.u)",
    // A template, and raw code, which the parser makes a module of its own.
    "module M = {let x = \"a\"\nlet t = `b${x}`\nlet r: int = %raw(\"1\")\nmodule N = {let f = () => (t, r)}}\nlet y = (M.t, M.r, M.N.f())",
    // Exceptions: the place of what is after one, one from inside, beside, below and through
    // an alias, before and after its module has ended, and one of its name in another.
    "module M = {exception E(int)\nlet a = 1\nexception F = E\nlet b = E(2)\nlet f = x => switch x { | E(n) => n | F(_) => a | _ => 0 }}\nlet y = (M.a, M.b, M.E(3), M.F(4))\nlet g = x => switch x { | M.E(n) => n | _ => M.f(x) }\nmodule N = M\nlet z = N.E(5)\nexception G = N.F",
    "module M = {module N = {exception E\nexception D(string)}\nlet x = N.E\nexception E = N.E\nmodule O = {exception E\nlet y = E}}\nlet z = [M.x, M.E, M.N.E, M.O.E, M.O.y, M.N.D(\"\")]\nopen M.N\nlet w = (E, D(\"a\"))",
    // One that is named before the module around its own has ended, and after.
    "module M = {module N = {exception E(int)\nexception D}\nmodule A = N\nlet x = (N.E(1), A.E(2), A.D)\nlet f = e => switch e { | A.E(n) => n | N.D => 1 | _ => 0 }}\nlet y = (M.N.E(3), M.A.E(4), M.A.D, M.N.D)\nexception F = M.A.E\nmodule B = M.A\nlet g = e => switch e { | B.E(n) => n | M.N.E(n) => n + 1 | F(n) => n | _ => 0 }",
    "module M = {type t = A(int)\nmodule N = {exception E(t)\nlet x = E(A(1))}\nmodule K = N\nlet x = switch K.E(A(2)) { | N.E(A(n)) => n | _ => 0 }}\nlet y = switch M.K.E(M.A(3)) { | M.N.E(M.A(n)) => n | _ => 0 }",
    // One exception by two paths is two cases of a match, with an argument and without.
    "module M = {exception E(int)\nexception D}\nmodule A = M\nmodule B = A\nlet f = e => switch e { | M.E(n) => n | A.E(n) => n + 1 | B.E(n) => n + 2 | M.D => 3 | A.D => 4 | B.D => 5 | A.D => 6 | _ => 0 }\nopen B\nlet g = e => switch e { | E(n) => n | B.E(n) => n + 1 | M.E(n) => n + 2 | D => 3 | A.D => 4 | _ => 0 }",
    "module M = {module N = {exception E(int)\nexception D}\nmodule K = N\nlet f = e => switch e { | N.E(n) => n | K.E(n) => n + 1 | N.D => 2 | K.D => 3 | _ => 0 }}\nmodule A = M\nmodule C = A.K\nlet g = e => switch e { | M.N.E(n) => n | M.K.E(n) => n + 1 | A.N.E(n) => n + 2 | A.K.E(n) => n + 3 | C.E(n) => n + 4 | _ => 0 }",
    "exception E\nmodule M = {let a = E\nexception E(int)\nlet b = E(1)\nlet f = () => {exception E(string)\nE(\"\")}}\nlet c = (E, M.E(1))",
    // A function of a module that has ended, called with labels left out: what the call
    // makes of it is named by the path.
    "module M = {let f = (~a, ~b=1, c) => a + b + c}\nlet g = M.f(~a=1, ...)\nlet x = (g(3), M.f(~b=5, ~a=1, 0))",
    "module M = {module N = {let f = (~a, ~b=1, c) => a + b + c}\nlet g = N.f(~a=1, ...)}\nmodule A = M\nlet x = (M.N.f(~b=2, ~a=1, 3), A.N.f(~a=1, ...), M.g(1))",
];

/// What a module can hold, and an expression that reads it, where `%` is the path to the
/// module with a dot, or nothing; whether the new road has a form for it.
const HELD: &[(&str, &str, bool)] = &[
    ("exception D", "%D", true),
    (
        "exception E(int)",
        "switch %E(1) { | %E(n) => n | _ => 0 }",
        true,
    ),
    (
        "type q = Q(int)\nexception G(q)",
        "switch %G(%Q(1)) { | %G(%Q(n)) => n | _ => 0 }",
        true,
    ),
    ("exception E(int)\nexception F = E", "(%F(1), %E(2))", true),
    (
        "type t = A | B(int)",
        "switch %B(1) { | %B(n) => n | %A => 0 }",
        true,
    ),
    (
        "type r = {mutable f: int, g?: string}",
        "({%f: 1}: %r).%f",
        true,
    ),
    (
        "type p<'a> = {a: 'a}\nlet v = {a: 1}",
        "{...%v, %a: \"\"}",
        true,
    ),
    ("@val external x: int => int = \"x\"", "(%x(1), %x)", true),
    (
        "@module(\"./m\") external y: int => int = \"y\"",
        "(%y(1), %y)",
        true,
    ),
    (
        "module In = {type u = U\nlet v = U\nexception I(u)}",
        "(%In.v, (%In.U: %In.u), %In.I(%In.U))",
        true,
    ),
    (
        "module In = {let v = 1}\nmodule K = In",
        "(%K.v, %In.v)",
        true,
    ),
    ("type t = A\nlet v = A\nlet f = (x: t) => x", "%f(%v)", true),
    (
        "@inline let c = 7\n@inline let d = x => (x, x)",
        "(%c, %d(1))",
        true,
    ),
    // Types with two names, of a base type, of a closed one and of one with parameters.
    (
        "type n = int\ntype m = n\nlet v: m = 1",
        "((%v: %n), (1: %m))",
        true,
    ),
    (
        "type c = array<int>\nlet v: c = [1]\nexternal w: c => c = \"%identity\"",
        "(%w(%v): %c)",
        true,
    ),
    (
        "type t = A(int)\ntype s = t = A(int)\nlet v: s = A(1)",
        "switch %v { | %A(n) => (n, (%v: %t)) }",
        true,
    ),
    (
        "type p<'a> = {a: 'a}\ntype s = p<int>\nlet v: s = {a: 1}",
        "((%v: %p<int>).%a, (%v: %s))",
        true,
    ),
    (
        "type i = I({g: int})",
        "switch %I({g: 1}) { | %I({g}) => g }",
        true,
    ),
    (
        "exception I({g: int})",
        "switch %I({g: 1}) { | %I({g}) => g | _ => 0 }",
        true,
    ),
    // Without a form.
    ("type x = ..\ntype x += X(int)", "%X(1)", false),
];

/// Everything a module can hold, read through every kind of path and from every place: in
/// the module itself, after it but in the module around it, and after that one. What is made
/// of an item must not outlive the path it has in one of these.
#[test]
fn whatever_a_module_holds_is_read_through_every_path() {
    let library = opened_units();
    let mut wrong = Vec::new();
    let mut read = 0;
    for &(held, read_as, form) in HELD {
        let read_by = |path: &str| read_as.replace('%', path);
        let opened = |path: &str| format!("{{open {path}\n{}}}", read_as.replace('%', ""));
        // What stands beside the module, what is read there and what is read after the
        // module around it.
        let ways = [
            (
                "",
                read_by("M."),
                format!(
                    "module T = O.M\nlet a = {}\nlet b = {}",
                    read_by("O.M."),
                    read_by("T.")
                ),
            ),
            (
                "module A = M",
                read_by("A."),
                format!(
                    "module T = O.A\nlet a = {}\nlet b = {}",
                    read_by("O.A."),
                    read_by("T.")
                ),
            ),
            (
                "module A = M\nmodule B = A",
                read_by("B."),
                format!(
                    "module T = O.B\nmodule U = T\nlet a = {}\nlet b = {}",
                    read_by("O.B."),
                    read_by("U.")
                ),
            ),
            (
                "",
                opened("M"),
                format!(
                    "let a = {}\nopen O.M\nlet b = {}",
                    opened("O.M"),
                    read_by("")
                ),
            ),
            (
                "module A = M",
                opened("A"),
                format!(
                    "let a = {}\nopen O.A\nlet b = {}",
                    opened("O.A"),
                    read_by("")
                ),
            ),
            (
                "module I = {include M}",
                read_by("I."),
                format!("let a = {}", read_by("O.I.")),
            ),
        ];
        for (at, (beside, inner, after)) in ways.iter().enumerate() {
            for places in 1..8 {
                let of = |place: u32, text: String| {
                    if places & place != 0 {
                        text
                    } else {
                        String::new()
                    }
                };
                let text = format!(
                    "module O = {{module M = {{{held}\n{}}}\n{beside}\n{}}}\n{}",
                    of(1, format!("let i = {}", read_by(""))),
                    of(2, format!("let j = {inner}")),
                    of(4, after.clone()),
                );
                let options = options(CheckerChoice::Old, &["Pervasives"], "-a");
                let road = match form && at < 5 {
                    true => Road::New,
                    false => Road::Old,
                };
                read += 1;
                match compared(&library.registry, options, false, &text, None) {
                    Ok(taken) if taken == road => {}
                    Ok(_) => wrong.push(format!("{text}\n--- by the other road, {:?}", kept())),
                    Err(difference) => wrong.push(difference),
                }
            }
        }
    }
    println!("{read} programs");
    none_differs(&wrong);
}

/// Below `-no-alias-deps`, as the runtime is built, a unit that is only given a name is not
/// loaded (compiler/ml/env.ml:1136); one of which a member is read is. Without the flag, then
/// with it. What a build records of a unit that is not of the runtime does not depend on it:
/// the name takes the whole unit (`unit_reads`), so no change is missed. Of the runtime only
/// the loaded units are recorded.
#[test]
fn a_name_for_a_unit_reads_it_when_a_member_is_read() {
    let mut library = opened_units();
    let old = "@@deprecated(\"gone\")\nlet v = 1";
    let plain = options(CheckerChoice::Old, &["Pervasives"], "-a");
    library.add("Gone", old, &plain).expect("a library");
    let mut wrong = Vec::new();
    for (text, without, units) in [
        ("module A = Low", &["Low"][..], &[][..]),
        (
            "module A = Low\nmodule B = A\nmodule M = {module C = B}",
            &["Low"][..],
            &[][..],
        ),
        (
            "module A = Low\nmodule B = High",
            &["High", "Low"][..],
            &[][..],
        ),
        ("module A = Low.In", &["Low"][..], &["Low"]),
        ("module A = Low\nmodule B = A.In", &["Low"][..], &["Low"]),
        ("module A = Low\nlet x = A.a", &["Low"][..], &["Low"]),
        ("module A = Low\nlet x: A.t = B(1)", &["Low"][..], &["Low"]),
        (
            "module A = Low\nopen A\nlet x = make()",
            &["Low"][..],
            &["Low"],
        ),
        (
            "module A = High\nlet x = A.Same.a",
            &["High", "Low"][..],
            &["High", "Low"],
        ),
        (
            "module A = High\nmodule B = A.Same",
            &["High"][..],
            &["High"],
        ),
        (
            "module Low = {let a = 2}\nmodule A = Low\nlet x = A.a",
            &[][..],
            &[],
        ),
        ("let y = Low.a\nmodule A = Low", &["Low"][..], &["Low"]),
        ("module A = Gone", &["Gone"][..], &[][..]),
    ] {
        for transparent in [false, true] {
            for warnings in ["-a", "+a-32-60"] {
                let mut options = options(CheckerChoice::Old, &["Pervasives"], warnings);
                options.transparent_modules = transparent;
                let same = compared(&library.registry, options.clone(), false, text, None);
                match same {
                    Ok(Road::New) => {}
                    Ok(_) if warnings != "-a" => {}
                    Ok(_) => wrong.push(format!("{text}\n--- by the old road, {:?}", kept())),
                    Err(difference) => wrong.push(difference),
                }
                if warnings != "-a" {
                    continue;
                }
                let expected: BTreeSet<&str> = match transparent {
                    true => units.iter().copied().collect(),
                    false => without.iter().copied().collect(),
                };
                for checker in [CheckerChoice::Old, CheckerChoice::New] {
                    options.checker = checker;
                    let done = compile_source_in_process(
                        text,
                        "Case.res",
                        "Case",
                        &options,
                        &library.registry,
                        false,
                        None,
                    );
                    done.expect("it compiles");
                    let loaded = read().0;
                    let mut loaded: BTreeSet<_> = loaded.iter().map(String::as_str).collect();
                    loaded.remove("Pervasives");
                    if loaded != expected {
                        wrong.push(format!(
                            "{text}\n--- {checker:?}, transparent: {transparent}, loads {loaded:?}, not {expected:?}"
                        ));
                    }
                }
            }
        }
    }
    none_differs(&wrong);
}

/// A type below an alias of an alias in a module of the unit is named by the path it is read
/// at, as in OCaml (`prefix_idents`, compiler/ml/env.ml:1506-1555), and not by what the alias
/// stands for (`Low.M2.q`).
#[test]
fn a_type_below_an_alias_of_an_alias_in_a_module_is_named_as_it_is_read() {
    let library = Library::new(&[(
        "Low",
        "module M2 = {type q = int\nlet z: q = 7}\nmodule A1 = M2\nmodule M0 = {module A0 = A1}\nmodule A2 = M0.A0",
    )]);
    let text = "module M1 = {module A1 = Low.A2\nmodule A4 = A1}\nlet x = try {let a: M1.A4.q = 7\n(a: int)} catch { | _ => M1.A4.z }";
    let of = |checker| {
        let options = options(checker, &[], "-a");
        let (outcome, _) = outcome(&library.registry, &options, false, text).expect("it compiles");
        outcome
    };
    let old = of(CheckerChoice::Old);
    let _ = compiled();
    let new = of(CheckerChoice::New);
    assert!(compiled(), "by the new road");
    assert_eq!(old.javascript, new.javascript);
    assert_eq!(old.signature, new.signature);
    let named = new.signature.lines().any(|line| line == "  let x: M1.A4.q");
    assert!(named, "{}", new.signature);
}

/// A fault of today's checker (CHECKER_DEPARTURES, AA-2): below `-no-alias-deps` it says of a
/// unit that is deprecated, and has only been given a name, that it is, once a member is read
/// through the name. OCaml and the new checker say nothing (compiler/ml/env.ml:1136-1140).
/// When today's is repaired this test fails: then the program belongs in
/// [`a_name_for_a_unit_reads_it_when_a_member_is_read`].
#[test]
fn a_member_of_a_deprecated_unit_behind_its_name_has_todays_fault() {
    let mut library = opened_units();
    let plain = options(CheckerChoice::Old, &["Pervasives"], "-a");
    let gone = "@@deprecated(\"gone\")\nlet v = 1";
    library.add("Gone", gone, &plain).expect("a library");
    let of = |checker| {
        let mut options = options(checker, &["Pervasives"], "+a-32-60");
        options.transparent_modules = true;
        let text = "module A = Gone\nlet x = A.v";
        let (outcome, _) = outcome(&library.registry, &options, false, text).expect("it compiles");
        outcome
    };
    let old = of(CheckerChoice::Old);
    let _ = compiled();
    let new = of(CheckerChoice::New);
    assert!(compiled(), "by the new road");
    assert!(old.warnings.contains("deprecated: module Gone"), "{old:?}");
    assert_eq!(new.warnings, "");
    assert_eq!(old.signature, new.signature);
    assert_eq!(old.javascript, new.javascript);
    assert_eq!(old.stored, new.stored);
}

/// Structures and aliases, in both kinds of module and below an open of the command line.
#[test]
fn a_module_of_the_unit_compiles_as_todays() {
    let opens: [&[&str]; 2] = [&["Pervasives"], &["Pervasives", "Low"]];
    compile_as_todays(&opened_units(), &opens, MODULES);
}

fn opened_units() -> Library {
    Library::new(&[
        ("Pervasives", OPERATORS),
        ("Primitive_promise", PROMISES),
        (
            "Low",
            "type t = A | B(int)\ntype r = {p: int}\nlet a = 1\nlet f = (~l, x) => (l, x)\nlet make = () => {p: 1}\nmodule In = {type u = D(int) | E\nlet deep = 2}",
        ),
        (
            "High",
            "let a = \"high\"\nmodule Same = Low\nmodule Inner = Low.In",
        ),
    ])
}

/// Records of other units: found directly, through one alias and two, behind an include, with
/// parameters at two types in one unit, private, with a name at run time, and in a module.
const FOREIGN_RECORDS: &[&str] = &[
    "let x: Own.r = {a: 1, c: true}\nlet y = {...x, b: \"b\"}\nlet f = (r: Own.r) => (r.a, r.b)",
    "let f = (r: One.O.r) => {...r, a: r.a}\nlet x: One.O.r = {a: 1, c: true}",
    "let f = (r: Two.P.O.r) => {...r, a: r.a}\nlet x: Two.P.O.r = {a: 1, c: true}\nlet g = ({a, ?b}: Two.P.O.r) => (a, b)",
    "module A = Own\nmodule B = A\nlet x: B.r = {a: 1, c: true}\nlet y: Own.r = {...x, a: 2}\nlet z = (x.a, y.a, x)",
    "module A = Two.P\nlet f = (r: A.O.r, s: Own.r) => (r.a, s.a, {...s, c: r.c})",
    "let x: Again.r = {a: 1, c: true}\nlet y: Own.r = x\nlet z = (x.a, y.b)",
    "let x: Again.p<int> = {v: 1, w: [2]}\nlet y = {...x, w: []}",
    "let x: Own.p<int> = {v: 1, w: [2]}\nlet y: Own.p<string> = {v: \"a\", w: []}\nlet f = (p: Own.p<'a>) => (p.v, p.w)\nlet z = (x.v, y.v, f(x), f(y))",
    "let f = (r: Own.hidden) => (r.h, r)\nlet g = ({h}: Own.hidden) => h",
    "let x: Own.named = {n: 1, m: 2}\nlet f = (r: Own.named) => {\n  r.m = r.n\n  switch r { | {n: 1, m} => m | {n} => n }\n}",
    "let x: Own.In.r = {a: \"deep\"}\nlet y: Own.r = {a: 1, c: false}\nlet z = (x.a, y.a)",
    "type r = {a: int}\nlet x: r = {a: 1}\nlet y: Own.In.r = {a: \"deep\"}\nlet z = (x.a, y.a)",
    // In a module closed by a signature, and in the result of a functor.
    "let x: Made.C.r = {c: 1, d: 2}\nlet y: Made.K.r = {f: 1}\nlet z = ({...x, d: 3}, {...y, g: 2}, x.c, y.f)",
];

#[test]
fn a_record_of_another_unit_compiles_as_todays() {
    let library = Library::new(&[
        ("Pervasives", OPERATORS),
        (
            "Own",
            "type r = {a: int, b?: string, c: bool}\ntype p<'a> = {v: 'a, w: array<'a>}\ntype hidden = private {h: int}\ntype named = {@as(\"N\") n: int, mutable m: int}\nmodule In = {type r = {a: string}}",
        ),
        ("One", "module O = Own"),
        ("Two", "module P = One"),
        ("Again", "include Own"),
        (
            "Made",
            "module F = (X: {type t}) => {type r = {f: X.t, g?: int}}\nmodule K = F({type t = int})\nmodule C: {type r = {c: int, d: int}} = {type r = {c: int, d: int}\nlet hidden = 1}",
        ),
    ]);
    compile_as_todays(&library, &[&["Pervasives"]], FOREIGN_RECORDS);
}

/// A record in a module of the unit itself, also behind an alias of the unit, has an
/// identifier for its path (`Types::path`) and its labels described by the unit: beside a
/// record of its name at the top and in another unit. The text, and the road it takes. With
/// an interface: `an_implementation_and_its_interface_compile_as_todays`.
#[test]
fn a_record_in_a_module_of_the_unit_compiles_as_todays() {
    let library = opened_units();
    let mut wrong = Vec::new();
    for (text, road) in [
        (
            "module M = {type r = {a: int, b?: string}\nlet x = {a: 1}}\nlet y: M.r = {a: 1, b: \"b\"}\nlet f = (r: M.r) => {...r, a: M.x.a}",
            Road::New,
        ),
        (
            "module M = {module N = {type r = {mutable a: int}}\nlet f = (r: N.r) => r.a}\nlet x: M.N.r = {a: 1}\nlet y = {\n  x.a = 2\n  M.f(x)\n}",
            Road::New,
        ),
        (
            "module M = {type r = {a: int}\nmodule N = {type r = {n: int}}}\nmodule A = M\nmodule B = A.N\nlet x: A.r = {a: 1}\nlet y: B.r = {n: 1}\nlet z = (x.a, y.n)",
            Road::New,
        ),
        (
            "type r = {t: int}\nmodule M = {type r = {p: string}\nmodule L = Low}\nlet x: r = {t: 1}\nlet y: M.r = {p: \"a\"}\nlet z: Low.r = {p: 1}\nlet w: M.L.r = {...z, p: 2}\nlet v = (x.t, y.p, z.p, w.p)",
            Road::New,
        ),
        // Without a form or declined.
        (
            "module M: {type r = {a: int}} = {type r = {a: int}\nlet hidden = 1}\nlet x: M.r = {a: 1}",
            Road::Old,
        ),
        (
            "module F = (X: {type t}) => {type r = {f: X.t}}\nmodule K = F({type t = int})\nlet x: K.r = {f: 1}\nlet y = x.f",
            Road::Old,
        ),
    ] {
        let options = options(CheckerChoice::Old, &["Pervasives"], "-a");
        match compared(&library.registry, options, false, text, None) {
            Ok(taken) if taken == road => {}
            Ok(_) => wrong.push(format!("{text}\n--- by the other road")),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    // With an interface that shows the module, which has no form yet, the implementation has one.
    let texts = [
        "module M: {type r = {a: int, b?: int}\nlet x: r}\nlet y: M.r",
        "module M = {type r = {a: int, b?: int}\nlet x = {a: 1}}\nlet y = {...M.x, b: 2}",
        "let z = {...Case.y, a: Case.M.x.a}",
    ];
    let [old, new] = [CheckerChoice::Old, CheckerChoice::New]
        .map(|checker| interfaced([checker; 2], ModuleFormat::EsModule, "-a", texts));
    assert!(old.0.is_ok() && old.0 == new.0, "{old:#?}\n{new:#?}");
    assert!(new.1);
}

/// The labels of a record of another unit are described once for all units: one that is not
/// used costs a unit nothing but the depth of a search.
#[test]
fn the_labels_of_another_unit_are_not_described_again() {
    let new = options(CheckerChoice::New, &[], "-a");
    let [small, large] = [1_000, 10_000].map(|labels| {
        let fields: String = (0..labels).map(|at| format!("a{at}?: int, ")).collect();
        let library = Library::new(&[("Wide", &format!("type t = {{{fields}}}"))]);
        let text = "let f = (r: Wide.t) => r.a7\nlet x: Wide.t = {a1: 2}";
        [(); 2].map(|()| {
            steps::scope(|| {
                let registry = &library.registry;
                compile_source_in_process(text, "Case.res", "Case", &new, registry, false, None)
                    .unwrap();
                assert!(compiled());
            })
        })
    });
    println!("{small:?} {large:?}");
    // The first unit of a worker reads the other one. After it a name is searched for in the
    // labels, in at most 4 steps more a time.
    assert!(large[1] <= small[1] + 8 * 4, "{small:?} {large:?}");
}

/// The JavaScript with its map, what the unit reads, and what it publishes, also when the
/// unit starts with an open of the command line.
#[test]
fn an_open_compiles_as_todays() {
    let opens: [&[&str]; 3] = [
        &["Pervasives"],
        &["Pervasives", "High"],
        &["Pervasives", "Low"],
    ];
    compile_as_todays(&opened_units(), &opens, OPENS);
}

#[test]
fn an_open_of_an_interface_is_as_todays() {
    let library = opened_units();
    let mut wrong = Vec::new();
    for text in [
        "open Low\nlet x: t",
        "open Low\nopen In\nlet x: u => t\ntype a = A(r)",
        "open High\nopen Same\nlet x: t\nopen! Inner\nlet y: u",
        "open High.Inner\nexternal x: u => int = \"x\"",
        "open Low\ntype t = int\nlet x: t",
    ] {
        let options = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, options, true, text, None) {
            Ok(Road::New) => {}
            Ok(_) => wrong.push(format!("{text}\n--- by the old road")),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
}

const DICTS: &[&str] = &[
    "let x: dict<int> = dict{}\nlet y = dict{\"a\": 1, \"b-c\": 2}\nlet z = (x, y)",
    // A spread first, last, alone and twice, and a key twice.
    "let f = (x, y) => dict{\"a\": y, ...x, \"\u{c3}\u{a9}\": y, ...x}",
    "let f = x => dict{...x}\nlet g = (x, y) => dict{...x, ...y, \"a\": 1, \"a\": 2}",
    "let f = (g, h, x) => dict{\"a\": g(x), ...h(2), \"b\": g(x + 1)}\nlet k = (h, x) => dict{\"a\": dict{\"c\": x}, ...h(2), \"b\": dict{}}",
    "let f = x => {\n  let d = @a dict{\"a\": (x, 1), \"b\": (x, 2)}\n  dict{...d, \"__proto__\": (x, 3)}\n}",
    "let f = d => switch d { | dict{\"a\": x} => dict{\"b\": x, ...d} | d => d }",
    "type t = {d: dict<string>}\nlet x = {d: dict{\"a\": \"b\"}}\nlet f = c => c ? dict{\"a\": 1} : dict{}",
];

/// Entries and spreads of a dict, in the order they are evaluated.
#[test]
fn a_dict_compiles_as_todays() {
    let library = Library::new(&[("Pervasives", OPERATORS)]);
    compile_as_todays(&library, &[&["Pervasives"]], DICTS);
}

const LOOPS: &[&str] = &[
    "let f = (c, g) => while c() { g() }",
    "let f = (c, g) => while true { if c() { break } else if g() { continue } else { g()->ignore } }",
    "let f = g => for i in 0 to 3 { g(i) }\nlet h = g => for i in 3 downto 0 { g(i) }",
    "let f = (g, a, b) => for _ in a(1) downto b(2) { for _ in 0 to 1 { for _ in 1 to 2 { g() } } }",
    // The variable is taken by a closure, hidden in the body, and used after.
    "let f = (g, n) => for i in 0 to n { g(() => i) }",
    "let f = (g, n) => for i in 0 to n { let i = (i, n); for j in 0 to 1 { g((i, j)) } }",
    "let f = (g, i) => for i in i to i + 1 { g(i) }",
    "let f = (g, xs: array<int>) => for x of xs { if x > 1 { continue } else { g(x) } }",
    "let f = (g, xs: iterable<string>) => for _ of xs { for x of xs { if g(x) { break } } }",
    "let f = (g, xs) => for x of g(xs) { for y of x { while y { break } } }",
    "let _for = 1\nlet f = g => for _ in 0 to _for { g(_for) }",
    "let _for_of = [1]\nlet f = g => for _ of _for_of { g(_for_of) }",
    "let f = (c, g) => c ? @a while c { g(1) } : for i in 0 to 1 { switch i { | 0 => break | _ => g(i) } }",
];

/// Every loop, with a name and without one, and the jumps, below each other. Those in
/// an `async` function are in [`ASYNC`].
#[test]
fn a_loop_compiles_as_todays() {
    let runtime = format!("{OPERATORS}\nexternal ignore: 'a => unit = \"%ignore\"");
    let library = Library::new(&[("Pervasives", &runtime)]);
    compile_as_todays(&library, &[&["Pervasives"]], LOOPS);
}

const TRIES: &[&str] = &[
    "let f = g => try g() catch { | _ => 1 }",
    "let h = g => try g() catch { | e => (e, 1) }",
    "let f = (g, h, p, q) => try g(1) catch { | e if p(e) => 2 | _ if q(g(3)) => 4 | e => h(e) }",
    "let f = g => try g() catch { | _ => 1 } finally { g()->ignore }",
    "let f = (g, h, k) => try g() catch { | e => h(e) } finally { k(g()) }",
    "let f = (g, h) => try g() finally { h() }",
    "let f = (g, h) => try { try g() catch { | e => h(e) } } catch { | _ => 2 }",
    "let f = (g, h) => try g() catch { | e => try h(e) catch { | _ => 1 } }",
    "let f = (g, x) => { let y = try g(x) catch { | _ => x }\n(y, x) }",
    "let f = (c, g) => while c() { try { if g() { break } } catch { | _ => continue } }",
    "let f = (c, g) => c ? @a try g() catch { | _ => 1 } : 2",
];

/// A `try` whose handlers name no exception: guards, `finally`, and one in another.
#[test]
fn a_try_compiles_as_todays() {
    let runtime = format!("{OPERATORS}\nexternal ignore: 'a => unit = \"%ignore\"");
    let library = Library::new(&[
        ("Pervasives", &runtime),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
    ]);
    compile_as_todays(&library, &[&["Pervasives"]], TRIES);
}

/// Exceptions declared, rebound, built and matched, in a `try` and in a `switch`.
const EXCEPTIONS: &[&str] = &[
    "let x = Not_found\nlet y = Failure(\"a\")\nlet z = [x, y, End_of_file, Invalid_argument(\"b\")]",
    "exception E(int)\nlet x = E(1)\nlet f = e => switch e { | E(n) if n > 1 => n | E(1 | 2) => 3 | E(n) => n | _ => 0 }",
    "exception E(int, string)\nexception P((int, string))\nexception N\nlet f = e => switch e { | E(n, _) | P((n, _)) => n | P(p) => {\n  let (n, _) = p\n  n\n} | N => 1 | Failure(_) => 2 | _ => 0 }\nlet x = (E(1, \"a\"), P((1, \"a\")), P(1, \"b\"), N)",
    "exception E(int)\nexception F = E\nexception G = Not_found\nexception H = F\nlet f = (a, b) => switch a { | F(n) | H(n) => n | G => 1 | _ => b }\nlet x = [F(1), G, H(2)]",
    "exception Failure(int)\nlet x = Failure(1)\nlet f = e => switch e { | Failure(n) => n | _ => 0 }",
    "let f = x => {\n  exception E(int)\n  x(E(1))\n}\nlet g = x => {\n  exception E(string)\n  exception F = E\n  exception E(int)\n  try x(E(1), F(\"a\")) catch { | E(n) => n | F(_) => 2 | _ => 0 }\n}",
    "let f = g => try g() catch { | _ => 1 }\nlet h = g => try g() catch { | e => (e, 1) }",
    "let f = (g, p) => try g() catch { | Not_found => 1 | Failure(s) if p(s) => 2 | Failure(\"x\" | \"y\") => 4 | _ => 3 }",
    "let f = g => try g() catch { | Not_found => 1 } finally { ignore(g()) }",
    "let f = (g, h) => (try g() catch { | Not_found => h() } finally { h()->ignore }, 1)",
    "let f = g => try { try g() catch { | Not_found => 1 } } catch { | Failure(_) => 2 }",
    "let f = (g, c) => while c() { try { if g() { break } } catch { | Not_found => continue | _ => () } }",
    "let f = g => switch g() { | exception _ => 1 | n => n }",
    "let f = g => switch g() { | n => (n, None) | exception e => (0, Some(e)) }",
    "let f = g => switch g() { | exception _ => 1 | true => 2 | false => 3 }",
    "let f = (g, p) => switch g() { | exception Not_found => 1 | n if p(n) => n | exception Failure(s) if p(2) => p(3) ? 1 : 0 | _ => 5 | exception (End_of_file | Division_by_zero) => 6 }",
    "let f = g => switch g() { | (a, b) => a + b | exception Invalid_argument(_) => 0 }",
    "exception A\nlet f = g => {\n  let r = switch g() { | exception A => None | x => Some(x) }\n  switch r { | Some(x) => x | None => 1 }\n}",
    // Those of another unit: by its path, through an alias and from an open.
    "let x = Far.E\nlet f = g => try g() catch { | Far.E => 1 | Far.M.P(n, _) => n | Near.F(_) => 2 }",
    "exception F = Far.E\nexception G = Near.P\nlet x = [F, G(1, Far.t), Near.P(2, Far.t), Far.M.P(3, Far.t)]\nlet f = e => switch e { | F => 1 | G(n, _) => n | _ => 0 }",
    "let f = g => switch g() { | exception Far.M.F(s) => s | exception (Near.F(s) | Failure(s)) => s | s => s }",
    // One of another unit through an alias of this one is another case than by its own path.
    "module L = Far\nmodule K = L.M\nlet f = e => switch e { | K.F(s) => (s, 1) | L.M.F(s) => (s, 2) | Far.M.F(s) => (s, 3) | L.E => (\"\", 4) | Far.E => (\"\", 5) | _ => (\"\", 6) }\nlet x = [K.F(\"\"), L.E, Far.M.F(\"\")]",
    "module P = {let z = 1\nmodule L = Far\nmodule K = L.M}\nmodule O = P.L\nexception G = P.K.P\nlet f = e => switch e { | P.K.P(n, _) => n | O.M.P(n, _) => n + 1 | Far.M.P(n, _) => n + 2 | O.E => 3 | P.L.E => 4 | _ => 0 }",
    // One that is made before its module has ended and named after.
    "module M = {let z = 1\nexception E(int)\nlet a = E(1)\nlet f = e => switch e { | E(n) => n | _ => 0 }}\nlet b = M.E(2)\nlet f = e => switch e { | M.E(n) => n + M.f(e) | _ => 0 }",
];

#[test]
fn an_exception_compiles_as_todays() {
    let library = Library::new(&[
        (
            "Pervasives",
            &format!("{OPERATORS}\nexternal ignore: 'a => unit = \"%ignore\""),
        ),
        (
            "Far",
            "type t = T\nlet t = T\nexternal none: int = \"%none\"\nexception E\nmodule M = {\n  let x = 1\n  exception P(int, t)\n  exception F(string)\n}",
        ),
        ("Near", "module M = Far.M\ninclude Far.M"),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
    ]);
    compile_as_todays(&library, &[&["Pervasives"]], EXCEPTIONS);
}

/// Inline records of constructors and of exceptions: declared, built, matched, read, set,
/// updated and with a `...rest`; in a module, through an alias, rebound, local, and of
/// another unit.
const INLINE_RECORDS: &[&str] = &[
    "type t = A({x: int, mutable y?: string}) | B\nlet a = A({x: 1})\nlet f = v => switch v { | A({x, ?y}) => (x, y) | B => (0, None) }",
    "type t<'a> = A({x: 'a, y: int}) | B({z: 'a})\nlet f = v => switch v { | A(r) => (r.x, r.y) | B(r) => (r.z, 0) }\nlet g = v => switch v { | A(r) => A({...r, y: 2}) | B(_) => v }",
    "type t = A({mutable x: int})\nlet f = v => switch v { | A(r) => r.x = 2 }",
    "exception E({x: int, mutable y?: string})\nlet a = E({x: 1})\nlet f = e => switch e { | E({x: 1}) => 1 | E(r) => r.x | _ => 0 }\nlet g = e => switch e { | E(r) => r.y = Some(\"a\") | _ => () }\nlet h = e => switch e { | E(r) => E({...r, x: 2}) | _ => e }",
    "exception E({@as(\"k\") x: int, y: int})\nlet a = E({x: 1, y: 2})\nlet f = g => try g() catch { | E({x, y: 2}) => x | E({y}) => y }",
    "exception E({x: int})\nexception F = E\nlet a = [E({x: 1}), F({x: 2})]\nlet f = e => switch e { | F({x}) => x | E(r) => r.x | _ => 0 }",
    "let f = h => {\n  exception E({x: int, y: string})\n  try h(E({x: 1, y: \"\"})) catch { | E(r) => r.x }\n}",
    "module M = {exception E({x: int})\nlet a = E({x: 1})\nlet f = e => switch e { | E(r) => r.x | _ => 0 }}\nmodule A = M\nlet b = (M.E({x: 2}), A.E({x: 3}))\nlet f = e => switch e { | M.E(r) => r.x | A.E({x}) => x | _ => 0 }",
    "module M = {type t = A({x: int}) | B\nlet a = A({x: 1})}\nmodule A = M\nlet b = (M.A({x: 2}), A.A({x: 3}))\nlet f = e => switch e { | A.A(r) => r.x | M.B => 0 }",
    "let a = [Rec.E({x: 1, y: \"\"}), Rec.M.P({x: 1})]\nexception F = Rec.E\nlet f = e => switch e { | Rec.E(r) => r.x | Rec.M.P({x}) => x | F({y: \"a\"}) => 1 | _ => 0 }",
    "module L = Rec\nmodule K = L.M\nlet f = e => switch e { | K.P(r) => r.x | L.E({x}) => x | Rec.E(r) => r.x | _ => 0 }\nlet a = K.P({x: 1})",
    "let a = Rec.A({x: 1, y: 2})\nlet f = v => switch v { | Rec.A({x: 1}) => 1 | Rec.A(r) => r.y | Rec.B => 0 }\nmodule L = Rec\nlet g = v => switch v { | L.A(r) => L.A({...r, x: 1}) | L.B => v }",
];

#[test]
fn an_inline_record_compiles_as_todays() {
    let library = Library::new(&[
        ("Pervasives", OPERATORS),
        (
            "Rec",
            "exception E({x: int, y: string})\nmodule M = {exception P({@as(\"k\") x: int})}\ntype t = A({x: int, y: int}) | B",
        ),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
    ]);
    compile_as_todays(&library, &[&["Pervasives"]], INLINE_RECORDS);
}

/// An exception that an interface declares.
#[test]
fn an_exception_of_an_interface_compiles_as_todays() {
    let library = Library::new(&[]);
    let mut wrong = Vec::new();
    for text in [
        "exception E",
        "type t = A\nexception E(t, int)\nlet x: exn\nexception F(string)",
        "type t = A({x: int})\nexception E({x: t, @as(\"k\") mutable y?: int})",
    ] {
        let options = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, options, true, text, None) {
            Ok(Road::New | Road::Unlinked) => {}
            Ok(Road::Old) => wrong.push(format!("{text}\n--- by the old road")),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
}

/// Programs of the forms of control below each other, all well typed: an `int` or a `unit`
/// at every place.
pub(super) struct Control {
    /// With sequences, opens of `Op`, written types and annotations of GenType among them.
    meeting: bool,
    rng: decl_oracle::Rng,
    /// The names in scope of type `int`, and how many were made.
    ints: Vec<String>,
    made: usize,
    looping: bool,
}

impl Control {
    fn pick(&mut self, texts: &[&'static str]) -> &'static str {
        texts[self.rng.below(texts.len() as u64) as usize]
    }

    fn name(&mut self) -> String {
        self.made += 1;
        // One in three has the name of one before it.
        match self.rng.below(3) {
            0 if !self.ints.is_empty() => self.used(),
            _ => format!("x{}", self.made),
        }
    }

    fn used(&mut self) -> String {
        let at = self.rng.below(self.ints.len() as u64) as usize;
        self.ints[at].clone()
    }

    /// `below` with `name` in scope.
    fn under(&mut self, name: &str, below: impl FnOnce(&mut Self) -> String) -> String {
        self.ints.push(name.to_string());
        let text = below(self);
        self.ints.pop();
        text
    }

    /// The text of an exception with an argument that `name` is.
    fn raised(&mut self, argument: &str) -> String {
        let head = self.pick(&["E", "F", "G", "Far.M.F", "Near.F", "Far.H"]);
        format!("{head}({argument})")
    }

    /// Handlers, or cases of exceptions, each after `before`.
    fn handlers(&mut self, depth: u32, before: &str) -> String {
        let mut out = String::new();
        for _ in 0..1 + self.rng.below(3) {
            let name = self.name();
            let (pattern, body) = match self.rng.below(4) {
                0 => {
                    let head = self.pick(&[
                        "Not_found",
                        "Far.E",
                        "N",
                        "Failure(\"a\")",
                        "End_of_file | N",
                    ]);
                    (format!("({head})"), self.int(depth))
                }
                1 => ("Failure(_)".to_string(), self.int(depth)),
                _ => {
                    let pattern = self.raised(&name);
                    let guard = match self.rng.below(3) {
                        0 => format!(" if {name} > {}", self.rng.below(5)),
                        _ => String::new(),
                    };
                    let body = self.under(&name, |of| of.int(depth));
                    (format!("{pattern}{guard}"), body)
                }
            };
            out.push_str(&format!("| {before}{pattern} => {body} "));
        }
        if self.rng.below(2) == 0 {
            out.push_str(&format!("| {before}_ => {} ", self.int(depth)));
        }
        out
    }

    fn int(&mut self, depth: u32) -> String {
        let choice = self.rng.below(match (depth, self.meeting) {
            (0, _) => 3,
            (_, false) => 20,
            (_, true) => 28,
        });
        let choice = if !self.meeting && choice >= 12 {
            choice + 8
        } else {
            choice
        };
        let below = depth.saturating_sub(1);
        match choice {
            12 | 13 => format!("{{ show(0); {}; {} }}", self.step(below), self.int(below)),
            14 | 15 => {
                let (open, body) = (self.open(), self.under("op", |of| of.int(below)));
                // `((` starts the parameters of a function.
                format!("{{ {open}\n({{{body}}}: num) }}")
            }
            16 => format!("({{{}}}: Op.num)", self.int(below)),
            18 | 19 => {
                let (value, name) = (self.int(below), self.name());
                let (given, result) = (
                    self.pick(&["", ": Op.num", ": Op.In.num"]),
                    self.pick(&["", ": Op.num", ": Op.In.num"]),
                );
                // A jump does not leave a function.
                let looping = std::mem::replace(&mut self.looping, false);
                let body = self.under(&name, |of| of.int(below));
                self.looping = looping;
                match choice {
                    18 => format!("(({name}{given}){result} => {{ {body} }})({value})"),
                    _ => format!(
                        "{{ let fn = (~{name}{given}={{ {value} }}, ()){result} => {{ {body} }}; fn() }}"
                    ),
                }
            }
            17 => {
                let (value, name) = (self.int(below), self.name());
                let body = self.under(&name, |of| of.int(below));
                format!("{{ let {name}: Op.num = {value}; {body} }}")
            }
            20 => format!(
                "len(`a${{str({})}}b${{str({})}}`)",
                self.int(below),
                self.int(below)
            ),
            21 => format!("len(`${{{{ let s = str({}); s }}}}`)", self.int(below)),
            // No backslash: in the default of a parameter the parser refuses a template with
            // one, as OCaml's does.
            22 => format!("count`a${{{}}}b${{{}}}`", self.int(below), self.int(below)),
            23 => format!(
                "sum([{}, ...[{}], ...many({}), 1])",
                self.int(below),
                self.int(below),
                self.int(below)
            ),
            24 => format!("sum([...many({}), {}])", self.int(below), self.int(below)),
            25 => format!(
                "first(list{{{}, ...list{{{}, 2}}, {}}})",
                self.int(below),
                self.int(below),
                self.int(below)
            ),
            26 => {
                let value = self.int(below);
                format!(
                    "{{ let made: int => int = %raw(\"x => x\")\n made({value}) + (%raw(`1`): int) }}"
                )
            }
            27 => {
                let (value, name) = (self.int(below), self.name());
                let body = self.under(&name, |of| of.int(below));
                format!(
                    "{{ let _ = assert({value} > 0); switch Some({value}) {{ | Some({name}) => {body} | None => assert(false) }} }}"
                )
            }
            0 => format!("{}", self.rng.below(9)),
            1 | 2 if !self.ints.is_empty() => self.used(),
            1 | 2 => "1".to_string(),
            3 => format!("({} + {})", self.int(below), self.int(below)),
            4 => format!(
                "({} > {} ? {} : {})",
                self.int(below),
                self.int(below),
                self.int(below),
                self.int(below)
            ),
            5 => {
                let argument = self.int(below);
                format!("raise({})", self.raised(&argument))
            }
            6 | 7 => {
                // A jump does not leave a `finally`.
                let (body, handlers) = (self.int(below), self.handlers(below, ""));
                let looping = std::mem::replace(&mut self.looping, false);
                let end = match self.rng.below(3) {
                    0 => format!(" finally {{ {} }}", self.unit(below)),
                    _ => String::new(),
                };
                self.looping = looping;
                format!("(try {body} catch {{ {handlers}}}{end})")
            }
            8 | 9 => {
                let (matched, name) = (self.int(below), self.name());
                let value = self.under(&name, |of| of.int(below));
                let handlers = self.handlers(below, "exception ");
                match self.rng.below(2) {
                    0 => format!("(switch {matched} {{ {handlers}| {name} => {value} }})"),
                    _ => format!("(switch {matched} {{ | 1 => 2 {handlers}| {name} => {value} }})"),
                }
            }
            10 => {
                let kind = self.pick(&["E(int)", "F = E", "G = Far.M.F", "E(int)"]);
                format!("{{ exception {kind}\n{} }}", self.int(below))
            }
            _ => {
                let name = self.name();
                let (one, other) = (self.int(below), self.int(below));
                let spread = self.pick(&["", "...d, ", "...dict{\"b\": 1}, "]);
                let found = self.under(&name, |of| of.int(below));
                format!(
                    "(switch dict{{{spread}\"a\": {one}, \"c\": {other}}} {{ | dict{{\"a\": {name}}} => {found} | _ => 0 }})"
                )
            }
        }
    }

    /// Every module opened has `num`, `op`, and an exception that hides one of the unit.
    fn open(&mut self) -> &'static str {
        self.pick(&["open Op", "open! Op.In", "open Op\nopen In", "open Same"])
    }

    /// A [`Control::unit`] with another expression after it. The parser refuses `break;`
    /// and `continue;` in a block that is itself an expression, so they have braces.
    fn step(&mut self, depth: u32) -> String {
        let unit = self.unit(depth);
        match unit.as_str() {
            "break" | "continue" => format!("{{ {unit} }}"),
            _ => unit,
        }
    }

    fn unit(&mut self, depth: u32) -> String {
        let choice = self.rng.below(match (depth, self.meeting) {
            (0, _) => 2,
            (_, false) => 10,
            (_, true) => 14,
        });
        let choice = if !self.meeting && choice >= 8 {
            choice + 4
        } else {
            choice
        };
        let below = depth.saturating_sub(1);
        match choice {
            8 | 9 => format!("{{ show(0); {}; {} }}", self.step(below), self.unit(below)),
            10 | 11 => {
                let (open, body) = (self.open(), self.under("op", |of| of.unit(below)));
                format!("{{ {open}\n{body} }}")
            }
            12 | 13 => format!("assert({} > 1)", self.int(below)),
            0 if self.looping => self.pick(&["break", "continue"]).to_string(),
            0 | 1 => format!("show({})", self.int(below)),
            2 => format!("if {} > 1 {{ {} }}", self.int(below), self.unit(below)),
            3 => {
                let handlers =
                    self.pick(&["| _ => ()", "| Not_found => ()", "| E(_) => () | N => ()"]);
                format!("try {{ {} }} catch {{ {handlers} }}", self.unit(below))
            }
            _ => {
                let name = self.name();
                let first = self.int(below);
                let looping = std::mem::replace(&mut self.looping, true);
                let body = match choice {
                    // A `while` binds nothing.
                    4 => self.unit(below),
                    _ => self.under(&name, |of| of.unit(below)),
                };
                self.looping = looping;
                match choice {
                    4 => format!("while {first} > 1 {{ {body} }}"),
                    5 => format!("for {name} in {first} to 3 {{ {body} }}"),
                    6 => format!("for {name} in 3 downto {first} {{ {body} }}"),
                    _ => format!("for {name} of [{first}, 2] {{ {body} }}"),
                }
            }
        }
    }

    pub(super) fn program(seed: u64, meeting: bool) -> String {
        let mut of = Control {
            meeting,
            rng: decl_oracle::Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
            ints: Vec::new(),
            made: 0,
            looping: false,
        };
        let mut out = "exception E(int)\nexception F = E\nexception G(int)\nexception N\nlet d = dict{\"a\": 1}\n".to_string();
        for at in 0..1 + of.rng.below(3) {
            let depth = 2 + of.rng.below(3) as u32;
            let name = format!("p{at}");
            if meeting {
                if of.rng.below(3) == 0 {
                    out.push_str(&format!("{}\n", of.open()));
                    of.ints.push("op".to_string());
                }
                out.push_str(of.pick(&["", "@genType "]));
            }
            let body = match of.rng.below(2) {
                0 => of.under(&name, |of| of.int(depth)),
                _ => of.under(&name, |of| of.unit(depth)),
            };
            out.push_str(&format!("let f{at} = {name} => {{ {body} }}\n"));
        }
        out
    }
}

/// What the programs of [`Control`] use.
pub(super) fn control_library() -> Library {
    let runtime = format!(
        "{OPERATORS}\nexternal raise: exn => 'a = \"%raise\"\n@val external show: int => unit = \"show\"\n@val external len: string => int = \"len\"\n@val external str: int => string = \"String\"\n@val external sum: array<int> => int = \"sum\"\n@val external many: int => array<int> = \"many\"\n@val external first: list<int> => int = \"first\"\n@module(\"m\") external count: taggedTemplate<int, int> = \"count\""
    );
    Library::new(&[
        ("Pervasives", &runtime),
        (
            "Far",
            "exception E\nexception H(int)\nmodule M = {\n  let x = 1\n  exception F(int)\n}",
        ),
        ("Near", "include Far.M"),
        ("Primitive_array", "let spread = (a: array<array<'a>>) => a"),
        ("Primitive_list", "let spread = (a: array<list<'a>>) => a"),
        (
            "Primitive_exceptions",
            "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
        ),
    ])
}

/// Every form is met by the new road with every other below it.
#[test]
fn generated_forms_of_control_compile_as_todays() {
    let library = control_library();
    let (mut taken, mut wrong) = (Vec::new(), Vec::new());
    for seed in 0..3_000 {
        let text = Control::program(seed, false);
        let options = options(CheckerChoice::Old, &["Pervasives"], "-a");
        match both(&library.registry, options, false, &text) {
            Ok(same) if same.road == Road::New => taken.push(text),
            Ok(same) => wrong.push(format!("{text}\n--- old road: {:?}", same.answer)),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    for form in [
        "while ",
        " to ",
        " downto ",
        " of [",
        "break",
        "continue",
        "try ",
        "finally",
        "| exception ",
        "{ exception ",
        "dict{",
        "Far.H",
        "Near.F",
        "raise(",
        "len(`",
        "count`",
        "sum([",
        "first(list{",
        "%raw(",
        "assert(",
    ] {
        let with = taken.iter().filter(|text| text.contains(form)).count();
        println!("{form}: {with}");
        assert!(with >= 100, "{form}: {with}");
    }
}

/// Templates and tagged ones. The last three have a letter of two bytes, which the source
/// has as two characters, an escape that means nothing, which only a tag may have, and
/// attributes.
const TEMPLATES: &[&str] = &[
    "let a = ``\nlet b = `x`\nlet c = `a b`",
    "let f = (x, y) => `a${x}b${y}`\nlet g = (x, y) => `${x}${y}`\nlet h = x => `${x}`",
    "let g = x => `${`${x}`}`\nlet h = g(`1`)\nlet i = `a${`b`}c${\"d\"}`",
    "let f = (g, x) => `${g(x)}${switch x { | Some(y) => y | None => `none` }}${if g(None) > \"\" { \"1\" } else { `2` }}`",
    "type r = {s: string}\nlet f = (r, n) => {s: `${r.s}, ${(n: string)}`}\nlet g = r => (`${r.s}`, [`a`, r.s])",
    "let f = x => switch x { | `a` => 1 | \"b\" => 2 | _ => 3 }",
    "let f = (~x=`d`, y) => `${x}:${y}`\nlet g = f(~x=\"a\", _)\nlet h = f(\"b\")",
    "@module(\"m\") external tag: taggedTemplate<int, string> = \"tag\"\nlet f = x => tag`a${x}b${1}`\nlet g = tag``",
    "let f = (tag: taggedTemplate<'a, 'b>, x) => (tag`${x}`, tag``)\nlet g = (p, x) => { let t: taggedTemplate<string, int> = p(x); t`${x}${`in ${x}`}` }",
    "let c = `\u{c3}\u{a9}\\n\\u{1F600} \\\\ \"q\" 'r' \\` \\${`\nlet f = x => `\n  \u{c3}\u{a9}${x}\n\t`",
    "@module(\"m\") external tag: taggedTemplate<int, string> = \"tag\"\nlet f = x => tag`\\u${x}\\x`",
    "@module(\"m\") external tag: taggedTemplate<int, string> = \"tag\"\nlet f = x => tag`a\\n${x}\\t\\u{41}\\`\\${`",
    "let f = (g, x) => (@a `a${x}`, @b g`${@c x}`)",
];

#[test]
fn a_template_compiles_as_todays() {
    let library = Library::new(&[("Pervasives", OPERATORS)]);
    compile_as_todays(&library, &[&["Pervasives"]], TEMPLATES);
}

/// Arrays and lists with spreads.
const SPREADS: &[&str] = &[
    "let f = x => [1, ...x]\nlet g = (x, y) => [...x, 1, 2, ...y, ...x, 3]\nlet h = x => [...x]",
    "let f = (x, y) => [...[...x, 1], ...[y]]\nlet g = (x, y) => [...[], ...x, ...[y]]",
    "let f = x => list{...x, 1}\nlet g = (x, y) => list{1, ...x, 2, 3, ...y, ...x}",
    "let f = (x, y) => list{...x, ...y}\nlet g = (x, y) => list{y, ...x, y, 2, y}\nlet h = x => list{1, 2, ...x}",
    "let f = (g, x) => [g(1), ...x, g(2), ...switch g(3) { | y if y > 1 => [y] | _ => [] }]",
    "let f = (g, x, y) => (@a [@b g(y), ...@c y], @d list{@e 1, ...@f x, @g 2})",
    "type t<'a> = {l: list<'a>, a: array<list<int>>}\nlet f = r => {l: list{...r.l, 1, ...r.l}, a: [list{1}, ...r.a, list{...r.l, 2}]}",
    "let f = x => switch list{...x, 1, ...x} { | list{a, ..._} => a | list{} => 0 }",
];

#[test]
fn a_literal_with_spreads_compiles_as_todays() {
    let library = Library::new(&[
        ("Pervasives", OPERATORS),
        ("Primitive_array", "let spread = (a: array<array<'a>>) => a"),
        ("Primitive_list", "let spread = (a: array<list<'a>>) => a"),
    ]);
    compile_as_todays(&library, &[&["Pervasives"]], SPREADS);
}

/// `assert`. `assert(false)` has any type.
const ASSERTS: &[&str] = &[
    "let f = x => assert(x)\nlet g = () => assert(1 > 2)\nlet h = () => assert(false)",
    "let f = c => c ? 1 : assert(false)\nlet g = x => switch x { | Some(y) => `${y}` | None => assert(false) }",
    "let f = (g, x) => { let _ = assert(g(x)); let y = @a assert(x > 1); y }",
];

#[test]
fn an_assertion_compiles_as_todays() {
    let library = Library::new(&[("Pervasives", OPERATORS)]);
    compile_as_todays(&library, &[&["Pervasives"]], ASSERTS);
}

/// The code of `%raw`: a value, functions, of a type of its own and in other forms.
const RAWS: &[&str] = &[
    "let x: int = %raw(`1 + 2`)\nlet f: (int, int) => int = %raw(`function (a, b) { return a + b }`)\nlet y = f(x, 2)",
    "let f = x => {\n  let g: string => string = %raw(\"a => a\")\n  `${g(x)}${%raw(\"'3'\")}`\n}\nlet g = () => (%raw(\"undefined\"): option<int>)",
    "let x: string = %raw(`'a'`)\nlet y: string = %raw(`'\u{c3}\u{a9}'`)",
    "let f: 'a. 'a => 'a = %raw(`x => x`)\nlet g = (f(1), f(`a`))\nlet h = %raw(`null`)",
];

#[test]
fn raw_code_compiles_as_todays() {
    let library = Library::new(&[("Pervasives", OPERATORS)]);
    compile_as_todays(&library, &[&["Pervasives"]], RAWS);
}

/// What the programs use of the runtime: the unified operators, where their rule asks for
/// them, and references.
const OPERATORS: &str = "type ref<'a> = {mutable contents: 'a}\n\
                         external \\\"+\": ('a, 'a) => 'a = \"%add\"\n\
                         external \\\"<\": ('a, 'a) => bool = \"%lessthan\"\n\
                         external \\\">\": ('a, 'a) => bool = \"%greaterthan\"";

const INTERFACES: [&str; 7] = [
    "let x: Low.t",
    "let x: int\nlet x: Low.M.u\nlet y: Mid.K.N.v<int>",
    "type t = A(Low.t)\nlet f: (~a: t, ~b: int=?) => Mid.L.t",
    "@deprecated(\"no\") let x: int\n@@doc(\"y\")",
    "type t\nlet x: t\nexternal e: t => 'a = \"%e\"",
    // A node that is shared, beside one of the same text that is not.
    "type t<'a> = {x: 'a}\nlet f: (array<Low.t> as 'b) => 'b\nlet g: array<Low.t> => array<Low.t>",
    "type t<'a> = {x: 'a, y: ('a, array<int>)}\nlet f: ((t<int> as 'b), 'b) => array<'b>",
];

#[test]
fn a_written_unit_compiles_as_todays() {
    let library = Library::new(&[
        (
            "Low",
            "type t = A\nmodule M = {\n  type u = B\n  module N = {\n    type v<'a> = C('a)\n  }\n}",
        ),
        ("Mid", "module L = Low\nmodule K = Low.M"),
    ]);
    let (mut old_road, mut unlinked, mut wrong) = (Vec::new(), 0, Vec::new());
    let both = WRITTEN
        .iter()
        .flat_map(|text| [(false, text), (true, text)]);
    let units = both.chain(INTERFACES.iter().map(|text| (true, text)));
    for (interface, text) in units {
        for opens in [&[][..], &["Low"][..]] {
            let options = options(CheckerChoice::Old, opens, "-a");
            match compared(&library.registry, options, interface, text, None) {
                Ok(Road::Old) => old_road.push((interface, *text)),
                Ok(Road::New) => {}
                Ok(Road::Unlinked) => unlinked += 1,
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
    println!("{old_road:#?}\nwith links followed: {unlinked}");
    assert!((8..=14).contains(&unlinked), "{unlinked}");
    assert!(old_road.is_empty(), "{old_road:#?}");
}

/// A type that only a constraint of another unit names is published as the component table
/// gives it: through the alias the constrained type is reached by when the alias's module
/// has it, else by its own path. The paths are those of the OCaml compiler's `.cmi`.
#[test]
fn a_type_a_constraint_names_is_published_by_the_path_of_its_type() {
    let library = Library::new(&[
        (
            "Low",
            "type base = A | B\ntype s<'ty> constraint 'ty = base",
        ),
        ("Mid", "module L = Low"),
        ("Far", "module N = Mid.L\nmodule M = Mid"),
        ("Third", "type t = X | Y"),
        (
            "Other",
            "type s<'ty> constraint 'ty = Third.t\nmodule T = Third\ntype u<'ty> constraint 'ty = T.t",
        ),
        (
            "Nest",
            "type outer = O\nmodule In = {\n  type base = A | B\n  type s<'ty> constraint 'ty = base\n  type o<'ty> constraint 'ty = outer\n}\ntype d<'ty> constraint 'ty = In.base",
        ),
        (
            "Up",
            "module O = Other\nmodule L = Nest\nmodule I = Nest.In",
        ),
    ]);
    let mut wrong = Vec::new();
    for (path, argument) in [
        ("Low.s", "Low.base"),
        ("Mid.L.s", "Mid.L.base"),
        ("Far.N.s", "Far.N.base"),
        ("Far.M.L.s", "Far.M.L.base"),
        ("Up.O.s", "Third.t"),
        ("Up.O.u", "Up.O.T.t"),
        ("Up.L.In.s", "Up.L.In.base"),
        ("Up.L.In.o", "Nest.outer"),
        ("Up.L.d", "Up.L.In.base"),
        ("Up.I.s", "Up.I.base"),
        ("Up.I.o", "Nest.outer"),
    ] {
        let text = format!("@val external f: int => {path}<'a> = \"f\"");
        for interface in [false, true] {
            let mut options = options(CheckerChoice::Old, &[], "-a");
            match compared(&library.registry, options.clone(), interface, &text, None) {
                Ok(Road::Old) => wrong.push(format!("{text}\n--- by the old road")),
                Ok(_) => {}
                Err(difference) => wrong.push(difference),
            }
            options.checker = CheckerChoice::New;
            let (outcome, _) = outcome(&library.registry, &options, interface, &text).unwrap();
            if !outcome.signature.contains(&format!("{path}<{argument}>")) {
                wrong.push(format!("{text}\n--- not {argument}\n{}", outcome.signature));
            }
        }
    }
    none_differs(&wrong);
}

/// Those of [`PROGRAMS`] that the lowering refuses: their externals have names it does not
/// know, which the reports they are made for do not read.
const REFUSED: [(&str, &str); 3] = [
    ("let a = Old.e(1)", "Unknown builtin primitive \"%a\""),
    (
        "@deprecated external own",
        "Unknown builtin primitive \"%a\"",
    ),
    (
        "let f = () => {hide.w = 1}",
        "using unrecognized primitive %b",
    ),
];

/// Three units, each compiled on its road and read by those after it: the fingerprint and
/// the JavaScript of each. What the new road published is read without a conversion.
fn chain(texts: &[(&str, &str); 3], roads: [CheckerChoice; 3]) -> Vec<(u64, String)> {
    let mut registry = ModuleRegistry::new();
    let mut units = Vec::new();
    for ((name, text), road) in texts.iter().zip(roads) {
        let file = format!("{name}.res");
        let mut options = options(road, &[], "-a");
        // Without a package for both, an import is an error; without the file, no import
        // is written.
        options.package_name = Some("chain".to_string());
        options.source_filename = Some(file.clone());
        options.output_module_format = Some(ModuleFormat::EsModule);
        let _ = compiled();
        let done = compile_source_in_process(text, &file, name, &options, &registry, false, None);
        let done = done.unwrap_or_else(|error| panic!("{name}: {error}"));
        assert_eq!(compiled(), road == CheckerChoice::New, "{name}");
        let unit = done.pers_struct.expect("published");
        let output = CmjPackageInfo {
            module_system: CmjPackageModuleSystem::EsModule,
            path: ".".to_string(),
            suffix: ".mjs".to_string(),
        };
        let info = InMemoryModuleInfo::new(file.into(), true, Default::default(), false)
            .with_package("chain".to_string(), "".into(), None)
            .with_package_outputs(vec![output]);
        registry.register_module_arc(name, unit.clone(), info);
        units.push((unit, done.js_output));
    }
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    for ((unit, _), road) in units.iter().zip(roads) {
        if road == CheckerChoice::New {
            assert_eq!(
                ctx.world().conversion_counts(unit)[0],
                0,
                "{}",
                unit.ps_name
            );
        }
        // Held once: what a reader gets is the checker's.
        let held = published_segment(unit, &ctx).unwrap();
        assert!(Arc::ptr_eq(&held, &published_segment(unit, &ctx).unwrap()));
    }
    let of = |(unit, js): (Arc<_>, String)| {
        let unit: Arc<crate::cmi::portable_types::PortablePersStruct> = unit;
        (unit.fingerprint, js)
    };
    units.into_iter().map(of).collect()
}

/// [`chain`] on today's road, which every mixture of the two roads agrees with.
fn chains_agree(texts: &[(&str, &str); 3]) -> Vec<(u64, String)> {
    use CheckerChoice::{New, Old};
    let old = chain(texts, [Old; 3]);
    for roads in [[New; 3], [New, Old, New], [Old, New, Old], [Old, New, New]] {
        assert_eq!(chain(texts, roads), old, "{texts:?}");
    }
    old
}

/// A unit of the new road is read by the next one as the checker published it: nothing is
/// converted (decision 163). One that reads it by the old road gets the same.
#[test]
fn a_unit_of_the_new_road_is_read_without_a_conversion() {
    let texts = [
        (
            "First",
            "type t<'a> = {x: 'a, y?: int}\ntype u = A | B(t<int>)\nlet v = {x: 1}\nlet f = (r, ~k=1) => (r.x, k)",
        ),
        (
            "Second",
            "type w = First.u\nlet a = First.f(First.v, ~k=2)\nlet b = First.B(First.v)\nlet c = {...First.v, x: a}",
        ),
        (
            "Third",
            "let g = (x: Second.w) => switch x { | A => Second.c.x | B({x}) => First.f({x: x}) }",
        ),
    ];
    let old = chains_agree(&texts);
    let imports = &old[2].1;
    assert!(
        imports.contains("import * as First from") && imports.contains("import * as Second from"),
        "{imports}"
    );
}

/// A variable that is not generic, where an expansion drops it: the unit is accepted, and
/// its reader gets a generic one (`newpersty`, compiler/ml/subst.ml:116-119).
#[test]
fn a_variable_an_expansion_drops_is_published_generic() {
    let far = "type drop<'a> = int\ntype keep<'a, 'b> = array<'b>\nlet mk = (): array<drop<'a>> => []\nlet two = (): (drop<'a>, array<drop<'a>>) => (1, [])\nlet kept = (): keep<'a, int> => []\ntype rec k<_> = K(int): k<drop<'c>>\nlet one = () => 1\ntype box<'a> = {mutable v: array<'a>}\nlet box = (): box<'a> => {v: []}\nlet put = (b: box<'a>, x: 'a) => b.v = [x]\nlet str = (x: box<array<drop<string>>>) => x";
    for (case, reader) in [
        ("let v = Far.mk()", "let w = Case.v"),
        (
            "let v = Far.mk()\nlet u = (v, [v], 1)\nlet n = [1]",
            "let w = (Case.v, Case.u, Case.n)\nlet x = Case.u",
        ),
        (
            "let (a, b) = Far.two()\nlet f = (x, y) => (x, y, a)",
            "let w = (Case.a, Case.b)\nlet x = Case.f(1, \"a\")",
        ),
        ("let k = Far.kept()", "let w = [Case.k, [1]]"),
        // The result a constructor states; of a literal it would be generalized.
        ("let v = Far.K(Far.one())", "let w = Case.v"),
        // The variable of `r` is of the unit before the type is, so the `array` that takes
        // its place, above the dropped variable, is not generic either.
        (
            "let r = Far.box()\nlet s = Far.put(r, Far.mk())\nlet q = [r]",
            "let u = Far.str(Case.r)\nlet w = (Case.r, Case.q)",
        ),
    ] {
        chains_agree(&[("Far", far), ("Case", case), ("Use", reader)]);
    }
}

/// What a build reads of an implementation and its interface.
#[derive(Debug, PartialEq)]
pub(super) struct Pair {
    interface: Outcome,
    javascript: String,
    warnings: String,
    loaded: Vec<String>,
    reads: BTreeSet<String>,
    /// What the implementation says to its importers beside the interface.
    exports: String,
    /// The JavaScript of a unit that reads both.
    reader: String,
}

/// An interface compiled by `roads[0]`, its implementation by `roads[1]` and a reader of
/// the two by today's, or the error of the implementation; and whether the
/// implementation went by the new road.
fn interfaced(
    roads: [CheckerChoice; 2],
    format: ModuleFormat,
    warnings: &str,
    texts: [&str; 3],
) -> (Result<Pair, String>, bool) {
    let library = Library::new(&[("Far", "type f = F(int)\nlet far = F(1)")]);
    interfaced_with(
        library,
        |checker| options(checker, &[], warnings),
        roads,
        format,
        texts,
    )
}

/// [`interfaced`] beside the units of `library`, with the options `base` gives a checker.
pub(super) fn interfaced_with(
    mut library: Library,
    base: impl Fn(CheckerChoice) -> CompilerOptions,
    roads: [CheckerChoice; 2],
    format: ModuleFormat,
    [interface, implementation, reader]: [&str; 3],
) -> (Result<Pair, String>, bool) {
    let options = |checker| CompilerOptions {
        output_module_format: Some(format),
        // The JavaScript has its map in it, and no location comes from a publication.
        source_map: SourceMapMode::Inline,
        keep_locs: false,
        ..base(checker)
    };
    let on = options(roads[0]);
    let registry = &library.registry;
    let (mut first, followed) = outcome(registry, &on, true, interface).expect("an interface");
    // As in `both`.
    first.fingerprint = followed.followed.unwrap_or(first.fingerprint);
    let done = typecheck_interface_source_in_process(interface, "Case.resi", "Case", &on, registry);
    let unit = done.unwrap().pers_struct.expect("published");
    let info = InMemoryModuleInfo::new("Case.res".into(), true, Default::default(), false);
    let info = decl_oracle::in_package(info);
    library.registry.register_module_arc("Case", unit, info);
    let registry = &library.registry;
    let on = options(roads[1]);
    let _ = (compiled(), read());
    let done = compile_source_in_process(
        implementation,
        "Case.res",
        "Case",
        &on,
        registry,
        true,
        None,
    );
    let new = compiled();
    let (loaded, reads) = read();
    let done = match done {
        Ok(done) => done,
        Err(error) => return (Err(error.to_string()), new),
    };
    assert!(done.pers_struct.is_none(), "the interface has published");
    let sorted = |rows: Vec<String>| rows.into_iter().collect::<BTreeSet<_>>();
    let arities = done.cmj_export_arities.iter();
    let constants = done.cmj_export_constants.iter();
    let exports = format!(
        "{} {:?} {:?}",
        done.is_pure,
        sorted(arities.map(|row| format!("{row:?}")).collect()),
        sorted(constants.map(|row| format!("{row:?}")).collect()),
    );
    let on = CompilerOptions {
        source_filename: Some("Reader.res".into()),
        ..options(CheckerChoice::Old)
    };
    let of_reader =
        compile_source_in_process(reader, "Reader.res", "Reader", &on, registry, false, None);
    let pair = Pair {
        interface: first,
        javascript: done.js_output,
        warnings: done.warnings,
        loaded,
        reads: reads.iter().map(|read| format!("{read:?}")).collect(),
        exports,
        reader: of_reader.expect("the reader compiles").js_output,
    };
    (Ok(pair), new)
}

/// An implementation with an interface: what either checker makes of the two, also when
/// only one of the files goes by the new road.
#[test]
fn an_implementation_and_its_interface_compile_as_todays() {
    use CheckerChoice::{New, Old};
    const CELL: &str = "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N | S('a)\n";
    // The interface, the implementation, a reader, the error of the implementation; one
    // that compiles goes by the new road.
    let pairs = [
        ("let x: int", "let x = 1", "let y = Case.x", None),
        // Hidden values have a place in the implementation, and the interface has its order.
        (
            "let c: int => int\nlet a: int",
            "let a = 1\nlet b = _ => a\nlet c = x => b(x)",
            "let y = Case.c(Case.a)",
            None,
        ),
        // One a later value of its name hides.
        (
            "let x: string",
            "let x = 1\nlet x = \"a\"",
            "let y = Case.x",
            None,
        ),
        ("", "let x = 1", "let y = 1", None),
        (
            "type t\nlet x: t",
            "type t = int\nlet x: t = 1",
            "let y = Case.x",
            None,
        ),
        (
            "type t = A | B(int)\nlet f: t => int",
            "type t = A | B(int)\nlet f = x => switch x { | A => 0 | B(n) => n }",
            "let y = Case.f(B(2))",
            None,
        ),
        // Externals: on both sides, shown as a value, and with a narrower type.
        (
            "external f: int => int = \"f\"\nlet x: int",
            "external f: int => int = \"f\"\nlet x = f(1)",
            "let y = Case.f(Case.x)",
            None,
        ),
        (
            "let f: int => int\nlet x: int",
            "@module(\"m\") external f: int => int = \"g\"\nlet x = 1",
            "let y = Case.f(Case.x)",
            None,
        ),
        (
            "let x: int\nlet id: int => int\nlet add: (int, int) => int",
            "external add: (int, int) => int = \"%addint\"\nlet x = 1\nexternal id: 'a => 'a = \"%identity\"",
            "let y = Case.add(Case.id(1), Case.x)",
            None,
        ),
        (
            "type t\nlet v: t => t",
            "type t = {a: int}\nexternal v: t => t = \"v\"\nlet z = v({a: 1})",
            "let y = Case.v",
            None,
        ),
        (
            "let far: Far.f\nlet n: int",
            "let far = Far.far\nlet n = switch far { | F(n) => n }",
            "let y = Case.n",
            None,
        ),
        // A weak variable: given a type, and hidden.
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N | S('a)\nlet r: cell<opt<int>>",
            &format!("{CELL}let r = {{contents: N}}"),
            "let y = Case.r.contents",
            None,
        ),
        (
            "let one: int",
            &format!("{CELL}let r = {{contents: N}}\nlet one = 1"),
            "let y = Case.one",
            None,
        ),
        // Modules that are not shown, before and after what is.
        (
            "let y: int\nlet z: int",
            "module M = {let x = 1}\nlet y = M.x\nmodule N = {module O = M\nlet w = O.x}\nlet z = N.w",
            "let y = Case.y",
            None,
        ),
        (
            "type t\nlet a: t",
            "module M = {type t = A\nlet a = A}\ntype t = M.t\nlet a = M.a",
            "let y = Case.a",
            None,
        ),
        // A record in a module that the interface hides.
        (
            "let z: int",
            "module M = {type r = {a: int}\nlet x = {a: 1}}\nmodule A = M\nlet y: A.r = {a: 2}\nlet z = switch y { | {a: 2} => M.x.a | {a} => a }",
            "let y = Case.z",
            None,
        ),
        // A name JavaScript does not have.
        ("let \\\"a-b\": int", "let \\\"a-b\" = 1", "let y = 1", None),
        (
            "let x: string",
            "let x = 1",
            "let y = 1",
            Some("does not match the interface"),
        ),
        (
            "let x: int\nlet y: int",
            "let x = 1",
            "let y = 1",
            Some("is required but not provided"),
        ),
    ];
    let mut wrong = Vec::new();
    for (interface, implementation, reader, refused) in pairs {
        let texts = [interface, implementation, reader];
        for format in [ModuleFormat::EsModule, ModuleFormat::CommonJs] {
            let (old, _) = interfaced([Old, Old], format, "-a", texts);
            for roads in [[New, New], [Old, New], [New, Old]] {
                let (pair, new) = interfaced(roads, format, "-a", texts);
                if new != (refused.is_none() && roads[1] == New) {
                    wrong.push(format!("{texts:?}\n--- {roads:?}: by the new road: {new}"));
                }
                let as_expected = match (&pair, refused) {
                    (Ok(_), None) => true,
                    (Err(error), Some(expected)) => error.contains(expected),
                    _ => false,
                };
                if pair != old || !as_expected {
                    wrong.push(format!(
                        "{texts:?}\n--- old\n{old:#?}\n--- {roads:?}\n{pair:#?}"
                    ));
                }
            }
        }
    }
    none_differs(&wrong);
}

/// An implementation whose interface shows modules: items in another order, left out, and
/// externals that are shown as values, in structures and through aliases of the unit and of
/// others. The interface goes by the old road.
#[test]
fn a_module_of_an_interface_is_coerced_as_todays() {
    use CheckerChoice::{New, Old};
    let low = "type f = F(int)\nlet far = F(1)\nmodule I = {let j = 1\nlet k = 2\nexternal h: int => int = \"h\"}\nmodule L = I\nexternal g: int => int = \"g\"\nlet last = 3";
    let mut wrong = Vec::new();
    for (interface, implementation, reader) in [
        // The path of an alias from the unit: names of it are bound again where they may be.
        (
            "module M: {module B: {let x: int}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A}\nexception M(int)",
            "let y = (Case.M.B.x)",
        ),
        (
            "module M: {module K: {module B: {let x: int}}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule K = {module M = {module A = {let x = num(\"9\")}}\nmodule B = A}}",
            "let y = (Case.M.K.B.x)",
        ),
        (
            "module M: {let w: int\nmodule B: {let x: int}\nlet z: int}",
            "external num: string => int = \"Number\"\nmodule M = {let z = num(\"0\")\nmodule A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A\nlet w = num(\"5\")}",
            "let y = (Case.M.w, Case.M.B.x, Case.M.z)",
        ),
        (
            "module M: {let b: int\nmodule N: {let q: int\nlet p: int}\nlet a: int}",
            "external num: string => int = \"Number\"\nmodule M = {let a = num(\"1\")\nmodule N = {let p = num(\"3\")\nlet q = num(\"4\")}\nlet b = num(\"2\")\nlet c = num(\"9\")}",
            "let y = (Case.M.b, Case.M.N.q, Case.M.N.p, Case.M.a)",
        ),
        (
            "module M: {module K: {module B: {let x: int}}}",
            "external num: string => int = \"Number\"\nmodule M = {module K = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A}}",
            "let y = Case.M.K.B.x",
        ),
        (
            "module M: {module B: {let x: int}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {module C = {let y = num(\"2\")\nlet x = num(\"1\")}}\nmodule B = A.C}",
            "let y = Case.M.B.x",
        ),
        (
            "module M: {module B: {let x: int}}",
            "external num: string => int = \"Number\"\nmodule A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule M = {module B = A}",
            "let y = Case.M.B.x",
        ),
        (
            "module B: {let x: int}",
            "external num: string => int = \"Number\"\nmodule A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A",
            "let y = Case.B.x",
        ),
        (
            "module C: {let x: int}",
            "external num: string => int = \"Number\"\nmodule A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A\nmodule C = B",
            "let y = Case.C.x",
        ),
        (
            "module M: {module B: {let x: int}\nmodule A: {let y: int}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A}",
            "let y = (Case.M.B.x, Case.M.A.y)",
        ),
        (
            "module M: {module B: {let y: int\nlet x: int}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule B = A}",
            "let y = Case.M.B.x",
        ),
        (
            "module N: {module B: {let x: int}}",
            "external num: string => int = \"Number\"\nmodule M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule K = {let k = num(\"7\")\nmodule B = A}}\nmodule N = M.K",
            "let y = Case.N.B.x",
        ),
        (
            "module T: {module N: {module B: {let x: int}}}",
            "external num: string => int = \"Number\"\nmodule T = {module M = {module A = {let y = num(\"2\")\nlet x = num(\"1\")}\nmodule K = {let k = num(\"7\")\nmodule B = A}}\nmodule N = M.K}",
            "let y = Case.T.N.B.x",
        ),
        (
            "module M: {let a: int\nlet b: int}\nlet c: int",
            "external num: string => int = \"Number\"\nmodule M = {let a = num(\"1\")\nlet b = num(\"2\")}\nlet c = M.a",
            "let y = (Case.M.b, Case.c)",
        ),
        (
            "module N: {let far: Low.f}",
            "module N = Low",
            "let y = Case.N.far",
        ),
        (
            "module N: {let last: int\nlet far: Low.f}",
            "module N = Low",
            "let y = (Case.N.last, Case.N.far)",
        ),
        (
            "module M: {module N: {let k: int}}",
            "module M = {let a = 1\nmodule N = Low.I}",
            "let y = Case.M.N.k",
        ),
        (
            "module N: {module I: {let k: int}}",
            "module N = Low",
            "let y = Case.N.I.k",
        ),
        (
            "module N: {module L: {let k: int}}",
            "module O = Low\nmodule N = O",
            "let y = Case.N.L.k",
        ),
        (
            "module N = Low\nmodule I = Low.I",
            "module N = Low\nmodule I = N.I\nlet x = 1",
            "let y = (Case.N.last, Case.I.k)",
        ),
        (
            "module N: {let g: int => int\nmodule I: {let h: int => int}}",
            "module N = Low",
            "let y = Case.N.g(Case.N.I.h(1))",
        ),
        (
            "module M: {let f: int => int\nlet x: int}",
            "external num: string => int = \"Number\"\nmodule M = {let x = num(\"1\")\n@module(\"m\") external f: int => int = \"g\"}",
            "let y = Case.M.f(Case.M.x)",
        ),
        (
            "module M: {let add: (int, int) => int\nmodule K: {let id: int => int}}\nlet z: int",
            "module M = {external add: (int, int) => int = \"%addint\"\nmodule K = {let hidden = 1\nexternal id: 'a => 'a = \"%identity\"}}\nlet z = M.add(1, 2)",
            "let y = Case.M.add(Case.M.K.id(1), Case.z)",
        ),
        (
            "module M: {external f: int => int = \"g\"\nlet x: int}",
            "module M = {let h = 2\nexternal f: int => int = \"g\"\nlet x = f(h)}",
            "let y = Case.M.f(Case.M.x)",
        ),
        (
            "module M: {type t\nexception E(int)\nlet x: t}\nlet y: M.t",
            "module M = {let h = 1\ntype t = A | B(int)\nexception E(int)\nexception Hidden\nlet x = B(h)}\nlet y = M.A",
            "let y = switch Case.M.E(1) {| Case.M.E(n) => n | _ => 0}",
        ),
        (
            "module M: {type r = {a: int, b?: int}\nlet x: r}\nlet y: M.r",
            "module M = {type r = {a: int, b?: int}\nlet h = {a: 1}\nlet x = {...h, b: 2}}\nlet y = {...M.x, a: 3}",
            "let y = {...Case.y, a: Case.M.x.a}",
        ),
        (
            "module M: {let x: string\nlet z: int}",
            "external num: string => int = \"Number\"\nmodule M = {let x = num(\"1\")\nlet z = x\nlet x = \"a\"}",
            "let y = (Case.M.x, Case.M.z)",
        ),
        (
            "module M: {let y: array<int>}",
            "external num: string => int = \"Number\"\n@internal.local module P = {let p = num(\"1\")}\nmodule M = {@internal.local module Q = {let q = num(\"3\")}\nmodule H = {let x = P.p}\nlet y = [H.x, Q.q]}",
            "let y = Case.M.y",
        ),
    ] {
        let texts = [interface, implementation, reader];
        for format in [ModuleFormat::EsModule, ModuleFormat::CommonJs] {
            let compile = |roads| {
                let library = Library::new(&[("Low", low)]);
                interfaced_with(
                    library,
                    |checker| options(checker, &[], "-a"),
                    roads,
                    format,
                    texts,
                )
            };
            let (old, _) = compile([Old, Old]);
            for roads in [[New, New], [Old, New]] {
                let (pair, new) = compile(roads);
                if !new || pair != old || pair.is_err() {
                    wrong.push(format!(
                        "{texts:?}\n--- by the new road: {new}, {:?}\n--- old\n{old:#?}\n--- {roads:?}\n{pair:#?}", kept()
                    ));
                }
            }
        }
    }
    none_differs(&wrong);
}

/// An external of a relative path is at its place in the source map, also when no places are
/// published (`interfaced_with`).
#[test]
fn an_external_of_a_relative_path_has_todays_place() {
    use CheckerChoice::{New, Old};
    for [interface, implementation] in [
        [
            "@module(\"./native.mjs\") external mm: int => int = \"half\"",
            "let a = 1\n@module(\"./native.mjs\") external mm: int => int = \"half\"\nlet b = mm(a)",
        ],
        [
            "let mm: int => int",
            "let a = 1\n@module(\"./native.mjs\") external mm: int => int = \"half\"",
        ],
        [
            "let z: int",
            "module Q = {let a = 1\n@module(\"./native.mjs\") external mm: int => int = \"half\"}\nlet z = Q.mm(2)",
        ],
        [
            "module Q: {@module(\"./native.mjs\") external mm: int => int = \"half\"}",
            "module Q = {let a = 1\n@module(\"./native.mjs\") external mm: int => int = \"half\"}",
        ],
    ] {
        let texts = [interface, implementation, "let y = 1"];
        let (old, _) = interfaced([Old, Old], ModuleFormat::EsModule, "-a", texts);
        let (new, by_new) = interfaced([New, New], ModuleFormat::EsModule, "-a", texts);
        assert!(by_new && old.is_ok(), "{texts:?}");
        assert_eq!(new, old, "{texts:?}");
    }
}

/// An interface with modules: structures at any depth and aliases. What it publishes, its
/// fingerprint and its reads.
#[test]
fn an_interface_with_modules_compiles_as_todays() {
    let low = "type f = F(int)\nmodule I = {type j = J}";
    let library = Library::new(&[("Low", low)]);
    let mut wrong = Vec::new();
    for text in [
        "module Zed: {let zz: int\nlet a: string}\nmodule Bob: {let k: int}",
        "module M: {type t = A | B(int)\ntype r = {z: t, a?: int}\nlet x: r\nexception E(t)}\nlet y: M.t\ntype u = M.r",
        "module M: {module N: {module O: {type t<'a> = {b: 'a, a: int}\nlet f: t<'x> => 'x}\nlet g: O.t<int> => int}\nlet h: N.O.t<string>}",
        "module N = Low\nmodule I = Low.I\nlet x: N.f\nlet y: I.j",
        "module A: {type t}\nmodule B = A\nlet x: B.t\nmodule C: {module D = B\nlet y: D.t}",
        "module M: {type t = private int\ntype p = private A | B\ntype row = private [> #b | #a]\nlet x: row}",
        "module M: {external f: int => int = \"f\"\n@deprecated(\"no\") let x: int}\n@deprecated(\"old\") module Q: {let y: int}",
        "module M: {open Low\nlet x: f\nmodule K: {open I\nlet y: j}}",
        "open Low\nmodule M: {let x: f}\nmodule K = I",
        "module M: {type rec t = A(u) and u = B(t) | C\nlet x: [#z(t) | #a(u)]\nlet o: {\"z\": t, \"a\": u}}",
        "/** Doc */\nmodule M: {/** in */ let x: int}\nmodule Empty: {}",
        "type t = int\nmodule M: {type t = string\nlet x: t}\nlet y: t\nlet z: M.t",
        "module M: @warning(\"-3\") {let x: int}",
        "module M: {@@warning(\"-3\")\nlet x: int}",
    ] {
        for keep_locs in [false, true] {
            let options = CompilerOptions {
                keep_locs,
                ..options(CheckerChoice::Old, &[], "-a")
            };
            match compared(&library.registry, options, true, text, None) {
                Ok(Road::Old) => wrong.push(format!("{text}\n--- by the old road: {:?}", kept())),
                Ok(_) => {}
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}

/// The steps of an implementation and its interface are linear in the modules, side by side
/// and in one another, in the externals of another unit that are shown as values, and in the
/// aliases beside a hidden module.
#[test]
fn a_module_of_an_interface_is_linear() {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    let run = thread.spawn(coercion_steps).expect("a thread");
    run.join().expect("linear");
}

fn coercion_steps() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    let steps_of = |low: &str, interface: &str, implementation: &str| {
        let library = Library::new(&[("Low", low)]);
        let texts = [interface, implementation, "let y = 1"];
        let roads = [CheckerChoice::New; 2];
        let base = |checker| options(checker, &[], "-a");
        let mut library = Some(library);
        steps::scope(|| {
            let library = library.take().expect("one run");
            let (pair, new) = interfaced_with(library, base, roads, ModuleFormat::EsModule, texts);
            assert!(new && pair.is_ok(), "{interface}");
        })
    };
    let sizes = |n: usize| {
        let deep = n / 10;
        [
            steps_of(
                "let x = 1",
                &lines(n, &|at| {
                    format!("module M{at}: {{let y: int\nlet x: int}}\n")
                }),
                &lines(n, &|at| {
                    format!("module M{at} = {{let x = 1\nlet y = 2}}\n")
                }),
            ),
            steps_of(
                "let x = 1",
                &(lines(deep, &|at| format!("module M{at}: {{"))
                    + "let x: int"
                    + &"}".repeat(deep)),
                &(lines(deep, &|at| format!("module M{at} = {{let y{at} = 1\n"))
                    + "let x = 1"
                    + &"}".repeat(deep)),
            ),
            steps_of(
                &lines(n, &|at| format!("external e{at}: int => int = \"e{at}\"\n")),
                &format!(
                    "module N: {{{}}}",
                    lines(n, &|at| format!("let e{at}: int => int\n"))
                ),
                "module N = Low",
            ),
            steps_of(
                "let y = 1\nlet x = 1",
                &lines(n, &|at| format!("module B{at}: {{let x: int}}\n")),
                &("@internal.local module H = {let h = 1}\n".to_string()
                    + &lines(n, &|at| format!("module B{at} = Low\n"))),
            ),
        ]
    };
    for (at, (small, large)) in sizes(100).into_iter().zip(sizes(1_000)).enumerate() {
        println!("{at}: {small:?} {large:?}");
        assert!(large <= 14 * small, "{at}: {small:?} {large:?}");
    }
}

/// Of two externals of one name in an interface the later is the one another unit has.
#[test]
fn the_later_external_of_a_name_is_coerced_as_todays() {
    use CheckerChoice::{New, Old};
    let compile = |roads| {
        let plain = options(Old, &[], "-a");
        let twice = "external f: int => int = \"one\"\nexternal f: int => int = \"two\"";
        let mut library = Library::new(&[]);
        library.add_interface("Low", twice, &plain).expect(twice);
        let texts = [
            "module N: {let f: int => int}",
            "module N = Low",
            "let y = Case.N.f(1)",
        ];
        let base = |checker| options(checker, &[], "-a");
        interfaced_with(library, base, roads, ModuleFormat::EsModule, texts)
    };
    let (old, _) = compile([Old, Old]);
    let (new, by_new) = compile([New, New]);
    assert!(by_new);
    assert_eq!(new, old);
    assert!(new.unwrap().javascript.contains("two("));
}

/// The programs of `INTERFACED`, a file of lists `[library, interface, implementation,
/// reader, the unit OCaml refuses or "", number]`: both roads publish, read and write the same.
#[test]
#[ignore = "for programs from outside, which OCaml has compiled"]
fn interfaced_programs_of_a_file_compile_as_todays() {
    use CheckerChoice::{New, Old};
    let file = std::env::var("INTERFACED").expect("a file");
    let file = std::fs::read_to_string(file).expect("a file");
    let programs: Vec<[String; 6]> = serde_json::from_str(&file).expect("lists");
    let (mut wrong, mut roads) = (Vec::new(), [0; 3]);
    for [low, interface, implementation, reader, refused, number] in &programs {
        if !refused.is_empty() {
            continue;
        }
        let compile = |roads| {
            let mut library = Library::new(&[(
                "Eff",
                "@module(\"./native.mjs\") external num: int => int = \"num\"\n@module(\"./native.mjs\") external show: 'a => unit = \"show\"",
            )]);
            let plain = options(Old, &[], "-a");
            let name = format!("L{number}");
            library.add(&name, low, &plain).expect(low);
            let reader = [".", "\n"].iter().fold(reader.clone(), |text, end| {
                text.replace(&format!("C{number}{end}"), &format!("Case{end}"))
            });
            let texts = [interface, implementation, &reader];
            let texts = texts.map(String::as_str);
            let base = |checker| options(checker, &[], "-a");
            interfaced_with(library, base, roads, ModuleFormat::EsModule, texts)
        };
        let (old, _) = compile([Old, Old]);
        let _ = kept();
        let (new, by_new) = compile([New, New]);
        roads[usize::from(by_new)] += 1;
        roads[2] += usize::from(!by_new && kept() != Some(Missing::HiddenModule));
        if old != new {
            wrong.push(format!("{number}\n--- old\n{old:#?}\n--- new\n{new:#?}"));
        }
    }
    println!("old, new, old for another reason: {roads:?}");
    none_differs(&wrong);
    assert_eq!(roads[2], 0);
}

/// A module that leads to a hidden one is missing, also when both files write out a module
/// type of it, which the comparison reaches first. The texts are OCaml's.
#[test]
fn a_module_that_leads_to_a_hidden_one_is_unbound() {
    use CheckerChoice::New;
    const HIDDEN: &str = "@internal.local module A = {module type T = {let x: int}\nmodule type Q = Far.S\nmodule C = {module type T = {let x: int}}}\n";
    const T: &str = "{module type T = {let x: int}}";
    for (interface, body, path) in [
        (
            format!("module D: {T}"),
            "module D = A",
            "In module D: Unbound module A",
        ),
        (
            "module D: {module type Q = {let one: int}}".into(),
            "module D = A",
            "In module D: Unbound module A",
        ),
        (
            format!("module D: {T}"),
            "module D = A.C",
            "In module D: Unbound module A.C",
        ),
        (
            format!("module D: {T}"),
            "module B = A\nmodule D = B",
            "In module D: Unbound module A",
        ),
        (
            format!("module O: {{module D: {T}}}"),
            "module O = {module D = A}",
            "In module O.D: Unbound module A",
        ),
    ] {
        let library = Library::new(&[("Far", "module type S = {let one: int}")]);
        let body = format!("{HIDDEN}{body}");
        let texts = [interface.as_str(), &body, "let y = 1"];
        let base = |checker| options(checker, &[], "-a");
        let (done, _) = interfaced_with(library, base, [New, New], ModuleFormat::EsModule, texts);
        let Err(error) = done else {
            panic!("accepted: {body}");
        };
        let error = error.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(error.contains(path), "{body}\n{error}");
    }
}

/// The readers of the same programs, which may have a form their libraries and interfaces are
/// not compiled with: both roads publish, read and write the same, and refuse the same. Each
/// that is accepted goes by the new road.
#[test]
#[ignore = "for programs from outside, which OCaml has compiled"]
fn readers_of_a_file_compile_as_todays() {
    let file = std::env::var("INTERFACED").expect("a file");
    let file = std::fs::read_to_string(file).expect("a file");
    let programs: Vec<[String; 6]> = serde_json::from_str(&file).expect("lists");
    let (mut wrong, mut accepted, mut refused) = (Vec::new(), 0, 0);
    for [low, interface, _, reader, refused_unit, number] in &programs {
        if !refused_unit.is_empty() && !refused_unit.starts_with('U') {
            continue;
        }
        let mut library = Library::new(&[(
            "Eff",
            "@module(\"./native.mjs\") external num: int => int = \"num\"\n@module(\"./native.mjs\") external show: 'a => unit = \"show\"",
        )]);
        let plain = options(CheckerChoice::Old, &[], "-a");
        library.add(&format!("L{number}"), low, &plain).expect(low);
        let name = format!("C{number}");
        library
            .add_interface(&name, interface, &plain)
            .expect(interface);
        match both_or_refused(&library.registry, plain, false, reader) {
            Ok(same) if same.error.is_some() == refused_unit.is_empty() => {
                wrong.push(format!("{number}: not OCaml's verdict"));
            }
            Ok(same) if same.error.is_some() => refused += 1,
            Ok(same) if same.road == Road::New => accepted += 1,
            Ok(same) => wrong.push(format!("{number}: {:?}", same.answer)),
            Err(difference) => wrong.push(format!("{number}: {difference}")),
        }
    }
    println!("accepted {accepted}, refused {refused}");
    none_differs(&wrong);
}

/// A warning of the lowering, at the external that the interface shows as a value: the unit
/// has gone by the new road by then.
#[test]
fn a_warning_of_the_lowering_is_told_as_todays() {
    use CheckerChoice::{New, Old};
    let texts = [
        "let one: int\nlet eq: ('a, 'a) => bool",
        "let one = 1\n\nexternal eq: ('a, 'a) => bool = \"%equal\"",
        "let y = Case.eq(1, 2)",
    ];
    let format = ModuleFormat::EsModule;
    let (old, _) = interfaced([Old, Old], format, "+102", texts);
    let (new, by_new) = interfaced([New, New], format, "+102", texts);
    assert!(by_new);
    assert_eq!(new, old);
    let warnings = new.unwrap().warnings;
    assert!(warnings.contains("Case.res:3:1"), "{warnings}");
}

/// A unit with private types, and one that reads them.
#[test]
fn private_types_compile_as_todays() {
    let library = Library::new(&[("Far", "type p = private int\ntype v = private A | B(int)")]);
    let texts = [
        "type t = private int\nlet f = (x: t) => x",
        "type t = private A | B(int)\nlet f = (x: t) => switch x { | A => 0 | B(n) => n }",
        "type t = private {a: int, b?: int}\nlet f = (x: t) => x.a\nlet g = ({a}: t) => a",
        "type rec t = private A(t) | B\nlet f = x => switch x { | A(A(_)) => 1 | A(B) => 2 | B => 3 }",
        "type u = private Far.p\ntype w = private Far.v\nlet f = (x: Far.v) => switch x { | A => 0 | B(n) => n }",
    ];
    compile_as_todays(&library, &[&[]], &texts);
}

/// A unit with types that repeat others with their members, private ones too.
#[test]
fn repeated_types_compile_as_todays() {
    let library = Library::new(&[(
        "Far",
        "type v = A | B(int)\ntype r<'a> = {a: 'a, mutable b?: int}\ntype rec g<'a> = N(int): g<int> | M: g<string>",
    )]);
    let texts = [
        "type v = Far.v = A | B(int)\nlet x = B(1)\nlet f = (y: Far.v) => switch y { | A => x | B(_) => A }",
        "type r<'a> = Far.r<'a> = {a: 'a, mutable b?: int}\nlet f = (x: Far.r<int>) => x.a\nlet y = f({a: 1})",
        "type v = Far.v = private A | B(int)\nlet f = (x: v) => switch x { | A => 0 | B(n) => n }",
        "type rec u = K | L(u)\ntype v = u = K | L(u)\nlet f = (x: v): u => L(x)\nlet y = f(K)",
        "type rec g<'a> = Far.g<'a> = N(int): g<int> | M: g<string>\nlet x = N(1)",
        "type rec t = u = private A | B(t) and u = A | B(u)\nlet f = x => switch x { | A => 0 | B(_) => 1 }",
    ];
    compile_as_todays(&library, &[&[]], &texts);
}

/// What the interface hides and nothing uses is told once, by today's checker.
#[test]
fn a_value_that_an_interface_hides_is_told_as_todays() {
    use CheckerChoice::{New, Old};
    let texts = [
        "type t\nlet x: int",
        "type t = A | B\ntype u = int\nlet hidden = 1\nlet x = 1",
        "let y = Case.x",
    ];
    let format = ModuleFormat::EsModule;
    let (old, _) = interfaced([Old, Old], format, "+32+34+37", texts);
    let (new, by_new) = interfaced([New, New], format, "+32+34+37", texts);
    assert!(!by_new);
    assert_eq!(kept(), Some(Missing::Warning));
    assert_eq!(new, old);
    let warnings = new.unwrap().warnings;
    for text in ["unused value hidden", "unused type u", "constructor A"] {
        assert_eq!(warnings.matches(text).count(), 1, "{text}: {warnings}");
    }
}

/// The context of the tree gets the store of the thread, with what the units before opened
/// (decision 172): the bridge's own context, which read `Low`, is gone by then.
#[test]
fn the_tree_gets_the_store_of_the_thread() {
    let library = Library::new(&[("Low", "type t = A")]);
    let compile = |name: &str, checker| {
        let options = options(checker, &["Low"], "-a");
        let (text, file) = ("type u = {x: Low.t}", format!("{name}.res"));
        let _ = compiled();
        compile_source_in_process(text, &file, name, &options, &library.registry, false, None)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        assert_eq!(compiled(), checker == CheckerChoice::New, "{name}");
    };
    compile("First", CheckerChoice::New);
    let made = stores_made();
    compile("Second", CheckerChoice::New);
    compile("Third", CheckerChoice::Old);
    compile("Fourth", CheckerChoice::New);
    assert_eq!(stores_made(), made);
}

/// A unit with a warning is today's, and its text is printed once (decision 162).
#[test]
fn a_unit_with_a_warning_takes_the_old_road() {
    let library = Library::new(&[("Old", OLD), ("Too", "module O = Old")]);
    let (mut wrong, mut refused) = (Vec::new(), 0);
    for &(text, count) in PROGRAMS {
        let options = options(CheckerChoice::Old, &["Old"], RAISED);
        let expected = REFUSED.iter().find(|(start, _)| text.starts_with(start));
        let expected = expected.map(|(_, error)| *error);
        refused += usize::from(expected.is_some());
        match compared(&library.registry, options, false, text, expected) {
            Ok(road) => assert!(count == 0 || road == Road::Old, "{text}"),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
    assert_eq!(refused, REFUSED.len());
}

/// A unit that is refused, and one that is declined: today's text, and nothing before.
#[test]
fn a_unit_that_is_not_accepted_takes_the_old_road() {
    let library = Library::new(&[]);
    let mut wrong = Vec::new();
    for (text, expected) in [
        ("type t = no", Some("`no`, can't be found")),
        (
            "type t = int\ntype t = int",
            Some("Multiple definition of the type name t"),
        ),
        ("module M: {type t} = {type t = int}", None),
        (
            "external f: No.t = \"%a\"",
            Some("The module or file No can't be found."),
        ),
    ] {
        let options = options(CheckerChoice::Old, &[], "-a");
        match compared(&library.registry, options, false, text, expected) {
            Ok(road) => assert!(road == Road::Old, "{text}"),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
}

/// The steps of a whole compile are linear in the unit.
#[test]
fn the_new_road_is_linear() {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(linear).unwrap().join().unwrap();
}

fn linear() {
    let mut library = opened_units();
    let exceptions = "let internalToException = (e: exn) => e";
    let plain = options(CheckerChoice::Old, &[], "-a");
    (library.add("Primitive_exceptions", exceptions, &plain)).expect("a library");
    library
        .add(
            "Primitive_array",
            "let spread = (a: array<array<'a>>) => a",
            &plain,
        )
        .expect("a library");
    library
        .add(
            "Primitive_list",
            "let spread = (a: array<list<'a>>) => a",
            &plain,
        )
        .expect("a library");
    let registry = library.registry;
    let new = options(CheckerChoice::New, &[], "-a");
    let shapes: [(&str, &dyn Fn(usize) -> String); 33] = [
        ("declarations", &|at| format!("type t{at} = array<int>\n")),
        ("members", &|at| match at {
            0 => "type t =\n".to_string(),
            _ => format!("  | A{at}(int, t)\n"),
        }),
        ("externals", &|at| {
            format!("external f{at}: int => int = \"%f\"\n")
        }),
        ("hidden externals", &|_| {
            "external f: int => array<int> = \"%f\"\n".to_string()
        }),
        ("values", &|at| format!("let x{at} = (1, [{at}])\n")),
        ("functions", &|at| {
            format!(
                "let f{at} = (~a, ~b=1, (c, d)) => (a, b, c, d)\nlet y{at} = f{at}(~a=1, (2, 3))\n"
            )
        }),
        ("records", &|at| match at {
            0 => "type r = {a: int, b?: int}\n".to_string(),
            _ => format!("let r{at} = {{b: 1, a: 2}}\nlet s{at} = {{...r{at}, a: r{at}.a}}\n"),
        }),
        ("cases", &|at| match at {
            0 => "let f = x => switch x {\n| _ if false => 0\n".to_string(),
            _ => format!("| {at} => {at}\n"),
        }),
        ("elements", &|at| match at {
            0 => "let a = [0".to_string(),
            _ => format!(", {at}"),
        }),
        ("statements", &|at| match at {
            0 => "let f = g => {\n".to_string(),
            _ => format!("g({at})\n"),
        }),
        ("opens", &|at| {
            format!("open Low\nlet x{at} = {{open Low\na}}\n")
        }),
        ("modules", &|at| {
            format!(
                "module M{at} = {{type t = A\nmodule N = {{let a = A}}\nmodule L = Low}}\nlet x{at} = (M{at}.N.a, M{at}.L.a)\n"
            )
        }),
        ("exceptions of modules", &|at| {
            format!("module M{at} = {{exception E\nlet a = E}}\nlet x{at} = (M{at}.E, M{at}.a)\n")
        }),
        ("exceptions under an alias", &|at| {
            format!(
                "module M{at} = {{exception E(int)}}\nmodule A{at} = M{at}\nlet x{at} = (A{at}.E(1), M{at}.E(2))\n"
            )
        }),
        ("values of a module", &|at| match at {
            0 => "module M = {\nlet v0 = 1\n".to_string(),
            _ => format!("let v{at} = v0\n"),
        }),
        ("async functions", &|at| {
            format!("let f{at} = async p => await p\n")
        }),
        ("awaits", &|at| match at {
            0 => "let f = async g => {\n".to_string(),
            _ => format!("await g({at})\n"),
        }),
        ("exceptions", &|at| {
            format!("exception E{at}(int)\nexception F{at} = E{at}\nlet x{at} = F{at}(1)\n")
        }),
        ("local exceptions", &|at| {
            format!("let l{at} = x => {{ exception E(int)\nx(E({at})) }}\n")
        }),
        ("exceptions with a record", &|at| {
            format!("exception R{at}({{x: int}})\nlet x{at} = R{at}({{x: {at}}})\n")
        }),
        ("loops", &|at| {
            format!("let f{at} = g => for i in 0 to {at} {{ g(i) }}\n")
        }),
        ("tries", &|at| {
            format!("let f{at} = g => try g() catch {{ | Not_found => 1 | _ => 2 }}\n")
        }),
        ("handlers", &|at| match at {
            0 => "let f = g => try g() catch {\n| Not_found => 0\n".to_string(),
            _ => format!("| Failure(\"a{at}\") => {at}\n"),
        }),
        ("cases of exceptions", &|at| match at {
            0 => "let f = g => switch g() {\n| exception Not_found => 0\n".to_string(),
            _ => format!("| exception Failure(\"a{at}\") => {at}\n"),
        }),
        ("array of spreads", &|at| match at {
            0 => "let f = x => [0".to_string(),
            _ => format!(", ...x, {at}, {at}"),
        }),
        ("array after a spread", &|at| match at {
            0 => "let f = x => [...x".to_string(),
            _ => format!(", {at}"),
        }),
        ("list of spreads", &|at| match at {
            0 => "let f = x => list{0".to_string(),
            _ => format!(", ...x, {at}"),
        }),
        ("template", &|at| match at {
            0 => "let f = x => `a".to_string(),
            _ => format!("${{x}}b{at}"),
        }),
        ("raws", &|at| format!("let r{at}: int = %raw(`{at}`)\n")),
        ("asserts", &|at| format!("let a{at} = x => assert(x)\n")),
        ("entries", &|at| match at {
            0 => "let d = dict{\"a\": 0".to_string(),
            _ => format!(", \"a{at}\": {at}"),
        }),
        ("tags", &|at| format!("let x{at} = #a{at}({at}, #b)\n")),
        // One row. Two shapes are not linear on any road:
        // `private_rows_and_tags_of_an_array_cost_no_more_than_today`.
        ("tags of a type", &|at| match at {
            0 => "type t = [\n".to_string(),
            _ => format!("| #a{at}(int)\n"),
        }),
    ];
    for (shape, line) in shapes {
        let [small, large] = [1_000, 10_000].map(|n| {
            let mut text: String = (0..n).map(line).collect();
            if shape == "members" {
                text = text.replace("type t =", "type rec t =");
            }
            match shape {
                "cases" | "handlers" | "cases of exceptions" => text.push_str("| _ => 0\n}\n"),
                "entries" | "list of spreads" => text.push('}'),
                "array of spreads" | "array after a spread" => text.push(']'),
                "template" => text.push('`'),
                "elements" | "tags of a type" => text.push(']'),
                "statements" | "awaits" | "values of a module" => text.push_str("}\n"),
                _ => {}
            }
            println!("{shape} {n}");
            steps::scope(|| {
                compile_source_in_process(&text, "Case.res", "Case", &new, &registry, false, None)
                    .unwrap();
                assert!(compiled(), "{shape}");
            })
        });
        println!("{shape}: {small} {large}");
        // Whether a value of a module is hidden is asked by `rows::missing` and by the
        // publication: a binary search of the module's members each, which has at most this
        // many steps. All other steps of the shape are linear, as every other shape is whole.
        let searches = |values: u64| match shape {
            "values of a module" => 2 * values * u64::from(values.ilog2() + 1),
            _ => 0,
        };
        // What a unit costs whatever its size is no part of a line.
        let bound = 10 * (small - searches(1_000)) + searches(10_000) + 1_000;
        assert!(large <= bound, "{shape}: {small} {large}");
    }
}

/// What GenType keeps of the declarations of a unit without an annotation, for those that
/// reach it, and the notes with it (decision 177).
fn declarations(
    registry: &ModuleRegistry,
    road: CheckerChoice,
    opens: &[&str],
    text: &str,
) -> String {
    declarations_with(registry, options(road, opens, "-a"), text)
}

/// [`declarations`] of a unit compiled with `options`.
pub(super) fn declarations_with(
    registry: &ModuleRegistry,
    options: CompilerOptions,
    text: &str,
) -> String {
    use crate::gentype::main::type_declarations_of_module;
    // What GenType keeps is the process's, by the name of the unit, and two tests ask.
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _one = ONE
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    compile_for_gentype(registry, GENTYPED, options, text);
    let kept = type_declarations_of_module(GENTYPED);
    assert_eq!(kept.len(), 1, "{text}");
    format!("{:#?}", kept[0].1.decode())
}

/// The unit [`declarations`] compiles. GenType keeps the declarations by unit for the whole
/// process, so no test beside it may compile one of this name.
const GENTYPED: &str = "GentypeOfTheFork";

/// Compiles a unit GenType is to know the declarations of.
fn compile_for_gentype(
    registry: &ModuleRegistry,
    unit: &str,
    mut options: CompilerOptions,
    text: &str,
) {
    // A directory that is not there: nothing is written.
    let root = std::env::temp_dir().join("gentype-of-the-fork");
    let file = root.join(format!("src/{unit}.res"));
    let file = file.to_str().expect("a name");
    let root = root.to_str().expect("a name").to_string();
    let flags = [
        "-bs-project-root".to_string(),
        root,
        "-bs-gentype".to_string(),
    ];
    let config = crate::gentype::config::build_config_from_cli_args(None, &flags);
    options.gentype_config = Some(Arc::new(config));
    let done = compile_source_in_process(text, file, unit, &options, registry, false, None);
    done.unwrap_or_else(|error| panic!("{text}: {error}"));
}

#[test]
fn gentype_reads_the_declarations_as_they_are_written() {
    let library = Library::new(&[(
        "Far",
        "type u<'x, 'y> = {x: 'x, y: 'y}\ntype t = A\ntype mine = int\ntype again<'k> = u<'k, 'k>\nmodule N = {\n  type d<'z> = array<'z>\n}\nmodule M = N",
    )]);
    // The text, and what has to be in the answer.
    let texts = [
        ("type t<'b> = Far.u<'b, 'b>", "\"b\""),
        ("type t<'c> = Far.again<'c>", "again"),
        ("type t = Far.mine", "mine"),
        (
            "type a<'v> = Far.N.d<'v>\ntype b<'w> = Far.M.d<'w>",
            "\"w\"",
        ),
        (
            "type f<'a, 'r> = (~x: int, ~y: string=?, 'a) => 'r",
            "\"r\"",
        ),
        (
            "type f = (@as(\"other\") ~x: int) => ((int, string)) => unit",
            "Tuple",
        ),
        ("type t = (list<int> as 'l, 'l)", "\"l\""),
        // One alias twice: its two types become one node, and each keeps its path.
        ("type t = (Far.mine as 'x, int as 'x)", "mine"),
        ("type t = (int as 'x, Far.mine as 'x)", "mine"),
        (
            "type rec t<'a> = array<u<'a>> and u<'b> = {next: option<t<'b>>}",
            "\"b\"",
        ),
        (
            "type c<'p> = array<'p> constraint 'p = int\ntype d = c<Far.mine>",
            "mine",
        ),
        ("type p<_, 'n> = array<'n>", "\"n\""),
        (
            "/** said */ type t = {/** a field */ a: int, mutable c?: string}",
            "a field",
        ),
        ("type t = | A | C(int, Far.mine)", "mine"),
        ("type t", "TypeDeclaration"),
        // Tags in their order, with the attributes that name them; what they carry; types
        // taken in.
        ("type t = [#b | #a | #\"c-d\" | #1]", "c-d"),
        ("@string type t = [@as(\"other\") #a | #b]", "other"),
        ("type t = @string [@as(\"other\") #a | #b]", "other"),
        ("type t = @int [#a | @as(7) #b | #c]", "7"),
        (
            "type t = [#a(Far.mine) | #b(int, Far.mine) | #c((int, string))]",
            "mine",
        ),
        ("type t = [#z | #a(array<[#y(Far.mine)]>)]", "mine"),
        ("type r = [#a | #b]\ntype t<'q> = [r | #c('q) | r]", "\"q\""),
        (
            "type t = [#a(int => [#b])]\ntype c = A([#x | #y(Far.mine)])",
            "mine",
        ),
        ("type t = private [> #a]", "#row"),
        (
            "type rec t<'g> = private [> #a(u<'g>)] and u<'h> = private [< #b | #c('h)]",
            "u#row",
        ),
        // Only an argument nobody reads has the tag.
        ("type ph<'a> = int\ntype a = ph<[#a]>", "ph"),
    ];
    for (text, holds) in texts {
        // Without the open and with it, where a type has the name of one of `Far`.
        for opens in [&[][..], &["Far"][..]] {
            let old = declarations(&library.registry, CheckerChoice::Old, opens, text);
            let _ = (compiled(), kept());
            let new = declarations(&library.registry, CheckerChoice::New, opens, text);
            assert!(compiled(), "{text}: {:?}", kept());
            assert_eq!(old, new, "{text}");
            assert!(new.contains(holds), "{text}: {new}");
        }
    }
    // `t` is that of `Far` in the first, that of the unit in the second.
    let text = "type a = t\ntype t = string\ntype b = t";
    let old = declarations(&library.registry, CheckerChoice::Old, &["Far"], text);
    let _ = compiled();
    let new = declarations(&library.registry, CheckerChoice::New, &["Far"], text);
    assert!(compiled());
    assert_eq!(old, new);
    // Those the new checker does not take, by whichever road.
    for text in [
        "type t = {@as(\"b\") a: Far.mine}",
        "@tag(\"kind\") type t = | @as(1) A | B({x: int})",
        "type t = private Far.mine",
        "type t<'a> = private Far.N.d<'a>",
        "type t<'p, 'q> = Far.u<'p, 'q> = {x: 'p, y: 'q}",
        "type t = Far.t = A",
    ] {
        let old = declarations(&library.registry, CheckerChoice::Old, &[], text);
        let new = declarations(&library.registry, CheckerChoice::New, &[], text);
        assert_eq!(old, new, "{text}");
    }
    // In an argument nobody reads.
    for text in [
        "type ph<'a> = int\ntype a = ph<[#a({\"x\": int})]>",
        "type ph<'a> = int\ntype a = ph<{\"x\": int}>",
    ] {
        let old = declarations(&library.registry, CheckerChoice::Old, &[], text);
        let _ = compiled();
        let new = declarations(&library.registry, CheckerChoice::New, &[], text);
        assert!(compiled(), "{text}");
        assert_eq!(old, new, "{text}");
    }
}

/// 1 step a node of a written type and what `Types::convert` costs. The nested type is
/// ten times shorter: GenType's own translation copies it at each level, on both roads.
#[test]
fn written_types_are_linear() {
    let cost = |count: usize| {
        let library = Library::new(&[]);
        let wide = vec!["int"; count].join(", ");
        let depth = count / 10;
        let deep = format!("{}int{}", "array<".repeat(depth), ">".repeat(depth));
        [format!("type t = ({wide})"), format!("type t = {deep}")].map(|text| {
            steps::scope(|| {
                let _ = compiled();
                let options = options(CheckerChoice::New, &[], "-a");
                compile_for_gentype(&library.registry, "GentypeSteps", options, &text);
                assert!(compiled());
            })
        })
    };
    let run = move || {
        let (small, large) = (cost(1_000), cost(10_000));
        println!("written types: {small:?} {large:?}");
        for (small, large) in small.into_iter().zip(large) {
            assert!(large <= 10 * small + 1_000, "{small} {large}");
        }
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(run);
    thread.expect("a thread").join().expect("linear");
}
