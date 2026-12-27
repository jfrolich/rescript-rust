//! The variance and the immediacy of a group of type declarations (steps 20,
//! 21 and 23 of CHECKER_REWRITE 10.3; 10.17). (R5a-7)
//!
//! OCaml computes both for the whole group again and again, each round from
//! the results of the last, until nothing changes. Here every type of every
//! declaration has a row, a change goes only where it is read, and each of
//! the seven bits of a row or a parameter is set once.

use super::decl::{
    ABSTRACT, Decls, DeclErrorKind, IMMEDIATE, MARKED_IMMEDIATE, MEMBER_MUTABLE, PRIVATE, VARIANT,
};
use super::decl_runtime::Content;
use super::expand::{ABBREV, ExpandMode, IMMEDIATE_TYPE, MAY_NEG, MAY_POS, PLAIN_PARAMS};
use super::graph::{ARROW, CONSTR, NONE, Node, TUPLE, Ty, VAR};
use super::segment::{EXTENDED, ExtraDescriptor, RowFieldKind};
use super::unify::Checker;
use super::rows::{RowSlot, cell_mutable, cell_repr};
use super::{Declined, Stop};
use crate::fast_hash::AHashMap;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{Attribute, TypeDeclaration, Variance};

/// The bits of a variance besides `MAY_POS` and `MAY_NEG`
/// (`Variance.single`, compiler/ml/types.ml:104-111).
pub const MAY_WEAK: u8 = 4;
/// `Inj`.
pub const INJECTIVE: u8 = 8;
/// `Pos`.
pub const POS: u8 = 16;
/// `Neg`.
pub const NEG: u8 = 32;
/// `Inv`.
pub const INV: u8 = 64;
/// `Variance.full`.
pub const FULL: u8 = 127;
/// `Variance.covariant`.
pub const COVARIANT: u8 = MAY_POS | POS | INJECTIVE;
/// `Variance.conjugate Variance.covariant`.
pub const CONTRAVARIANT: u8 = MAY_NEG | NEG | INJECTIVE;

/// A type of a declaration: a row for each node, once a declaration.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Flow {
    pub ty: Ty,
    /// The last parameter this node is, as a row of [`Properties::params`];
    /// the others follow by [`Param::same`]. `NONE` for any other node.
    param: u32,
    /// The first of its rows of [`Properties::parts`]; they end where the
    /// next type's start.
    parts: u32,
    /// The variance of its occurrences so far (`visited` of
    /// `compute_variance`, compiler/ml/typedecl.ml:1072).
    variance: u8,
    /// It is on [`Properties::changed`].
    waits: bool,
    /// It was a variable when it was met: an expansion of
    /// [`Decls::held_variables`] can bind it.
    free: bool,
}

/// A part of a type: what the variance of `from` gives `to`.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Part {
    from: u32,
    to: u32,
    /// [`SAME`], [`TURNED`], or the byte of
    /// `TypeTable::occurs` that is the variance of the parameter it is the
    /// argument of.
    by: u32,
    /// The next part read through the same parameter of the group, or
    /// `NONE`.
    next: u32,
}

/// [`Part::by`]: the result of an arrow, a component of a tuple.
const SAME: u32 = NONE;
/// [`Part::by`]: a parameter of an arrow.
const TURNED: u32 = NONE - 1;
/// [`Part::by`]: a type of an `Either` tag, of which nothing is known to be
/// there: the lower bits are taken off (compiler/ml/typedecl.ml:1137-1149).
const UPPER: u32 = NONE - 2;
/// [`Part::by`]: a field that is read and written, both ways whatever the
/// object is (compiler/ml/typedecl.ml:1127-1133).
const BOTH: u32 = NONE - 3;

/// A parameter of the group, or an argument of a result that a constructor
/// states, which stands for one in that constructor (`compute_variance_gadt`,
/// compiler/ml/typedecl.ml:1284-1312).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Param {
    /// Its row of [`Properties::flows`].
    flow: u32,
    /// The parameter of the same declaration that is the same node, or
    /// `NONE`.
    same: u32,
    /// The first of the parts read through it, or `NONE`; of a parameter only.
    readers: u32,
    /// The row of the parameter: of a parameter its own, so always when no
    /// constructor states its result; of an argument of a result the one it
    /// stands for.
    of: u32,
    stated: Stated,
}

/// A declaration with a variable that is in a parameter and is none
/// ([`Decls::held_variables`]), or a constructor that states its result and has
/// one there. (R5a-8, R6c)
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Held {
    type_index: u32,
    /// The constructor's row of `Decls::members`; `NONE` for the declaration
    /// itself, so always when no constructor states its result.
    member: u32,
    /// The first of its rows of [`Properties::params`], one a parameter: for the
    /// declaration itself those of its own parameters.
    params: u32,
    /// Its rows of [`Properties::flows`].
    flows: [u32; 2],
}

/// The high half of a key of [`Properties::classes`] that starts a type: what
/// it is, with its type index or its length below. Else the high half is the
/// class so far and the low half that of the next part, or its label under
/// [`LABELLED`]. No class reaches bit 30.
const OF_NODE: u32 = NONE;
const OF_CONSTRUCTOR: u32 = NONE - 1;
const OF_TUPLE: u32 = NONE - 2;
const OF_ARROW: u32 = NONE - 3;
const OF_ROW: u32 = NONE - 4;
const LABELLED: u32 = 1 << 30;

/// The marks one walk of [`Decls::class_of`] may give, one a class.
const CLASSES: u32 = 1 << 30;

/// Bit of an entry of [`Properties::work`]: its parts are done.
const DONE: u32 = 1 << 31;

/// The scratch of [`Decls::properties`], for one group.
#[derive(Default)]
pub struct Properties {
    flows: Vec<Flow>,
    parts: Vec<Part>,
    params: Vec<Param>,
    /// Types whose variance grew after their parts read it last.
    changed: Vec<u32>,
    /// Scratch of [`Decls::held_variables`], as all below: the declarations
    /// it is for.
    held: Vec<Held>,
    /// The classes of types that are equal once expanded: from the pair of
    /// the class of a type's first parts and that of its next. A hash map
    /// because no dense index of such pairs exists.
    classes: AHashMap<u64, u32>,
    /// By class: the variance in the parameters of the types of that class.
    lower: Vec<u8>,
    /// Types still to visit, or their rows, and the classes of those done.
    work: Vec<Ty>,
    done: Vec<u32>,
    /// The expanded types whose parts are under way in [`Decls::class_of`].
    /// Kept as they were: the parts can bind them to others.
    entered: Vec<Node>,
    /// The rows of the manifest and the members of the declaration.
    roots: Vec<Ty>,
    /// Those and the rows of the types below them, each once.
    body: Vec<u32>,
    /// By row of the declaration: [`Properties::lower`] of its class.
    deduced: Vec<u8>,
    /// The types of a variant whose parts are being made.
    slots: Vec<(Ty, RowSlot)>,
    /// The names of the row [`Decls::class_of`] is at, each with its kind.
    names: Vec<[u32; 2]>,
    /// [`Decls::class_of`] met a package, which has a class of its own there
    /// although another can be equal to it: a refusal is none.
    unplaced: Option<Declined>,
}

impl Properties {
    /// Forget the group: O(1) a pool.
    pub(super) fn clear(&mut self) {
        let Properties {
            flows,
            parts,
            params,
            changed,
            held,
            classes,
            lower,
            work,
            done,
            entered,
            roots,
            body,
            deduced,
            slots,
            names,
            unplaced,
        } = self;
        flows.clear();
        parts.clear();
        params.clear();
        changed.clear();
        held.clear();
        classes.clear();
        lower.clear();
        work.clear();
        done.clear();
        entered.clear();
        roots.clear();
        body.clear();
        deduced.clear();
        slots.clear();
        names.clear();
        *unplaced = None;
    }

    /// The class of the type or part of one that `high` and `low` name. O(1).
    fn class(&mut self, high: u32, low: u32) -> u32 {
        let next = self.classes.len() as u32;
        let key = u64::from(high) << 32 | u64::from(low);
        *self.classes.entry(key).or_insert(next)
    }

    /// Every table as text.
    #[cfg(test)]
    pub(super) fn contents(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?} {} {:?} {:?} {:?} {:?}",
            self.flows,
            self.parts,
            self.params,
            self.changed,
            self.held,
            self.classes.len(),
            self.lower,
            self.work,
            self.done,
            self.deduced
        )
    }

    /// An occurrence of type `at` with a variance. O(1).
    fn raise(&mut self, at: u32, variance: u8) {
        let flow = &mut self.flows[at as usize];
        if variance & !flow.variance == 0 {
            return;
        }
        flow.variance |= variance;
        if !flow.waits {
            flow.waits = true;
            self.changed.push(at);
        }
    }

    /// Give a part what its type and the parameter have now. 1 step.
    fn read(&mut self, occurs: &[u8], part: u32) {
        #[cfg(test)]
        super::steps::tick();
        let part = self.parts[part as usize];
        let variance = self.flows[part.from as usize].variance;
        if variance == 0 {
            return;
        }
        let variance = match part.by {
            SAME => variance,
            TURNED => turned(variance),
            UPPER => variance & (MAY_POS | MAY_NEG | MAY_WEAK),
            BOTH => FULL,
            byte => argument(variance, occurs[byte as usize]),
        };
        self.raise(part.to, variance);
    }

    /// `check` of the types of a body (compiler/ml/typedecl.ml:1207-1232)
    /// from the rows on [`Properties::work`] down. `start` is the first row
    /// of the declaration. 1 step a type and a part.
    fn deduce(&mut self, start: u32) -> Result<(), Stop> {
        while let Some(at) = self.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let Flow { param, parts, variance, waits, free, .. } = self.flows[at.0 as usize];
            let lower = self.deduced[(at.0 - start) as usize];
            let positive = variance & MAY_POS != 0 && lower & POS == 0;
            let negative = variance & MAY_NEG != 0 && lower & NEG == 0;
            if waits || !(positive || negative) {
                continue;
            }
            // Nothing waits any more: the mark of a type visited.
            self.flows[at.0 as usize].waits = true;
            if free && param == NONE {
                return Err(Stop::Error);
            }
            for part in parts..self.flows[at.0 as usize + 1].parts {
                #[cfg(test)]
                super::steps::tick();
                self.work.push(Ty(self.parts[part as usize].to));
            }
        }
        Ok(())
    }

    /// [`Properties::body`]: the rows [`Properties::roots`] lead to, of a
    /// declaration whose rows are those from `start` to `end`. 1 step a type
    /// and a part.
    fn body_types(&mut self, start: u32, end: u32) {
        for flow in &mut self.flows[start as usize..end as usize] {
            flow.waits = false;
        }
        self.body.clear();
        for root in 0..self.roots.len() {
            self.body_type(self.roots[root].0);
        }
        let mut met = 0;
        while met < self.body.len() {
            #[cfg(test)]
            super::steps::tick();
            let at = self.body[met] as usize;
            met += 1;
            for part in self.flows[at].parts..self.flows[at + 1].parts {
                #[cfg(test)]
                super::steps::tick();
                self.body_type(self.parts[part as usize].to);
            }
        }
    }

    /// Row `at` joins [`Properties::body`], once. O(1).
    fn body_type(&mut self, at: u32) {
        if !std::mem::replace(&mut self.flows[at as usize].waits, true) {
            self.body.push(at);
        }
    }

    /// The end of the last type's parts. O(1).
    fn end_flows(&mut self) {
        self.flows.push(Flow {
            ty: Ty(NONE),
            param: NONE,
            parts: self.parts.len() as u32,
            variance: 0,
            waits: false,
            free: false,
        });
    }

    /// Give the parts of every type on [`Properties::changed`] what it has,
    /// until none changes. 1 step a part and a parameter for each time its
    /// type grew, at most seven.
    fn settle(&mut self, occurs: &mut [u8], first: u32) {
        while let Some(at) = self.changed.pop() {
            let flow = &mut self.flows[at as usize];
            flow.waits = false;
            let (start, mut param) = (flow.parts, flow.param);
            for part in start..self.flows[at as usize + 1].parts {
                self.read(occurs, part);
            }
            while param != NONE {
                self.grow(occurs, first, param);
                param = self.params[param as usize].same;
            }
        }
    }

    /// Row `at` of [`Properties::params`] from what its node has now; when its
    /// parameter got a bit it had not, the readers read it again. `first` is the
    /// byte of the group's first parameter. A parameter of
    /// [`Definition::Constructors`] has the union of what the constructors give it,
    /// and all when that is both ways (compiler/ml/typedecl.ml:1347-1351). 1 step,
    /// and 1 a reader then.
    fn grow(&mut self, occurs: &mut [u8], first: u32, at: u32) {
        #[cfg(test)]
        super::steps::tick();
        let param = &self.params[at as usize];
        let variance = of_parameter(self.flows[param.flow as usize].variance, param.stated);
        let byte = &mut occurs[(first + param.of) as usize];
        if variance & !*byte == 0 {
            return;
        }
        *byte |= variance;
        let constructors = param.stated.definition == Definition::Constructors;
        if constructors && *byte & POS != 0 && *byte & NEG != 0 {
            *byte = FULL;
        }
        let mut reader = self.params[param.of as usize].readers;
        while reader != NONE {
            self.read(occurs, reader);
            reader = self.parts[reader as usize].next;
        }
    }
}

/// `Variance.conjugate`. O(1).
pub fn conjugate(v: u8) -> u8 {
    v & !(MAY_POS | MAY_NEG | POS | NEG) | (v & (MAY_POS | POS)) << 1 | (v & (MAY_NEG | NEG)) >> 1
}

/// The variance of a parameter of an arrow that occurs with `v`
/// (compiler/ml/typedecl.ml:1087-1093). O(1).
pub fn turned(v: u8) -> u8 {
    let v = conjugate(v);
    if v & (MAY_POS | MAY_NEG) != 0 {
        v | MAY_WEAK
    } else {
        v
    }
}

/// The variance of an argument of a constructor that occurs with `v`, where
/// the declaration has `param` for the parameter
/// (compiler/ml/typedecl.ml:1105-1125). O(1). It never falls when `v` or
/// `param` grows.
pub fn argument(v: u8, param: u8) -> u8 {
    if v & INV != 0 && param & INJECTIVE != 0 || v & (POS | NEG) != 0 && param & INV != 0 {
        return FULL;
    }
    let may = MAY_POS | MAY_NEG;
    // `covariant` and its conjugate share `Inj`, which either side gives.
    let positive = param & v;
    let negative = param & conjugate(v);
    let weak = v & MAY_WEAK != 0 && param & may != 0 || v & may != 0 && param & MAY_WEAK != 0;
    COVARIANT & (positive | conjugate(positive))
        | CONTRAVARIANT & (negative | conjugate(negative))
        | if weak { MAY_WEAK } else { 0 }
}

/// What a declaration is, for the variance of its parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    /// An abstract type.
    None,
    /// An abbreviation: abstract, with a manifest.
    Manifest,
    /// A record or a variant (`concr`).
    Datatype,
    /// A variant with a constructor that states its result: each constructor is
    /// read as one of a private type (compiler/ml/typedecl.ml:1289, 1310).
    Constructors,
}

/// What a parameter's declaration says about it, besides its occurrences.
#[derive(Clone, Copy, Debug)]
pub struct Stated {
    /// The variance written: `+`, `-` or none.
    pub written: Variance,
    pub definition: Definition,
    /// The parameter is a variable (`Btype.is_Tvar`).
    pub variable: bool,
    pub private: bool,
}

impl Stated {
    /// The signs that are allowed (`required`, compiler/ml/typedecl.ml:
    /// 1160-1165): the one written, both without. O(1).
    fn signs(self) -> (bool, bool) {
        match self.written {
            Variance::Covariant => (true, false),
            Variance::Contravariant => (false, true),
            Variance::Invariant => (true, true),
        }
    }

    /// `Bad_variance` of a parameter whose node occurs with `v`
    /// (compiler/ml/typedecl.ml:1174-1186): it is a variable, and has a sign
    /// that is not allowed. O(1).
    pub fn refuses(self, v: u8) -> bool {
        let (positive, negative) = self.signs();
        self.variable
            && self.definition != Definition::None
            && (v & MAY_POS != 0 && !positive || v & MAY_NEG != 0 && !negative)
    }
}

/// The variance of a parameter whose node occurs with `v` in the body: the
/// end of `compute_variance_type` (compiler/ml/typedecl.ml:1235-1265), and
/// of an abstract type what is written (1325-1334). A written mark counts
/// for a private type and for a parameter that is no variable; for any
/// other it is only checked. O(1). It never loses a bit when `v` gains one:
/// `May_weak` is put to `May_neg`, which does not.
pub fn of_parameter(v: u8, stated: Stated) -> u8 {
    let (positive, negative) = stated.signs();
    // `make positive negative`.
    let made = if positive { MAY_POS } else { 0 } | if negative { MAY_NEG | MAY_WEAK } else { 0 };
    if stated.definition == Definition::None {
        return made;
    }
    let constructors = stated.definition == Definition::Constructors;
    let concrete = constructors || stated.definition == Definition::Datatype;
    let private = constructors || stated.private;
    let mut v = v;
    if private || !stated.variable {
        v |= made;
    }
    if concrete {
        v |= INJECTIVE;
        if v & POS != 0 && v & NEG != 0 {
            v = FULL;
        } else if !stated.variable {
            v |= match (positive, negative) {
                (true, true) => FULL,
                (true, false) => COVARIANT,
                _ => CONTRAVARIANT,
            };
        }
    }
    if concrete || private {
        v = v & !MAY_WEAK | if v & MAY_NEG != 0 { MAY_WEAK } else { 0 };
    }
    v
}

/// `Builtin_attributes.immediate` (compiler/ml/builtin_attributes.ml:178-181):
/// an attribute has the name, whatever its payload. One comparison an
/// attribute.
pub(super) fn is_immediate(arena: &ParseArena, attributes: &[Attribute]) -> bool {
    attributes
        .iter()
        .any(|(name, _)| arena.get_string(name.txt) == "immediate")
}

/// Whether a type is a closed polymorphic variant whose tags have no argument
/// (`maybe_pointer_type`, compiler/ml/ctype.ml:4572-4580). 1 step a tag.
pub(super) fn is_constant_variant(c: &mut Checker, ty: Ty) -> bool {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    let mut constant = true;
    let row = c.read_row(node, |_, field| {
        constant &= match field.kind {
            RowFieldKind::Present => field.first.0 == NONE,
            RowFieldKind::Either { constant, .. } => constant,
            RowFieldKind::Absent => true,
        };
    });
    constant && row.is_some_and(|(closed, _)| closed)
}

/// `is_hash` (compiler/ml/typedecl.ml:1360-1362). O(1).
fn is_hash(arena: &ParseArena, declaration: &TypeDeclaration) -> bool {
    arena.get_string(declaration.ptype_name.txt).starts_with('#')
}

impl Decls {
    /// Steps 20, 21 and 23 for the group just checked
    /// (`compute_properties_fixpoint`, compiler/ml/typedecl.ml:1385-1438,
    /// called at 1662-1672): the variance of every parameter goes to
    /// `TypeTable::occurs` and `TypeTable::injective_bits`, the immediacy to
    /// the rows. `Stop::Error` for `Bad_immediate_attribute`, and for
    /// `Bad_variance` of a parameter that is a variable, and of a variable
    /// that is in a parameter and is none ([`Decls::held_variables`]).
    /// Neither is asked of a type whose name starts with `#` (`is_hash`,
    /// 1360-1362 and 1427-1431); `@immediate` is. `Varying_anonymous`:
    /// [`Decls::check_anonymous`].
    ///
    /// OCaml's rounds only add bits, and every rule keeps the order of the
    /// variances, so they end in the least solution, which does not depend on
    /// the order of the reads (CHECKER_REWRITE 10.17).
    ///
    /// Ends: a type and a parameter are read again only when they got a bit
    /// they had not, and there are seven. Cost: 3 steps a parameter and 1 more
    /// each time it grew, 1 a type, and 1 a part, once made and once for each
    /// time its type or its parameter grew; [`Decls::immediacies`] besides.
    pub(super) fn properties(
        &mut self,
        c: &mut Checker,
        arena: &ParseArena,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        self.properties.clear();
        self.immediacies(c)?;
        let first = c.types.occurs.len() as u32;
        let base = self.rows[self.group as usize].params;
        // The types of other units that the group named first have their
        // variance already, in rows behind the group's own.
        c.types.variances.resize(c.types.rows.len(), NONE);
        c.types.injective_bits.resize(c.types.rows.len(), 0);
        for at in self.group..self.group + self.group_len {
            let row = self.rows[at as usize];
            c.types.variances[at as usize] = first + (row.params - base);
            let end = c.types.occurs.len() + usize::from(row.arity);
            c.types.occurs.resize(end, 0);
        }
        for (at, declaration) in group.iter().enumerate() {
            self.params_of(c, self.group + at as u32, declaration);
        }
        let own = self.properties.params.len();
        for at in self.group..self.group + self.group_len {
            self.flows_of(c, at, first)?;
        }
        let properties = &mut self.properties;
        properties.end_flows();
        for at in 0..properties.params.len() as u32 {
            properties.grow(&mut c.types.occurs, first, at);
        }
        properties.settle(&mut c.types.occurs, first);
        for (at, declaration) in (self.group..).zip(group) {
            let row = self.rows[at as usize];
            let signs = !is_hash(arena, declaration);
            let mut injective = 0;
            for position in 0..u32::from(row.arity) {
                #[cfg(test)]
                super::steps::tick();
                let at = row.params - base + position;
                let param = self.properties.params[at as usize];
                let variance = self.properties.flows[param.flow as usize].variance;
                if signs && param.stated.refuses(variance) {
                    return Err(Stop::Error);
                }
                if position < 32 && c.types.occurs[(first + at) as usize] & INJECTIVE != 0 {
                    injective |= 1 << position;
                }
            }
            c.types.injective_bits[at as usize] = injective;
        }
        // The arguments of stated results. No variant is a `#` type.
        let Properties { params, flows, .. } = &self.properties;
        for param in &params[own..] {
            if param.stated.refuses(flows[param.flow as usize].variance) {
                return Err(Stop::Error);
            }
        }
        let first = self.group;
        let held = &mut self.properties.held;
        held.retain(|held| !is_hash(arena, &group[(held.type_index - first) as usize]));
        if !held.is_empty() {
            // `backtrack` (1214-1222): an expansion can bind a variable.
            let token = c.g.speculate();
            self.properties.unplaced = None;
            let deduced = self.held_variables(c);
            c.restore(token);
            c.cleanup_abbrev();
            // A package below a parameter (R6d).
            deduced.map_err(|stop| match self.properties.unplaced {
                Some(reason) if stop == Stop::Error => Stop::Declined(reason),
                _ => stop,
            })?;
        }
        Ok(())
    }

    /// Of each declaration of the group with a variable that is in a
    /// parameter and is none: where the body has that variable, it can be
    /// deduced from the parameters, `Bad_variance` with the codes -1, -2 and
    /// -3 ("a type variable cannot be deduced from the type parameters";
    /// compiler/ml/typedecl.ml:1187-1234). The types of the body are read
    /// from its roots down: one that occurs with no more than the variance of
    /// the types of the parameters that are equal to it once expanded is
    /// deduced and not entered; a variable that is not is the error.
    ///
    /// OCaml compares every type of the body with every one of the
    /// parameters (`Ctype.equal`, 1217-1221). Here the types that are equal
    /// have one class ([`Decls::class_of`]), which is asked only when the
    /// nodes the body has from the parameters are not enough. A use of a type
    /// of the group in a parameter can bind a variable of the body when it is
    /// expanded (`constraint 'p = s<'y>` with `s<'q> = int constraint 'q =
    /// int`: `'y` is `int`, and so is `s<'y>`). What is bound counts for that
    /// type of the parameters alone, so those are compared one by one.
    ///
    /// Cost: 4 steps a type of the declaration and 1 a part; then, of a
    /// declaration those do not settle, [`Decls::class_of`] of each type,
    /// which expands it; and of one that does not settle either and has such
    /// uses, that of each type of the body for each type of the parameters that
    /// holds one. OCaml has that product for every declaration with such a
    /// variable, over the types of the body that `check` meets (1208-1232).
    #[cold]
    fn held_variables(&mut self, c: &mut Checker) -> Result<(), Stop> {
        for at in 0..self.properties.held.len() {
            let held = &self.properties.held[at];
            let (type_index, member, params) = (held.type_index, held.member, held.params);
            let [start, end] = held.flows;
            let arity = self.rows[type_index as usize].arity;
            // The types of the parameters, with the variance written (1196-1205).
            let marks = self.marks(c.g.nodes.len() as u32);
            let seeds = self.properties.flows.len() as u32;
            for at in params..params + u32::from(arity) {
                #[cfg(test)]
                super::steps::tick();
                let param = &self.properties.params[at as usize];
                let (flow, stated) = (param.flow, param.stated);
                if stated.variable {
                    continue;
                }
                let ty = self.properties.flows[flow as usize].ty;
                let flow = self.flow(c, marks, seeds, ty);
                let variance = match stated.signs() {
                    (true, true) => FULL,
                    (true, false) => COVARIANT,
                    _ => CONTRAVARIANT,
                };
                self.properties.raise(flow, variance);
            }
            self.parts_of_flows(c, marks, seeds, NONE);
            let ends = self.properties.flows.len() as u32;
            self.properties.end_flows();
            self.properties.settle(&mut c.types.occurs, NONE);

            // By node first, which expands nothing: a type of the body that is
            // a node of the parameters is deduced by any test below too.
            self.properties.deduced.resize((end - start) as usize, 0);
            let nodes = self.marks(ends - seeds);
            for at in seeds..ends {
                let ty = self.properties.flows[at as usize].ty;
                *self.mark(c, ty) = nodes + (at - seeds);
            }
            for at in start..end {
                #[cfg(test)]
                super::steps::tick();
                let ty = self.properties.flows[at as usize].ty;
                if let Some(met) = self.mark(c, ty).checked_sub(nodes) {
                    let variance = self.properties.flows[(seeds + met) as usize].variance;
                    self.properties.deduced[(at - start) as usize] = variance;
                } else if member != NONE {
                    // An existential: it is in no parameter (`fvl`).
                    self.properties.flows[at as usize].free = false;
                }
            }
            self.body_rows(c, type_index, member, start, end);
            if self.deduce_body(start, end).is_ok() {
                self.properties.deduced.clear();
                continue;
            }

            // A use that binds a variable (`Decls::binds`) is a type of its own
            // here; what it binds counts below.
            self.properties.deduced.clear();
            self.properties.lower.clear();
            self.properties.classes.clear();
            let classes = self.marks(CLASSES);
            for at in seeds..ends {
                let Flow { ty, variance, .. } = self.properties.flows[at as usize];
                let class = self.class_of(c, classes, ty, false)? as usize;
                let lower = &mut self.properties.lower;
                if class >= lower.len() {
                    lower.resize(class + 1, 0);
                }
                lower[class] |= variance;
            }
            for at in start..end {
                let ty = self.properties.flows[at as usize].ty;
                let class = self.class_of(c, classes, ty, false)?;
                let lower = self.properties.lower.get(class as usize);
                let lower = lower.copied().unwrap_or(0);
                self.properties.deduced.push(lower);
            }
            self.give_back(classes);
            let deduced = self.deduce_body(start, end);
            if deduced.is_ok() {
                self.properties.deduced.clear();
                continue;
            }
            if !self.binding_seeds(c, seeds, ends) {
                return deduced;
            }

            // What a type of the parameters binds holds while it is compared,
            // and no longer (`eqtype_list`, ctype.ml).
            self.properties.body_types(start, end);
            for at in seeds..ends {
                #[cfg(test)]
                super::steps::tick();
                let Flow { ty, variance, waits, .. } = self.properties.flows[at as usize];
                if !waits {
                    continue;
                }
                let token = c.g.speculate();
                let compared = self.deduce_by(c, ty, variance, start);
                c.restore(token);
                c.cleanup_abbrev();
                compared?;
            }
            self.deduce_body(start, end)?;
            self.properties.deduced.clear();
        }
        Ok(())
    }

    /// The types of [`Properties::body`] equal to `ty`, a type of the
    /// parameters, are deduced with `variance`. [`Decls::class_of`] of each.
    fn deduce_by(&mut self, c: &mut Checker, ty: Ty, variance: u8, start: u32) -> Result<(), Stop> {
        let classes = self.marks(CLASSES);
        let class = self.class_of(c, classes, ty, true)?;
        for index in 0..self.properties.body.len() {
            let at = self.properties.body[index];
            let ty = self.properties.flows[at as usize].ty;
            if self.class_of(c, classes, ty, true)? == class {
                self.properties.deduced[(at - start) as usize] |= variance;
            }
        }
        self.give_back(classes);
        Ok(())
    }

    /// [`Properties::roots`]: the rows of the arguments of constructor `member`,
    /// or, without one, of the manifest and of the members of a declaration that
    /// state no result; its rows are those from `start` to `end`. 1 step a type,
    /// O(members).
    fn body_rows(&mut self, c: &mut Checker, type_index: u32, member: u32, start: u32, end: u32) {
        let row = self.rows[type_index as usize];
        let marks = self.marks(end - start);
        for at in start..end {
            #[cfg(test)]
            super::steps::tick();
            let ty = self.properties.flows[at as usize].ty;
            *self.mark(c, ty) = marks + (at - start);
        }
        let mut roots = std::mem::take(&mut self.properties.roots);
        roots.clear();
        if member != NONE {
            roots.extend_from_slice(&self.types[self.members[member as usize].types()]);
        } else {
            if row.manifest.0 != NONE {
                roots.push(row.manifest);
            }
            for member in
                &self.members[row.members as usize..(row.members + row.member_len) as usize]
            {
                if member.stated().is_none() {
                    roots.extend_from_slice(&self.types[member.types()]);
                }
            }
        }
        for ty in &mut roots {
            let node = c.g.repr(*ty);
            ty.0 = start + (*self.mark(c, node) - marks);
        }
        self.properties.roots = roots;
    }

    /// [`Properties::deduce`] from [`Properties::roots`] down, for the rows
    /// from `start` to `end`. 1 step a type.
    fn deduce_body(&mut self, start: u32, end: u32) -> Result<(), Stop> {
        let Properties { flows, work, roots, .. } = &mut self.properties;
        for flow in &mut flows[start as usize..end as usize] {
            flow.waits = false;
        }
        work.clear();
        work.extend_from_slice(roots);
        let deduced = self.properties.deduce(start);
        // A refusal leaves types there, and `class_of` uses it next.
        self.properties.work.clear();
        deduced
    }

    /// The marks of the classes no type has are given back. O(1).
    fn give_back(&mut self, classes: u32) {
        self.next_mark = classes + 1 + self.properties.classes.len() as u32;
    }

    /// O(1): the expansion of this use can bind a variable of it: its type is
    /// one of the group whose parameters are no distinct variables. The
    /// annotation has unified a use of an earlier type with its parameters.
    fn binds(&self, c: &Checker, node: Node) -> bool {
        node.tag() == CONSTR
            && (self.group..self.group + self.group_len).contains(&node.a)
            && c.types.info(node.a).reserved & PLAIN_PARAMS == 0
            && c.types.info(node.a).flags & ABBREV != 0
    }

    /// `Checker::expand_head`, but for a use that [`Decls::binds`]: that is
    /// where it stops, and `true`.
    fn expand_unbound(&self, c: &mut Checker, ty: Ty) -> (Ty, bool) {
        let mut head = c.g.repr(ty);
        while !self.binds(c, c.g.nodes[head.0 as usize]) {
            let next = c.expand_once(head, ExpandMode::Safe).unwrap_or(Ty(NONE));
            if next.0 == NONE {
                return (head, false);
            }
            head = c.g.repr(next);
        }
        (head, true)
    }

    /// [`Flow::waits`] of the types of the parameters, the rows from `seeds`
    /// to `ends`, that hold a use [`Decls::binds`] is true of; whether there
    /// is one. A round is 1 step a type and a part; there is another only
    /// for a type met before one that holds it.
    fn binding_seeds(&mut self, c: &Checker, seeds: u32, ends: u32) -> bool {
        let mut any = false;
        for at in seeds..ends {
            #[cfg(test)]
            super::steps::tick();
            let ty = self.properties.flows[at as usize].ty;
            let binds = self.binds(c, c.g.nodes[ty.0 as usize]);
            self.properties.flows[at as usize].waits = binds;
            any |= binds;
        }
        let mut again = any;
        while std::mem::take(&mut again) {
            for at in (seeds..ends).rev() {
                #[cfg(test)]
                super::steps::tick();
                let Properties { flows, parts, .. } = &mut self.properties;
                let own = flows[at as usize].parts..flows[at as usize + 1].parts;
                if !flows[at as usize].waits
                    && own.into_iter().any(|part| flows[parts[part as usize].to as usize].waits)
                {
                    flows[at as usize].waits = true;
                    again = true;
                }
            }
        }
        any
    }

    /// The class of a type: two types have one when they are equal once
    /// expanded (`Ctype.equal`, no renaming), so that a variable has its own.
    /// So has a polymorphic type, which no constraint has, and a package
    /// ([`Properties::unplaced`]); an object or a variant has that of its names
    /// and their types, whatever their order; and, unless `binding`, a use that
    /// [`Decls::binds`], which is not expanded then. `marks` and the class
    /// above it is the mark of a type whose class is known.
    ///
    /// A type that holds itself is refused: an expansion here can bind one so
    /// (`type rec t<'a, 'b> = ('b, 'x) constraint 'a = u<option<'x>, 'b> and
    /// u<'a, 'b> = 'b constraint 'a = t<array<'b>, 'b>`), and OCaml's
    /// `check_well_founded` (typedecl.ml:933-986) goes through the same ones.
    ///
    /// 2 steps a type and one a part, once a walk of
    /// [`Decls::held_variables`], and the expansions. A stack, no recursion;
    /// ends, since a type whose parts are under way is not entered again.
    fn class_of(
        &mut self,
        c: &mut Checker,
        marks: u32,
        root: Ty,
        binding: bool,
    ) -> Result<u32, Stop> {
        let bottom = self.properties.done.len();
        self.properties.work.push(root);
        while let Some(ty) = self.properties.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let left = ty.0 & DONE != 0;
            let ty = c.g.repr(Ty(ty.0 & !DONE));
            let known = *self.mark(c, ty);
            // What an expansion below it binds can make a type one with
            // another that is done: its parts are still taken off then.
            if known > marks && !left {
                self.properties.done.push(known - marks - 1);
                continue;
            }
            if known == marks && !left {
                return Err(Stop::Error);
            }
            // Step 18 found every use to be an instance: no clash.
            let (head, opaque) = match binding {
                _ if left => (ty, false),
                true => (c.expand_head(ty, ExpandMode::Safe).unwrap_or(ty), false),
                false => self.expand_unbound(c, ty),
            };
            let node = match left {
                true => self.properties.entered.pop().expect("a type under way"),
                false => c.g.nodes[head.0 as usize],
            };
            let row = c.breaks_cycles(node);
            let unplaced = if row { None } else { c.unplaced(node) };
            // A field of an object is no type of a parameter: a class of its own.
            if unplaced == Some(Declined::PackageType) {
                self.properties.unplaced = unplaced;
            }
            let opaque = opaque || unplaced.is_some();
            if row {
                let mut types = Vec::new();
                let object = c.extras.descriptors[node.a as usize] == ExtraDescriptor::Object;
                let mut class = self.properties.class(OF_ROW, u32::from(object));
                let mut names = std::mem::take(&mut self.properties.names);
                self.row_class(c, node, &mut types, |name, kind| names.push([name, kind]));
                if !left && !types.is_empty() {
                    self.properties.entered.push(node);
                    self.properties.work.push(Ty(ty.0 | DONE));
                    self.properties.work.append(&mut types);
                    names.clear();
                    self.properties.names = names;
                    continue;
                }
                for [name, kind] in names.drain(..) {
                    class = self.properties.class(class | LABELLED, name);
                    class = self.properties.class(class | LABELLED, kind);
                }
                self.properties.names = names;
                for _ in types {
                    let part = self.properties.done.pop().expect("a class a part");
                    class = self.properties.class(class, part);
                }
                *self.mark(c, ty) = marks + 1 + class;
                self.properties.done.push(class);
                continue;
            }
            let mut parts = 0;
            while !left && !opaque && let Some(part) = c.child(node, parts) {
                if parts == 0 {
                    // Under way.
                    *self.mark(c, ty) = marks;
                    self.properties.entered.push(node);
                    self.properties.work.push(Ty(ty.0 | DONE));
                }
                self.properties.work.push(part);
                parts += 1;
            }
            if parts != 0 {
                continue;
            }
            let mut class = match node.tag() {
                _ if opaque => self.properties.class(OF_NODE, head.0),
                CONSTR => self.properties.class(OF_CONSTRUCTOR, node.a),
                TUPLE => self.properties.class(OF_TUPLE, node.arity()),
                ARROW => self.properties.class(OF_ARROW, node.arity()),
                _ => self.properties.class(OF_NODE, head.0),
            };
            let mut at = 0;
            while left && c.child(node, at).is_some() {
                #[cfg(test)]
                super::steps::tick();
                // The last part was pushed last, so it was done first.
                let part = self.properties.done.pop().expect("a class a part");
                class = self.properties.class(class, part);
                if node.tag() == ARROW && at < node.arity() {
                    let label = c.g.params[(node.b + at) as usize].label;
                    class = self.properties.class(class | LABELLED, label);
                }
                at += 1;
            }
            *self.mark(c, ty) = marks + 1 + class;
            self.properties.done.push(class);
        }
        debug_assert_eq!(self.properties.done.len(), bottom + 1);
        Ok(self.properties.done.pop().expect("the class of the root"))
    }

    /// Whether every declaration of the group is immediate
    /// (`compute_immediacy`, compiler/ml/typedecl.ml:1361-1380), and
    /// `Bad_immediate_attribute` for one that says so and is not (1420-1426).
    /// A variant is when every constructor is a constant; an abstract type
    /// when it says so; an abbreviation when the type its manifest names is,
    /// and that one is done before it ([`super::decl_checks::Checks::finished`]),
    /// or when it is a closed variant whose tags have no argument.
    /// `type t = |` is no syntax, so no variant without constructors gets here;
    /// OCaml's `_ :: _` (1373) does not take one either. 3 steps a declaration,
    /// 1 a tag of a manifest that is a variant, and a binary search of the
    /// declarations that say what they are at run time; O(members) for a variant
    /// with stated results.
    fn immediacies(&mut self, c: &mut Checker) -> Result<(), Stop> {
        let group = self.group..self.group + self.group_len;
        for type_index in group.clone() {
            #[cfg(test)]
            super::steps::tick();
            let row = self.rows[type_index as usize];
            let immediate = match row.kind {
                VARIANT if row.states_results() => self.members
                    [row.members as usize..(row.members + row.member_len) as usize]
                    .iter()
                    .all(|member| member.types().is_empty()),
                VARIANT => row.member_len != 0 && self.types_of(row).is_empty(),
                ABSTRACT => row.manifest.0 == NONE && row.flags & MARKED_IMMEDIATE != 0,
                _ => false,
            };
            if immediate {
                self.set_immediate(c, type_index);
            }
        }
        // An unboxed type is what its content is (1368-1372), which is no
        // abbreviation and not unboxed: it is known by now.
        let first = group.start;
        let rows = self
            .represented
            .partition_point(|row| row.type_index < first);
        for at in rows..self.represented.len() {
            #[cfg(test)]
            super::steps::tick();
            let row = &self.represented[at];
            let immediate = match row.content {
                Content::Constructor(at) => c.types.info(at).reserved & IMMEDIATE_TYPE != 0,
                Content::Constant => true,
                Content::Pointer => false,
            };
            if immediate {
                self.set_immediate(c, row.type_index);
            }
        }
        for at in 0..self.checks.finished.len() {
            #[cfg(test)]
            super::steps::tick();
            let type_index = self.checks.finished[at];
            let manifest = c.g.repr(self.rows[type_index as usize].manifest);
            let node = c.g.nodes[manifest.0 as usize];
            // `maybe_pointer_type` (compiler/ml/ctype.ml:4559-4581).
            let immediate = match node.tag() {
                CONSTR => c.types.info(node.a).reserved & IMMEDIATE_TYPE != 0,
                _ => is_constant_variant(c, manifest),
            };
            if immediate {
                self.set_immediate(c, type_index);
            }
        }
        for row in &self.rows[group.start as usize..group.end as usize] {
            #[cfg(test)]
            super::steps::tick();
            if row.flags & (IMMEDIATE | MARKED_IMMEDIATE) == MARKED_IMMEDIATE {
                return Err(Stop::Error);
            }
        }
        Ok(())
    }

    /// O(1).
    fn set_immediate(&mut self, c: &mut Checker, type_index: u32) {
        self.rows[type_index as usize].flags |= IMMEDIATE;
        c.types.rows[type_index as usize].reserved |= IMMEDIATE_TYPE;
    }

    /// The rows of the parameters of one declaration, without their types.
    /// 1 step a parameter.
    fn params_of(&mut self, c: &mut Checker, type_index: u32, declaration: &TypeDeclaration) {
        let row = self.rows[type_index as usize];
        let definition = match row.kind {
            ABSTRACT if row.manifest.0 == NONE => Definition::None,
            ABSTRACT => Definition::Manifest,
            _ if row.states_results() => Definition::Constructors,
            _ => Definition::Datatype,
        };
        for (position, &(_, written)) in declaration.ptype_params.iter().enumerate() {
            #[cfg(test)]
            super::steps::tick();
            let param = c.g.repr(self.params[row.params as usize + position]);
            self.properties.params.push(Param {
                flow: NONE,
                same: NONE,
                readers: NONE,
                of: self.properties.params.len() as u32,
                stated: Stated {
                    written,
                    definition,
                    variable: c.g.nodes[param.0 as usize].tag() == VAR,
                    private: row.flags & PRIVATE != 0,
                },
            });
        }
    }

    /// The types of one declaration and their parts (`compute_variance`,
    /// compiler/ml/typedecl.ml:1074-1164), and the variance the body starts
    /// with: covariant, and a mutable field both ways (`for_constr`,
    /// 1280-1286, 1354-1359). `first` is the byte of the group's first
    /// parameter. A declaration with a variable that is no parameter is
    /// [`Held`]: every variable is below a parameter (step 15), so it is one
    /// of `fvl` (1190-1194). A constructor that states its result has rows of its
    /// own ([`Decls::stated_flows`]). 1 step a member's type, and
    /// [`Decls::parts_of_flows`].
    fn flows_of(&mut self, c: &mut Checker, type_index: u32, first: u32) -> Result<(), Stop> {
        let row = self.rows[type_index as usize];
        let base = self.rows[self.group as usize].params;
        // A node's mark is this one and the number of its row in the
        // declaration, and there are no more rows than nodes.
        let marks = self.marks(c.g.nodes.len() as u32);
        let start = self.properties.flows.len() as u32;
        for at in row.params - base..row.params - base + u32::from(row.arity) {
            let node = self.params[(base + at) as usize];
            let flow = self.flow(c, marks, start, node);
            let param = &mut self.properties.params[at as usize];
            param.flow = flow;
            param.same = std::mem::replace(&mut self.properties.flows[flow as usize].param, at);
        }
        if row.manifest.0 != NONE {
            let flow = self.flow(c, marks, start, row.manifest);
            self.properties.raise(flow, COVARIANT);
        }
        for at in row.members..row.members + row.member_len {
            let member = self.members[at as usize];
            if member.stated().is_some() {
                continue;
            }
            let mutable = member.flags & MEMBER_MUTABLE != 0;
            for at in member.types() {
                let flow = self.flow(c, marks, start, self.types[at]);
                let variance = if mutable { FULL } else { COVARIANT };
                self.properties.raise(flow, variance);
            }
        }
        if self.parts_of_flows(c, marks, start, first) {
            let end = self.properties.flows.len() as u32;
            self.properties.held.push(Held {
                type_index,
                member: NONE,
                params: row.params - base,
                flows: [start, end],
            });
        }
        if row.states_results() {
            for at in row.members..row.members + row.member_len {
                self.stated_flows(c, type_index, at, first)?;
            }
        }
        Ok(())
    }

    /// The types of a constructor that states its result
    /// (`compute_variance_gadt`, compiler/ml/typedecl.ml:1291-1311): the arguments
    /// of the result are its parameters. 1 step a parameter and an argument,
    /// [`Decls::check_anonymous`] and [`Decls::parts_of_flows`]. (R6c)
    fn stated_flows(
        &mut self,
        c: &mut Checker,
        type_index: u32,
        member: u32,
        first: u32,
    ) -> Result<(), Stop> {
        let row = self.members[member as usize];
        let Some(result) = row.stated() else {
            return Ok(());
        };
        let own = self.rows[type_index as usize].params - self.rows[self.group as usize].params;
        let result = c.g.repr(self.types[result]);
        let result = c.g.nodes[result.0 as usize];
        self.check_anonymous(c, type_index, own, result)?;
        let marks = self.marks(c.g.nodes.len() as u32);
        let start = self.properties.flows.len() as u32;
        let params = self.properties.params.len() as u32;
        let mut variables = true;
        for at in 0..result.arity() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(c.g.lists[(result.b + 1 + at) as usize]);
            let variable = c.g.nodes[ty.0 as usize].tag() == VAR;
            variables &= variable;
            let flow = self.flow(c, marks, start, ty);
            let same =
                std::mem::replace(&mut self.properties.flows[flow as usize].param, params + at);
            let stated = self.properties.params[(own + at) as usize].stated;
            self.properties.params.push(Param {
                flow,
                same,
                readers: NONE,
                of: own + at,
                stated: Stated { variable, ..stated },
            });
        }
        for at in row.types() {
            let flow = self.flow(c, marks, start, self.types[at]);
            self.properties.raise(flow, COVARIANT);
        }
        // Without a type among the arguments of the result there is no variable
        // to deduce (1190-1194), only existentials.
        if self.parts_of_flows(c, marks, start, first) && !variables {
            let end = self.properties.flows.len() as u32;
            self.properties.held.push(Held {
                type_index,
                member,
                params,
                flows: [start, end],
            });
        }
        Ok(())
    }

    /// `Varying_anonymous` (compiler/ml/typedecl.ml:1270-1275, 1294-1308): where the
    /// declaration writes `+` or `-`, the result has a variable that no other
    /// argument of it has. `own` is the first of the declaration's rows of
    /// [`Properties::params`], `result` the node of the result.
    ///
    /// O(parameters) without a sign; else 1 step a node of the result. OCaml
    /// looks through the variables of all the others for each. (R6c)
    fn check_anonymous(
        &mut self,
        c: &mut Checker,
        type_index: u32,
        own: u32,
        result: Node,
    ) -> Result<(), Stop> {
        let arity = result.arity();
        let signed = |decls: &Decls, at: u32| {
            decls.properties.params[(own + at) as usize].stated.written != Variance::Invariant
        };
        if !(0..arity).any(|at| signed(self, at)) {
            return Ok(());
        }
        let marks = self.marks(2);
        let (signs, met) = (marks, marks + 1);
        let mut work = std::mem::take(&mut self.properties.work);
        let mut varying = false;
        for at in 0..arity {
            let ty = c.g.repr(c.g.lists[(result.b + 1 + at) as usize]);
            if !signed(self, at) {
                work.push(ty);
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            varying |= c.g.nodes[ty.0 as usize].tag() != VAR;
            varying |= std::mem::replace(self.mark(c, ty), signs) == signs;
        }
        while !varying && let Some(ty) = work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(ty);
            let before = std::mem::replace(self.mark(c, ty), met);
            varying = before == signs;
            if before == met {
                continue;
            }
            let node = c.g.nodes[ty.0 as usize];
            if node.head & EXTENDED != 0
                && matches!(
                    c.extras.descriptors[node.a as usize],
                    ExtraDescriptor::Variant(_)
                )
            {
                c.each_row_type(node, |ty, _| work.push(ty));
                continue;
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                work.push(child);
                at += 1;
            }
        }
        work.clear();
        self.properties.work = work;
        if varying {
            let loc = self.rows[type_index as usize].loc;
            return Err(self.refuse(DeclErrorKind::VaryingAnonymous, loc, Ty(NONE), Ty(NONE)));
        }
        Ok(())
    }

    /// The parts of the types from row `start` on, whose marks start at
    /// `marks`, and of those, until no new type is met; whether one is a
    /// variable that is no parameter. 1 step a type and a part.
    fn parts_of_flows(&mut self, c: &mut Checker, marks: u32, start: u32, first: u32) -> bool {
        let mut held = false;
        let mut from = start;
        while let Some(&Flow { ty, param, .. }) = self.properties.flows.get(from as usize) {
            #[cfg(test)]
            super::steps::tick();
            self.properties.flows[from as usize].parts = self.properties.parts.len() as u32;
            let node = c.g.nodes[ty.0 as usize];
            held |= node.tag() == VAR && param == NONE;
            // The byte of the constructor's first parameter. Every type has
            // its bytes: the predefined ones, those of other units and of
            // earlier groups from before, those of this group from above. The
            // `Not_found` of `Env.find_type` (1125), a type whose unit is not
            // there, declines (`Declined::MissingType`).
            let bytes = match node.tag() {
                CONSTR => c.types.variances[node.a as usize],
                _ => NONE,
            };
            debug_assert!(node.tag() != CONSTR || bytes != NONE);
            let extra = match node.head & EXTENDED {
                0 => None,
                _ => Some(c.extras.descriptors[node.a as usize]),
            };
            // The slice that builds packages gives them their rule (R6d).
            debug_assert!(!matches!(extra, Some(ExtraDescriptor::Package(_))));
            if matches!(extra, Some(ExtraDescriptor::Variant(_))) {
                let mut types = std::mem::take(&mut self.properties.slots);
                c.each_row_type(node, |ty, slot| types.push((ty, slot)));
                for (ty, slot) in types.drain(..) {
                    #[cfg(test)]
                    super::steps::tick();
                    let by = match slot {
                        RowSlot::Present | RowSlot::More => SAME,
                        RowSlot::Either => UPPER,
                        // `row_name` is not read.
                        RowSlot::Argument => continue,
                    };
                    let to = self.flow(c, marks, start, ty);
                    self.properties.parts.push(Part { from, to, by, next: NONE });
                }
                self.properties.slots = types;
                from += 1;
                continue;
            }
            let settable = match extra {
                Some(ExtraDescriptor::Field { mutability, .. }) => {
                    cell_mutable(&c.g, cell_repr(&c.g, Ty(mutability)))
                }
                _ => false,
            };
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                #[cfg(test)]
                super::steps::tick();
                if node.tag() == CONSTR
                    && c.types.constrained(node.a, at)
                    && self.is_new_variable(c, node.a, child, marks)
                {
                    at += 1;
                    continue;
                }
                let by = match node.tag() {
                    ARROW if at < node.arity() => TURNED,
                    CONSTR => bytes + at,
                    _ if settable && at == 0 => BOTH,
                    _ => SAME,
                };
                let to = self.flow(c, marks, start, child);
                let mut next = NONE;
                if node.tag() == CONSTR && by >= first {
                    let param = &mut self.properties.params[(by - first) as usize];
                    next =
                        std::mem::replace(&mut param.readers, self.properties.parts.len() as u32);
                }
                self.properties.parts.push(Part { from, to, by, next });
                at += 1;
            }
            from += 1;
        }
        self.next_mark = marks + (from - start);
        held
    }

    /// O(1): `child` is a new variable in an argument of an earlier type that
    /// names itself in a constraint ([`Decls::names_itself`]), met by no type
    /// whose marks start at `marks`. OCaml has no variable there.
    fn is_new_variable(&mut self, c: &mut Checker, type_index: u32, child: Ty, marks: u32) -> bool {
        if c.types.info(type_index).reserved & PLAIN_PARAMS != 0
            || type_index >= self.group
            || !self.names_itself(type_index)
        {
            return false;
        }
        let child = c.g.repr(child);
        c.g.nodes[child.0 as usize].tag() == VAR && *self.mark(c, child) < marks
    }

    /// O(1) amortized: the row of a node of the declaration whose rows start
    /// at `start` and whose marks at `marks`, made when it is first met.
    fn flow(&mut self, c: &mut Checker, marks: u32, start: u32, ty: Ty) -> u32 {
        let ty = c.g.repr(ty);
        let count = self.properties.flows.len() as u32;
        let mark = self.mark(c, ty);
        if *mark >= marks {
            return start + (*mark - marks);
        }
        *mark = marks + (count - start);
        self.properties.flows.push(Flow {
            ty,
            param: NONE,
            parts: 0,
            variance: 0,
            waits: false,
            free: c.g.nodes[ty.0 as usize].tag() == VAR,
        });
        count
    }
}
