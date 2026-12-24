//! The variance and the immediacy of a group of type declarations (steps 20,
//! 21 and 23 of CHECKER_REWRITE 10.3; 10.17). (R5a-7)
//!
//! OCaml computes both for the whole group again and again, each round from
//! the results of the last, until nothing changes. Here every type of every
//! declaration has a row, a change goes only where it is read, and each of
//! the seven bits of a row or a parameter is set once.

use super::decl::{
    ABSTRACT, Decls, IMMEDIATE, MARKED_IMMEDIATE, MEMBER_MUTABLE, PRIVATE, VARIANT,
};
use super::expand::{ExpandMode, IMMEDIATE_TYPE, MAY_NEG, MAY_POS, PLAIN_PARAMS};
use super::graph::{ARROW, CONSTR, NONE, TUPLE, Ty, VAR};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::unify::Checker;
use super::Stop;
use crate::fast_hash::AHashMap;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{Attribute, Payload, TypeDeclaration, Variance};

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

/// A parameter of the group.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Param {
    /// Its row of [`Properties::flows`].
    flow: u32,
    /// The parameter of the same declaration that is the same node, or
    /// `NONE`.
    same: u32,
    /// The first of the parts read through it, or `NONE`.
    readers: u32,
    stated: Stated,
}

/// A declaration with a variable that is in a parameter and is none
/// ([`Decls::held_variables`]). (R5a-8)
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Held {
    type_index: u32,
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
const LABELLED: u32 = 1 << 30;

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
    /// By row of the declaration: [`Properties::lower`] of its class.
    deduced: Vec<u8>,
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
            deduced,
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
        deduced.clear();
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
            byte => argument(variance, occurs[byte as usize]),
        };
        self.raise(part.to, variance);
    }

    /// `check` of the types of a body (compiler/ml/typedecl.ml:1207-1232)
    /// from the rows on [`Properties::work`] down. `start` is the first row
    /// of the declaration. 1 step a type and a part.
    fn deduce(&mut self, c: &Checker, start: u32) -> Result<(), Stop> {
        while let Some(at) = self.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let Flow { ty, param, parts, variance, waits } = self.flows[at.0 as usize];
            let lower = self.deduced[(at.0 - start) as usize];
            let positive = variance & MAY_POS != 0 && lower & POS == 0;
            let negative = variance & MAY_NEG != 0 && lower & NEG == 0;
            if waits || !(positive || negative) {
                continue;
            }
            // Nothing waits any more: the mark of a type visited.
            self.flows[at.0 as usize].waits = true;
            if c.g.nodes[ty.0 as usize].tag() == VAR && param == NONE {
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

    /// The end of the last type's parts. O(1).
    fn end_flows(&mut self) {
        self.flows.push(Flow {
            ty: Ty(NONE),
            param: NONE,
            parts: self.parts.len() as u32,
            variance: 0,
            waits: false,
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

    /// Parameter `at` of the group from what its node has now; when it got a
    /// bit it had not, its readers read it again. `first` is the byte of the
    /// group's first parameter. 1 step, and 1 a reader then.
    fn grow(&mut self, occurs: &mut [u8], first: u32, at: u32) {
        #[cfg(test)]
        super::steps::tick();
        let param = self.params[at as usize];
        let variance = of_parameter(self.flows[param.flow as usize].variance, param.stated);
        let byte = &mut occurs[(first + at) as usize];
        if variance & !*byte == 0 {
            return;
        }
        *byte |= variance;
        let mut reader = param.readers;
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
    let concrete = stated.definition == Definition::Datatype;
    let mut v = v;
    if stated.private || !stated.variable {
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
    if concrete || stated.private {
        v = v & !MAY_WEAK | if v & MAY_NEG != 0 { MAY_WEAK } else { 0 };
    }
    v
}

/// Whether the attributes of a declaration are one `@immediate`, which has
/// no payload (`Builtin_attributes.immediate` reads the name only, and the
/// row keeps no more). O(1).
pub(super) fn is_immediate(arena: &ParseArena, attributes: &[Attribute]) -> bool {
    matches!(attributes, [(name, Payload::PStr(items))]
        if items.is_empty() && arena.get_string(name.txt) == "immediate")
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
    /// `Varying_anonymous` needs a stated result (R6c). Neither is asked of
    /// a type whose name starts with `#` (`is_hash`, 1360-1362 and
    /// 1427-1431); `@immediate` is.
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
        for at in self.group..self.group + self.group_len {
            self.flows_of(c, at, first);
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
        let first = self.group;
        let held = &mut self.properties.held;
        held.retain(|held| !is_hash(arena, &group[(held.type_index - first) as usize]));
        if !held.is_empty() {
            // `backtrack` (1214-1222): an expansion can bind a variable.
            let token = c.g.speculate();
            let deduced = self.held_variables(c);
            c.restore(token);
            c.cleanup_abbrev();
            deduced?;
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
    /// nodes the body has from the parameters are not enough.
    ///
    /// Cost: 4 steps a type of the declaration and 1 a part; then, of a
    /// declaration those do not settle, [`Decls::class_of`] of each type,
    /// which expands it.
    #[cold]
    fn held_variables(&mut self, c: &mut Checker) -> Result<(), Stop> {
        let base = self.rows[self.group as usize].params;
        for at in 0..self.properties.held.len() {
            let Held {
                type_index,
                flows: [start, end],
            } = self.properties.held[at];
            let row = self.rows[type_index as usize];
            // The types of the parameters, with the variance written (1196-1205).
            let marks = self.marks(c.g.nodes.len() as u32);
            let seeds = self.properties.flows.len() as u32;
            for at in row.params..row.params + u32::from(row.arity) {
                #[cfg(test)]
                super::steps::tick();
                let stated = self.properties.params[(at - base) as usize].stated;
                if stated.variable {
                    continue;
                }
                let flow = self.flow(c, marks, seeds, self.params[at as usize]);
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
                }
            }
            let deduced = self.deduce_body(c, type_index, start, end);
            self.properties.deduced.clear();
            if deduced.is_ok() {
                continue;
            }
            self.properties.work.clear();
            for flow in &mut self.properties.flows[start as usize..end as usize] {
                flow.waits = false;
            }

            // A mark a class; those not used are given back below.
            let classes = self.marks(1 << 30);
            self.properties.classes.clear();
            self.properties.lower.clear();
            for at in seeds..ends {
                let Flow { ty, variance, .. } = self.properties.flows[at as usize];
                let class = self.class_of(c, classes, ty) as usize;
                let lower = &mut self.properties.lower;
                if class >= lower.len() {
                    lower.resize(class + 1, 0);
                }
                lower[class] |= variance;
            }
            for at in start..end {
                let ty = self.properties.flows[at as usize].ty;
                let class = self.class_of(c, classes, ty);
                let lower = self.properties.lower.get(class as usize);
                let lower = lower.copied().unwrap_or(0);
                self.properties.deduced.push(lower);
            }
            // No type has a class above this one.
            self.next_mark = classes + 1 + self.properties.classes.len() as u32;

            self.deduce_body(c, type_index, start, end)?;
            self.properties.deduced.clear();
        }
        Ok(())
    }

    /// [`Properties::deduce`] for the body of a declaration, whose rows are
    /// those from `start` to `end`. 1 step a type.
    fn deduce_body(
        &mut self,
        c: &mut Checker,
        type_index: u32,
        start: u32,
        end: u32,
    ) -> Result<(), Stop> {
        let row = self.rows[type_index as usize];
        let marks = self.marks(end - start);
        for at in start..end {
            #[cfg(test)]
            super::steps::tick();
            let ty = self.properties.flows[at as usize].ty;
            *self.mark(c, ty) = marks + (at - start);
        }
        if row.manifest.0 != NONE {
            self.properties.work.push(row.manifest);
        }
        let members = self.types_of(row);
        self.properties.work.extend_from_slice(&self.types[members]);
        let mut roots = std::mem::take(&mut self.properties.work);
        for ty in &mut roots {
            let node = c.g.repr(*ty);
            ty.0 = start + (*self.mark(c, node) - marks);
        }
        self.properties.work = roots;
        self.properties.deduce(c, start)
    }

    /// The class of a type: two types have one when they are equal once
    /// expanded (`Ctype.equal`, no renaming), so that a variable has its own.
    /// So has a node of an extended kind, which no parameter holds: a
    /// constraint has no polymorphic type. `marks` and the class above it is
    /// the mark of a type whose class is known.
    ///
    /// 2 steps a type and one a part, once a walk of
    /// [`Decls::held_variables`], and the expansions. A stack, no recursion;
    /// ends, since no abbreviation keeps itself (step 13).
    fn class_of(&mut self, c: &mut Checker, marks: u32, root: Ty) -> u32 {
        let bottom = self.properties.done.len();
        self.properties.work.push(root);
        while let Some(ty) = self.properties.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let left = ty.0 & DONE != 0;
            let ty = c.g.repr(Ty(ty.0 & !DONE));
            let known = *self.mark(c, ty);
            if known > marks {
                self.properties.done.push(known - marks - 1);
                continue;
            }
            // Step 18 found every use to be an instance: no clash.
            let head = c.expand_head(ty, ExpandMode::Safe).unwrap_or(ty);
            let node = c.g.nodes[head.0 as usize];
            let mut parts = 0;
            while !left && let Some(part) = c.child(node, parts) {
                if parts == 0 {
                    self.properties.work.push(Ty(ty.0 | DONE));
                }
                self.properties.work.push(part);
                parts += 1;
            }
            if parts != 0 {
                continue;
            }
            let mut class = match node.tag() {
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
        self.properties.done.pop().expect("the class of the root")
    }

    /// Whether every declaration of the group is immediate
    /// (`compute_immediacy`, compiler/ml/typedecl.ml:1361-1380), and
    /// `Bad_immediate_attribute` for one that says so and is not (1420-1426).
    /// A variant is when every constructor is a constant; an abstract type
    /// when it says so; an abbreviation when the type its manifest names is,
    /// and that one is done before it ([`super::decl_checks::Checks::finished`]).
    /// `type t = |` is no syntax, so no variant without constructors gets here;
    /// OCaml's `_ :: _` (1373) does not take one either. 3 steps a declaration.
    fn immediacies(&mut self, c: &mut Checker) -> Result<(), Stop> {
        let group = self.group..self.group + self.group_len;
        for type_index in group.clone() {
            #[cfg(test)]
            super::steps::tick();
            let row = self.rows[type_index as usize];
            let immediate = match row.kind {
                VARIANT => row.member_len != 0 && self.types_of(row).is_empty(),
                ABSTRACT => row.manifest.0 == NONE && row.flags & MARKED_IMMEDIATE != 0,
                _ => false,
            };
            if immediate {
                self.set_immediate(c, type_index);
            }
        }
        for at in 0..self.checks.finished.len() {
            #[cfg(test)]
            super::steps::tick();
            let type_index = self.checks.finished[at];
            let manifest = c.g.repr(self.rows[type_index as usize].manifest);
            let node = c.g.nodes[manifest.0 as usize];
            if node.tag() == CONSTR && c.types.info(node.a).reserved & IMMEDIATE_TYPE != 0 {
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
    /// of `fvl` (1190-1194). 1 step a member's type, and
    /// [`Decls::parts_of_flows`].
    fn flows_of(&mut self, c: &mut Checker, type_index: u32, first: u32) {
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
                flows: [start, end],
            });
        }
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
            // The slices that build rows, objects and packages give them
            // their rules (R6b, R6d).
            debug_assert!(
                node.head & EXTENDED == 0
                    || matches!(
                        c.extras.descriptors[node.a as usize],
                        ExtraDescriptor::Poly | ExtraDescriptor::Univar(_)
                    )
            );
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
        });
        count
    }
}
