//! Objects and polymorphic variants below the parameters of a type
//! declaration (CHECKER_REWRITE 10.16, 10.27, decisions 152 and 272).
//!
//! A part of a parameter is named by its position. The slots of an object or
//! a variant are in the order it was written, and an instance of an open one
//! has more of them, so the position of a field or a tag is its place in the
//! row sorted by name, and a use is asked for the name that has that place.

use super::decl::Decls;
use super::decl_checks::{Checks, node_of, target};
use super::decl_constraints::declared_instance;
use super::expand::ExpandMode;
use super::graph::{NONE, Node, TUPLE, Ty, VAR};
use super::rows::{
    RES_ABSENT, RES_KIND, RES_PRESENT, RowSlot, cell_mutable, cell_repr, field_repr, field_types,
};
use super::segment::{EXTENDED, ExtraDescriptor, RowFieldKind, VariantRow};
use super::unify::Checker;
use super::walk::typetexp::Annot;

/// A type of a row: of a field or a tag, or what an open row ends in. 16
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct RowPart {
    /// The name, or `NONE` for the end of the row, which is the last part.
    pub name: u32,
    /// Which of the types of the tag it is: `[< #A(int) & (string)]` has two.
    pub nth: u32,
    /// The template node, or `NONE` for a tag without a type.
    pub node: u32,
    /// An instance of the row can lack the tag.
    pub optional: bool,
    /// The field can be set.
    pub settable: bool,
}

/// The parts of a row, a slice of [`Checks::row_parts`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Row {
    pub start: u32,
    pub end: u32,
    /// An instance has no other names.
    pub closed: bool,
}

/// `Tobject _ | Tvariant _`. O(1).
pub(super) fn is_row(c: &Checker, node: Node) -> bool {
    c.breaks_cycles(node)
}

impl Checks {
    /// The row of the template node `at` of manifest `manifest`, an object or
    /// a variant: its fields or tags sorted by name, and its end when it has a
    /// variable there an instance can fill (`static_row`,
    /// compiler/ml/btype.ml:162-170, has none). Read once a node: 1 step a
    /// field, O(n log n) comparisons of names.
    pub(super) fn row_of(&mut self, c: &Checker, manifest: u32, at: u32) -> Row {
        if let Some(&row) = self.rows.get(&at) {
            return row;
        }
        let start = self.row_parts.len() as u32;
        let node = node_of(c, at);
        let (closed, end) = match c.extras.descriptors[node.a as usize] {
            ExtraDescriptor::Object => self.read_object(c, manifest, node),
            ExtraDescriptor::Variant(_) => self.read_variant(c, manifest, node),
            _ => unreachable!("an object or a variant"),
        };
        let names = &c.extras.names;
        self.row_parts[start as usize..].sort_unstable_by(|left, right| {
            let order = names.text(left.name).cmp(names.text(right.name));
            order.then(left.nth.cmp(&right.nth))
        });
        if end != NONE {
            self.row_parts.push(RowPart {
                name: NONE,
                nth: 0,
                node: end,
                optional: false,
                settable: false,
            });
        }
        let row = Row {
            start,
            end: self.row_parts.len() as u32,
            closed,
        };
        self.rows.insert(at, row);
        row
    }

    /// The fields of an object, whether it is closed, and its row variable. 1
    /// step a field.
    fn read_object(&mut self, c: &Checker, manifest: u32, object: Node) -> (bool, u32) {
        let mut at = slot(c, manifest, object, 0);
        loop {
            #[cfg(test)]
            super::steps::tick();
            let node = node_of(c, at);
            if node.tag() == VAR {
                return (false, at);
            }
            let ExtraDescriptor::Field { name, mutability } = extra(c, node) else {
                return (true, NONE);
            };
            let ty = slot(c, manifest, node, 0);
            let settable = cell_mutable(&c.g, cell_repr(&c.g, Ty(mutability)));
            self.row_parts.push(RowPart {
                name,
                nth: 0,
                node: ty,
                optional: false,
                settable,
            });
            at = slot(c, manifest, node, 1);
        }
    }

    /// The tags of a variant, those that it surely lacks left out
    /// (`row_repr`, compiler/ml/btype.ml:126-135), whether it is closed, and
    /// its row variable unless it is static. 1 step a tag and a type, and the
    /// chains of its references.
    fn read_variant(&mut self, c: &Checker, manifest: u32, mut node: Node) -> (bool, u32) {
        let mut fixed_tags = true;
        loop {
            let ExtraDescriptor::Variant(row) = extra(c, node) else {
                unreachable!("a variant");
            };
            let row: VariantRow = c.extras.variants[row as usize];
            for at in row.fields.start..row.fields.start + row.fields.len {
                #[cfg(test)]
                super::steps::tick();
                let field = c.extras.row_fields[at as usize];
                let first = self.row_parts.len();
                let mut kind = field.kind;
                let either = matches!(kind, RowFieldKind::Either { .. });
                if !either || field.link >= node.arity() {
                    for nth in 0..field.types.len {
                        let node = slot(c, manifest, node, field.types.start + nth);
                        self.row_parts.push(RowPart {
                            name: field.name,
                            nth,
                            node,
                            optional: either,
                            settable: false,
                        });
                    }
                } else {
                    kind = self.read_reference(
                        c,
                        manifest,
                        field.name,
                        slot(c, manifest, node, field.link),
                    );
                }
                if matches!(kind, RowFieldKind::Absent) {
                    self.row_parts.truncate(first);
                    continue;
                }
                let either = matches!(kind, RowFieldKind::Either { .. });
                fixed_tags &= !either;
                if self.row_parts.len() == first {
                    self.row_parts.push(RowPart {
                        name: field.name,
                        nth: 0,
                        node: NONE,
                        optional: either,
                        settable: false,
                    });
                }
            }
            let more = slot(c, manifest, node, row.more);
            node = node_of(c, more);
            if !matches!(extra(c, node), ExtraDescriptor::Variant(_)) {
                let open = node.tag() == VAR && !(row.closed && fixed_tags);
                return (row.closed, if open { more } else { NONE });
            }
        }
    }

    /// `rows::field_repr` of a tag whose reference is the template node `at`:
    /// its types are added and its kind is the answer. O(chain).
    fn read_reference(
        &mut self,
        c: &Checker,
        manifest: u32,
        name: u32,
        mut at: u32,
    ) -> RowFieldKind {
        let first = self.row_parts.len();
        let mut kind = RowFieldKind::Either {
            constant: false,
            matched: false,
        };
        loop {
            let node = node_of(c, at);
            if node.tag() != TUPLE {
                return kind;
            }
            let types = match node.a & RES_KIND {
                RES_ABSENT => return RowFieldKind::Absent,
                RES_PRESENT => {
                    kind = RowFieldKind::Present;
                    self.row_parts.truncate(match node.arity() {
                        0 => first,
                        _ => self.row_parts.len().min(first + 1),
                    });
                    if self.row_parts.len() != first {
                        self.row_parts[first].optional = false;
                        return kind;
                    }
                    node.arity()
                }
                _ => node.arity() - 1,
            };
            for index in 0..types {
                let nth = (self.row_parts.len() - first) as u32;
                let node = slot(c, manifest, node, index);
                let optional = !matches!(kind, RowFieldKind::Present);
                self.row_parts.push(RowPart {
                    name,
                    nth,
                    node,
                    optional,
                    settable: false,
                });
            }
            if matches!(kind, RowFieldKind::Present) {
                return kind;
            }
            at = slot(c, manifest, node, types);
        }
    }

    /// The type the row `used` has for part `at` of the row `shape`, or `None`
    /// when it has none: a tag that can be absent, or no instance. The end of
    /// `shape` stands for the names `shape` lacks, which is a type of its own
    /// only when there are none: the end of `used`. O(log n) comparisons of
    /// names, and 1 step a part for the end.
    pub(super) fn row_part(&self, c: &Checker, used: Row, shape: Row, at: u32) -> Option<u32> {
        let parts = |row: Row| &self.row_parts[row.start as usize..row.end as usize];
        let wanted = parts(shape)[at as usize];
        let used = parts(used);
        if wanted.name == NONE {
            let same = used.len() == parts(shape).len()
                && used.iter().zip(parts(shape)).all(|(left, right)| {
                    #[cfg(test)]
                    super::steps::tick();
                    left.name == right.name
                });
            return used
                .last()
                .filter(|part| same && part.name == NONE)
                .map(|part| part.node);
        }
        let names = &c.extras.names;
        let text = names.text(wanted.name);
        let found = used.binary_search_by(|part| {
            if part.name == NONE {
                return std::cmp::Ordering::Greater;
            }
            names
                .text(part.name)
                .cmp(text)
                .then(part.nth.cmp(&wanted.nth))
        });
        found
            .ok()
            .map(|at| used[at].node)
            .filter(|&node| node != NONE)
    }
}

impl Checks {
    /// Whether two rows have the same names, of the same kinds: with equal types
    /// they are one type (`eqtype_fields`, `eqtype_row`,
    /// compiler/ml/ctype.ml:3276-3354). 1 step a part.
    pub(super) fn same_names(&self, left: Row, right: Row) -> bool {
        let parts = |row: Row| self.row_parts[row.start as usize..row.end as usize].iter();
        left.closed == right.closed
            && left.end - left.start == right.end - right.start
            && parts(left).zip(parts(right)).all(|(left, right)| {
                #[cfg(test)]
                super::steps::tick();
                let kind = |part: &RowPart| (part.name, part.nth, part.optional, part.settable);
                kind(left) == kind(right)
            })
    }
}

/// O(1): the descriptor of a node, `Nil` for one that is not extended.
fn extra(c: &Checker, node: Node) -> ExtraDescriptor {
    match node.head & EXTENDED {
        0 => ExtraDescriptor::Nil,
        _ => c.extras.descriptors[node.a as usize],
    }
}

/// O(1): the template node in slot `at` of an extended node or a reference.
fn slot(c: &Checker, manifest: u32, node: Node, at: u32) -> u32 {
    let pools = c.types.manifests[manifest as usize].template.pools as usize;
    let list = c.g.template_pools[pools].lists + node.b + at;
    target(c, manifest, c.g.template_lists[list as usize])
}

impl Decls {
    /// `Ctype.matches` (compiler/ml/ctype.ml:3163-3175) as OCaml does it, for a
    /// use whose parameters or arguments have a row: the use is unified with
    /// an instance of its declaration, and is one when each of its variables is
    /// still a variable of its own. What is bound is undone. The cost of the
    /// unification, and 1 step a node of the use.
    #[cold]
    pub(super) fn matches_rows(&mut self, annot: &mut Annot<'_>, ty: Ty) -> bool {
        let token = annot.c.g.speculate();
        let vars = self.rigidify(annot.c, ty);
        annot.c.cleanup_abbrev();
        let type_index = annot.c.g.nodes[ty.0 as usize].a;
        let declared = declared_instance(annot, type_index);
        let mut matches = annot.c.unify(ty, declared).is_ok();
        let met = self.marks(1);
        for var in vars {
            #[cfg(test)]
            super::steps::tick();
            if !matches {
                break;
            }
            let head = annot.c.expand_head(var, ExpandMode::Safe).unwrap_or(var);
            let head = annot.c.g.repr(head);
            matches = annot.c.g.nodes[head.0 as usize].tag() == VAR
                && std::mem::replace(self.mark(annot.c, head), met) != met;
        }
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        matches
    }

    /// `rigidify` (ctype.ml:3118-3146): the variables below `root`. A variant
    /// that ends in a variable is fixed, and of a static one that variable does
    /// not count. 1 step a node.
    fn rigidify(&mut self, c: &mut Checker, root: Ty) -> Vec<Ty> {
        let met = self.marks(1);
        let (mut vars, mut work) = (Vec::new(), vec![root]);
        while let Some(ty) = work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(ty);
            if std::mem::replace(self.mark(c, ty), met) == met {
                continue;
            }
            let node = c.g.nodes[ty.0 as usize];
            if node.tag() == VAR {
                vars.push(ty);
                continue;
            }
            let ExtraDescriptor::Variant(row) = extra(c, node) else {
                let mut at = 0;
                while let Some(child) = c.child(node, at) {
                    work.push(child);
                    at += 1;
                }
                continue;
            };
            let row = c.extras.variants[row as usize];
            let mut fixed_tags = true;
            let (closed, more) = c
                .read_row(node, |_, field| {
                    fixed_tags &= !matches!(field.kind, RowFieldKind::Either { .. });
                })
                .expect("a variant");
            // The types of every node of the row, and what it ends in but for
            // a variable.
            let mut next = node;
            while let ExtraDescriptor::Variant(_) = extra(c, next) {
                let mut rest = Ty(NONE);
                c.each_row_type(next, |ty, slot| match slot {
                    RowSlot::More => rest = ty,
                    _ => work.push(ty),
                });
                let rest = c.g.repr(rest);
                next = c.g.nodes[rest.0 as usize];
            }
            let more_node = c.g.nodes[more.0 as usize];
            if more_node.tag() != VAR {
                work.push(more);
                continue;
            }
            let end = c.g.push(more_node);
            if !row.fixed {
                let start = c.extras.row_fields.len() as u32;
                let index = c.extras.variants.len() as u32;
                c.extras.variants.push(VariantRow {
                    fields: super::segment::Range { start, len: 0 },
                    more: 0,
                    name: NONE,
                    name_arguments: super::segment::Range { start: 1, len: 0 },
                    closed,
                    fixed: true,
                });
                let fixed = c.extended(more_node.level, ExtraDescriptor::Variant(index), &[end]);
                c.g.link(more, fixed);
            }
            if !(closed && fixed_tags) {
                vars.push(if row.fixed { more } else { end });
            }
        }
        vars
    }

    /// The parts by which [`Decls::class_of`] tells an object or a variant from
    /// others (`eqtype_fields` and `eqtype_row`, compiler/ml/ctype.ml:3276-
    /// 3354), and what else is compared of it: `each` name and kind in the
    /// order of the names, and of the types `out` gets those. `None` for
    /// another node. 1 step a field and O(n log n) comparisons of names.
    pub(super) fn row_class(
        &self,
        c: &mut Checker,
        node: Node,
        out: &mut Vec<Ty>,
        mut each: impl FnMut(u32, u32),
    ) -> bool {
        match extra(c, node) {
            ExtraDescriptor::Object => {
                let mut fields = Vec::new();
                let end = c.flatten_fields(c.g.lists[node.b as usize], &mut fields);
                for field in fields {
                    let cell = cell_repr(&c.g, c.cell_of(Ty(field.at)));
                    each(field.name, u32::from(cell_mutable(&c.g, cell)));
                    out.push(field.ty);
                }
                // `Tnil` is one type wherever it stands.
                if c.g.nodes[end.0 as usize].tag() == VAR {
                    out.push(end);
                }
                true
            }
            ExtraDescriptor::Variant(_) => {
                let (mut tags, mut types) = (Vec::new(), Vec::new());
                let (mut fixed_tags, mut node) = (true, node);
                let (closed, more) = loop {
                    let ExtraDescriptor::Variant(row) = extra(c, node) else {
                        unreachable!("a variant");
                    };
                    let row = c.extras.variants[row as usize];
                    for at in row.fields.start..row.fields.start + row.fields.len {
                        #[cfg(test)]
                        super::steps::tick();
                        let field = c.extras.row_fields[at as usize];
                        let now = field_repr(&c.g, node.b, node.arity(), field);
                        let first = types.len();
                        let kind = match now.kind {
                            RowFieldKind::Absent => continue,
                            RowFieldKind::Present => {
                                types.extend((now.first.0 != NONE).then_some(now.first));
                                1
                            }
                            RowFieldKind::Either { constant, .. } => {
                                fixed_tags = false;
                                field_types(&c.g, node.b, node.arity(), field, &mut types);
                                2 + u32::from(constant)
                            }
                        };
                        tags.push((field.name, kind, first..types.len()));
                    }
                    let more = c.g.repr(c.g.lists[(node.b + row.more) as usize]);
                    node = c.g.nodes[more.0 as usize];
                    if !matches!(extra(c, node), ExtraDescriptor::Variant(_)) {
                        break (row.closed, more);
                    }
                };
                let names = &c.extras.names;
                tags.sort_unstable_by(|left, right| names.text(left.0).cmp(names.text(right.0)));
                for (name, kind, own) in tags {
                    each(name, kind | (own.len() as u32) << 2);
                    out.extend_from_slice(&types[own]);
                }
                each(NONE >> 2, u32::from(closed));
                if !(closed && fixed_tags) {
                    out.push(more);
                }
                true
            }
            _ => false,
        }
    }
}
