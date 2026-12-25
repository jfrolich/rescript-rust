//! The shake (THREE_TREES 11.4, "T4f: the shake"): the statements of the top
//! level that nothing needs leave the unit. What the backend in use does in
//! `lambda/js_shake.rs` (js_shake.ml:25-104).
//!
//! It runs between the projections and the names: [`shake`] opens the
//! top-level list, writes the statuses of its declarations, finds what is
//! live through the sites of the declared variables and releases the rest.
//! The free lists, the imports and the names are then those of what is left.
use super::js::{Found, Pools};
use super::js_stmt::JsStmt;
use super::names::{ScopeId, ScopeRow};
use super::scope::Site;
use super::splice::{self, Plan};
use crate::bir::{NodeId, VarId};
use crate::emit::row::{Kind, flag};
use crate::js_ir::op::UsedStats;

#[cfg(test)]
thread_local! {
    /// [`Shake::check_found`] does not run on this thread. It walks with the
    /// stack the walks after it use, and what it grows they need not allocate: a
    /// test that counts the allocations of a whole unit turns it off.
    pub(crate) static UNCHECKED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// No variable, no edge.
const NONE: u32 = u32::MAX;

/// A statement of the top-level list. 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    /// The variable it declares.
    var: u32,
    /// The last edge from it in `Shake::edges`.
    edges: u32,
    /// The next row that declares the same identifier, in a ring: itself in a
    /// unit without copies.
    same: u32,
    live: bool,
}

/// The statement an edge starts at refers to the variable of the row `to`. 8
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Edge {
    to: u32,
    next: u32,
}

/// What the shake did in one unit. Check mode reports it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Shaken {
    /// Statements of the top-level list, one step each.
    pub shaken_rows: usize,
    /// References to the variables of declarations that are no roots, one
    /// step each.
    pub shaken_sites: usize,
    /// Nodes of the statements that are no roots, outside their functions, and
    /// functions passed from a reference to the outermost one around it, one
    /// step each.
    pub shaken_passed: usize,
    /// Edges followed from a live statement, one step each.
    pub shaken_edges: usize,
    /// Statements that left.
    pub shaken_removed: usize,
}
impl Shaken {
    /// All steps. O(1).
    #[cfg(test)]
    pub(crate) fn steps(&self) -> usize {
        self.shaken_rows + self.shaken_sites + self.shaken_passed + self.shaken_edges
    }
}

/// No row: what stands in a root. The value of `Standing::row` for it.
const ROOT: u32 = u32::MAX;

/// The row a node or a function stands in plus one, by its id, or [`ROOT`]; zero
/// while it is not known. Every entry is zero between two units: `passed` says which were
/// written.
#[derive(Default)]
struct Standing {
    row: Vec<u32>,
    passed: Vec<u32>,
}
impl Standing {
    /// Room for the ids below `bound`. Cost: O(1), an allocation of zeroed
    /// memory when the table never was as large.
    fn size(&mut self, bound: usize) {
        if self.row.len() < bound {
            self.row = vec![0; bound];
        }
    }
    /// Cost: O(1), one push.
    fn set(&mut self, id: u32, row: u32) {
        self.row[id as usize] = row;
        self.passed.push(id);
    }
    /// Cost: one write per entry written.
    fn clear(&mut self) {
        for id in self.passed.drain(..) {
            self.row[id as usize] = 0;
        }
    }
}

/// The tables of the rule, reused by the next unit.
pub(crate) struct Shake<B: JsStmt> {
    statements: Vec<B::S>,
    /// The statements of block statements that are taken apart, the next one
    /// last.
    pending: Vec<B::S>,
    rows: Vec<Row>,
    edges: Vec<Edge>,
    /// The rows that became live and whose edges are to be followed.
    work: Vec<u32>,
    of_node: Standing,
    /// By row of the naming log.
    of_scope: Standing,
    /// What one climb passes.
    path: Vec<u32>,
    /// The range loops of the list: the row and the variable, which a
    /// declaration of the list can hold (`finish_loop`).
    loops: Vec<(u32, u32)>,
    /// By variable the row that declares it, in a unit with such a loop.
    of_var: Standing,
    /// Per origin the last row that declares it, in a unit with copies.
    of_origin: Vec<u32>,
    /// The variables of the declarations that left. They cover the references
    /// to JavaScript globals all the same: the backend in use decides these
    /// before its shake (`Globals::enter`).
    pub(crate) removed: Vec<VarId>,
    /// The rule tests of the steps before it read the unit whole: the list is
    /// opened and nothing leaves it.
    #[cfg(test)]
    pub(crate) keep: bool,
    /// How often [`Shake::check_found`] found each node and each function.
    #[cfg(any(test, debug_assertions))]
    found: [Vec<u8>; 2],
    pub(crate) done: Shaken,
}
impl<B: JsStmt> Default for Shake<B> {
    /// Empty tables. Cost: O(1), no allocation.
    fn default() -> Self {
        Self {
            statements: Vec::new(),
            pending: Vec::new(),
            rows: Vec::new(),
            edges: Vec::new(),
            work: Vec::new(),
            of_node: Standing::default(),
            of_scope: Standing::default(),
            path: Vec::new(),
            loops: Vec::new(),
            of_var: Standing::default(),
            of_origin: Vec::new(),
            removed: Vec::new(),
            #[cfg(test)]
            keep: false,
            #[cfg(any(test, debug_assertions))]
            found: Default::default(),
            done: Shaken::default(),
        }
    }
}

/// Remove what nothing needs from the top-level list of the unit whose root
/// block is `root`: call it when every read of a block is replaced
/// (`project::project`) and the external shadow was decided
/// (`globals::decide`), and before the free lists are settled. The list is
/// open afterwards and its declarations have their status, which a count
/// taken later would give wrongly: a declaration that only a removed one
/// reads was used (js_pass_flatten_and_mark_dead.ml runs before js_shake.ml).
///
/// Cost: one step per statement of the list, with that of
/// `splice::open_list` and `project::status`, and one per statement
/// `JsStmt::effect_free` reads until the first effect. When a declaration is no
/// root also one step per reference to such a declaration up to the first from
/// a live statement, one per function between a reference and the top
/// level, each once however deep they nest, one per node of a statement that is
/// no root, outside its functions, and one per edge followed; one
/// per node released. In a unit with copies one write per variable. Nothing is
/// allocated once the storage has held a unit of this size.
pub(crate) fn shake<B: JsStmt>(js: &mut B, a: &mut Pools, root: &mut B::S, plan: &mut Plan<B>, storage: &mut Shake<B>) {
    storage.done = Shaken::default();
    storage.rows.clear();
    storage.edges.clear();
    storage.loops.clear();
    storage.removed.clear();
    let list = js.body(a, root, 0);
    let (list, mut changed) = splice::open_list(js, a, plan, list);
    let mut candidates = false;
    #[cfg(test)]
    let keep = storage.keep;
    #[cfg(not(test))]
    let keep = false;
    for at in 0..js.len(a, list) {
        let mut next = Some(js.take_at(a, list, at));
        while let Some(mut statement) = next {
            if js.stmt_kind(a, &statement) == Kind::Block && !keep {
                js.own(a, &mut statement);
                let start = storage.pending.len();
                js.unblock(a, statement, |inner| storage.pending.push(inner));
                storage.pending[start..].reverse();
                changed = true;
            } else {
                candidates |= !storage.row(js, a, plan, statement);
            }
            next = storage.pending.pop();
        }
    }
    if candidates && !keep {
        if plan.has_copies() {
            storage.join_copies(a);
        }
        storage.live(js, a);
        changed |= storage.release(js, a, plan);
        storage.of_node.clear();
        storage.of_scope.clear();
    }
    let len = index(storage.statements.len());
    let list = js.list(a, len, storage.statements.drain(..));
    if changed {
        js.set_body_adopting(a, root, 0, list);
    } else {
        js.set_body(a, root, 0, list);
    }
}

impl<B: JsStmt> Shake<B> {
    /// A row for `statement`; returns whether it is a root: an exported
    /// declaration, one with an effect, or another statement with one
    /// (js_shake.ml:42-59). A rest is a call. Cost: O(1), and
    /// `JsStmt::effect_free` for a statement that declares nothing.
    fn row(&mut self, js: &mut B, a: &mut Pools, plan: &Plan<B>, mut statement: B::S) -> bool {
        self.done.shaken_rows += 1;
        let kind = js.stmt_kind(a, &statement);
        let mut var = NONE;
        let live = if matches!(kind, Kind::Declare | Kind::Rest) {
            let status = super::project::status(js, a, &statement);
            js.set_status(a, &mut statement, status);
            var = js.declared(a, &statement).expect("a declaration declares").0;
            status == UsedStats::Exported || kind == Kind::Rest || js.value_of(a, &statement).is_some_and(|value| !js.has(a, value, flag::STRICT))
        } else {
            if kind == Kind::ForRange && let Some(var) = js.binder(a, &statement) {
                self.loops.push((index(self.rows.len()), var.0));
            }
            !js.effect_free(a, &statement, |a, var| plan.is_gone(a, var))
        };
        let row = index(self.rows.len());
        self.rows.push(Row { var, edges: NONE, same: row, live });
        self.statements.push(statement);
        live
    }

    /// Two declarations of one identifier, a variable and its copy, live
    /// together: the pass asks for the identifier. Cost: one write per variable
    /// of the unit and two steps per row.
    fn join_copies(&mut self, a: &Pools) {
        self.of_origin.clear();
        self.of_origin.resize(a.vars.len(), NONE);
        for row in 0..self.rows.len() {
            if self.rows[row].var == NONE {
                continue;
            }
            let origin = a.vars.j_origin[self.rows[row].var as usize].index();
            let last = std::mem::replace(&mut self.of_origin[origin], index(row));
            if last != NONE {
                self.rows[row].same = std::mem::replace(&mut self.rows[last as usize].same, index(row));
            }
        }
        for row in 0..self.rows.len() {
            if self.rows[row].live {
                self.mark_same(row);
            }
        }
    }

    /// The row lives: so do those that declare its identifier. Cost: O(1), and
    /// one step per row of the ring, once.
    fn mark(&mut self, row: usize) {
        if !self.rows[row].live {
            self.rows[row].live = true;
            self.work.push(index(row));
            self.mark_same(row);
        }
    }

    /// Whether the tables say nothing of the last unit. One step per entry.
    #[cfg(test)]
    pub(crate) fn is_clear(&self) -> bool {
        [&self.of_node, &self.of_scope, &self.of_var].iter().all(|table| table.passed.is_empty() && table.row.iter().all(|&row| row == 0))
    }

    /// The other rows of the ring of `row` live. Cost: one step each until one
    /// that lives already.
    fn mark_same(&mut self, row: usize) {
        let mut at = self.rows[row].same as usize;
        while at != row && !self.rows[at].live {
            self.rows[at].live = true;
            self.work.push(index(at));
            at = self.rows[at].same as usize;
        }
    }

    /// Which rows live (`live_idents`, js_shake.ml:25-70): of each declaration
    /// that is no root the references are gone through. One in a live row makes
    /// it live; one in another row, not its own, is an edge that is followed when
    /// that row becomes live. The rows that are no roots are read first, each
    /// once, for the references and the functions in them: any other stands in a
    /// root. Cost: stated at [`shake`].
    fn live(&mut self, js: &mut B, a: &mut Pools) {
        self.of_node.size(js.id_bound(a) as usize);
        self.of_scope.size(a.js_scope.as_ref().expect("lowering scope").names.rows.len());
        let Self { statements, rows, of_node, of_scope, done, .. } = self;
        let names = &a.js_scope.as_ref().expect("lowering scope").names;
        for (row, statement) in statements.iter().enumerate() {
            if rows[row].live {
                continue;
            }
            let standing = index(row + 1);
            done.shaken_passed += js.references_in(a, statement, |found| match found {
                Found::Var { id, .. } => of_node.set(id, standing),
                Found::Module { .. } => {}
                Found::Function(header) => of_scope.set(names.scope(header).expect("a function literal has a scope row").0, standing),
            }) as usize;
        }
        // After the walk, whose allocations a test counts; not its own.
        #[cfg(test)]
        if !UNCHECKED.get() {
            allocation_counter::opt_out(|| self.check_found(js, a));
        }
        #[cfg(all(debug_assertions, not(test)))]
        self.check_found(js, a);
        self.loop_variables(a);
        for row in 0..self.rows.len() {
            let Row { var, live, .. } = self.rows[row];
            if live || var == NONE {
                continue;
            }
            let mut next = a.js_scope.as_ref().expect("lowering scope").site_heads[var as usize];
            while next != 0 {
                self.done.shaken_sites += 1;
                let site = a.js_scope.as_ref().expect("lowering scope").sites[next as usize - 1];
                next = site.next;
                if site.node == NodeId(u32::MAX) || site.row == ScopeRow::GONE {
                    continue;
                }
                match self.row_of(a, site) {
                    Some(from) => self.edge(from as usize, row),
                    None => self.mark(row),
                }
                if self.rows[row].live {
                    break;
                }
            }
        }
        while let Some(row) = self.work.pop() {
            let mut next = self.rows[row as usize].edges;
            while next != NONE {
                self.done.shaken_edges += 1;
                let edge = self.edges[next as usize];
                next = edge.next;
                self.mark(edge.to as usize);
            }
        }
    }

    /// What makes "not found, so in a root" right, asserted in debug builds:
    /// over all the statements the walk finds each live reference of the top
    /// level once, none that stands in a function, and each function of the
    /// top level once and no other. A reference in a function has a row whose
    /// parents end at one of those. Cost: one read per node of the list
    /// outside its functions, per site and per function; no step.
    #[cfg(any(test, debug_assertions))]
    fn check_found(&mut self, js: &mut B, a: &Pools) {
        let scope = a.js_scope.as_ref().expect("lowering scope");
        let names = &scope.names;
        let Self { statements, found: [nodes, functions], .. } = self;
        nodes.clear();
        nodes.resize(js.id_bound(a) as usize, 0);
        functions.clear();
        functions.resize(names.rows.len(), 0);
        for statement in statements.iter() {
            js.references_in(a, statement, |found| match found {
                Found::Var { id, .. } | Found::Module { id, .. } => nodes[id as usize] += 1,
                Found::Function(header) => functions[names.scope(header).expect("a function literal has a scope row").0 as usize] += 1,
            });
        }
        for (at, site) in scope.sites.iter().enumerate() {
            if site.node != NodeId(u32::MAX) && site.row != ScopeRow::GONE {
                assert_eq!(nodes[site.node.0 as usize], u8::from(site.row == ScopeId::PROGRAM.0), "the reference of site {at}, in the function of row {}", site.row);
            }
        }
        for (at, row) in names.rows.iter().enumerate().skip(1) {
            if row.flags & ScopeRow::MERGED != 0 || names.scope(row.function) != Some(ScopeId(index(at))) || js.literal(a, row.function).is_none() {
                continue;
            }
            let mut parent = row.parent;
            while names.rows[parent as usize].flags & ScopeRow::MERGED != 0 {
                parent = names.rows[parent as usize].parent;
            }
            assert_eq!(functions[at], u8::from(parent == ScopeId::PROGRAM.0), "the function of row {at}");
        }
    }

    /// The references no site records: a range loop reads and writes the
    /// variable a declaration of the same list holds for it. Cost: O(1) in a
    /// unit without a range loop in its list; else one step per row and one per
    /// loop.
    fn loop_variables(&mut self, a: &Pools) {
        if self.loops.is_empty() {
            return;
        }
        self.of_var.size(a.vars.len());
        for (row, declared) in self.rows.iter().enumerate() {
            if declared.var != NONE {
                self.of_var.set(declared.var, index(row + 1));
            }
        }
        for at in 0..self.loops.len() {
            let (from, var) = self.loops[at];
            let row = self.of_var.row[var as usize];
            if row != 0 {
                self.edge(from as usize, row as usize - 1);
            }
        }
        self.of_var.clear();
    }

    /// The row `from` refers to the variable of `to`. Cost: O(1), and
    /// [`Shake::mark`] when `from` lives.
    fn edge(&mut self, from: usize, to: usize) {
        if self.rows[from].live {
            self.mark(to);
        } else if from != to {
            let edge = index(self.edges.len());
            let next = std::mem::replace(&mut self.rows[from].edges, edge);
            self.edges.push(Edge { to: index(to), next });
        }
    }

    /// The row a live reference stands in, none for a root: through the
    /// functions around it, as the splice merged them, a body that is not put in
    /// its place yet being in that of its call. Cost: O(1), or that of
    /// [`Shake::row_of_scope`].
    fn row_of(&mut self, a: &mut Pools, site: Site) -> Option<u32> {
        if site.row != ScopeId::PROGRAM.0 {
            return self.row_of_scope(a, site.row);
        }
        match self.of_node.row[site.node.0 as usize] {
            0 => None,
            row => Some(row - 1),
        }
    }

    /// The row the function of the naming log's row `scope` stands in, none for
    /// a root. Cost: one step per function around it, each once a unit.
    fn row_of_scope(&mut self, a: &mut Pools, scope: u32) -> Option<u32> {
        self.path.clear();
        let names = &mut a.js_scope.as_mut().expect("lowering scope").names;
        let mut at = names.resolve(scope);
        let known = loop {
            let known = self.of_scope.row[at as usize];
            if known != 0 {
                break known;
            }
            self.done.shaken_passed += 1;
            self.path.push(at);
            let parent = names.rows[at as usize].parent;
            at = names.resolve(parent);
            if at == ScopeId::PROGRAM.0 {
                // The outermost function, in no statement that was read.
                break ROOT;
            }
        };
        for &row in &self.path {
            self.of_scope.set(row, known);
        }
        (known != ROOT).then(|| known - 1)
    }

    /// Release the statements that do not live, with the bodies that wait to be
    /// spliced into them, and note what they declared. Returns whether one
    /// left. Cost: one step per row, that of [`Plan::release_waiting`], one
    /// step per node released.
    fn release(&mut self, js: &mut B, a: &mut Pools, plan: &mut Plan<B>) -> bool {
        if self.rows.iter().all(|row| row.live) {
            return false;
        }
        plan.release_waiting(js, a, |a, scope| self.row_of_scope(a, scope).is_some_and(|row| !self.rows[row as usize].live));
        let mut kept = std::mem::take(&mut self.pending);
        for (row, mut statement) in self.statements.drain(..).enumerate() {
            let Row { var, live, .. } = self.rows[row];
            if live {
                kept.push(statement);
                continue;
            }
            self.done.shaken_removed += 1;
            if var != NONE {
                self.removed.push(VarId(var));
            }
            js.own(a, &mut statement);
            js.release_stmt(a, statement);
        }
        self.pending = std::mem::replace(&mut self.statements, kept);
        true
    }
}

/// A `u32` index. Cost: O(1).
fn index(len: usize) -> u32 {
    u32::try_from(len).expect("shake table capacity")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Row>(), 16);
        assert_eq!(std::mem::size_of::<Edge>(), 8);
    }
}
