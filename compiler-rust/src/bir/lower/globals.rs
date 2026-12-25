//! The external-shadow decision (THREE_TREES 11.4, "T5 design" and "T6r:
//! the naming replay behind the interface", decisions 10, 14 and 28 to
//! 31): which references to JavaScript globals print as `globalThis.name`
//! because a binding around them prints with the global's name. The
//! legacy pass is `lambda/js_pass_external_shadow.rs`; this takes the same
//! decision in a walk of its own (`names::qualify`), before the free lists
//! are settled, as OCaml does it before it names (js_pass_external_shadow.ml):
//! a reference that is qualified reads `globalThis` and no longer the name. `decide` builds the table of the referenced
//! global names from what the lowering recorded by variable (the heads of
//! the sites, the homes of the naming log, a count of live references per
//! imported module) and says whether a binding or an import can print
//! with one (`Globals::active`). The walk then keeps, per name, the number
//! of the bindings of that name that cover the place it is at, and a
//! reference its descent finds (`JsStmt::below`) is qualified when that
//! number is not zero or an imported module prints with the name. No node
//! is read by an id.
use super::js::Pools;
use super::js_stmt::JsStmt;
use crate::bir::{Bir, VarId};
use crate::ident::Ident;
use crate::name::Name;

/// One referenced global name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Row {
    /// The bindings that print with the name and cover the place the
    /// replay's walk is at.
    covering: u32,
    /// The last referenced global variable with the name, plus one.
    global: u32,
    /// An imported module with a live reference prints with the name.
    imported: bool,
}

/// A link of a row's chain of referenced global variables: the variable,
/// and the link before it plus one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Link {
    item: u32,
    next: u32,
}

/// In `Globals::of_var`: the variable is a referenced global of the row,
/// not a binding that prints with its name.
const GLOBAL: u32 = 1 << 31;

/// The tables of the decision, kept on the lowering's scope so that a
/// second unit of the same arena allocates nothing.
#[derive(Default)]
pub(crate) struct Globals {
    /// The row of each referenced global name. Keyed by the interned name:
    /// the legacy pass relates a binding to a global through the spelling
    /// alone, and a `Name` is a process-wide pointer without an index per
    /// unit. The hash is stored in the name. Empty for a unit that
    /// references no JavaScript global.
    names: hashbrown::HashMap<Name, u32, ahash::RandomState>,
    rows: Vec<Row>,
    links: Vec<Link>,
    /// Per variable, in an active unit: its row plus one, with `GLOBAL`
    /// for a referenced global; zero for a variable of no row. Empty in a
    /// unit that is not active.
    of_var: Vec<u32>,
    /// A variable with a binder or a live import prints with a referenced
    /// global's name: `names::qualify` walks the unit, counts bindings and
    /// asks its descent for the references to globals. False in almost every unit.
    pub(crate) active: bool,
    /// The rows of the bindings the walk has entered, innermost last.
    covering: Vec<u32>,
    /// Where the bindings of each open list and of each held statement of
    /// the walk start in `covering`, innermost last.
    opened: Vec<u32>,
    /// Variables read, variables with a home looked up, imports read,
    /// statements read for the declarations of a list, bindings entered
    /// and left, and in an active unit the nodes the replay's descent read (`Replayed::descended` counts
    /// them too).
    pub(crate) steps: usize,
    /// References that print as `globalThis.name`.
    pub(crate) qualified: usize,
    /// Their variables and sites, of the unit in hand: `names::qualify` gives
    /// them to `globalThis` when its walk is done.
    pub(super) moved: Vec<(VarId, u32)>,
    /// The spellings of the referenced variables that are JavaScript names
    /// (`js_ir::arena::is_raw_js_name`), of those with a reference left after
    /// the shake: the raw names of the naming replay (`names::Program::raw`).
    /// May repeat a name.
    pub(crate) raw: Vec<Name>,
    /// The variables step 1 found with such a spelling.
    raw_variables: Vec<VarId>,
}

/// `is_js_global` of the legacy pass. Cost: O(1).
pub(super) fn is_js_global(ident: &Ident) -> bool {
    ident.is_js_global()
}

impl Globals {
    /// The live references to the referenced globals. Cost: one read per
    /// variable of a row.
    fn references(&self, scope: &super::scope::Scope) -> usize {
        self.links.iter().map(|link| scope.uses[link.item as usize].remaining as usize).sum()
    }

    /// The references the walk qualified read `global_this`, whose spelling is
    /// a raw name of the unit then. Cost: one step per such reference.
    pub(super) fn move_sites(&mut self, scope: &mut super::scope::Scope, global_this: VarId) {
        if self.moved.is_empty() {
            return;
        }
        for (var, site) in self.moved.drain(..) {
            self.steps += 1;
            scope.reads_global_this(var, site, global_this);
        }
        self.raw_variables.push(global_this);
    }

    /// Write `raw`, when no reference is released any more: after the shake.
    /// Cost: one read per variable with such a spelling, one push per name.
    pub(crate) fn raw_names(&mut self, bir: &Bir, uses: &[super::scope::Uses], idents: &[Ident]) {
        self.raw.clear();
        let left = self.raw_variables.iter().filter(|var| uses[var.index()].remaining > 0);
        self.raw.extend(left.map(|var| idents[bir.vars.j_origin[var.index()].index()].name_atom()));
    }

    /// The row of `name`, added when new. Cost: one lookup.
    fn row(&mut self, name: Name) -> u32 {
        let next = self.rows.len() as u32;
        let row = *self.names.entry(name).or_insert(next);
        if row == next {
            self.rows.push(Row { covering: 0, global: 0, imported: false });
        }
        row
    }

    /// Chain `item` before `head`. One push.
    fn link(&mut self, head: u32, item: u32) -> u32 {
        self.links.push(Link { item, next: head });
        self.links.len() as u32
    }

    /// Where the bindings entered from here on start: what `leave` takes.
    /// Cost: O(1).
    pub(crate) fn mark(&self) -> u32 {
        self.covering.len() as u32
    }

    /// An open list or a held statement of the walk starts here: its
    /// bindings are those entered until `close`. Cost: O(1), one push.
    pub(crate) fn open(&mut self) {
        self.opened.push(self.covering.len() as u32);
    }

    /// A held statement of the walk whose bindings start at `mark` (its
    /// loop variable was entered before it was known to be held). Cost:
    /// O(1), one push.
    pub(crate) fn open_at(&mut self, mark: u32) {
        self.opened.push(mark);
    }

    /// The innermost open list or held statement is done: its bindings
    /// are left. Cost: one step per binding left.
    pub(crate) fn close(&mut self) {
        let mark = self.opened.pop().expect("an open list or statement");
        self.leave(mark);
    }

    /// The walk enters the scope of `var`'s binding: when the variable
    /// prints with a referenced global's name, one more binding of that
    /// row covers the walk. Cost: O(1), one read of `of_var`; one step and
    /// one push for a binding of a row.
    pub(crate) fn enter(&mut self, var: VarId) {
        let Some(&entry) = self.of_var.get(var.index()) else { return };
        if entry == 0 || entry & GLOBAL != 0 {
            return;
        }
        let row = entry - 1;
        self.steps += 1;
        self.rows[row as usize].covering += 1;
        self.covering.push(row);
    }

    /// The walk leaves the scopes of the bindings entered since `mark`.
    /// Cost: one step per binding left. A row's count cannot fall below
    /// zero: each entry of `covering` was counted when it was pushed.
    pub(crate) fn leave(&mut self, mark: u32) {
        while self.covering.len() > mark as usize {
            let row = self.covering.pop().expect("a binding entered");
            self.steps += 1;
            self.rows[row as usize].covering -= 1;
        }
    }

    /// The decision for the reference at `site` to the global `var` at the
    /// place the walk is at: a binding around it, or an imported module,
    /// prints with its name. Cost: O(1), one read of `of_var` and one of the
    /// row, one push for a reference that is qualified.
    pub(crate) fn qualifies(&mut self, var: VarId, site: u32) -> bool {
        let Some(&entry) = self.of_var.get(var.index()) else { return false };
        if entry & GLOBAL == 0 {
            return false;
        }
        let row = self.rows[((entry & !GLOBAL) - 1) as usize];
        let qualified = row.covering != 0 || row.imported;
        self.qualified += usize::from(qualified);
        if qualified {
            self.moved.push((var, site));
        }
        qualified
    }

    /// The walk enters `list`: the bindings its declarations bring cover
    /// it, those of the block statements among its statements included
    /// (`JsStmt::declarations`: the flatten pass splices such a block, and
    /// the legacy pass counts its declarations in the list,
    /// `add_declarations`). They are entered before a statement of the
    /// list is walked, so a declaration after a reference in the same list
    /// covers it. The elements that are declared before a block literal
    /// (`Plan::undeclared`) are entered with it while its own list is not
    /// opened: the list of a block statement is opened later. Cost: one step
    /// per statement read, `enter` per declaration and per such element.
    pub(crate) fn enter_list<B: JsStmt>(&mut self, js: &mut B, a: &Pools, plan: &super::splice::Plan<B>, list: B::L) {
        let read = js.declarations(a, list, |js, a, statement| {
            let Some(var) = js.declared(a, statement) else { return };
            self.enter(var);
            for element in plan.undeclared(a, var) {
                self.enter(element);
            }
        });
        self.steps += read as usize;
    }
}

/// Build the table of the decision for the finished unit: the rows of the
/// referenced global names, and, when a binding or an import can print
/// with one (`Globals::active`), the row of each variable the walk
/// reads (`of_var`). `idents` gives the identifier a variable prints
/// as, by origin. The references are decided by the walk
/// (`names::qualify`), which runs after the shake.
///
/// Cost. A unit that references no JavaScript global: one read per
/// variable (its site head). Otherwise also one read per variable (its
/// home in the naming log) and, for one that has a home, one lookup of its
/// printed name, and at most three reads per import. In an active unit the same
/// reads again, one write per variable (`of_var`) and one per referenced
/// global variable. Nothing is
/// allocated when the tables have their capacity. The walk's part is
/// `names::qualify`'s: in an active unit one step per statement read where
/// a list is entered, one per binding of a row entered and left, and the
/// descent asked for the references to globals; nothing in a unit that is
/// not active. The tests of `oracle_tests.rs` assert that the steps are
/// linear at 10,000 references and at 10,000 bindings.
pub(crate) fn decide(bir: &mut Bir, idents: &[Ident]) {
    let Some(mut scope) = bir.js_scope.take() else { return };
    let mut globals = std::mem::take(&mut scope.globals);
    globals.names.clear();
    globals.rows.clear();
    globals.links.clear();
    globals.raw_variables.clear();
    globals.of_var.clear();
    globals.covering.clear();
    globals.opened.clear();
    globals.moved.clear();
    globals.active = false;
    let ident = |bir: &Bir, var: usize| idents.get(bir.vars.j_origin[var].index()).copied();
    let variables = bir.vars.len();
    globals.steps += variables;
    for (var, head) in scope.site_heads.iter().enumerate().take(variables) {
        if *head == 0 {
            continue;
        }
        let Some(ident) = ident(bir, var) else { continue };
        if crate::js_ir::arena::is_raw_js_name(&ident) {
            globals.raw_variables.push(VarId(var as u32));
        }
        if is_js_global(&ident) {
            // What the descent gives as a reference to a global is a
            // variable with the flag (`JsStmt::below`): a global without
            // it would never be decided (decision 14).
            debug_assert!(
                bir.vars.flags(VarId(var as u32)).contains(crate::bir::VarFlags::JS_GLOBAL),
                "a referenced JavaScript global without `VarFlags::JS_GLOBAL`"
            );
            let row = globals.row(ident.name_atom());
            let head = globals.rows[row as usize].global;
            globals.rows[row as usize].global = globals.link(head, var as u32);
        }
    }
    if !globals.rows.is_empty() {
        globals.active = bindings(bir, &scope, &mut globals, idents);
        if globals.active {
            globals.of_var.resize(variables, 0);
            let bound = bound(bir, &scope, &mut globals, idents);
            // Room for every binding the walk can have entered at once: a
            // variable is bound in one place.
            globals.covering.reserve_exact(bound);
            // And for every reference to a global: the walk qualifies each at
            // most once.
            let references = globals.references(&scope);
            globals.moved.reserve_exact(references);
        }
    }
    scope.globals = globals;
    bir.js_scope = Some(scope);
}

/// Step 2: whether a variable with a binder or a live imported module prints
/// with a referenced global's name; the rows an imported module binds are
/// flagged. A module that is imported without a reference does not count
/// (compiler/core/js_pass_external_shadow.ml:60-75). A variable has a binder when the naming log gave it
/// a home (`Log::bind` where a binder is written, `Log::close` for a
/// parameter): no binder node is read. A binder that was released since
/// keeps its home, so the answer can be yes where nothing binds the name
/// any more: the walk then counts no binding of it. One step and one
/// lookup per variable with a home, up to the first that binds a row, and
/// at most three steps per import.
fn bindings(bir: &Bir, scope: &super::scope::Scope, globals: &mut Globals, idents: &[Ident]) -> bool {
    use crate::js_ir::printer::convert_ident_atom;
    let mut bound = false;
    for var in 0..bir.vars.len() {
        if binds(bir, scope, globals, idents, var).is_some() {
            bound = true;
            break;
        }
    }
    let used = (0..bir.pools.j_modules.len()).filter(|&import| scope.import_uses.get(import).is_some_and(|&uses| uses > 0));
    globals.steps += bir.pools.j_modules.len();
    for import in used {
        globals.steps += 1;
        let module = &bir.pools.j_modules[import];
        if module.dynamic_import || module.id.is_js() {
            continue;
        }
        if let Some(&row) = globals.names.get(&convert_ident_atom(module.id.name_atom())) {
            globals.rows[row as usize].imported = true;
            bound = true;
        }
    }
    bound
}

/// The row of the referenced global name the variable `var` prints with,
/// when it has a binder (a home in the naming log) and is no JavaScript
/// identifier. Cost: O(1), one read of the home; one step and one lookup
/// for a variable with one.
fn binds(bir: &Bir, scope: &super::scope::Scope, globals: &mut Globals, idents: &[Ident], var: usize) -> Option<u32> {
    if scope.names.home(VarId(var as u32)) == super::names::ScopeId::NONE {
        return None;
    }
    globals.steps += 1;
    let ident = idents.get(bir.vars.j_origin[var].index())?;
    if ident.is_js() {
        return None;
    }
    globals.names.get(&crate::js_ir::printer::convert_ident_atom(ident.name_atom())).copied()
}

/// The table the walk reads, in an active unit: per variable with a binder
/// the row it prints as, per referenced global variable its row with
/// `GLOBAL`. One step and one lookup per variable with a home, and one
/// write per referenced global variable. Returns the number of
/// variables that print with a referenced global's name.
fn bound(bir: &Bir, scope: &super::scope::Scope, globals: &mut Globals, idents: &[Ident]) -> usize {
    let mut bound = 0;
    for var in 0..bir.vars.len() {
        if let Some(row) = binds(bir, scope, globals, idents, var) {
            globals.of_var[var] = row + 1;
            bound += 1;
        }
    }
    for row in 0..globals.rows.len() {
        let mut at = globals.rows[row].global;
        while at != 0 {
            let Link { item, next } = globals.links[at as usize - 1];
            at = next;
            globals.of_var[item as usize] = GLOBAL | (row as u32 + 1);
        }
    }
    bound
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn row_sizes() {
        assert_eq!(std::mem::size_of::<Row>(), 12);
        assert_eq!(std::mem::size_of::<Link>(), 8);
    }
}
