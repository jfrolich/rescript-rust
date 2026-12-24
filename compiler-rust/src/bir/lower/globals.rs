//! The external-shadow decision (THREE_TREES 11.4, "T5 design" and "T6r:
//! the naming replay behind the interface", decisions 10, 14 and 28 to
//! 31): which references to JavaScript globals print as `globalThis.name`
//! because a binding around them prints with the global's name. The
//! legacy pass is `lambda/js_pass_external_shadow.rs`; this takes the same
//! decision in the walk of the naming replay (`names::replay`), which is
//! the legacy pass's own walk. `decide` builds the table of the referenced
//! global names from what the lowering recorded by variable (the heads of
//! the sites, the homes of the naming log, a count of live references per
//! imported module) and says whether a binding or an import can print
//! with one (`Globals::active`). The walk then keeps, per name, the number
//! of the bindings of that name that cover the place it is at, and a
//! reference its descent finds (`JsStmt::below`) is qualified when that
//! number is not zero or an imported module prints with the name. No node
//! is read by an id.
use super::js::{Js, Pools};
use super::js_stmt::JsStmt;
use crate::bir::{Bir, ImportId, VarId};
use crate::emit::row::Kind;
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
    /// global's name, or a referenced global's name holds an underscore
    /// (`underscored`): the replay's walk counts bindings and asks its
    /// descent for the references to globals. False in almost every unit.
    pub(crate) active: bool,
    /// The rows of the bindings the walk has entered, innermost last.
    covering: Vec<u32>,
    /// Where the bindings of each open list and of each held statement of
    /// the walk start in `covering`, innermost last.
    opened: Vec<u32>,
    /// Variables read, variables with a home looked up, imports read,
    /// statements read for the declarations of a list, bindings entered
    /// and left, the steps of `element_bindings`, and in an active unit
    /// the nodes the replay's descent read (`Replayed::descended` counts
    /// them too).
    pub(crate) steps: usize,
    /// References that print as `globalThis.name`.
    pub(crate) qualified: usize,
    /// The spellings of the referenced variables that are JavaScript names
    /// (`js_ir::arena::is_raw_js_name`), written by step 1: the raw names
    /// of the naming replay (`names::Program::raw`). May repeat a name.
    pub(crate) raw: Vec<Name>,
    /// The referenced global names that hold an underscore, with their
    /// rows: the only names a variable of the substitution pass
    /// (`<binder>_<suffix>`, `element_bindings`) can print with. Empty in
    /// almost every unit, which then reads no block declaration.
    underscored: Vec<(Name, u32)>,
    /// The spelling of a substitution variable and its printed form, kept
    /// so that spelling one allocates nothing once they have capacity.
    spelled: String,
    printed: String,
}

/// `is_js_global` of the legacy pass. Cost: O(1).
pub(super) fn is_js_global(ident: &Ident) -> bool {
    ident.is_js_global()
}

impl Globals {
    /// The row of `name`, added when new. Cost: one lookup; O(name bytes)
    /// for a new row, which is read once for an underscore (`underscored`).
    fn row(&mut self, name: Name) -> u32 {
        let next = self.rows.len() as u32;
        let row = *self.names.entry(name).or_insert(next);
        if row == next {
            self.rows.push(Row { covering: 0, global: 0, imported: false });
            if name.as_str().contains('_') {
                self.underscored.push((name, row));
            }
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
        self.cover(entry - 1);
    }

    /// One more binding of `row` covers the walk. One step, one push.
    fn cover(&mut self, row: u32) {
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

    /// The decision for a reference to the global `var` at the place the
    /// walk is at: a binding around it, or an imported module, prints
    /// with its name. Cost: O(1), one read of `of_var` and one of the row.
    pub(crate) fn qualifies(&mut self, var: VarId) -> bool {
        let Some(&entry) = self.of_var.get(var.index()) else { return false };
        if entry & GLOBAL == 0 {
            return false;
        }
        let row = self.rows[((entry & !GLOBAL) - 1) as usize];
        let qualified = row.covering != 0 || row.imported;
        self.qualified += usize::from(qualified);
        qualified
    }

    /// The walk enters `list`: the bindings its declarations bring cover
    /// it, those of the block statements among its statements included
    /// (`JsStmt::declarations`: the flatten pass splices such a block, and
    /// the legacy pass counts its declarations in the list,
    /// `add_declarations`). They are entered before a statement of the
    /// list is walked, so a declaration after a reference in the same list
    /// covers it. Cost: one step per statement read, `enter` per
    /// declaration, and `element_bindings` per declaration when a
    /// referenced global's name holds an underscore.
    pub(crate) fn enter_list<B: JsStmt>(&mut self, js: &mut B, a: &Pools, idents: &[Ident], list: B::L) {
        let read = js.declarations(a, list, |js, a, statement| {
            let Some(var) = js.declared(a, statement) else { return };
            self.enter(var);
            if !self.underscored.is_empty() {
                element_bindings(js, a, self, idents, var, statement);
            }
        });
        self.steps += read as usize;
    }
}

/// Build the table of the decision for the finished unit: the rows of the
/// referenced global names, and, when a binding or an import can print
/// with one (`Globals::active`), the row of each variable the replay's
/// walk reads (`of_var`). `idents` gives the identifier a variable prints
/// as, by origin. The references are decided by the walk
/// (`names::replay`), which runs next.
///
/// Cost. A unit that references no JavaScript global: one read per
/// variable (its site head). Otherwise also one read per variable (its
/// home in the naming log) and, for one that has a home, one lookup of its
/// printed name, and at most three reads per import. In an active unit the same
/// reads again, one write per variable (`of_var`) and one per referenced
/// global variable. Nothing is
/// allocated when the tables have their capacity. The walk's part is
/// `names::replay`'s: in an active unit one step per statement read where
/// a list is entered, one per binding of a row entered and left, and the
/// descent asked for the references to globals; nothing in a unit that is
/// not active. The tests of `oracle_tests.rs` assert that the steps are
/// linear at 10,000 references and at 10,000 bindings.
pub(crate) fn decide(bir: &mut Bir, idents: &[Ident], registered: &[ImportId]) {
    let Some(mut scope) = bir.js_scope.take() else { return };
    let mut globals = std::mem::take(&mut scope.globals);
    globals.names.clear();
    globals.rows.clear();
    globals.links.clear();
    globals.raw.clear();
    globals.underscored.clear();
    globals.of_var.clear();
    globals.covering.clear();
    globals.opened.clear();
    globals.active = false;
    let ident = |bir: &Bir, var: usize| idents.get(bir.vars.j_origin[var].index()).copied();
    let variables = bir.vars.len();
    globals.steps += variables;
    for (var, head) in scope.site_heads.iter().enumerate().take(variables) {
        if *head == 0 {
            continue;
        }
        let Some(ident) = ident(bir, var) else { continue };
        if crate::js_ir::arena::is_raw_js_name(&ident) && scope.uses[var].remaining > 0 {
            globals.raw.push(ident.name_atom());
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
        globals.active = bindings(bir, &scope, &mut globals, idents, registered) || !globals.underscored.is_empty();
        if globals.active {
            globals.of_var.resize(variables, 0);
            let bound = bound(bir, &scope, &mut globals, idents);
            // Room for every binding the walk can have entered at once: a
            // variable is bound in one place, and an element of a block
            // declaration is a node (`element_bindings`).
            let room = if globals.underscored.is_empty() { bound } else { bir.nodes.len() };
            globals.covering.reserve_exact(room);
        }
    }
    scope.globals = globals;
    bir.js_scope = Some(scope);
}

/// Step 2: whether a variable with a binder, a live imported module or one
/// of the `registered` ones, which are imported without a reference, prints with a referenced global's name; the rows an imported module
/// binds are flagged. A variable has a binder when the naming log gave it
/// a home (`Log::bind` where a binder is written, `Log::close` for a
/// parameter): no binder node is read. A binder that was released since
/// keeps its home, so the answer can be yes where nothing binds the name
/// any more: the walk then counts no binding of it. One step and one
/// lookup per variable with a home, up to the first that binds a row, and
/// at most three steps per import.
fn bindings(bir: &Bir, scope: &super::scope::Scope, globals: &mut Globals, idents: &[Ident], registered: &[ImportId]) -> bool {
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
    for import in used.chain(registered.iter().map(|import| import.index())) {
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

/// The variables the substitution pass declares for the elements of
/// the block declaration `statement` of `var`, entered as bindings of
/// the rows of the referenced globals they print as. The backend in
/// use runs the external-shadow pass after that pass
/// (lam_compile_main.ml:418-425), so they shadow a global of their
/// name. The pass (js_pass_flatten_and_mark_dead.ml, `subst_map`; Rust
/// `Substitute::statement`) binds `<binder>_<suffix>` before a live
/// `Strict`, `StrictOpt` or `Alias` declaration of an immutable block
/// of two or more elements (an alias of deep constants excepted) for
/// each element that is not simple (`simple_element`). Its variables
/// stand in a block statement beside the declaration, so they are in
/// the declaration's scope: they cover what the declaration covers. A
/// live declaration is one the tail-call pass does not find dead: a dead one
/// is in no list the replay opens (`splice::open_list`).
///
/// Cost: O(1) for a declaration that is not one of a block; otherwise
/// one step per element (twice for an alias, whose elements are read
/// for deep constants first, one step per node of an element) and, per
/// element that is not simple, O(binder name + suffix bytes) to spell
/// its name into the kept buffers and one string comparison per
/// underscored row. Nothing is allocated once the buffers have their
/// capacity (`deep_constant` apart).
fn element_bindings<B: JsStmt>(js: &B, a: &Pools, globals: &mut Globals, idents: &[Ident], var: VarId, statement: &B::S) {
    use crate::lambda::TagInfo;
    use crate::lambda::lam_compat::LetKind;
    if js.stmt_kind(a, statement) != Kind::Declare {
        return;
    }
    let Some(value) = js.value_of(a, statement) else { return };
    // The `LetKind` (`JsStmt::stmt_aux`).
    let kind = u16::from(js.stmt_aux(a, statement));
    let alias = kind == LetKind::Alias as u16;
    if !(alias || kind == LetKind::Strict as u16 || kind == LetKind::StrictOpt as u16) {
        return;
    }
    // `aux` 0: an immutable block (`emit::row::Kind::BlockLit`).
    if js.kind(a, value) != Kind::BlockLit || js.aux(a, value) != 0 {
        return;
    }
    let origin = a.vars.j_origin[var.index()];
    let Some(ident) = idents.get(origin.index()) else { return };
    if ident.is_js() {
        return;
    }
    let Some(info) = js.info_of(a, value) else { return };
    let tag = a.block_tag(info);
    let elements = js.arity(a, value);
    let count = match tag {
        TagInfo::Record(_) | TagInfo::RecordInlined(_) => tag.logical_field_count(),
        _ => elements as usize,
    };
    if count < 2 {
        return;
    }
    if alias && (0..elements).all(|index| deep_constant(js, a, js.operand(a, value, index), &mut globals.steps)) {
        return;
    }
    for index in 0..elements {
        globals.steps += 1;
        if simple_element(js, a, idents, js.operand(a, value, index)) {
            continue;
        }
        let mut spelled = std::mem::take(&mut globals.spelled);
        spelled.clear();
        spelled.push_str(ident.name());
        spelled.push('_');
        let field = match tag {
            TagInfo::Module(fields) => fields.get(index as usize).map(String::as_str),
            TagInfo::Record(record) => record.fields.get(index as usize).map(|(field, _)| field.as_str()),
            _ => None,
        };
        match field {
            Some(field) => spelled.push_str(field),
            None => {
                use std::fmt::Write;
                write!(spelled, "{index}").expect("writing to a string");
            }
        }
        let mut printed = std::mem::take(&mut globals.printed);
        crate::js_ir::printer::convert_ident_into(&spelled, &mut printed);
        for at in 0..globals.underscored.len() {
            let (name, row) = globals.underscored[at];
            if name.as_str() == printed {
                globals.cover(row);
            }
        }
        globals.spelled = spelled;
        globals.printed = printed;
    }
}

/// `is_simple_block_binding_item` of the substitution pass on a lowered
/// element: a variable that no assignment or JavaScript code may change
/// (`var_may_change`: not `ASSIGNED`, not a JavaScript global), a module
/// member, a number, a string, a template without holes, a boolean or
/// `undefined`. O(1).
fn simple_element<B: Js>(js: &B, a: &Pools, idents: &[Ident], item: B::Ref<'_>) -> bool {
    match js.kind(a, item) {
        Kind::Var => js.var_of(a, item).is_some_and(|var| {
            !a.vars.flags(var).contains(crate::bir::VarFlags::ASSIGNED)
                && !idents.get(a.vars.j_origin[var.index()].index()).is_some_and(is_js_global)
        }),
        // `aux` 1: a template without holes (`emit::row::Kind::Template`).
        Kind::Template => js.aux(a, item) == 1,
        Kind::Qualified | Kind::Number | Kind::Str | Kind::Bool | Kind::Undefined => true,
        _ => false,
    }
}

/// `is_deep_constant_block_binding_item` of the substitution pass: a
/// constant, or an optional or an immutable block of them. One step per
/// node of the element it reads, up to the first that is none. A loop
/// over the options and blocks that are open, innermost last, each with
/// the operand to read next: no recursion, and no allocation for an
/// element that nests at most eight deep. The stack is the call's own
/// (a local of eight entries, not a scratch of the walk), so an element
/// that nests deeper allocates once in every call that reads it, and
/// frees it at the call's end. It is called for the elements of a block
/// declaration in a unit that has an underscored global only.
fn deep_constant<'r, B: Js>(js: &B, a: &'r Pools, item: B::Ref<'r>, steps: &mut usize) -> bool {
    let mut open: smallvec::SmallVec<[(B::Ref<'r>, u32); 8]> = smallvec::SmallVec::new();
    let mut next = Some(item);
    loop {
        if let Some(item) = next.take() {
            *steps += 1;
            match js.kind(a, item) {
                Kind::Template if js.aux(a, item) == 1 => {}
                Kind::Number | Kind::Str | Kind::Bool | Kind::Undefined => {}
                Kind::Optional => open.push((item, 0)),
                Kind::BlockLit if js.aux(a, item) == 0 => open.push((item, 0)),
                _ => return false,
            }
        }
        let Some((parent, at)) = open.last_mut() else { return true };
        if *at < js.arity(a, *parent) {
            next = Some(js.operand(a, *parent, *at));
            *at += 1;
        } else {
            open.pop();
        }
    }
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
