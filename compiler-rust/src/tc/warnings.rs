//! Which warnings are on (R5b-5, CHECKER_REWRITE.md 10.22, decisions 115 and
//! 116): the sets a unit's attributes make, and the set each warning is asked
//! in. A warning that is off is no row of `Scopes::warnings`.

use super::scope::{Binder, BinderKind, Key, LOCAL_VALUE, Namespace, USED};
use super::scope::{Scopes, Warning, WarningKind};
use crate::diagnostics::WarningConfig;

/// From armed entry `first` on, entries were armed under set `set`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArmedRun {
    pub first: u32,
    pub set: u32,
}

/// The sets of a unit. Lexical, as `Scopes::current` is: whoever enters the
/// scope of a construct's attributes puts the set before it back.
pub struct WarningSets {
    /// Row 0 is the unit's; one row more for each attribute that changed one.
    pub sets: Vec<WarningConfig>,
    /// The set in force.
    pub current: u32,
    /// Those of the scopes around the one in force, the innermost last.
    outer: Vec<u32>,
    /// The sets of `Scopes::armed`, which is under set 0 before the first run.
    pub armed: Vec<ArmedRun>,
    /// A warning was raised that is an error: the unit is refused at its end
    /// (`Warnings.check_fatal`, compiler/ext/warnings.ml:500).
    pub fatal: bool,
}

/// What is on in a unit whose driver says nothing: all but 4 and 41, which are
/// off in OCaml too (compiler/ext/bsc_warnings.ml:47) and are the two that cost
/// work of their own when they are on.
pub const UNSET: WarningConfig = WarningConfig::all_but(&[4, 41]);

impl Default for WarningSets {
    fn default() -> WarningSets {
        WarningSets {
            sets: vec![UNSET],
            current: 0,
            outer: Vec::new(),
            armed: Vec::new(),
            fatal: false,
        }
    }
}

impl WarningSets {
    /// O(1): the sets of a unit that starts with `config`.
    pub fn start(&mut self, config: WarningConfig) {
        self.sets.clear();
        self.sets.push(config);
        self.current = 0;
        self.outer.clear();
        self.armed.clear();
        self.fatal = false;
    }

    /// O(1): a scope starts with the set in force.
    pub fn enter(&mut self) {
        self.outer.push(self.current);
    }

    /// O(1): the set of the scope around it is in force again.
    pub fn leave(&mut self) {
        self.current = self.outer.pop().expect("a scope is open");
    }

    /// O(1): how many scopes are open, for [`WarningSets::leave_to`].
    pub fn depth(&self) -> u32 {
        self.outer.len() as u32
    }

    /// O(1): the scopes opened since [`WarningSets::depth`] was `depth` are left.
    pub fn leave_to(&mut self, depth: u32) {
        if let Some(&set) = self.outer.get(depth as usize) {
            self.current = set;
            self.outer.truncate(depth as usize);
        }
    }

    /// O(1): whether warning `number` is on now.
    pub fn on(&self, number: u8) -> bool {
        self.sets[self.current as usize].is_on(number)
    }

    /// O(1): entry `at` of `Scopes::armed` is under the current set.
    pub(super) fn arm(&mut self, at: u32) {
        self.arm_under(at, self.current);
    }

    /// O(1): entry `at` of `Scopes::armed` is under `set`.
    pub(super) fn arm_under(&mut self, at: u32, set: u32) {
        if self.armed.last().map_or(0, |run| run.set) != set {
            self.armed.push(ArmedRun { first: at, set });
        }
    }

    /// The set entry `at` was armed under: a binary search.
    pub(super) fn armed_under(&self, at: u32) -> u32 {
        let after = self.armed.partition_point(|run| run.first <= at);
        self.armed[..after].last().map_or(0, |run| run.set)
    }

    /// Amortized O(1): forget the runs of entries from `mark` on.
    pub(super) fn disarm(&mut self, mark: u32) {
        while self.armed.last().is_some_and(|run| run.first >= mark) {
            self.armed.pop();
        }
    }

    /// Amortized O(1) over entries in order: the set entry `at` was armed under
    /// is in force. `run` starts at 0 and is the caller's place in the runs.
    pub fn enter_armed(&mut self, at: u32, run: &mut usize) {
        if at == 0 {
            self.current = 0;
        }
        while let Some(next) = self.armed.get(*run)
            && next.first <= at
        {
            self.current = next.set;
            *run += 1;
        }
    }
}

impl Scopes {
    /// `@warning(list)`, or `@warnerror(list)` when `errors`
    /// (`Builtin_attributes.warning_attribute`, compiler/ml/
    /// builtin_attributes.ml:141-160): the set in force from now on. `None`
    /// is a payload that is no string. A list that is ill formed changes
    /// nothing; both are warning 47 at `loc`, under the set in force. A caller
    /// with several attributes takes the last one first. O(the list).
    pub fn change_warnings(&mut self, errors: bool, list: Option<&str>, loc: u32) {
        let sets = &mut self.warning_sets;
        let mut set = sets.sets[sets.current as usize].clone();
        let parsed = list.map(|list| match errors {
            true => set.parse_as_error(list),
            false => set.parse(list),
        });
        let name = u32::from(errors);
        match parsed {
            Some(Ok(())) => {
                sets.current = sets.sets.len() as u32;
                sets.sets.push(set);
            }
            Some(Err(_)) => self.warn(WarningKind::IllegalPayload, loc, 0, name),
            None => self.warn(WarningKind::IllegalPayload, loc, 1, name),
        }
    }

    /// O(1): raise a warning, when it is on.
    pub fn warn(&mut self, kind: WarningKind, loc: u32, a: u32, b: u32) {
        let number = self.warning_number(kind, a, b);
        let set = &self.warning_sets.sets[self.warning_sets.current as usize];
        if !set.is_on(number) {
            return;
        }
        let error = set.is_error_number(number);
        self.warning_sets.fatal |= error;
        self.warnings.push(Warning {
            kind,
            error,
            loc,
            a,
            b,
        });
    }

    /// The variables of one pattern of a `let` inside an expression: one that nobody
    /// uses is warning 26 when all of them are unused, else 27
    /// (compiler/ml/typecore.ml:5018-5051). O(variables), no step; a pattern of
    /// several has a row of 8 bytes.
    pub fn local_values(&mut self, variables: &[Binder]) {
        for binder in variables {
            self.binders.used[binder.0 as usize] |= LOCAL_VALUE;
        }
        if let [first, .., last] = variables {
            debug_assert!(first.0 < last.0, "made in this order");
            self.local_patterns.push((first.0, last.0));
        }
    }

    /// At the end of the unit, when every use is known: leaves the rows of
    /// `Scopes::local_patterns` of which a variable is used (`some_used`,
    /// compiler/ml/typecore.ml:5018-5051). 1 step a variable, to the first used of
    /// each pattern, whatever number of them is unused.
    pub(super) fn keep_used_patterns(&mut self) {
        let binders = &self.binders;
        self.local_patterns.retain(|&(first, last)| {
            (first as usize..=last as usize).any(|at| {
                #[cfg(test)]
                super::steps::tick();
                binders.kind[at] == BinderKind::Let && binders.used[at] & USED != 0
            })
        });
    }

    /// The number of a [`LOCAL_VALUE`] that nobody uses, after
    /// [`Scopes::keep_used_patterns`]: a binary search.
    pub(super) fn unused_local(&self, binder: Binder) -> u8 {
        let at = binder.0;
        // The rows do not overlap: a pattern is typed at once.
        let after = self.local_patterns.partition_point(|row| row.0 <= at);
        match self.local_patterns[..after].last() {
            Some(&(_, last)) if at <= last => 27,
            _ => 26,
        }
    }

    /// O(1): `Warnings.number` (compiler/ext/warnings.ml:66-132) of a row.
    pub fn warning_number(&self, kind: WarningKind, a: u32, b: u32) -> u8 {
        match kind {
            WarningKind::Deprecated
            | WarningKind::DeprecatedMember
            | WarningKind::DeprecatedInclusion => 3,
            WarningKind::PartialApplication => 5,
            WarningKind::MissingFields => 9,
            WarningKind::UnusedArgument => 20,
            WarningKind::NonreturningStatement => 21,
            WarningKind::Preprocessor => 22,
            WarningKind::UselessSpread => 23,
            WarningKind::WildcardOfConstant => 28,
            WarningKind::DuplicateMember => 30,
            WarningKind::ConstraintOnGadt => 62,
            WarningKind::UnusedOpen => 33,
            WarningKind::UnusedRecFlag => 39,
            WarningKind::AmbiguousName => 41,
            WarningKind::NonoptionalLabel => 43,
            WarningKind::OpenShadows => {
                let ns = Key(a).namespace();
                let member = [Namespace::Constructor as u32, Namespace::Label as u32];
                if member.contains(&ns) { 45 } else { 44 }
            }
            WarningKind::IllegalPayload => 47,
            WarningKind::FragileLiteral => 52,
            WarningKind::ToplevelExpression => 109,
            WarningKind::PrivateMutation => 111,
            WarningKind::RestOverlap => 112,
            WarningKind::Match | WarningKind::External => b as u8,
            WarningKind::Unused => self.unused_number(Binder(a)),
        }
    }

    /// The warning of a binder nobody uses. A value bound by a `let` inside an
    /// expression ([`LOCAL_VALUE`]) is a variable, one of a structure a declaration.
    /// O(1), or [`Scopes::unused_local`].
    fn unused_number(&self, binder: Binder) -> u8 {
        let at = binder.0 as usize;
        match self.binders.kind[at] {
            BinderKind::Let if self.binders.used[at] & LOCAL_VALUE != 0 => {
                self.unused_local(binder)
            }
            BinderKind::Let | BinderKind::External | BinderKind::RelativeExternal => 32,
            BinderKind::Alias => 26,
            BinderKind::Variable => 27,
            BinderKind::Type => 34,
            BinderKind::Index => 35,
            BinderKind::Constructor => 37,
            BinderKind::Extension => 38,
            BinderKind::Module | BinderKind::ModuleAlias => 60,
            BinderKind::Label
            | BinderKind::ExtensionName
            | BinderKind::FunctorParameter
            | BinderKind::ModuleType
            | BinderKind::ModuleTypeName => {
                unreachable!("never armed")
            }
        }
    }

    /// What `exhaust::check_delayed` does at the end of a unit, for names without a
    /// walk, and so without a match: 1 step per armed entry, in the order armed,
    /// each under the set it was armed in. A binder without `USED` (a constructor: without
    /// `POSITIVE`) raises `Unused` at its location;
    /// an open without `OPEN_USED` raises `UnusedOpen` at its location. Not
    /// called when the unit has an error: the warnings of a failing unit are
    /// those raised before the error (CHECKER_REWRITE 2.1, O15).
    #[cfg(test)]
    pub fn finish(&mut self) {
        let mut run = 0;
        for at in 0..self.armed.len() {
            self.warning_sets.enter_armed(at as u32, &mut run);
            let entry = self.armed[at];
            self.finish_entry(entry);
        }
        self.warning_sets.current = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::super::scope::DEPRECATED;
    use super::*;

    fn unit(config: &str, errors: &str) -> Scopes {
        let mut s = Scopes::new();
        s.enter();
        let mut set = WarningConfig::new();
        set.parse(config).unwrap();
        set.parse_as_error(errors).unwrap();
        s.warning_sets.start(set);
        s
    }

    fn arm(s: &mut Scopes, text: &str, kind: BinderKind, loc: u32) -> Binder {
        let key = Key::new(s.names.intern(text), kind.namespace());
        let binder = s.binders.push(key, 0, loc, kind);
        s.bind(binder);
        s.arm(binder);
        binder
    }

    fn raised(s: &Scopes) -> Vec<(u8, u32, bool)> {
        let row = |w: &Warning| (s.warning_number(w.kind, w.a, w.b), w.loc, w.error);
        s.warnings.iter().map(row).collect()
    }

    /// `e02.res` of the slice's OCaml programs: a floating attribute holds for
    /// the items after it of its own structure.
    #[test]
    fn a_warning_keeps_the_set_it_was_armed_in() {
        let mut s = unit("", "");
        let outer = s.warning_sets.current;
        s.change_warnings(false, Some("-32"), 0);
        arm(&mut s, "a", BinderKind::Let, 1);
        let inner = s.warning_sets.current;
        arm(&mut s, "b", BinderKind::Let, 2);
        s.change_warnings(false, Some("+32"), 0);
        arm(&mut s, "c", BinderKind::Let, 3);
        s.warning_sets.current = inner;
        arm(&mut s, "d", BinderKind::Let, 4);
        s.warning_sets.current = outer;
        arm(&mut s, "e", BinderKind::Let, 5);
        s.change_warnings(false, Some("-32"), 0);
        arm(&mut s, "g", BinderKind::Let, 6);
        s.finish();
        assert_eq!(raised(&s), [(32, 3, false), (32, 5, false)]);
        assert!(!s.warning_sets.fatal);
    }

    /// The first entries are under the unit's set, whatever the set was when
    /// `finish` is called.
    #[test]
    fn the_first_entries_have_the_set_of_the_unit() {
        let mut s = unit("", "");
        arm(&mut s, "a", BinderKind::Let, 1);
        s.change_warnings(false, Some("-32"), 0);
        s.finish();
        assert_eq!(raised(&s), [(32, 1, false)]);
        s.reset();
        assert_eq!(s.warning_sets.sets.len(), 1);
        assert!(s.warning_sets.on(9), "a unit that says nothing has all");
    }

    /// `e03.res` and `e04.res`: an error that is off is neither.
    #[test]
    fn an_error_is_one_only_when_it_is_on() {
        let mut s = unit("", "");
        s.change_warnings(true, Some("+32"), 0);
        arm(&mut s, "a", BinderKind::Let, 1);
        s.change_warnings(true, Some("-32"), 0);
        arm(&mut s, "b", BinderKind::Let, 2);
        s.finish();
        assert_eq!(raised(&s), [(32, 1, true), (32, 2, false)]);
        assert!(s.warning_sets.fatal);
        let mut s = unit("-32", "+32");
        arm(&mut s, "a", BinderKind::Let, 1);
        s.finish();
        assert!(s.warnings.is_empty() && !s.warning_sets.fatal);
    }

    /// A bad list changes nothing, not even by its good beginning, and is
    /// reported only while 47 is on.
    #[test]
    fn a_list_that_is_ill_formed() {
        let mut s = unit("", "");
        s.change_warnings(false, Some("-32!"), 7);
        s.change_warnings(true, None, 8);
        assert!(s.warning_sets.on(32));
        s.change_warnings(false, Some("-47"), 0);
        s.change_warnings(false, Some("nope!"), 9);
        assert_eq!(raised(&s), [(47, 7, false), (47, 8, false)]);
        assert_eq!((s.warnings[0].a, s.warnings[1].a), (0, 1));
    }

    #[test]
    fn numbers_of_unused_binders() {
        for (kind, number) in [
            (BinderKind::Let, 32),
            (BinderKind::External, 32),
            (BinderKind::RelativeExternal, 32),
            (BinderKind::Alias, 26),
            (BinderKind::Variable, 27),
            (BinderKind::Type, 34),
            (BinderKind::Index, 35),
            (BinderKind::Constructor, 37),
            (BinderKind::Extension, 38),
            (BinderKind::Module, 60),
            (BinderKind::ModuleAlias, 60),
        ] {
            let mut s = unit("-a", "-a");
            s.change_warnings(false, Some(&format!("+{number}")), 0);
            arm(&mut s, "M", kind, 1);
            s.finish();
            assert_eq!(raised(&s), [(number, 1, false)], "{kind:?}");
        }
        let mut s = unit("", "");
        let local = arm(&mut s, "x", BinderKind::Let, 1);
        s.binders.used[local.0 as usize] |= LOCAL_VALUE;
        s.finish();
        assert_eq!(raised(&s), [(26, 1, false)]);
    }

    /// A speculation that is undone takes its entries and their sets along.
    #[test]
    fn disarmed_entries_leave_no_set() {
        let mut s = unit("", "");
        arm(&mut s, "a", BinderKind::Let, 1);
        let mark = s.armed_mark();
        let before = s.warning_sets.current;
        s.change_warnings(false, Some("-32"), 0);
        arm(&mut s, "b", BinderKind::Let, 2);
        s.warning_sets.current = before;
        s.disarm(mark);
        arm(&mut s, "c", BinderKind::Let, 3);
        s.finish();
        assert_eq!(raised(&s), [(32, 1, false), (32, 3, false)]);
        // The undone entry had the set the next one has, but a later place.
        let mut s = unit("", "");
        let mark = s.armed_mark();
        arm(&mut s, "a", BinderKind::Let, 1);
        s.change_warnings(false, Some("-32"), 0);
        arm(&mut s, "b", BinderKind::Let, 2);
        s.disarm(mark);
        arm(&mut s, "c", BinderKind::Let, 3);
        s.finish();
        assert!(s.warnings.is_empty(), "{:?}", raised(&s));
        assert_eq!(s.warning_sets.current, 0);
    }

    /// 33 has the set of the open, 44 and 45 that of the use; an open under
    /// which all three are off never reports, whatever is on at the use.
    #[test]
    fn an_open_and_its_uses_have_their_own_sets() {
        use super::super::names::ModuleShape;
        use super::super::scope::{Found, NONE, OPEN_OVERRIDE, Resolved, UnitSource};
        use std::sync::Arc;
        struct NoUnits;
        impl UnitSource for NoUnits {
            fn segment(&mut self, _: &str) -> Option<Arc<super::super::segment::Segment>> {
                None
            }
        }
        let check = |at_open: &str, at_use: &str| {
            let mut s = unit("-a", "-a");
            arm(&mut s, "x", BinderKind::Let, 1);
            let structure = s.enter_structure();
            arm(&mut s, "x", BinderKind::Let, 2);
            let table = s.leave_structure(structure);
            let key = Key::new(s.names.intern("M"), Namespace::Module);
            let m = s.binders.push(key, table.0, 3, BinderKind::Module);
            let found = Found {
                item: Resolved::binder(m),
                layer: NONE,
            };
            s.change_warnings(false, Some(at_open), 0);
            for loc in [4, 5] {
                let shape = s.open_module(&[found], loc, NONE, true, &mut NoUnits);
                assert!(matches!(shape, Ok(ModuleShape::Structure(_))));
            }
            s.change_warnings(false, Some(at_use), 0);
            let x = Key::new(s.names.intern("x"), Namespace::Value);
            let found = s.find(x).unwrap();
            s.use_found(found, x, 6);
            s.finish();
            let silent = s.opens[0].flags & OPEN_OVERRIDE != 0;
            (raised(&s), silent)
        };
        assert_eq!(check("+33", "-33"), (vec![(33, 4, false)], false));
        assert_eq!(check("+45", "-45+44"), (vec![(44, 5, false)], false));
        assert_eq!(check("+44", "-44"), (vec![], false));
        assert_eq!(check("+32", "+33+44"), (vec![], true));
    }

    #[test]
    fn a_shadowed_member_is_45() {
        let s = unit("", "");
        for (ns, number) in [
            (Namespace::Value, 44),
            (Namespace::Type, 44),
            (Namespace::Module, 44),
            (Namespace::Constructor, 45),
            (Namespace::Label, 45),
        ] {
            let key = Key::new(super::super::name_table::Name(1), ns);
            assert_eq!(s.warning_number(WarningKind::OpenShadows, key.0, 0), number);
        }
    }

    /// `e05.res`: a `let` is deprecated from outside its structure only, an
    /// `external` and a type everywhere.
    #[test]
    fn a_let_is_deprecated_from_outside() {
        for (kind, inside) in [
            (BinderKind::Let, 0),
            (BinderKind::External, 1),
            (BinderKind::RelativeExternal, 1),
            (BinderKind::Type, 1),
        ] {
            let mut s = unit("", "");
            let structure = s.enter_structure();
            let binder = arm(&mut s, "x", kind, 1);
            s.binders.used[binder.0 as usize] |= DEPRECATED;
            let key = Key::new(s.names.intern("x"), kind.namespace());
            let used = |s: &mut Scopes| {
                let found = s.find(key).unwrap();
                s.use_found(found, key, 2);
                raised(s).iter().filter(|row| row.0 == 3).count()
            };
            assert_eq!(used(&mut s), inside, "{kind:?}");
            s.enter();
            assert_eq!(used(&mut s), 2 * inside, "in a function of it: {kind:?}");
            s.leave();
            let table = s.leave_structure(structure);
            // `M.x`: read from the table, no layer.
            let item = s.resolved(table, s.search(table, key).unwrap());
            let found = super::super::scope::Found {
                item,
                layer: super::super::scope::NONE,
            };
            s.use_found(found, key, 3);
            s.open(table, 0, super::super::scope::NONE, 0);
            assert_eq!(used(&mut s), 2 * inside + 2, "{kind:?}");
        }
    }

    /// 1 step an entry, whatever the number of sets.
    #[test]
    fn finish_is_linear() {
        for n in [1_000u32, 10_000] {
            let mut s = unit("", "");
            for i in 0..n {
                let list = if i % 2 == 0 { "-32" } else { "+32" };
                s.change_warnings(false, Some(list), 0);
                arm(&mut s, "x", BinderKind::Let, i);
            }
            let count = super::super::steps::scope(|| s.finish());
            assert_eq!(count, u64::from(n));
            assert_eq!(s.warnings.len() as u32, n / 2);
        }
    }
}
