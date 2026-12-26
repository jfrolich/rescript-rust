//! The environments of the arms of matches with GADTs (CHECKER_REWRITE 10.29,
//! decisions 354 to 356). OCaml types the patterns of a match, unifies them again,
//! types the bodies and at the end of the unit the cases it takes for unused, each in
//! the environment of its arm (compiler/ml/typecore.ml:4843-4934), and keeps a
//! persistent map for each. Here an arm is a row in a tree, and [`Checker::go_to`]
//! moves the one type table from arm to arm. (R6c)

use super::expand::{ABBREV, NEWTYPE, TypeInfo};
use super::rows::Equation;
use super::unify::{CaseMark, Checker, GADT_LOCAL};

/// One arm of the unit. 0 is the unit, which has no equation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArmId(pub u32);

impl ArmId {
    pub const UNIT: ArmId = ArmId(0);
}

/// One arm. 24 bytes; one an arm typed in the unit, and one a match, whose own has the
/// scope of its instances and no equation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Arm {
    pub parent: ArmId,
    /// Of the unit 0, of a child one more than its parent's.
    pub depth: u32,
    /// Its own equations, a run of [`Checker::equations`].
    pub first: u32,
    pub len: u32,
    /// The innermost scope of instances, an index of `Members::scopes` or `NONE`.
    pub scope: u32,
    /// `Checker::gadt & GADT_LOCAL` in it.
    pub local: u8,
}

const _: () = assert!(std::mem::size_of::<Arm>() == 24);

/// The arms of a unit, and where the checker stands. Empty and [`ArmId::UNIT`] in a
/// unit without a match with GADTs.
#[derive(Debug, Default)]
pub struct Arms {
    /// Without the unit's: arm `i` is row `i - 1`. An arm comes after its parent.
    rows: Vec<Arm>,
    pub current: ArmId,
    /// The current arm still takes equations.
    open: bool,
    /// How many equations the type table has now.
    pub in_force: u32,
    /// Scratch of [`Checker::go_to`].
    way: Vec<ArmId>,
}

impl Arms {
    /// O(1). The unit's has no scope and nothing local.
    pub fn row(&self, arm: ArmId) -> Arm {
        match arm.0.checked_sub(1) {
            Some(at) => self.rows[at as usize],
            None => Arm {
                parent: ArmId::UNIT,
                depth: 0,
                first: 0,
                len: 0,
                scope: super::graph::NONE,
                local: 0,
            },
        }
    }

    /// O(1): whether an equation belongs to an arm here: in the open one. A test of the
    /// kernel that has no arm adds them to the unit.
    pub fn takes(&self) -> bool {
        self.open || self.rows.is_empty()
    }

    /// O(1): whether the unit has no match on a GADT so far.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// O(1): forget the unit; no pool is freed.
    pub fn reset(&mut self) {
        let Arms {
            rows,
            current,
            open,
            in_force,
            way,
        } = self;
        rows.clear();
        *current = ArmId::UNIT;
        *open = false;
        *in_force = 0;
        way.clear();
    }
}

impl Checker {
    /// A child of the current arm becomes the current one and takes the scopes,
    /// existential types and equations that come (`save_state`,
    /// compiler/ml/typecore.ml:1299-1301) until [`Checker::end_arm`] or
    /// [`Checker::drop_arm`]. No arm may be open: its equations are one run. So a
    /// function, whose later parameters see the equations of the earlier ones, has a
    /// child of the last parameter's arm for each. O(1).
    pub fn begin_arm(&mut self) {
        assert!(!self.arms.open, "an arm is open");
        let parent = self.arms.current;
        self.arms.rows.push(Arm {
            parent,
            depth: self.arms.row(parent).depth + 1,
            first: self.equations.len() as u32,
            len: 0,
            scope: self.g.members.scope(),
            local: self.gadt & GADT_LOCAL,
        });
        self.arms.current = ArmId(self.arms.rows.len() as u32);
        self.arms.open = true;
    }

    /// The level of the match whose arm is open (`get_newtype_level`,
    /// compiler/ml/typecore.ml:483-486). O(1).
    pub fn arm_level(&self) -> u32 {
        let members = &self.g.members;
        members.scopes[members.scope() as usize].level
    }

    /// Whether the current scope of instances is one at `level`. O(1).
    pub fn in_scope_of(&self, level: u32) -> bool {
        let members = &self.g.members;
        members.scope() != super::graph::NONE && self.arm_level() == level
    }

    /// Whether an arm is open, so that a pattern may add to it. O(1).
    pub fn in_arm(&self) -> bool {
        self.arms.open
    }

    /// The open arm takes nothing more; it stays the current one. O(1).
    pub fn end_arm(&mut self) -> ArmId {
        assert!(self.arms.open, "no arm is open");
        self.arms.open = false;
        let arm = self.arms.rows.last_mut().expect("the open arm");
        arm.len = self.equations.len() as u32 - arm.first;
        arm.scope = self.g.members.scope();
        arm.local = self.gadt & GADT_LOCAL;
        self.arms.current
    }

    /// The open arm was an attempt that failed (`set_state`,
    /// compiler/ml/typecore.ml:1303-1305): it is forgotten with its equations, and its
    /// parent is the current one. [`Checker::cut_equations`].
    pub fn drop_arm(&mut self) {
        assert!(self.arms.open, "no arm is open");
        let arm = self.arms.rows.pop().expect("the open arm");
        self.arms.open = false;
        self.arms.current = arm.parent;
        // The scope and the bit are the parent's as they were at `begin_arm`.
        self.leave_case(CaseMark {
            equations: arm.first,
            scope: arm.scope,
            local: arm.local,
        });
    }

    /// Stand in `arm`, a closed one, as when it was ended: its equations and those of
    /// the arms around it are in the type table and no others, and the scope of
    /// instances and [`GADT_LOCAL`] are its own. The equations of the arms left are
    /// taken out last first, those of the arms entered put in first first. A type may
    /// mean something else there, so what was memorized is forgotten when an equation
    /// moved (`check_abbrev_env`, compiler/ml/ctype.ml:1163). Not logged: a restore of
    /// the graph has to be in the arm its speculation began in.
    ///
    /// Cost: 1 step an arm and an equation on the way, not those of the unit, and
    /// [`Checker::cleanup_abbrev`].
    pub fn go_to(&mut self, arm: ArmId) {
        assert!(!self.arms.open, "an arm is open");
        if arm == self.arms.current {
            return;
        }
        let mut way = std::mem::take(&mut self.arms.way);
        let (mut from, mut to) = (self.arms.current, arm);
        let mut moved = 0;
        while from != to {
            #[cfg(test)]
            super::steps::tick();
            let (left, entered) = (self.arms.row(from), self.arms.row(to));
            if left.depth >= entered.depth {
                for at in (left.first..left.first + left.len).rev() {
                    self.swap_equation(at as usize);
                }
                self.arms.in_force -= left.len;
                moved += left.len;
                from = left.parent;
            } else {
                way.push(to);
                to = entered.parent;
            }
        }
        while let Some(next) = way.pop() {
            let entered = self.arms.row(next);
            for at in entered.first..entered.first + entered.len {
                self.swap_equation(at as usize);
            }
            self.arms.in_force += entered.len;
            moved += entered.len;
        }
        self.arms.way = way;
        self.arms.current = arm;
        let row = self.arms.row(arm);
        self.stand_in_scope(row.scope);
        self.gadt = self.gadt & !GADT_LOCAL | row.local;
        if moved != 0 {
            self.cleanup_abbrev();
        }
    }

    /// The equation's part of the row of its type changes places with what
    /// [`Equation`] keeps. 1 step.
    pub(super) fn swap_equation(&mut self, at: usize) {
        #[cfg(test)]
        super::steps::tick();
        let equation = &mut self.equations[at];
        let row = &mut self.types.rows[equation.type_index as usize];
        let kept = Equation::of(equation.type_index, *row);
        *row = TypeInfo {
            manifest: equation.manifest,
            newtype: equation.newtype,
            flags: row.flags & !(ABBREV | NEWTYPE) | equation.flags as u8,
            ..*row
        };
        *equation = kept;
    }
}
