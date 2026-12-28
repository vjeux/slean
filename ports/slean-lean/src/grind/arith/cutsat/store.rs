//! The constraints of `cutsat` in the engine's form (spec 027 FR81): the bounds, the disequalities and the divisibility of each variable,
//! the equations that eliminate one, the values that the search has given and its conflict, [`Constraints`], stand in the goal's own store
//! ([`crate::grind::solver_store`]). All else that the solver's state has (Lean v4.37.0's `Cutsat.State`,
//! `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Types.lean`), terms, variables, their orders, splits and which variable occurs where, is in
//! Lean's fields alone.

use super::known::{Cnstr, Diseq, Dvd, Eqn, Known, Le, Unsat};
use super::util;
use crate::grind::arith::by_variable::{Lists, Slots, Values};
use crate::grind::egraph_store::EGraphSlot;
use crate::grind::handles::Res;
use crate::grind::solver_store::{self, Saved, Solver, Store};
use lean_obj::{Nat, Obj};
use lean_types::Option as LOption;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    DiseqCnstr as LDiseq, DvdCnstr as LDvd, EqCnstr as LEq, LeCnstr as LLe, State,
};
use lean_types::lean::meta::tactic::grind::types::Goal;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::number::Cut;
use slean_meta_arena::grind::named::each;

/// The solver's constraints.
#[derive(Clone)]
pub(crate) struct Constraints {
    pub(super) dvds: Slots<Dvd>,
    pub(super) lowers: Lists<Le>,
    pub(super) uppers: Lists<Le>,
    pub(super) diseqs: Lists<Diseq>,
    /// `elimEqs`
    pub(super) elims: Slots<Eqn>,
    /// `assignment`
    pub(super) values: Values,
    /// `conflict?`
    conflict: Option<Unsat>,
    conflict_is_new: bool,
}

impl Constraints {
    /// `lowers`, or `uppers`.
    pub(super) fn bounds(&self, lower: bool) -> &Lists<Le> {
        if lower { &self.lowers } else { &self.uppers }
    }

    /// (see [`Constraints::bounds`])
    pub(super) fn bounds_mut(&mut self, lower: bool) -> &mut Lists<Le> {
        if lower {
            &mut self.lowers
        } else {
            &mut self.uppers
        }
    }

    /// A new variable: without constraints.
    pub(super) fn add_variable(&mut self) {
        self.dvds.add_variable();
        self.lowers.add_variable();
        self.uppers.add_variable();
        self.diseqs.add_variable();
        self.elims.add_variable();
    }

    pub(super) fn conflict(&self) -> Option<&Unsat> {
        self.conflict.as_ref()
    }

    pub(super) fn set_conflict(&mut self, h: Unsat) {
        (self.conflict, self.conflict_is_new) = (Some(h), true);
    }

    /// The objects that it holds itself.
    fn objs(&self) -> impl Iterator<Item = &Obj> {
        let bounds = self.lowers.objs().chain(self.uppers.objs());
        let slots = self.dvds.objs().chain(self.elims.objs());
        let others = self.diseqs.objs().chain(self.values.objs());
        bounds.chain(slots).chain(others)
    }

    /// Each constraint.
    fn all(&self) -> impl Iterator<Item = Cnstr> {
        let dvds = self.dvds.iter().flatten().map(Cnstr::from);
        let bounds = self.lowers.iter().chain(self.uppers.iter());
        let elims = self.elims.iter().flatten().map(Cnstr::from);
        let conflict = self.conflict.iter().flat_map(Unsat::named);
        dvds.chain(bounds.map(Cnstr::from))
            .chain(self.diseqs.iter().map(Cnstr::from))
            .chain(elims)
            .chain(conflict)
    }
}

/// The solver.
pub(crate) struct Cutsat;

/// The number of its state, the one that it has.
fn its() -> Nat {
    Nat::small(0)
}

impl Solver for Cutsat {
    type State = State;
    type Struct = State;
    type Part = Constraints;
    type Known = Known;

    fn ext_id() -> Cut {
        util::ext_id()
    }

    fn store(s: &EGraphSlot) -> &Store<Self> {
        &s.cutsat
    }

    fn store_mut(s: &mut EGraphSlot) -> &mut Store<Self> {
        &mut s.cutsat
    }

    fn structs(s: &State) -> &[State] {
        std::slice::from_ref(s)
    }

    fn with_struct(s: State, i: usize, f: impl FnOnce(State) -> State) -> State {
        if i == 0 { f(s) } else { s }
    }

    fn get(g: &mut GoalM<'_>, _: &Nat) -> Res<State> {
        util::get(g)
    }

    fn fields(s: &State) -> Vec<&Obj> {
        vec![
            s.dvds(),
            s.lowers(),
            s.uppers(),
            s.diseqs(),
            s.elim_eqs(),
            s.assignment(),
            s.conflict_q().obj(),
        ]
    }

    fn read(s: &State, known: &mut Known) -> Constraints {
        Constraints {
            dvds: Slots::of(s.dvds(), |c: &LDvd| known.dvd_of(c)),
            lowers: Lists::of(s.lowers(), |c: &LLe| known.le_of(c)),
            uppers: Lists::of(s.uppers(), |c: &LLe| known.le_of(c)),
            diseqs: Lists::of(s.diseqs(), |c: &LDiseq| known.diseq_of(c)),
            elims: Slots::of(s.elim_eqs(), |c: &LEq| known.eq_of(c)),
            values: Values::of(s.assignment()),
            conflict: s.conflict_q().get().map(|h| known.unsat_of(h)),
            conflict_is_new: false,
        }
    }

    fn is_behind(c: &Constraints) -> bool {
        c.dvds.is_behind()
            || c.lowers.is_behind()
            || c.uppers.is_behind()
            || c.diseqs.is_behind()
            || c.elims.is_behind()
            || c.values.is_behind()
            || c.conflict_is_new
    }

    fn fill(mut s: State, c: &mut Constraints, known: &mut Known) -> State {
        // (each field comes out before it changes: then it changes in place)
        let none = || Obj::boxed(0);
        macro_rules! fill {
            ($($part:ident: $field:ident, $with:ident, $lean:ident;)*) => { $(
                if c.$part.is_behind() {
                    let field = s.$field().clone();
                    s = s.$with(none());
                    s = s.$with(c.$part.fill(field, |c| known.$lean(c)));
                }
            )* };
        }
        fill! {
            dvds: dvds, with_dvds, lean_dvd;
            lowers: lowers, with_lowers, lean_le;
            uppers: uppers, with_uppers, lean_le;
            diseqs: diseqs, with_diseqs, lean_diseq;
            elims: elim_eqs, with_elim_eqs, lean_eq;
        }
        if c.values.is_behind() {
            let values = s.assignment().clone();
            s = s.with_assignment(none());
            s = s.with_assignment(c.values.fill(values));
        }
        if c.conflict_is_new {
            let h = c.conflict.as_ref().map(|h| known.lean_unsat(h));
            s = s.with_conflict_q(LOption::from_option(h));
            c.conflict_is_new = false;
        }
        s
    }

    fn visit_objs<'a>(
        parts: impl Iterator<Item = &'a Constraints>,
        known: &Known,
        f: &mut dyn FnMut(&Obj),
    ) {
        known.objs().for_each(&mut *f);
        let mut all: Vec<Cnstr> = known.cnstrs().cloned().collect();
        for part in parts {
            part.objs().for_each(&mut *f);
            all.extend(part.all());
        }
        each(all, |c| c.given().into_iter().for_each(|g| g.objs(f)));
    }
}

/// `f` on the constraints.
pub(super) fn read<R>(g: &mut GoalM<'_>, f: impl FnOnce(&Constraints) -> R) -> Res<R> {
    solver_store::read::<Cutsat, R>(g, &its(), f)
}

/// `f` on the constraints, which it may change.
pub(super) fn change<R>(g: &mut GoalM<'_>, f: impl FnOnce(&mut Constraints) -> R) -> Res<R> {
    solver_store::change::<Cutsat, R>(g, &its(), f)
}

/// The state as it is now.
pub(super) fn save(g: &mut GoalM<'_>) -> Res<Saved<Cutsat>> {
    solver_store::save(g, &its())
}

/// The state as it was when it was saved.
pub(super) fn restore(g: &mut GoalM<'_>, saved: Saved<Cutsat>) {
    solver_store::restore(g, &its(), saved);
}

/// `f` on which object each constraint is that Lean's code has met.
pub(super) fn known<R>(g: &mut GoalM<'_>, f: impl FnOnce(&mut Known) -> R) -> R {
    solver_store::known::<Cutsat, R>(g, f)
}

/// The object that `c` is for Lean's code.
pub(super) fn object_of(g: &mut GoalM<'_>, c: Cnstr) -> Obj {
    known(g, |known| known.object(c).clone())
}

/// `f` on the state of a goal that Lean's code may have made, and on its values; `None`: it has none.
pub(crate) fn of_goal<R>(goal: &Goal, f: impl FnOnce(&State, &Values) -> R) -> Option<R> {
    solver_store::of_goal::<Cutsat, R>(goal, 0.into(), |s, c| f(s, &c.values))
}
