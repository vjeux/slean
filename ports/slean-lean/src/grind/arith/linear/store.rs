//! The constraints of `grind`'s linear solver in the engine's form (spec 027 FR81): of each structure the bounds and the disequalities of
//! its variables, the equations that eliminate one, the values that a search has given and its conflict, [`Constraints`], stand in the goal's
//! own store ([`crate::grind::solver_store`]). All else that the solver's state has (Lean v4.36.0's `Linear.State`,
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Types.lean`), terms, variables, instances, splits and which variable occurs where, is in Lean's
//! fields alone.

use super::known::{Cnstr, Diseq, Eqn, Ineq, Known, Unsat};
use crate::grind::arith::by_variable::{Lists, Slots, Values};
use crate::grind::egraph_store::EGraphSlot;
use crate::grind::handles::Res;
use crate::grind::solver_store::{self, Saved, Solver, Store};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi as _};
use lean_types::lean::meta::tactic::grind::arith::linear::linear_m::ContextApi;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr as LDiseq, EqCnstr as LEq, IneqCnstr as LIneq, State, Struct,
};
use lean_types::lean::meta::tactic::grind::types::Goal;
use lean_types::monad::{GoalM, LinearM};
use lean_types::prelude::*;
use slean_base::linarith::Poly;
use slean_base::number::Cut;
use slean_base::rational::Rational;
use slean_meta_arena::grind::linear::cnstr::each_given;
use slean_meta_arena::grind::linear::values::eval;
use slean_meta_arena::lean_map::Key;
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::key::KeyOps;

/// One structure's constraints.
#[derive(Clone)]
pub(crate) struct Constraints {
    pub(super) lowers: Lists<Ineq>,
    pub(super) uppers: Lists<Ineq>,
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
    pub(super) fn bounds(&self, lower: bool) -> &Lists<Ineq> {
        if lower { &self.lowers } else { &self.uppers }
    }

    /// (see [`Constraints::bounds`])
    pub(super) fn bounds_mut(&mut self, lower: bool) -> &mut Lists<Ineq> {
        if lower {
            &mut self.lowers
        } else {
            &mut self.uppers
        }
    }

    /// A new variable: without constraints.
    pub(super) fn add_variable(&mut self) {
        self.lowers.add_variable();
        self.uppers.add_variable();
        self.diseqs.add_variable();
        self.elims.add_variable();
    }

    /// `p.eval?`: its value for those of its variables, `None` where one has none.
    pub(super) fn eval(&self, p: &Poly) -> Option<Rational> {
        eval(p.terms(), |x| self.values.get(x))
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
        let others = self.diseqs.objs().chain(self.elims.objs());
        bounds.chain(others).chain(self.values.objs())
    }

    /// Each constraint.
    fn all(&self) -> impl Iterator<Item = Cnstr> {
        let bounds = self.lowers.iter().chain(self.uppers.iter());
        let bounds = bounds.cloned().map(Cnstr::Ineq);
        let diseqs = self.diseqs.iter().cloned().map(Cnstr::Diseq);
        let elims = self.elims.iter().flatten().cloned().map(Cnstr::Eq);
        let conflict = self.conflict.iter().map(Unsat::cnstr);
        bounds.chain(diseqs).chain(elims).chain(conflict)
    }
}

/// The `Hashable` and the `BEq` of a type of Lean's by its engine's form.
pub(super) struct By<F>(pub(super) F);

impl<K: Key, F: Fn(&Obj) -> K> KeyOps for By<F> {
    fn hash(&self, k: &Obj) -> u64 {
        (self.0)(k).hash()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        (self.0)(a) == (self.0)(b)
    }
}

/// The solver.
pub(crate) struct Linear;

impl Solver for Linear {
    type State = State;
    type Struct = Struct;
    type Part = Constraints;
    type Known = Known;

    fn ext_id() -> Cut {
        super::linear_m::ext_id()
    }

    fn store(s: &EGraphSlot) -> &Store<Self> {
        &s.linear
    }

    fn store_mut(s: &mut EGraphSlot) -> &mut Store<Self> {
        &mut s.linear
    }

    fn structs(s: &State) -> &[Struct] {
        s.structs().as_slice()
    }

    fn with_struct(s: State, i: usize, f: impl FnOnce(Struct) -> Struct) -> State {
        let mut structs = s.structs().clone();
        let s = s.with_structs(LArray::new());
        if i < structs.len() {
            let mut m = structs.make_mut();
            let st = m.take(i);
            m.set(i, f(st));
        }
        s.with_structs(structs)
    }

    fn get(g: &mut GoalM<'_>, i: &Nat) -> Res<Struct> {
        super::linear_m::struct_at(g, i)
    }

    fn fields(st: &Struct) -> Vec<&Obj> {
        vec![
            st.lowers(),
            st.uppers(),
            st.diseqs(),
            st.elim_eqs(),
            st.assignment(),
            st.conflict_q().obj(),
        ]
    }

    fn read(st: &Struct, known: &mut Known) -> Constraints {
        Constraints {
            lowers: Lists::of(st.lowers(), |c: &LIneq| known.ineq_of(c)),
            uppers: Lists::of(st.uppers(), |c: &LIneq| known.ineq_of(c)),
            diseqs: Lists::of(st.diseqs(), |c: &LDiseq| known.diseq_of(c)),
            elims: Slots::of(st.elim_eqs(), |c: &LEq| known.eq_of(c)),
            values: Values::of(st.assignment()),
            conflict: st.conflict_q().get().map(|h| known.unsat_of(h)),
            conflict_is_new: false,
        }
    }

    fn is_behind(c: &Constraints) -> bool {
        c.lowers.is_behind()
            || c.uppers.is_behind()
            || c.diseqs.is_behind()
            || c.elims.is_behind()
            || c.values.is_behind()
            || c.conflict_is_new
    }

    fn fill(mut st: Struct, c: &mut Constraints, known: &mut Known) -> Struct {
        // (each field comes out before it changes: then it changes in place)
        let none = || Obj::boxed(0);
        macro_rules! fill {
            ($($part:ident: $field:ident, $with:ident, $lean:ident;)*) => { $(
                if c.$part.is_behind() {
                    let field = st.$field().clone();
                    st = st.$with(none());
                    st = st.$with(c.$part.fill(field, |c| known.$lean(c)));
                }
            )* };
        }
        fill! {
            lowers: lowers, with_lowers, lean_ineq;
            uppers: uppers, with_uppers, lean_ineq;
            diseqs: diseqs, with_diseqs, lean_diseq;
            elims: elim_eqs, with_elim_eqs, lean_eq;
        }
        if c.values.is_behind() {
            let values = st.assignment().clone();
            st = st.with_assignment(none());
            st = st.with_assignment(c.values.fill(values));
        }
        if c.conflict_is_new {
            let h = c.conflict.as_ref().map(|h| known.lean_unsat(h));
            st = st.with_conflict_q(LOption::from_option(h));
            c.conflict_is_new = false;
        }
        st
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
        let f = std::cell::RefCell::new(f);
        each_given(
            all,
            |g| g.objs(&mut **f.borrow_mut()),
            |p| f.borrow_mut()(p.0.obj()),
        );
    }
}

fn id(m: &LinearM<'_>) -> Nat {
    m.ctx().struct_id().clone()
}

/// `f` on the constraints of `m`'s structure.
pub(super) fn read<R>(m: &mut LinearM<'_>, f: impl FnOnce(&Constraints) -> R) -> Res<R> {
    let i = id(m);
    solver_store::read::<Linear, R>(m.inner_mut(), &i, f)
}

/// `f` on the constraints of `m`'s structure, which it may change.
pub(super) fn change<R>(m: &mut LinearM<'_>, f: impl FnOnce(&mut Constraints) -> R) -> Res<R> {
    let i = id(m);
    solver_store::change::<Linear, R>(m.inner_mut(), &i, f)
}

/// `modifyStruct`: `f` on the constraints of `m`'s structure, if there's one.
pub(super) fn modify(m: &mut LinearM<'_>, f: impl FnOnce(&mut Constraints)) -> Res<()> {
    let i = id(m);
    match solver_store::is_there::<Linear>(m.inner_mut(), &i) {
        true => change(m, f),
        false => Ok(()),
    }
}

/// `m`'s structure as it is now.
pub(super) fn save(m: &mut LinearM<'_>) -> Res<Saved<Linear>> {
    let i = id(m);
    solver_store::save(m.inner_mut(), &i)
}

/// `m`'s structure as it was when it was saved.
pub(super) fn restore(m: &mut LinearM<'_>, saved: Saved<Linear>) {
    let i = id(m);
    solver_store::restore(m.inner_mut(), &i, saved);
}

/// `getAssignment? st e`, with the values of `st`.
pub(super) fn value_in<'a>(st: &Struct, values: &'a Values, e: &Expr) -> Option<&'a Rational> {
    let vars = PersistentHashMap::<ExprPtr, Nat>::cast_ref(st.var_map());
    values.get(&vars.find(&ExprPtr::mk(e.clone()))?.into())
}

/// The values of the structure numbered `i` of `goal`, which Lean's code may have made.
pub(super) fn values_of_goal(goal: &Goal, i: Cut) -> Option<Values> {
    solver_store::of_goal::<Linear, _>(goal, i, |_, c| c.values.clone())
}
