//! What each of `grind`'s solvers keeps in the engine's form, in the goal's own store ([`EGraphSlot`]; spec 027 FR81): the constraints of
//! each of its structures (rings, modules), one [`Solver::Part`] for each. All else that a solver's state has is in Lean's fields alone.
//!
//! A field says what it did when Lean's code last had the goal, and the store holds it with what came since: [`Store::fill`] adds that to it
//! by the steps that Lean's functions take. Where a program put something else there, [`Store::take_up`] forgets that structure, and whoever
//! asks for its constraints next makes them of the fields again: a program that does the solver's steps itself asks for none.

use super::egraph_store::{EGraphSlot, with_egraph_mut, with_egraph_ref, with_goal_egraph_ref};
use super::goal_types::{GoalStateMut, gs_field, modify_solver_state};
use super::handles::{Res, no_solver_state, throw_error};
use crate::m;
use crate::meta::arena::OffTheCount;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalState};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_base::number::Cut;

/// One of `grind`'s solvers.
pub(crate) trait Solver: Sized + 'static {
    /// The solver's state, and that of one of its structures, as Lean has them.
    type State: Value;
    /// (see [`Solver::State`])
    type Struct: Value;
    /// The constraints of a structure.
    type Part: Clone;
    /// Which object each constraint is that Lean's code has met. A proof is made once for each constraint, and Lean tells them by their
    /// addresses, so one is never two on the other side.
    type Known: Clone + Default;

    /// Where its state is among the goal's `sstates`.
    fn ext_id() -> Cut;
    /// Its store in the goal's.
    fn store(s: &EGraphSlot) -> &Store<Self>;
    /// (see [`Solver::store`])
    fn store_mut(s: &mut EGraphSlot) -> &mut Store<Self>;

    /// The structures that the state has.
    fn structs(s: &Self::State) -> &[Self::Struct];
    /// The state with the structure numbered `i`, which it has, changed by `f`.
    fn with_struct(
        s: Self::State,
        i: usize,
        f: impl FnOnce(Self::Struct) -> Self::Struct,
    ) -> Self::State;
    /// The structure numbered `i`, or the error that Lean's code ends with where there's none.
    fn get(g: &mut GoalM<'_>, i: &Nat) -> Res<Self::Struct>;

    /// The fields of a structure that its constraints are in.
    fn fields(st: &Self::Struct) -> Vec<&Obj>;
    /// What those fields say.
    fn read(st: &Self::Struct, known: &mut Self::Known) -> Self::Part;
    /// Whether the constraints have something that the fields haven't.
    fn is_behind(part: &Self::Part) -> bool;
    /// The structure with those fields as Lean's solver would have them.
    fn fill(st: Self::Struct, part: &mut Self::Part, known: &mut Self::Known) -> Self::Struct;
    /// Each object that the constraints and `known` hold.
    fn visit_objs<'a>(
        parts: impl Iterator<Item = &'a Self::Part>,
        known: &Self::Known,
        f: &mut dyn FnMut(&Obj),
    );
}

/// The constraints of a structure, and its fields as they were left: held, so that no other object can have the address of one.
struct Held<S: Solver> {
    part: S::Part,
    fields: Vec<Obj>,
}

/// The constraints of a solver's structures, by their numbers: `None` where nobody asked since a program changed them.
pub(crate) struct Store<S: Solver> {
    parts: Vec<Option<Held<S>>>,
    pub(crate) known: S::Known,
}

impl<S: Solver> Clone for Held<S> {
    fn clone(&self) -> Self {
        let (part, fields) = (self.part.clone(), self.fields.clone());
        Held { part, fields }
    }
}

impl<S: Solver> Clone for Store<S> {
    fn clone(&self) -> Self {
        let (parts, known) = (self.parts.clone(), self.known.clone());
        Store { parts, known }
    }
}

impl<S: Solver> Default for Store<S> {
    fn default() -> Self {
        let (parts, known) = (Vec::new(), S::Known::default());
        Store { parts, known }
    }
}

/// The state of the solver `S` among `states`, those of a goal's solvers.
fn state_of<S: Solver>(states: &[Obj]) -> Option<&S::State> {
    Some(S::State::cast_ref(S::ext_id().of(states)?))
}

fn left<S: Solver>(st: &S::Struct) -> Vec<Obj> {
    S::fields(st).into_iter().cloned().collect()
}

impl<S: Solver> Store<S> {
    /// Each object that it holds.
    pub(crate) fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        let held = || self.parts.iter().flatten();
        held().flat_map(|h| &h.fields).for_each(&mut *f);
        S::visit_objs(held().map(|h| &h.part), &self.known, f);
    }

    fn of(&self, i: Cut) -> Option<&S::Part> {
        Some(&i.of(&self.parts)?.as_ref()?.part)
    }

    fn of_mut(&mut self, i: Cut) -> Option<&mut S::Part> {
        Some(&mut i.nth(&mut self.parts)?.as_mut()?.part)
    }

    /// Whether it has something that the fields of the solver's state haven't.
    pub(crate) fn is_behind(&self) -> bool {
        self.parts.iter().flatten().any(|h| S::is_behind(&h.part))
    }

    /// Whether the solver's fields among `states` are as it left them.
    pub(crate) fn holds(&self, states: &[Obj]) -> bool {
        self.parts.iter().all(Option::is_none) || self.changed(states).is_empty()
    }

    /// The structures whose fields aren't as it left them.
    fn changed(&self, states: &[Obj]) -> Vec<usize> {
        let structs = state_of::<S>(states).map_or(&[][..], S::structs);
        let is_other = |(i, h): &(usize, &Held<S>)| {
            structs.get(*i).is_none_or(|st| {
                let mut fields = h.fields.iter().zip(S::fields(st));
                !fields.all(|(a, b)| a.ptr_eq(b))
            })
        };
        let held = self.parts.iter().enumerate();
        let held = held.filter_map(|(i, h)| Some((i, h.as_ref()?)));
        held.filter(is_other).map(|(i, _)| i).collect()
    }

    /// The goal whose solvers' states these are was in the hands of Lean's code: what it changed is forgotten here, until somebody asks for it.
    pub(crate) fn take_up(&mut self, states: &[Obj]) {
        for i in self.changed(states) {
            self.parts[i] = None;
        }
    }

    /// The solver's state in `gs` with every field as Lean's solver would have it. (What that takes was counted as heartbeats when it was
    /// done.)
    pub(crate) fn fill(&mut self, gs: &mut GoalStateMut) {
        if !self.is_behind() {
            return;
        }
        let _off = OffTheCount::from_here();
        fn sstates(s: &GoalState) -> &Obj {
            s.sstates().as_obj()
        }
        gs.modify_field(gs_field::SSTATES, sstates, |a| {
            let mut a = LArray::<Obj>::from_obj(a);
            let id = S::ext_id().min(a.len());
            if id < a.len() {
                let mut m = a.make_mut();
                let state = self.filled(Value::from_obj(m.take(id)));
                m.set(id, state.into_obj());
            }
            a.into_obj()
        });
    }

    fn filled(&mut self, state: S::State) -> S::State {
        let Store { parts, known } = self;
        let held = parts.iter_mut().enumerate();
        let behind = held.filter_map(|(i, h)| Some((i, h.as_mut()?)));
        let behind = behind.filter(|(_, h)| S::is_behind(&h.part));
        behind.fold(state, |state, (i, h)| {
            // (the store's own references go first: then the fields change in place)
            h.fields = Vec::new();
            S::with_struct(state, i, |st| {
                let st = S::fill(st, &mut h.part, known);
                h.fields = left::<S>(&st);
                st
            })
        })
    }

    /// Makes the constraints of the structure numbered `i` of the fields of `st`.
    fn make(&mut self, i: usize, st: &S::Struct) {
        if self.parts.len() <= i {
            self.parts.resize_with(i + 1, || None);
        }
        let part = S::read(st, &mut self.known);
        let fields = left::<S>(st);
        self.parts[i] = Some(Held { part, fields });
    }
}

const MADE: &str = "the structure's constraints, made before";

/// How many structures there are.
fn count<S: Solver>(g: &mut GoalM<'_>) -> usize {
    let of = |states: &[Obj]| state_of::<S>(states).map(|s| S::structs(s).len());
    let n = g.with_state(|goal| of(goal.to_goal_state().sstates().as_slice()));
    n.unwrap_or(0)
}

/// The structure numbered `i`: `getStruct` of the solvers that `throwError` where there's none.
pub(crate) fn struct_at<S: Solver>(g: &mut GoalM<'_>, i: &Nat) -> Res<S::Struct> {
    let of = |states: &[Obj]| Some(i.cut().of(S::structs(state_of::<S>(states)?)).cloned());
    match g.with_state(|goal| of(goal.to_goal_state().sstates().as_slice())) {
        Some(Some(st)) => Ok(st),
        Some(None) => throw_error(g, m!("`grind` internal error, invalid structure id")),
        None => no_solver_state(),
    }
}

/// Where the structure numbered `i` is, which is there.
fn place<S: Solver>(g: &mut GoalM<'_>, i: &Nat) -> usize {
    i.cut().min(count::<S>(g))
}

/// Makes the constraints of the structure numbered `i` where the store has none.
fn make<S: Solver>(g: &mut GoalM<'_>, i: &Nat) -> Res<()> {
    if with_goal_egraph_ref(g, |s| S::store(s).of(i.cut()).is_some()) {
        return Ok(());
    }
    // (a goal that a program holds, too, is copied for it)
    let _off = OffTheCount::from_here();
    let st = S::get(g, i)?;
    let i = place::<S>(g, i);
    with_egraph_mut(g, |s| S::store_mut(s).make(i, &st));
    Ok(())
}

/// `f` on the constraints of the structure numbered `i`.
pub(crate) fn read<S: Solver, R>(
    g: &mut GoalM<'_>,
    i: &Nat,
    f: impl FnOnce(&S::Part) -> R,
) -> Res<R> {
    make::<S>(g, i)?;
    let read = |s: &EGraphSlot| f(S::store(s).of(i.cut()).expect(MADE));
    Ok(with_goal_egraph_ref(g, read))
}

/// `f` on the constraints of the structure numbered `i`, which it may change.
pub(crate) fn change<S: Solver, R>(
    g: &mut GoalM<'_>,
    i: &Nat,
    f: impl FnOnce(&mut S::Part) -> R,
) -> Res<R> {
    make::<S>(g, i)?;
    let change = |s: &mut EGraphSlot| f(S::store_mut(s).of_mut(i.cut()).expect(MADE));
    Ok(with_egraph_mut(g, change))
}

/// `f` on which object each constraint is.
pub(crate) fn known<S: Solver, R>(g: &mut GoalM<'_>, f: impl FnOnce(&mut S::Known) -> R) -> R {
    let _off = OffTheCount::from_here();
    with_egraph_mut(g, |s| f(&mut S::store_mut(s).known))
}

/// Whether there's a structure numbered `i`.
pub(crate) fn is_there<S: Solver>(g: &mut GoalM<'_>, i: &Nat) -> bool {
    i.cut() < count::<S>(g)
}

/// The structure numbered `i` of a goal that Lean's code may have made: `f` on it and on its constraints, the store's where the fields are as
/// that left them.
pub(crate) fn of_goal<S: Solver, R>(
    goal: &Goal,
    i: Cut,
    f: impl FnOnce(&S::Struct, &S::Part) -> R,
) -> Option<R> {
    let states = goal.to_goal_state().sstates().as_slice();
    let st = i.of(S::structs(state_of::<S>(states)?))?;
    Some(with_egraph_ref(goal, |s| {
        let store = S::store(s);
        let part = store.of(i);
        match part.filter(|_| store.holds(states)) {
            Some(part) => f(st, part),
            None => f(st, &S::read(st, &mut S::Known::default())),
        }
    }))
}

/// A structure as it is at one time, with its constraints: what a search goes back to.
pub(crate) struct Saved<S: Solver> {
    st: S::Struct,
    held: Held<S>,
}

impl<S: Solver> Clone for Saved<S> {
    fn clone(&self) -> Self {
        let (st, held) = (self.st.clone(), self.held.clone());
        Saved { st, held }
    }
}

impl<S: Solver> Saved<S> {
    /// The constraints.
    pub(crate) fn part(&mut self) -> &mut S::Part {
        &mut self.held.part
    }

    /// (see [`Saved::part`])
    pub(crate) fn of(&self) -> &S::Part {
        &self.held.part
    }

    /// The structure.
    pub(crate) fn state(&self) -> &S::Struct {
        &self.st
    }

    /// The structure changed by `f`, in fields that aren't its constraints'.
    pub(crate) fn update(&mut self, f: impl FnOnce(S::Struct) -> S::Struct) {
        self.st = f(self.st.clone());
    }

    /// The structure `st`, which Lean's code made.
    pub(crate) fn made(g: &mut GoalM<'_>, st: S::Struct) -> Saved<S> {
        let read = |s: &mut EGraphSlot| S::read(&st, &mut S::store_mut(s).known);
        let part = with_egraph_mut(g, read);
        let fields = left::<S>(&st);
        let held = Held { part, fields };
        Saved { st, held }
    }
}

/// The structure numbered `i`, saved.
pub(crate) fn save<S: Solver>(g: &mut GoalM<'_>, i: &Nat) -> Res<Saved<S>> {
    make::<S>(g, i)?;
    let st = S::get(g, i)?;
    let held = with_goal_egraph_ref(g, |s| {
        let held = i.cut().of(&S::store(s).parts).and_then(Option::as_ref);
        held.expect(MADE).clone()
    });
    Ok(Saved { st, held })
}

/// The structure numbered `i` as it was when it was saved.
pub(crate) fn restore<S: Solver>(g: &mut GoalM<'_>, i: &Nat, saved: Saved<S>) {
    let i = place::<S>(g, i);
    let Saved { st, held } = saved;
    modify_solver_state(g, S::ext_id(), |s| {
        S::with_struct(Value::from_obj(s), i, |_| st).into_obj()
    });
    with_egraph_mut(g, |s| S::store_mut(s).parts[i] = Some(held));
}
