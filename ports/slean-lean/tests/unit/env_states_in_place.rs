//! What a program's function that changes an extension's state is given (`Lean.Environment`, `Lean.EnvExtension`): the functions around it that slean runs in place of Lean's.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value as _};
use lean_types::lean::environment::{PersistentEnvExtensionState, PersistentEnvExtensionStateApi};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_lean::env::env_extension::{
    rspe_add_entry_lam, rspe_export_entries_lam, rspe_replay_lam, spems_lam_0,
};
use slean_lean::env::environment::{pea_lam_0, pems_lam_0, rpeu_replay_lam};
use std::cell::Cell;

thread_local! {
    /// For each time that the function was called: whether nobody but it has the state.
    static ALONE: Cell<Vec<bool>> = const { Cell::new(vec![]) };
}

/// A program's function of `arity` arguments, whose `state`th is the state that it changes.
fn changes(arity: usize, state: usize) -> Obj {
    let f = move |mut args: Vec<Obj>| {
        let state = args.swap_remove(state);
        let mut said = ALONE.take();
        said.push(state.is_exclusive());
        ALONE.set(said);
        LArray::<Obj>::from_obj(state)
            .push(Nat::small(7).into_obj())
            .into_obj()
    };
    Closure::from_fn(arity, f).into_obj()
}

/// A new state that nobody else has: an array with one element.
fn state() -> Obj {
    LArray::from_vec(vec![Nat::small(1).into_obj()]).into_obj()
}

fn whole(state: Obj) -> Obj {
    PersistentEnvExtensionState::<Obj, Obj>::mk(LArray::new(), state).into_obj()
}

fn pair(state: Obj) -> Obj {
    let entries = List::from_vec(vec![Nat::small(3).into_obj()]);
    Prod::<List<Obj>, Obj>::new(entries, state).into_obj()
}

/// spec 002 FR34: whatever changes an extension's state by a function of a program's gives it that state alone, which so is changed in its place: with `modifyState` 40,000 elements took 1.1 s, and
/// stock Lean 16 ms. A state that somebody else has is given as it is, and stays for him what it was.
#[test]
fn a_function_is_given_the_state_that_it_changes_alone() {
    let new = || Nat::small(5).into_obj();
    let nil = || Obj::boxed(0);
    let none = || LOption::<Obj>::none().into_obj();
    // each way with its state in the object that it's given, and whether the function gives it back changed
    type Way<'a> = (&'a str, &'a dyn Fn(Obj) -> Obj, fn(Obj) -> Obj);
    let old = pair(state());
    let replayed = |args: Vec<Obj>| {
        let its = Closure::from_obj(changes(3, 2)).into_apply(args);
        pair(its)
    };
    let replayed = Closure::from_fn(3, replayed).into_obj();
    let ways: [Way<'_>; 7] = [
        (
            "PersistentEnvExtension.addEntry",
            &|s| pea_lam_0(changes(2, 0), new(), s),
            whole,
        ),
        (
            "PersistentEnvExtension.modifyState",
            &|s| pems_lam_0(changes(1, 0), s),
            whole,
        ),
        (
            "a persistent extension's replay",
            &|s| rpeu_replay_lam(changes(4, 3), whole(state()), whole(state()), nil(), s),
            whole,
        ),
        (
            "SimplePersistentEnvExtension.modifyState",
            &|s| spems_lam_0(changes(1, 0), s),
            pair,
        ),
        (
            "SimplePersistentEnvExtension.addEntry",
            &|s| rspe_add_entry_lam(changes(2, 0), s, new()),
            pair,
        ),
        (
            "a simple extension's replay",
            &|s| rspe_replay_lam(&nil(), replayed.clone(), &old, old.clone(), &nil(), s),
            pair,
        ),
        (
            "a simple extension's exportEntriesFnEx",
            &|s| rspe_export_entries_lam(LOption::some(changes(3, 1)).into_obj(), none(), nil(), s),
            pair,
        ),
    ];
    for (what, way, holds) in ways {
        ALONE.take();
        way(holds(state()));
        assert_eq!(ALONE.take(), [true], "{what}: nobody else has it");
        let ours = state();
        let made = way(holds(ours.clone()));
        assert_eq!(ALONE.take(), [false], "{what}: this test has it, too");
        assert_eq!(LArray::<Obj>::cast_ref(&ours).len(), 1, "{what}");
        drop(made);
    }
}
