//! `Lake.Util.EStateT`'s port, its operations run through their dictionaries as code generic over
//! its monad runs them.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value as _};
use lean_types::init::prelude::{Monad, Pure};
use slean_lake::util::e_state_t;

// The runtime's C entries the crate's code calls.
use slean_cadical as _;
use slean_ir_capi as _;
use slean_lean_capi as _;

fn unit() -> Obj {
    Obj::boxed(0)
}

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

fn as_u64(o: &Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small Nat")
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a constructor").field(i).clone()
}

fn fun(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Obj {
    Closure::from_fn(arity, f).into_obj()
}

fn apply(f: Obj, args: Vec<Obj>) -> Obj {
    Closure::from_obj(f).into_apply(args)
}

/// The state: an array of numbers, with room for the ones the programs push.
fn log(ns: &[u64]) -> Obj {
    let empty = LArray::<Obj>::with_capacity(ns.len() + 16);
    ns.iter().fold(empty, |l, &n| l.push(nat(n))).into_obj()
}

fn numbers(l: &Obj) -> Vec<u64> {
    LArray::<Obj>::cast_ref(l).iter().map(as_u64).collect()
}

fn id() -> Monad<Obj> {
    slean_init::lean_globals::init::control::id::INST_MONAD
        .get()
        .clone()
}

thread_local! {
    /// The pushes of this thread that copied the state.
    static COPIES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// `modifyGet fun l => (n, l.push n)`. A push that copies is counted where it happens: the copies of
/// a whole program can end at the address they started from, a freed array's place used again.
fn push(n: u64) -> Obj {
    let pure = Pure::from_obj(field(&field(id().as_obj(), 0), 1));
    let state = e_state_t::inst_monad_state_of_of_pure(pure);
    let f = fun(1, move |mut a| {
        let at = a[0].addr();
        let l = LArray::<Obj>::from_obj(a.remove(0)).push(nat(n)).into_obj();
        COPIES.set(COPIES.get() + (l.addr() != at) as u64);
        Obj::new_ctor(0, [nat(n), l], 0).finish()
    });
    apply(field(&state, 2), vec![unit(), f])
}

/// Whether the program ended without an error, its value or its error, and the state it leaves.
fn run(program: Obj, state: Obj) -> (bool, u64, Obj) {
    let r = e_state_t::run(state, program);
    let ok = r.ctor().expect("an EResult").tag() == 0;
    (ok, as_u64(&field(&r, 0)), field(&r, 1))
}

/// spec 002 FR34: `EStateT`'s operations hand the state they are given on, so a program run through
/// its dictionaries updates a state nothing else holds in place, through a throw and its handler
/// too, and leaves one that something else holds as it was; every reference is given back once.
#[test]
fn e_state_t_updates_a_state_held_alone_in_place() {
    let monad = e_state_t::inst_monad(id()).into_obj();
    let except = e_state_t::inst_monad_except_of_of_monad(id());
    let finally = e_state_t::inst_monad_finally_of_monad(id());
    let or_else = e_state_t::inst_or_else_of_monad(id());
    let op = |i, args| apply(field(&field(&monad, 0), i), args);
    let map = |f, x| {
        let functor = field(&field(&monad, 0), 0);
        apply(field(&functor, 0), vec![unit(), unit(), f, x])
    };
    let bind = |x, k| apply(field(&monad, 1), vec![unit(), unit(), x, k]);
    let then_push = |n| fun(1, move |_| push(n));

    // every operation of the monad: 1, 11, 2, 3 and 4 are pushed, the value is 102_004
    let x = bind(push(1), fun(1, |a| push(as_u64(&a[0]) + 10)));
    let x = op(4, vec![unit(), unit(), x, then_push(2)]);
    let x = op(3, vec![unit(), unit(), x, then_push(3)]);
    let add = fun(2, |a| nat((as_u64(&a[0]) + 100) * 1000 + as_u64(&a[1])));
    let all = op(2, vec![unit(), unit(), map(add, x), then_push(4)]);
    // 5 is pushed, then 99 thrown
    let throw = || apply(field(&except, 0), vec![unit(), nat(99)]);
    let stops = {
        let throw = throw();
        let k = Closure::from_fn_with(vec![throw], 1, |c, _| c[0].take());
        bind(push(5), k.into_obj())
    };
    // the handler gets the error, and pushes it and one
    let handler = fun(1, |a| push(as_u64(&a[0]) + 1));
    let caught = apply(field(&except, 1), vec![unit(), stops.clone(), handler]);
    let other = apply(or_else, vec![stops.clone(), then_push(6)]);
    let ends = |x| {
        let x = apply(finally.clone(), vec![unit(), unit(), x, then_push(7)]);
        // `(a, b)`: the first one's value
        map(fun(1, |a| field(&a[0], 0)), x)
    };
    let programs = [
        (
            "the monad's operations",
            all.clone(),
            true,
            102_004,
            vec![1, 11, 2, 3, 4],
        ),
        ("throw", stops.clone(), false, 99, vec![5]),
        ("tryCatch", caught, true, 100, vec![5, 100]),
        ("orElse", other, true, 6, vec![5, 6]),
        (
            "tryFinally'",
            ends(all),
            true,
            102_004,
            vec![1, 11, 2, 3, 4, 7],
        ),
        ("tryFinally' of a throw", ends(stops), false, 99, vec![5, 7]),
    ];
    for (name, program, ok, value, pushed) in programs {
        for _ in 0..2 {
            COPIES.set(0);
            let (ended, v, l) = run(program.clone(), log(&[]));
            assert_eq!(
                (ended, v, numbers(&l)),
                (ok, value, pushed.clone()),
                "{name}"
            );
            assert_eq!(COPIES.get(), 0, "{name}: the state was copied");
            assert_eq!(l.rc(), 1, "{name}: a reference kept or given back twice");
        }
        let held = log(&[8]);
        COPIES.set(0);
        let (_, _, l) = run(program.clone(), held.clone());
        assert_eq!(
            COPIES.get(),
            1,
            "{name}: only the first push copies a held state"
        );
        assert_eq!(numbers(&l)[1..], pushed, "{name}");
        assert_eq!(
            numbers(&held),
            [8],
            "{name}: a state someone else holds changed"
        );
        assert_eq!((held.rc(), l.rc()), (1, 1), "{name}: counts");
    }
}
