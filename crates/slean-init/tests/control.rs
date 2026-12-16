//! `Init.Control`'s ports (slean-init's system lane): `StateT`'s operations over an inner
//! monad's dictionary, run through their closures as compiled generic code runs them.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::{
    Applicative, ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, Monad,
    MonadApi as _, Pure, PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _, SeqRight,
    SeqRightApi as _,
};
use lean_types::{Prod, ProdApi as _};
use slean_init::system::init::control::state;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

fn as_u64(o: &Obj) -> u64 {
    Nat::cast_ref(o).to_u64().expect("a small Nat")
}

/// The identity monad's dictionary, for the tests: `pure x := x`, `bind x f := f x`,
/// `map f x := f x` (its other methods are not called here).
fn id_monad() -> Monad<Obj> {
    let m = |arity: usize, f: fn(&[Obj]) -> Obj| {
        Closure::from_fn_with(vec![], arity, move |_, a| f(&a)).into_obj()
    };
    let map = m(4, |a| Closure::cast_ref(&a[2]).apply1(a[3].clone()));
    let pure = m(2, |a| a[1].clone());
    let bind = m(4, |a| Closure::cast_ref(&a[3]).apply1(a[2].clone()));
    let unused = m(4, |_| unreachable!("not used by these tests"));
    Monad::mk(
        Applicative::mk(
            Functor::mk(map, unused.clone()),
            Pure::mk(pure),
            Seq::mk(unused.clone()),
            SeqLeft::mk(unused.clone()),
            SeqRight::mk(unused),
        ),
        Bind::mk(bind),
    )
}

/// spec 002 FR29: `StateT.bind`, `get` and `set` over the identity monad: `get >>= fun s => set
/// (s + 1)` run from 5 ends with state 6; `modifyGet` returns its value with the new state;
/// `pure`, `map` and `lift` pair their values with the state.
#[test]
fn state_operations_thread_their_state() {
    let idm = id_monad();
    // `StateT.get`, a value of `StateT Nat Id Nat`: a closure of the state
    let get = Closure::from_fn_with(vec![idm.as_obj().clone()], 1, |c, a| {
        state::get(Monad::cast_ref(&c[0]).clone(), a[0].clone())
    })
    .into_obj();
    // `fun s => set (s + 1)`: a closure of the value and the state
    let f = Closure::from_fn_with(vec![idm.as_obj().clone()], 2, |c, a| {
        let s1 = nat(as_u64(&a[0]) + 1);
        state::set(Monad::cast_ref(&c[0]).clone(), s1, &a[1])
    })
    .into_obj();
    let r = state::state_bind(idm.clone(), get, f, nat(5));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!(p.fst().unbox(), Some(0));
    assert_eq!(as_u64(p.snd()), 6);

    let double = Closure::from_fn_with(vec![], 1, |_, a| {
        let n = as_u64(&a[0]);
        Prod::<Obj, Obj>::new(nat(n), nat(2 * n)).into_obj()
    })
    .into_obj();
    let r = state::modify_get(idm.clone(), double, nat(21));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (21, 42));

    let r = state::state_pure(idm.clone(), nat(1), nat(2));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (1, 2));

    let succ = Closure::from_fn_with(vec![], 1, |_, a| nat(as_u64(&a[0]) + 1)).into_obj();
    let x = Closure::from_fn_with(vec![], 1, |_, a| {
        Prod::<Obj, Obj>::new(nat(10), a[0].clone()).into_obj()
    })
    .into_obj();
    let r = state::state_map(idm.clone(), succ, x, nat(3));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (11, 3));

    let r = state::lift(idm, nat(9), nat(4));
    let p = Prod::<Obj, Obj>::cast_ref(&r);
    assert_eq!((as_u64(p.fst()), as_u64(p.snd())), (9, 4));
}

/// spec 002 FR29: `StateT.run'`: the value without the final state, through the inner monad's
/// `map`.
#[test]
fn state_run_prime_drops_the_state() {
    let idm = id_monad();
    let x = Closure::from_fn_with(vec![], 1, |_, a| {
        Prod::<Obj, Obj>::new(nat(7), a[0].clone()).into_obj()
    })
    .into_obj();
    let functor = idm.to_applicative().to_functor().clone();
    assert_eq!(as_u64(&state::run_prime(functor, x, nat(0))), 7);
}
