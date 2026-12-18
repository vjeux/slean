//! Port of Lake's `Lake.Util.Store` (`src/lake/Lake/Util/Store.lean`, v4.37):
//! `fetchOrCreateNonatomic` (and its deprecated abbreviation `fetchOrCreate`), over a
//! `MonadStore1Of key α m` instance (`fetch?`, `store`).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

lean_obj::import! {
    pap fn k0_pap(pure: Obj, val: Obj) -> Closure = "l_Lake_fetchOrCreateNonatomic___redArg___lam__0" / 3;
    pap fn k1_pap(pure: Obj, store: Obj, bind: Obj) -> Closure = "l_Lake_fetchOrCreateNonatomic___redArg___lam__1" / 4;
    pap fn k2_pap(bind: Obj, create: Obj, k: Obj, pure: Obj) -> Closure = "l_Lake_fetchOrCreateNonatomic___redArg___lam__2" / 5;
}

/// `Lake.fetchOrCreateNonatomic key create`: the stored value, or `create`'s, stored (not
/// atomically). v4.37's deprecated `fetchOrCreate` is an abbreviation of it, compiled to the same
/// code.
#[lean_obj::lean_export(
    "Lake.fetchOrCreateNonatomic",
    erased = [0, 1, 2],
    boxed,
    red_arg(x3, x5, x6)
)]
#[lean_obj::lean_export("Lake.fetchOrCreate", erased = [0, 1, 2], boxed, red_arg(x3, x5, x6))]
pub fn fetch_or_create(
    monad: lean_types::init::prelude::Monad<Obj>,
    _key: &Obj,
    store_inst: Obj,
    create: Obj,
) -> Obj {
    let monad = monad.into_obj();
    let (applicative, bind) = (field(&monad, 0), field(&monad, 1));
    let pure = field(&applicative, 1);
    let (fetch, store) = (field(&store_inst, 0), field(&store_inst, 1));
    let k1 = k1_pap(pure.clone(), store, bind.clone()).into_obj();
    let k2 = k2_pap(bind.clone(), create, k1, pure).into_obj();
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), fetch, k2])
}

/// `Lake.fetchOrCreateNonatomic._redArg._lam_2`: `pure val`, or `create >>= k`.
#[lean_obj::lean_export("Lake.fetchOrCreateNonatomic._redArg._lam_2")]
pub fn fetch_or_create_lam_2(bind: Obj, create: Obj, k: Obj, pure: Obj, val: Obj) -> Obj {
    match val.ctor() {
        Some(c) => app(&pure, vec![Obj::boxed(0), c.field(0).clone()]),
        None => app(&bind, vec![Obj::boxed(0), Obj::boxed(0), create, k]),
    }
}

/// `Lake.fetchOrCreateNonatomic._redArg._lam_1`: `store key val >>= fun _ => pure val`.
#[lean_obj::lean_export("Lake.fetchOrCreateNonatomic._redArg._lam_1")]
pub fn fetch_or_create_lam_1(pure: Obj, store: Obj, bind: Obj, val: Obj) -> Obj {
    let k = k0_pap(pure, val.clone()).into_obj();
    let stored = app(&store, vec![val]);
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), stored, k])
}

/// `Lake.fetchOrCreateNonatomic._redArg._lam_0`: `fun _ => pure val`.
#[lean_obj::lean_export("Lake.fetchOrCreateNonatomic._redArg._lam_0")]
pub fn fetch_or_create_lam_0(pure: Obj, val: Obj, _u: Obj) -> Obj {
    app(&pure, vec![Obj::boxed(0), val])
}

// ----- The lifted and derived store instances (paps of their lambdas, as compiled)

lean_obj::import! {
    pap fn lift_fetch_pap(dstore: Obj, lift: Obj) -> Closure = "l_Lake_instMonadDStoreOfMonadLift___redArg___lam__0" / 3;
    pap fn lift_store_pap(dstore: Obj, lift: Obj) -> Closure = "l_Lake_instMonadDStoreOfMonadLift___redArg___lam__1" / 4;
    pap fn store1_store_pap(store: Obj, key: Obj) -> Closure = "l_Lake_instMonadStore1OfOfMonadDStore___redArg___lam__0" / 3;
}

fn sfield(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn sapp(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// `instance [MonadLift m n] [MonadDStore κ β m] : MonadDStore κ β n`.
#[lean_obj::lean_export("Lake.instMonadDStoreOfMonadLift", erased = [0, 1, 2, 3], red_arg(x4, x5))]
pub fn inst_dstore_of_lift(lift: lean_types::init::prelude::MonadLift<Obj>, dstore: Obj) -> Obj {
    let lift = lift.into_obj();
    let fetch = lift_fetch_pap(dstore.clone(), lift.clone()).into_obj();
    let store = lift_store_pap(dstore, lift).into_obj();
    Obj::new_ctor(0, [fetch, store], 0).finish()
}

/// Its `fetch? k`: `liftM (fetch? k)`.
#[lean_obj::lean_export("Lake.instMonadDStoreOfMonadLift._redArg._lam_0")]
pub fn inst_dstore_of_lift_lam_0(dstore: Obj, lift: Obj, k: Obj) -> Obj {
    let x = sapp(&sfield(&dstore, 0), vec![k]);
    sapp(&lift, vec![Obj::boxed(0), x])
}

/// Its `store k a`: `liftM (store k a)`.
#[lean_obj::lean_export("Lake.instMonadDStoreOfMonadLift._redArg._lam_1")]
pub fn inst_dstore_of_lift_lam_1(dstore: Obj, lift: Obj, k: Obj, a: Obj) -> Obj {
    let x = sapp(&sfield(&dstore, 1), vec![k, a]);
    sapp(&lift, vec![Obj::boxed(0), x])
}

/// `instance [MonadStore1Of k α m] : MonadStore1 k α m` (the same functions).
#[lean_obj::lean_export("Lake.instMonadStore1OfMonadStore1Of", erased = [0, 2, 3], boxed, red_arg(x4))]
pub fn inst_store1_of_store1_of(_k: &Obj, inst: Obj) -> Obj {
    Obj::new_ctor(0, [sfield(&inst, 0), sfield(&inst, 1)], 0).finish()
}

/// `instance [MonadDStore κ β m] : MonadStore1Of k (β k) m`: `fetch? k` and `store k`.
#[lean_obj::lean_export("Lake.instMonadStore1OfOfMonadDStore", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_store1_of_dstore(key: Obj, dstore: Obj) -> Obj {
    let fetch = sapp(&sfield(&dstore, 0), vec![key.clone()]);
    let store = store1_store_pap(sfield(&dstore, 1), key).into_obj();
    Obj::new_ctor(0, [fetch, store], 0).finish()
}

/// Its `store a`: `store key a`.
#[lean_obj::lean_export("Lake.instMonadStore1OfOfMonadDStore._redArg._lam_0")]
pub fn inst_store1_of_dstore_lam_0(store: Obj, key: Obj, a: Obj) -> Obj {
    sapp(&store, vec![key, a])
}
