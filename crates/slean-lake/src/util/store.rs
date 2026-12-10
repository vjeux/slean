//! Port of Lake's `Lake.Util.Store` (`src/lake/Lake/Util/Store.lean`): `fetchOrCreate`, over a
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
    pap fn k0_pap(pure: Obj, val: Obj) -> Closure = "l_Lake_fetchOrCreate___redArg___lam__0" / 3;
    pap fn k1_pap(pure: Obj, store: Obj, bind: Obj) -> Closure = "l_Lake_fetchOrCreate___redArg___lam__1" / 4;
    pap fn k2_pap(bind: Obj, create: Obj, k: Obj, pure: Obj) -> Closure = "l_Lake_fetchOrCreate___redArg___lam__2" / 5;
}

/// `Lake.fetchOrCreate key create`: the stored value, or `create`'s, stored.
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

/// `Lake.fetchOrCreate._redArg._lam_2`: `pure val`, or `create >>= k`.
pub fn fetch_or_create_lam_2(bind: Obj, create: Obj, k: Obj, pure: Obj, val: Obj) -> Obj {
    match val.ctor() {
        Some(c) => app(&pure, vec![Obj::boxed(0), c.field(0).clone()]),
        None => app(&bind, vec![Obj::boxed(0), Obj::boxed(0), create, k]),
    }
}

/// `Lake.fetchOrCreate._redArg._lam_1`: `store key val >>= fun _ => pure val`.
pub fn fetch_or_create_lam_1(pure: Obj, store: Obj, bind: Obj, val: Obj) -> Obj {
    let k = k0_pap(pure, val.clone()).into_obj();
    let stored = app(&store, vec![val]);
    app(&bind, vec![Obj::boxed(0), Obj::boxed(0), stored, k])
}

/// `Lake.fetchOrCreate._redArg._lam_0`: `fun _ => pure val`.
pub fn fetch_or_create_lam_0(pure: Obj, val: Obj, _u: Obj) -> Obj {
    app(&pure, vec![Obj::boxed(0), val])
}
