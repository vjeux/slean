//! Port of Lake's `Lake.Build.Store` (`src/lake/Lake/Build/Store.lean`, v4.37): the build store,
//! its atomic mutable reference `BuildStoreRef` and the `BuildStoreT` transformer over it.
//!
//! A `BuildStore` is a `DTreeMap` from build keys to jobs ordered by `BuildKey.quickCmp`: a leaf
//! (`box 1`) or an inner node `[size, key, job, left, right]`. A `BuildStoreRef` is a
//! `Std.Mutex BuildStore`, `[ref, mutex]`: the store's `IO.Ref` and its `BaseMutex`. Each of its
//! operations is `Mutex.atomically` at `BaseIO` (lock the mutex, run on the reference, unlock).
//! `BuildStoreT` is `ReaderT BuildStoreRef`: its actions take the reference.

#![forbid(unsafe_code)]

use crate::build::job_m::Store;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::lean_std::data::d_tree_map::basic::DTreeMap;
use lean_types::lean_std::sync::mutex::MutexApi;
use slean_rt::containers::tree_map::raw;

/// The type of the Lake build store.
pub(crate) type BuildStore = DTreeMap<Obj, Obj>;

fn key_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    crate::build::key::quick_cmp_ord(a, b)
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// `Lake.BuildStore.empty`.
#[lean_obj::lean_export("Lake.BuildStore.empty", module = "Lake.Build.Store")]
pub fn build_store_empty() -> DTreeMap<Obj, Obj> {
    DTreeMap::from_obj(Obj::boxed(1))
}

/// `r.atomically k` at `BaseIO` (`Std.Mutex.atomically`): `k` on the store's reference with the
/// mutex held.
fn atomically<R>(r: &Store, k: impl FnOnce(&LeanRef<BuildStore>) -> R) -> R {
    let _ = lean_types::externs::lean_std::sync::mutex::lock(r.mutex());
    let cell = LeanRef::<BuildStore>::new(r.r#ref().clone()).expect("a mutex's state is an IO.Ref");
    let out = k(&cell);
    let _ = lean_types::externs::lean_std::sync::mutex::unlock(r.mutex());
    out
}

/// `Lake.BuildStoreRef.new s`: `Std.Mutex.new s`.
#[lean_obj::lean_export("Lake.BuildStoreRef.new", world, boxed)]
pub fn build_store_ref_new(s: BuildStore) -> Store {
    let m = slean_init::system::lean_std::sync::mutex::mutex_new(s.into_obj());
    Store::from_obj(m.into_obj())
}

/// `Lake.BuildStoreRef.modify f r`: `r.atomically (·.modify f)`.
#[lean_obj::lean_export("Lake.BuildStoreRef.modify", world, boxed)]
pub fn build_store_ref_modify(f: Obj, r: Store) {
    atomically(&r, |cell| {
        cell.modify(|s| BuildStore::from_obj(app(&f, vec![s.into_obj()])))
    });
}

/// `BuildStoreRef.modify f r` within a port, the store as the object that it is.
pub(crate) fn modify(r: &Store, f: impl FnOnce(Obj) -> Obj) {
    atomically(r, |cell| {
        cell.modify(|s| BuildStore::from_obj(f(s.into_obj())))
    });
}

/// `r.atomically (·.modifyGet f)` within a port.
fn modify_get(r: &Store, f: impl FnOnce(BuildStore) -> (Obj, BuildStore)) -> Obj {
    atomically(r, |cell| {
        let mut out = None;
        cell.modify(|s| {
            let (a, s) = f(s);
            out = Some(a);
            s
        });
        out.expect("modify runs its function")
    })
}

/// `Lake.BuildStoreRef.modifyGet f r`: `r.atomically (·.modifyGet f)`.
#[lean_obj::lean_export(
    "Lake.BuildStoreRef.modifyGet",
    erased = [0],
    world,
    boxed,
    red_arg(x1, x2, void),
    red_arg_boxed
)]
pub fn build_store_ref_modify_get(f: Obj, r: Store) -> Obj {
    modify_get(&r, |s| {
        let p = app(&f, vec![s.into_obj()]);
        let c = p.ctor().expect("a pair");
        (c.field(0).clone(), BuildStore::from_obj(c.field(1).clone()))
    })
}

/// `BuildStoreRef.get r` within a port.
pub(crate) fn get(r: &Store) -> BuildStore {
    atomically(r, |cell| cell.get())
}

/// `Lake.BuildStoreRef.get r`: a snapshot of the store (`r.atomically (·.get)`).
#[lean_obj::lean_export("Lake.BuildStoreRef.get", world, boxed)]
pub fn build_store_ref_get(r: Store) -> BuildStore {
    get(&r)
}

/// `Lake.BuildStoreRef.getMap f r`: `f` of the store (`r.atomically fun ref => return f (←
/// ref.get)`).
#[lean_obj::lean_export(
    "Lake.BuildStoreRef.getMap",
    erased = [0],
    world,
    boxed,
    red_arg(x1, x2, void),
    red_arg_boxed
)]
pub fn build_store_ref_get_map(f: Obj, r: Store) -> Obj {
    atomically(&r, |cell| app(&f, vec![cell.get().into_obj()]))
}

/// `BuildStoreRef.fetch? k r` within a port: the store's job for the key.
pub(crate) fn fetch_q(k: &Obj, r: &Store) -> Option<Obj> {
    atomically(r, |cell| {
        let s = cell.get();
        raw::get_entry(&key_cmp, s.as_obj(), k).map(|(_, v)| v.clone())
    })
}

/// `Lake.BuildStoreRef.fetch? k r`: the store's saved job for the key, if any (`r.getMap (·.get?
/// k)`).
#[lean_obj::lean_export(
    "Lake.BuildStoreRef.fetch?",
    erased = [0, 2],
    world,
    boxed,
    red_arg(x1, x3, void),
    red_arg_boxed
)]
pub fn build_store_ref_fetch_q(k: Obj, r: Store) -> LOption<Obj> {
    LOption::from_option(fetch_q(&k, &r))
}

/// `Lake.BuildStoreRef.store k v r`: the job inserted unless the key has one (`r.modify
/// (·.insertIfNew k v)`).
#[lean_obj::lean_export(
    "Lake.BuildStoreRef.store",
    erased = [0, 2],
    world,
    boxed,
    red_arg(x1, x3, x4, void),
    red_arg_boxed
)]
pub fn build_store_ref_store(k: Obj, v: Obj, r: Store) {
    atomically(&r, |cell| {
        cell.modify(|s| {
            let s = s.into_obj();
            if raw::get_entry(&key_cmp, &s, &k).is_some() {
                BuildStore::from_obj(s)
            } else {
                BuildStore::from_obj(raw::insert(&key_cmp, s, k, v))
            }
        })
    });
}

/// `BuildStoreRef.storeAndReturn k v r` within a port: the key's job if the store has one, else
/// `v`, inserted (`getThenInsertIfNew?`).
pub(crate) fn store_and_return(k: Obj, v: Obj, r: &Store) -> Obj {
    modify_get(r, |s| {
        let s = s.into_obj();
        match raw::get_entry(&key_cmp, &s, &k).map(|(_, j)| j.clone()) {
            Some(j) => (j, BuildStore::from_obj(s)),
            None => (
                v.clone(),
                BuildStore::from_obj(raw::insert(&key_cmp, s, k, v)),
            ),
        }
    })
}

/// `Lake.BuildStoreRef.storeAndReturn k v r` (private): the job inserted and returned, or the
/// store's job for the key if one already exists.
#[lean_obj::lean_export(
    "_private.Lake.Build.Store.0.Lake.BuildStoreRef.storeAndReturn",
    erased = [0, 2],
    world,
    boxed,
    red_arg(x1, x3, x4, void),
    red_arg_boxed
)]
pub fn build_store_ref_store_and_return(k: Obj, v: Obj, r: Store) -> Obj {
    store_and_return(k, v, &r)
}

// ----- The monadic forms: actions in any monad with a `MonadLiftT BaseIO m` (its lift function),
// through the monad's `bind` and `pure`.

/// `BaseIO` actions (closures of the world) of the reference's operations.
fn new_action(s: BuildStore) -> Obj {
    Closure::from_fn_with([s.into_obj()], 1, |c, _| {
        build_store_ref_new(BuildStore::from_obj(c[0].take())).into_obj()
    })
    .into_obj()
}

fn get_action(r: Obj) -> Obj {
    Closure::from_fn_with([r], 1, |c, _| get(Store::cast_ref(&c[0])).into_obj()).into_obj()
}

fn fetch_action(k: Obj, r: Obj) -> Obj {
    Closure::from_fn_with([k, r], 1, |c, _| {
        LOption::from_option(fetch_q(&c[0], Store::cast_ref(&c[1]))).into_obj()
    })
    .into_obj()
}

fn store_action(k: Obj, v: Obj, r: Obj) -> Obj {
    Closure::from_fn_with([k, v, r], 1, |c, _| {
        build_store_ref_store(c[0].take(), c[1].take(), Store::from_obj(c[2].take()));
        Obj::boxed(0)
    })
    .into_obj()
}

fn store_and_return_action(k: Obj, v: Obj, r: Obj) -> Obj {
    Closure::from_fn_with([k, v, r], 1, |c, _| {
        store_and_return(c[0].take(), c[1].take(), Store::cast_ref(&c[2]))
    })
    .into_obj()
}

/// The monad's `bind` and `pure` (`Monad`: `[toApplicative, toBind]`; `Applicative`:
/// `[toFunctor, toPure, ...]`).
fn bind_pure(monad: &Obj) -> (Obj, Obj) {
    let m = monad.ctor().expect("a Monad");
    let pure = m.field(0).ctor().expect("an Applicative").field(1).clone();
    (m.field(1).clone(), pure)
}

fn bind(bind: &Obj, x: Obj, k: Obj) -> Obj {
    app(bind, vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

/// `liftM x` through a `MonadLiftT BaseIO m` (its lift function).
fn lift(lift: &Obj, x: Obj) -> Obj {
    app(lift, vec![Obj::boxed(0), x])
}

/// `Lake.BuildStoreRef.fetchOrCreate k create r`: the store's job for the key, else `create`'s,
/// stored; a racing create may store one meanwhile, and whichever the store holds is returned
/// (`storeAndReturn`).
#[lean_obj::lean_export(
    "Lake.BuildStoreRef.fetchOrCreate",
    erased = [0, 1, 5],
    red_arg(x2, x3, x4, x6, x7)
)]
pub fn build_store_ref_fetch_or_create(
    monad: lean_types::init::prelude::Monad<Obj>,
    lift_t: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    k: Obj,
    create: Obj,
    r: Store,
) -> Obj {
    let (bnd, pure) = bind_pure(monad.as_obj());
    let lift_t = lift_t.into_obj();
    let r = r.into_obj();
    // `fun val => r.storeAndReturn k val`, lifted.
    let store = Closure::from_fn_with([lift_t.clone(), k.clone(), r.clone()], 1, |c, a| {
        let act = store_and_return_action(c[1].take(), a[0].clone(), c[2].take());
        lift(&c[0], act)
    })
    .into_obj();
    let cont = Closure::from_fn_with([pure, bnd.clone(), create, store], 1, |c, a| {
        match a[0].ctor() {
            Some(some) => app(&c[0], vec![Obj::boxed(0), some.field(0).clone()]),
            None => {
                let (create, store) = (c[2].take(), c[3].take());
                bind(&c[1], create, store)
            }
        }
    })
    .into_obj();
    bind(&bnd, lift(&lift_t, fetch_action(k, r)), cont)
}

/// `do let ref ← BuildStoreRef.new s; let a ← x ref; let s ← ref.get; return (a, s)` in the
/// monad (`BuildStoreT.run s x`, inlined in `RecBuildT.run`): `x` a closure of the reference.
pub(crate) fn run_over_new_ref(bnd: &Obj, pure: Obj, lift_t: &Obj, s: BuildStore, x: Obj) -> Obj {
    let k_ref = Closure::from_fn_with([pure, lift_t.clone(), bnd.clone(), x], 1, |c, a| {
        let r = a[0].clone();
        let k_a = Closure::from_fn_with(
            [c[0].take(), r.clone(), c[1].take(), c[2].clone()],
            1,
            |c, a| {
                let k_s = Closure::from_fn_with([a[0].clone(), c[0].take()], 1, |c, a| {
                    let pair = Obj::new_ctor(0, [c[0].take(), a[0].clone()], 0).finish();
                    app(&c[1], vec![Obj::boxed(0), pair])
                })
                .into_obj();
                let get = get_action(c[1].take());
                bind(&c[3], lift(&c[2], get), k_s)
            },
        )
        .into_obj();
        bind(&c[2], app(&c[3], vec![r]), k_a)
    })
    .into_obj();
    bind(bnd, lift(lift_t, new_action(s)), k_ref)
}

/// `Lake.BuildStoreT.run s x`: `x` run over a new reference to the store `s`, paired with the
/// store's final state.
#[lean_obj::lean_export(
    "Lake.BuildStoreT.run",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5),
    types(
        x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>",
        x3 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>",
        x4 = "lean_types::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Obj, lean_obj::Obj>"
    )
)]
pub fn build_store_t_run(monad: impl Value, lift_t: impl Value, s: impl Value, x: Obj) -> Obj {
    let (bnd, pure) = bind_pure(monad.as_obj());
    let store = BuildStore::from_obj(s.into_obj());
    run_over_new_ref(&bnd, pure, lift_t.as_obj(), store, x)
}

/// `instance [Monad m] [MonadLiftT BaseIO m] : MonadBuildStore (BuildStoreT m)`: `fetch? k :=
/// fun r => r.fetch? k` and `store k v := fun r => r.store k v`, lifted.
#[lean_obj::lean_export(
    "Lake.instMonadBuildStoreBuildStoreTOfMonadOfMonadLiftTBaseIO",
    erased = [0],
    boxed,
    red_arg(x2),
    types(
        x1 = "&lean_types::init::prelude::Monad<lean_obj::Obj>",
        x2 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>"
    )
)]
pub fn inst_monad_build_store_build_store_t(_monad: &impl Value, lift_t: impl Value) -> Obj {
    let lift_t = lift_t.into_obj();
    let fetch = Closure::from_fn_with([lift_t.clone()], 2, |c, a| {
        lift(&c[0], fetch_action(a[0].clone(), a[1].clone()))
    })
    .into_obj();
    let store = Closure::from_fn_with([lift_t], 3, |c, a| {
        lift(
            &c[0],
            store_action(a[0].clone(), a[1].clone(), a[2].clone()),
        )
    })
    .into_obj();
    Obj::new_ctor(0, [fetch, store], 0).finish()
}
