//! Port of Lake's `Lake.Util.StoreInsts` (`src/lake/Lake/Util/StoreInsts.lean`): the store
//! instances of `StateT`/`StateRefT'` over a `DTreeMap`, an `RBArray` and a `NameMap`, and
//! `MonadStore1Of` from a `MonadDStore`. Each is built as compiled code builds it: paps of its
//! exported lambdas.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

fn e() -> Obj {
    Obj::boxed(0)
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// `pure x` of a `Monad` instance.
fn pure(monad: &Obj, x: Obj) -> Obj {
    app(&field(&field(monad, 0), 1), vec![e(), x])
}

lean_obj::import! {
    fn tree_const_get(cmp: Obj, m: &Obj, k: &Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg";
    fn tree_get(cmp: Obj, m: &Obj, k: &Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_get_x3f___redArg";
    fn tree_insert(cmp: Obj, k: Obj, v: Obj, m: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_insert___redArg";
    fn rb_array_insert(cmp: Obj, a: Obj, k: Obj, v: Obj) -> Obj = "l_Lake_RBArray_insert___redArg";
    pap fn modify_get_pap(e1: Obj, e2: Obj, e3: Obj, r: Obj, f: Obj) -> Closure = "l_ST_Prim_Ref_modifyGetUnsafe___boxed" / 6;
    // NameMap, StateT
    pap fn nm_st_fetch_pap(monad: Obj) -> Closure = "l_Lake_instMonadStoreNameStateTNameMapOfMonad___redArg___lam__0___boxed" / 3;
    pap fn nm_st_store_pap(monad: Obj) -> Closure = "l_Lake_instMonadStoreNameStateTNameMapOfMonad___redArg___lam__1" / 4;
    // NameMap, StateRefT'
    pap fn nm_ref_get_pap(k: Obj) -> Closure = "l_Lake_instMonadStoreNameStateRefT_x27NameMapOfMonadLiftTSTOfMonad___redArg___lam__0___boxed" / 2;
    pap fn nm_ref_fetch_pap(lift: Obj) -> Closure = "l_Lake_instMonadStoreNameStateRefT_x27NameMapOfMonadLiftTSTOfMonad___redArg___lam__1___boxed" / 3;
    pap fn nm_ref_ins_pap(k: Obj, a: Obj) -> Closure = "l_Lake_instMonadStoreNameStateRefT_x27NameMapOfMonadLiftTSTOfMonad___redArg___lam__2" / 3;
    pap fn nm_ref_store_pap(lift: Obj) -> Closure = "l_Lake_instMonadStoreNameStateRefT_x27NameMapOfMonadLiftTSTOfMonad___redArg___lam__3___boxed" / 4;
    // RBArray, StateT
    pap fn rb_st_fetch_pap(monad: Obj, cmp: Obj) -> Closure = "l_Lake_instMonadStoreStateTRBArrayOfMonad___redArg___lam__0" / 4;
    pap fn rb_st_store_pap(monad: Obj, cmp: Obj) -> Closure = "l_Lake_instMonadStoreStateTRBArrayOfMonad___redArg___lam__1" / 5;
    // RBArray, StateRefT'
    pap fn rb_ref_get_pap(cmp: Obj, k: Obj) -> Closure = "l_Lake_instMonadStoreStateRefT_x27RBArrayOfMonadLiftTSTOfMonad___redArg___lam__0" / 3;
    pap fn rb_ref_fetch_pap(cmp: Obj, lift: Obj) -> Closure = "l_Lake_instMonadStoreStateRefT_x27RBArrayOfMonadLiftTSTOfMonad___redArg___lam__1___boxed" / 4;
    pap fn rb_ref_ins_pap(cmp: Obj, k: Obj, a: Obj) -> Closure = "l_Lake_instMonadStoreStateRefT_x27RBArrayOfMonadLiftTSTOfMonad___redArg___lam__2" / 4;
    pap fn rb_ref_store_pap(cmp: Obj, lift: Obj) -> Closure = "l_Lake_instMonadStoreStateRefT_x27RBArrayOfMonadLiftTSTOfMonad___redArg___lam__3___boxed" / 5;
    // DTreeMap, StateT
    pap fn dt_st_fetch_pap(monad: Obj, cmp: Obj) -> Closure = "l_Lake_instMonadDStoreStateTDTreeMapOfMonadOfLawfulEqCmp___redArg___lam__0" / 4;
    pap fn dt_st_store_pap(monad: Obj, cmp: Obj) -> Closure = "l_Lake_instMonadDStoreStateTDTreeMapOfMonadOfLawfulEqCmp___redArg___lam__1" / 5;
    // DTreeMap, StateRefT'
    pap fn dt_ref_get_pap(cmp: Obj, k: Obj) -> Closure = "l_Lake_instMonadDStoreStateRefT_x27DTreeMapOfMonadLiftTSTOfMonadOfLawfulEqCmp___redArg___lam__0" / 3;
    pap fn dt_ref_fetch_pap(cmp: Obj, lift: Obj) -> Closure = "l_Lake_instMonadDStoreStateRefT_x27DTreeMapOfMonadLiftTSTOfMonadOfLawfulEqCmp___redArg___lam__1___boxed" / 4;
    pap fn dt_ref_ins_pap(cmp: Obj, k: Obj, a: Obj) -> Closure = "l_Lake_instMonadDStoreStateRefT_x27DTreeMapOfMonadLiftTSTOfMonadOfLawfulEqCmp___redArg___lam__2" / 4;
    pap fn dt_ref_store_pap(cmp: Obj, lift: Obj) -> Closure = "l_Lake_instMonadDStoreStateRefT_x27DTreeMapOfMonadLiftTSTOfMonadOfLawfulEqCmp___redArg___lam__3___boxed" / 5;
    // MonadStore1Of
    pap fn store1_store_pap(store: Obj, key: Obj) -> Closure = "l_Lake_instMonadStore1OfOfMonadDStoreOfFamilyOut___redArg___lam__0" / 3;
}

/// `MonadDStore.mk fetch? store`.
fn dstore(fetch: Closure, store: Closure) -> Obj {
    Obj::new_ctor(0, [fetch.into_obj(), store.into_obj()], 0).finish()
}

/// `liftM (ref.modifyGet f)`.
fn lift_modify_get(lift: &Obj, r: &Obj, f: Closure) -> Obj {
    let act = modify_get_pap(e(), e(), e(), r.clone(), f.into_obj()).into_obj();
    app(lift, vec![e(), act])
}

/// `Lake.instMonadStoreNameStateTNameMapOfMonad`.
pub fn inst_name_state_t(monad: lean_types::init::prelude::Monad<Obj>) -> Obj {
    let monad = monad.into_obj();
    dstore(nm_st_fetch_pap(monad.clone()), nm_st_store_pap(monad))
}

/// Its `fetch? k`: `modifyGet fun m => (m.find? k, m)`.
pub fn inst_name_state_t_lam_0(monad: Obj, k: &Obj, s: Obj) -> Obj {
    let r = name_map_find(&s, k);
    pure(&monad, pair(r, s))
}

/// Its `store k a`: `modify (·.insert k a)`.
pub fn inst_name_state_t_lam_1(monad: Obj, k: Obj, a: Obj, s: Obj) -> Obj {
    let s = name_map_insert(k, a, s);
    pure(&monad, pair(e(), s))
}

/// `Lake.instMonadStoreNameStateRefT'NameMapOfMonadLiftTSTOfMonad`.
pub fn inst_name_state_ref_t(
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    _monad: &lean_types::init::prelude::Monad<Obj>,
) -> Obj {
    let lift = lift.into_obj();
    dstore(nm_ref_fetch_pap(lift.clone()), nm_ref_store_pap(lift))
}

/// `fun m => (m.find? k, m)`.
pub fn inst_name_state_ref_t_lam_0(k: &Obj, s: Obj) -> Obj {
    let r = name_map_find(&s, k);
    pair(r, s)
}

/// Its `fetch? k` on the state reference.
pub fn inst_name_state_ref_t_lam_1(lift: Obj, k: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, nm_ref_get_pap(k))
}

/// `fun m => ((), m.insert k a)`.
pub fn inst_name_state_ref_t_lam_2(k: Obj, a: Obj, s: Obj) -> Obj {
    pair(e(), name_map_insert(k, a, s))
}

/// Its `store k a` on the state reference.
pub fn inst_name_state_ref_t_lam_3(lift: Obj, k: Obj, a: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, nm_ref_ins_pap(k, a))
}

/// `Lake.instMonadStoreStateTRBArrayOfMonad`.
pub fn inst_rb_array_state_t(cmp: Obj, monad: lean_types::init::prelude::Monad<Obj>) -> Obj {
    let monad = monad.into_obj();
    dstore(
        rb_st_fetch_pap(monad.clone(), cmp.clone()),
        rb_st_store_pap(monad, cmp),
    )
}

/// Its `fetch? k`: `(m.find? k, m)` (the array's map, `RBArray`'s field 0).
pub fn inst_rb_array_state_t_lam_0(monad: Obj, cmp: Obj, k: Obj, s: Obj) -> Obj {
    let r = tree_const_get(cmp, &field(&s, 0), &k);
    pure(&monad, pair(r, s))
}

/// Its `store k a`.
pub fn inst_rb_array_state_t_lam_1(monad: Obj, cmp: Obj, k: Obj, a: Obj, s: Obj) -> Obj {
    let s = rb_array_insert(cmp, s, k, a);
    pure(&monad, pair(e(), s))
}

/// `Lake.instMonadStoreStateRefT'RBArrayOfMonadLiftTSTOfMonad`.
pub fn inst_rb_array_state_ref_t(
    cmp: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    _monad: &lean_types::init::prelude::Monad<Obj>,
) -> Obj {
    let lift = lift.into_obj();
    dstore(
        rb_ref_fetch_pap(cmp.clone(), lift.clone()),
        rb_ref_store_pap(cmp, lift),
    )
}

/// `fun m => (m.find? k, m)`.
pub fn inst_rb_array_state_ref_t_lam_0(cmp: Obj, k: Obj, s: Obj) -> Obj {
    let r = tree_const_get(cmp, &field(&s, 0), &k);
    pair(r, s)
}

/// Its `fetch? k` on the state reference.
pub fn inst_rb_array_state_ref_t_lam_1(cmp: Obj, lift: Obj, k: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, rb_ref_get_pap(cmp, k))
}

/// `fun m => ((), m.insert k a)`.
pub fn inst_rb_array_state_ref_t_lam_2(cmp: Obj, k: Obj, a: Obj, s: Obj) -> Obj {
    pair(e(), rb_array_insert(cmp, s, k, a))
}

/// Its `store k a` on the state reference.
pub fn inst_rb_array_state_ref_t_lam_3(cmp: Obj, lift: Obj, k: Obj, a: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, rb_ref_ins_pap(cmp, k, a))
}

/// `Lake.instMonadDStoreStateTDTreeMapOfMonadOfLawfulEqCmp`.
pub fn inst_tree_state_t(cmp: Obj, monad: lean_types::init::prelude::Monad<Obj>) -> Obj {
    let monad = monad.into_obj();
    dstore(
        dt_st_fetch_pap(monad.clone(), cmp.clone()),
        dt_st_store_pap(monad, cmp),
    )
}

/// Its `fetch? k`: `modifyGet fun m => (m.get? k, m)`.
pub fn inst_tree_state_t_lam_0(monad: Obj, cmp: Obj, k: Obj, s: Obj) -> Obj {
    let r = tree_get(cmp, &s, &k);
    pure(&monad, pair(r, s))
}

/// Its `store k a`: `modify (·.insert k a)`.
pub fn inst_tree_state_t_lam_1(monad: Obj, cmp: Obj, k: Obj, a: Obj, s: Obj) -> Obj {
    let s = tree_insert(cmp, k, a, s);
    pure(&monad, pair(e(), s))
}

/// `Lake.instMonadDStoreStateRefT'DTreeMapOfMonadLiftTSTOfMonadOfLawfulEqCmp`.
pub fn inst_tree_state_ref_t(
    cmp: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    _monad: &lean_types::init::prelude::Monad<Obj>,
) -> Obj {
    let lift = lift.into_obj();
    dstore(
        dt_ref_fetch_pap(cmp.clone(), lift.clone()),
        dt_ref_store_pap(cmp, lift),
    )
}

/// `fun m => (m.get? k, m)`.
pub fn inst_tree_state_ref_t_lam_0(cmp: Obj, k: Obj, s: Obj) -> Obj {
    let r = tree_get(cmp, &s, &k);
    pair(r, s)
}

/// Its `fetch? k` on the state reference.
pub fn inst_tree_state_ref_t_lam_1(cmp: Obj, lift: Obj, k: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, dt_ref_get_pap(cmp, k))
}

/// `fun m => ((), m.insert k a)`.
pub fn inst_tree_state_ref_t_lam_2(cmp: Obj, k: Obj, a: Obj, s: Obj) -> Obj {
    pair(e(), tree_insert(cmp, k, a, s))
}

/// Its `store k a` on the state reference.
pub fn inst_tree_state_ref_t_lam_3(cmp: Obj, lift: Obj, k: Obj, a: Obj, r: &Obj) -> Obj {
    lift_modify_get(&lift, r, dt_ref_ins_pap(cmp, k, a))
}

/// `Lake.instMonadStore1OfOfMonadDStoreOfFamilyOut`: `{fetch? := fetch? key, store := store
/// key}`.
pub fn inst_store1(key: Obj, dstore: Obj) -> Obj {
    let fetch = app(&field(&dstore, 0), vec![key.clone()]);
    let store = store1_store_pap(field(&dstore, 1), key).into_obj();
    Obj::new_ctor(0, [fetch, store], 0).finish()
}

/// Its `store a`: `store key a`.
pub fn inst_store1_lam_0(store: Obj, key: Obj, a: Obj) -> Obj {
    app(&store, vec![key, a])
}

/// `m.find? k` (`Lean.NameMap.find?`).
fn name_map_find(m: &Obj, k: &Obj) -> Obj {
    let k = lean_types::init::prelude::Name::cast_ref(k);
    lean_calls::lean::data::name_map::basic::find_q::<Obj>(m, k).into_obj()
}

/// `m.insert k v` (`Lean.NameMap.insert`).
fn name_map_insert(k: Obj, v: Obj, m: Obj) -> Obj {
    let k = <lean_types::init::prelude::Name as Value>::from_obj(k);
    lean_calls::lean::data::name_map::basic::name_map_insert::<Obj>(m, k, v).into_obj()
}
