//! `Init.ShareCommon` (src/Init/ShareCommon.lean). The sharing primitives (`State.shareCommon`,
//! `shareCommon'`) are the runtime's (`@[extern]`).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::core::NonScalar;
use lean_types::init::share_common::StateFactoryBuilder;

lean_obj::import! {
    /// The closures `StateFactory.mk` builds, over its ported lambdas and the sharing
    /// primitives' boxed entries (no Rust closures: an import image may hold a state factory).
    pap fn ptr_eq_pap() -> Closure = "l___private_Init_ShareCommon_0__ShareCommon_Internal_Object_ptrEq___boxed" / 2;
    pap fn ptr_hash_pap() -> Closure = "l_ShareCommon_StateFactory_mk___lam__0___boxed" / 1;
    pap fn object_eq_pap() -> Closure = "l___private_Init_ShareCommon_0__ShareCommon_Internal_Object_eq___boxed" / 2;
    pap fn object_hash_pap() -> Closure = "l___private_Init_ShareCommon_0__ShareCommon_Internal_Object_hash___boxed" / 1;
    pap fn mk_state_pap() -> Closure = "l_ShareCommon_StateFactory_mk___lam__2" / 4;
    fn rt_sharecommon_eq(a: &Obj, b: &Obj) -> bool = "lean_sharecommon_eq";
    fn rt_sharecommon_hash(a: &Obj) -> u64 = "lean_sharecommon_hash";
}

/// `_private.Init.ShareCommon.0.ShareCommon.Internal.Object.eq._boxed`.
#[lean_obj::lean_export("_private.Init.ShareCommon.0.ShareCommon.Internal.Object.eq._boxed")]
pub fn object_eq_boxed(a: Obj, b: Obj) -> Obj {
    Obj::boxed(usize::from(rt_sharecommon_eq(&a, &b)))
}

/// `_private.Init.ShareCommon.0.ShareCommon.Internal.Object.hash._boxed`.
#[lean_obj::lean_export("_private.Init.ShareCommon.0.ShareCommon.Internal.Object.hash._boxed")]
pub fn object_hash_boxed(a: Obj) -> Obj {
    use lean_types::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::new(rt_sharecommon_hash(&a)))
}

/// `ShareCommon.Internal.mkStateImpl σ` (unsafe): `σ.get.mkState ()`, the fresh map and set of the
/// factory (a `StateFactoryImpl`, whose first object field is `mkState`).
#[lean_obj::lean_export("_private.Init.ShareCommon.0.ShareCommon.Internal.mkStateImpl")]
pub fn mk_state_impl(factory: Obj) -> Obj {
    let mk_state = factory.ctor().expect("a StateFactoryImpl").field(0).clone();
    Closure::from_obj(mk_state).apply1(Obj::boxed(0))
}

/// `ShareCommon.Internal.Object.ptrEq a b` (unsafe): `ptrAddrUnsafe a == ptrAddrUnsafe b`.
#[lean_obj::lean_export("_private.Init.ShareCommon.0.ShareCommon.Internal.Object.ptrEq", boxed)]
pub fn object_ptr_eq(a: &NonScalar, b: &NonScalar) -> bool {
    a.as_obj().addr() == b.as_obj().addr()
}

/// `ShareCommon.Internal.Object.ptrHash a` (unsafe), `StateFactory.mk`'s `_lam_0`:
/// `ptrAddrUnsafe a |>.toUInt64`.
#[lean_obj::lean_export("ShareCommon.StateFactory.mk._lam_0", boxed)]
pub fn mk_impl_lam_0(a: &Obj) -> u64 {
    a.addr() as u64
}

/// `fun _ => (mkMap 1024, mkSet 1024)`, `StateFactory.mk`'s `_lam_2` (the factory's
/// `mkState`): a pointer-keyed map (`Object.ptrEq`, the given `Object.ptrHash`) and a structural
/// set (`Object.eq`, `Object.hash`), each of capacity 1024.
#[lean_obj::lean_export("ShareCommon.StateFactory.mk._lam_2")]
pub fn mk_impl_lam_2(mk_map: Obj, ptr_hash: Obj, mk_set: Obj, _unit: Obj) -> Obj {
    let erased = Obj::boxed(0);
    let capacity = Nat::small(1024).into_obj();
    let map = Closure::from_obj(mk_map).apply(vec![
        erased.clone(),
        erased.clone(),
        ptr_eq_pap().into_obj(),
        ptr_hash,
        capacity.clone(),
    ]);
    let set = Closure::from_obj(mk_set).apply(vec![
        erased,
        object_eq_pap().into_obj(),
        object_hash_pap().into_obj(),
        capacity,
    ]);
    Obj::new_ctor(0, [map, set], 0).finish()
}

/// `ShareCommon.StateFactory.mk b` (unsafe): the factory over the builder's map and set types
/// (a `StateFactoryImpl`: `mkState`, then the map's `find?` and `insert`, keyed by pointer, and the
/// set's, by structure, each applied to its instances).
#[lean_obj::lean_export("ShareCommon.StateFactory.mk")]
pub fn state_factory_mk_impl(b: StateFactoryBuilder) -> Obj {
    let b = b.into_obj();
    let field = |i: usize| b.ctor().expect("a StateFactoryBuilder").field(i).clone();
    let (mk_map, map_find, map_insert) = (field(0), field(1), field(2));
    let (mk_set, set_find, set_insert) = (field(3), field(4), field(5));
    drop(b);
    let erased = Obj::boxed(0);
    let ptr_hash = ptr_hash_pap().into_obj();
    let mk_state = mk_state_pap().apply(vec![mk_map, ptr_hash.clone(), mk_set]);
    let ptr_eq = ptr_eq_pap().into_obj();
    let map_op = |op: Obj| {
        Closure::from_obj(op).apply(vec![
            erased.clone(),
            erased.clone(),
            ptr_eq.clone(),
            ptr_hash.clone(),
        ])
    };
    let (map_find, map_insert) = (map_op(map_find), map_op(map_insert));
    let (eq, hash) = (object_eq_pap().into_obj(), object_hash_pap().into_obj());
    let set_op =
        |op: Obj| Closure::from_obj(op).apply(vec![erased.clone(), eq.clone(), hash.clone()]);
    let (set_find, set_insert) = (set_op(set_find), set_op(set_insert));
    Obj::new_ctor(0, [mk_state, map_find, map_insert, set_find, set_insert], 0).finish()
}

/// `withShareCommon a` over the `MonadShareCommon` instance `self` (a single-method class: the
/// instance is its `withShareCommon`), its `_redArg`.
#[lean_obj::lean_export("withShareCommon._redArg")]
pub fn with_share_common(self_: Obj, a: Obj) -> Obj {
    Closure::from_obj(self_).apply(vec![Obj::boxed(0), a])
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("ShareCommon.Internal.StateFactoryPointed", module = "Init.ShareCommon")] pub c_l_sharecommon_statefactorypointed "ShareCommon.Internal.StateFactoryPointed" = { boxed(0) } }
}
