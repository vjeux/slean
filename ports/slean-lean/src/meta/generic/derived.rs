//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
use crate::env::core_m_ops::derived::lean_inst_hashable_option_flags_hash;
use lean_obj::{LArray, Nat, Value};
#[allow(unused_imports)]
use lean_types::derive::{self, BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::basic::SynthInstanceCacheKey;
use lean_types::lean::metavar_context::LocalInstance;

lean_types::lean_items! {
/// `Lean.Meta.instInhabitedCanUnfoldPredicateConfig.default`: a scalar constant.
#[lean_obj::lean_export(
    "Lean.Meta.instInhabitedCanUnfoldPredicateConfig.default",
    module = "Lean.Meta.Basic"
)]
pub fn lean_meta_inst_inhabited_can_unfold_predicate_config_default() -> u8 {
    false as u8
}
/// `Lean.Meta.instInhabitedCanUnfoldPredicateConfig`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export(
    "Lean.Meta.instInhabitedCanUnfoldPredicateConfig",
    module = "Lean.Meta.Basic"
)]
pub fn lean_meta_inst_inhabited_can_unfold_predicate_config() -> u8 {
    lean_meta_inst_inhabited_can_unfold_predicate_config_default()
}
/// `Lean.Meta.ProjReductionKind.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.ProjReductionKind.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_meta_proj_reduction_kind_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(2); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 3u8; x_6 } 1 => { let x_7: u8 = 2u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_9: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)));
        match x_9 as usize { 0 => { let x_10: u8 = 1u8; x_10 } 1 => { let x_11: u8 = 0u8; x_11 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Meta.instBEqSynthInstanceCacheKey`, from its IR.
#[lean_obj::lean_export("Lean.Meta.instBEqSynthInstanceCacheKey", module = "Lean.Meta.Basic")]
pub fn lean_meta_inst_beq_synth_instance_cache_key() -> lean_obj::Obj {
    K_L_LEAN_META_INSTBEQSYNTHINSTANCECACHEKEY.get().clone()
}
/// `Lean.Meta.instDecidableEqProjReductionKind`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.instDecidableEqProjReductionKind", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::meta::basic::ProjReductionKind", x1 = "lean_types::lean::meta::basic::ProjReductionKind"))]
pub fn lean_meta_inst_decidable_eq_proj_reduction_kind<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
/// `Lean.Meta.instHashableSynthInstanceCacheKey`, from its IR.
#[lean_obj::lean_export("Lean.Meta.instHashableSynthInstanceCacheKey", module = "Lean.Meta.Basic")]
pub fn lean_meta_inst_hashable_synth_instance_cache_key() -> lean_obj::Obj {
    K_L_LEAN_META_INSTHASHABLESYNTHINSTANCECACHEKEY.get().clone()
}
/// `Lean.Meta.instReprCanUnfoldPredicateConfig`, from its IR.
#[lean_obj::lean_export("Lean.Meta.instReprCanUnfoldPredicateConfig", module = "Lean.Meta.Basic")]
pub fn lean_meta_inst_repr_can_unfold_predicate_config() -> lean_obj::Obj {
    K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG.get().clone()
}
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.instReprCanUnfoldPredicateConfig.repr",
    boxed,
    red_arg(x0),
    red_arg_boxed,
    types(x0 = "bool", x1 = "&lean_obj::Nat")
)]
pub fn lean_meta_inst_repr_can_unfold_predicate_config_repr<A1: lean_types::BoxedScalar, A2: lean_obj::Value>(x_1: A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_3: lean_obj::Obj = { let (i1_1,): (u8,) = (x_1,);
        let i1_2: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = { let (i2_1,): (u8,) = (i1_1,);
         match i2_1 as usize { 0 => { let i2_2: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__1.get().clone();
        i2_2 } 1 => { let i2_3: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__3.get().clone();
        i2_3 } _ => unreachable!("a constructor the case lists") } }; let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(4,
        [i1_3.clone(), i1_4.clone()], 0).finish(); let i1_6: u8 = 0u8;
        let mut i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_5.clone()], 1).finish(); i1_7.make_mut().expect(
        "a new constructor").set_u8(0, i1_6); let i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(),
        i1_7.clone()], 0).finish();
        let i1_9: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__10.get().clone();
        let i1_10: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__11.get().clone();
        let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_10.clone(), i1_8.clone()], 0).finish();
        let i1_12: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__12.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_12.clone()], 0).finish();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_9.clone(), i1_13.clone()], 0).finish();
        let mut i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_14.clone()], 1).finish(); i1_15.make_mut().expect(
        "a new constructor").set_u8(0, i1_6); i1_15 };
    x_3
}
}

/// `Lean.Meta.instBEqSynthInstanceCacheKey.beq`.
#[lean_obj::lean_export("Lean.Meta.instBEqSynthInstanceCacheKey.beq", boxed, slot)]
pub fn synth_instance_cache_key_beq(a: &SynthInstanceCacheKey, b: &SynthInstanceCacheKey) -> bool {
    let (a, b) = (a.view(), b.view());
    derive::beq(a.local_insts, b.local_insts)
        && derive::beq(a.r#type, b.r#type)
        && a.synth_pending_depth == b.synth_pending_depth
        && a.max_result_size == b.max_result_size
        && a.option_flags == b.option_flags
        && a.tracing == b.tracing
        && a.is_exporting == b.is_exporting
        && derive::beq(a.norm_f_var_types, b.norm_f_var_types)
}

/// `Lean.Meta.instHashableSynthInstanceCacheKey.hash`: the fields' hashes, mixed in order into 0.
#[lean_obj::lean_export("Lean.Meta.instHashableSynthInstanceCacheKey.hash", boxed, slot)]
pub fn synth_instance_cache_key_hash(k: &SynthInstanceCacheKey) -> u64 {
    let k = k.view();
    [
        derive::hash(k.local_insts),
        derive::hash(k.r#type),
        derive::hash(k.synth_pending_depth),
        derive::hash(k.max_result_size),
        lean_inst_hashable_option_flags_hash(k.option_flags),
        derive::hash(&k.tracing),
        derive::hash(&k.is_exporting),
        derive::hash(k.norm_f_var_types),
    ]
    .into_iter()
    .fold(0, derive::mix_hash)
}

/// `Array.isEqvAux xs ys n`: whether the first `n` elements are equal, the last of them first.
fn is_eqv_aux<T: BEq + Value>(xs: &LArray<T>, ys: &LArray<T>, n: &Nat) -> bool {
    let n = n.to_small().expect("a length");
    (0..n).rev().all(|i| match (xs.get(i), ys.get(i)) {
        (Some(x), Some(y)) => derive::beq(x, y),
        _ => unreachable!("an index in bounds"),
    })
}

/// `Array.foldl (fun h a => mixHash h (hash a)) h xs i stop`.
fn hash_from<T: Hashable + Value>(xs: &LArray<T>, i: usize, stop: usize, h: u64) -> u64 {
    let hash = |i| derive::hash(xs.get(i).expect("an index in bounds"));
    (i..stop).fold(h, |h, i| derive::mix_hash(h, hash(i)))
}

/// `isEqvAux` on the key's `normFVarTypes`.
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_0._redArg",
    boxed
)]
pub fn norm_fvar_types_eqv_aux(xs: &LArray<Expr>, ys: &LArray<Expr>, n: Nat) -> bool {
    is_eqv_aux(xs, ys, &n)
}

/// `isEqvAux` on the key's `localInsts`.
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_1._redArg",
    boxed
)]
pub fn local_insts_eqv_aux(xs: &LArray<LocalInstance>, ys: &LArray<LocalInstance>, n: Nat) -> bool {
    is_eqv_aux(xs, ys, &n)
}

/// The fold of the hash of the key's `normFVarTypes`.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_0",
    boxed
)]
pub fn norm_fvar_types_hash_from(xs: &LArray<Expr>, i: usize, stop: usize, h: u64) -> u64 {
    hash_from(xs, i, stop, h)
}

/// The fold of the hash of the key's `localInsts`.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_1",
    boxed
)]
pub fn local_insts_hash_from(xs: &LArray<LocalInstance>, i: usize, stop: usize, h: u64) -> u64 {
    hash_from(xs, i, stop, h)
}

lean_obj::import! {
    pap fn pap_l_lean_meta_instbeqsynthinstancecachekey_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instBEqSynthInstanceCacheKey_beq___boxed" / 2;
    pap fn pap_l_lean_meta_insthashablesynthinstancecachekey_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instHashableSynthInstanceCacheKey_hash___boxed" / 1;
    pap fn pap_l_lean_meta_instreprcanunfoldpredicateconfig_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instReprCanUnfoldPredicateConfig_repr___boxed" / 2;
}
lean_types::lean_items! {
/// `Bool.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("false"));
    x_1
});
/// `Bool.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Bool.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("true"));
    x_1
});
/// `Bool.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.instBEqSynthInstanceCacheKey`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTBEQSYNTHINSTANCECACHEKEY: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTBEQSYNTHINSTANCECACHEKEY___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Meta.instBEqSynthInstanceCacheKey._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTBEQSYNTHINSTANCECACHEKEY___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_meta_instbeqsynthinstancecachekey_beq_boxed_0());
    x_1
});
/// `Lean.Meta.instHashableSynthInstanceCacheKey`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTHASHABLESYNTHINSTANCECACHEKEY: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTHASHABLESYNTHINSTANCECACHEKEY___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Meta.instHashableSynthInstanceCacheKey._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTHASHABLESYNTHINSTANCECACHEKEY___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_meta_insthashablesynthinstancecachekey_hash_boxed_0());
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("toBool"));
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(10);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lean.Meta.instReprCanUnfoldPredicateConfig._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTREPRCANUNFOLDPREDICATECONFIG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_meta_instreprcanunfoldpredicateconfig_repr_boxed_0());
    x_1
});
}
