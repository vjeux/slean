//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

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
/// `Lean.Meta.instBEqSynthInstanceCacheKey.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.instBEqSynthInstanceCacheKey.beq",
    boxed,
    slot,
    types(x0 = "&lean_types::lean::meta::basic::SynthInstanceCacheKey", x1 = "&lean_types::lean::meta::basic::SynthInstanceCacheKey")
)]
pub fn lean_meta_inst_beq_synth_instance_cache_key_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_7: u16 = { let c = x_1.ctor().expect("a constructor"); c.u16(8 * (5 - c.num_objs()) + 0) };
    let x_8: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 2) };
    let x_9: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 3) };
    let x_10: lean_obj::Obj = x_1.ctor().expect("a constructor").field(4).clone();
    let x_11: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_12: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_13: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(3).clone();
    let x_15: u16 = { let c = x_2.ctor().expect("a constructor"); c.u16(8 * (5 - c.num_objs()) + 0) };
    let x_16: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 2) };
    let x_17: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 3) };
    let x_18: lean_obj::Obj = x_2.ctor().expect("a constructor").field(4).clone();
    let jp_1 = || { let x_19: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_10)).len() as u64)); let x_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_18)).len() as u64)); let x_21: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_19)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)));
        match x_21 as usize { 0 => {  x_21 } 1 => { let x_22: u8 = call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_0_redarg(
        &x_10, &x_18, x_19.clone()); x_22 } _ => unreachable!("a constructor the case lists") } };
    let jp_2 = || {  match x_17 as usize { 0 => {  match x_9 as usize { 0 => {  jp_1() } 1 => {  x_17 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match x_9 as usize { 0 => {  x_9 } 1 => {  jp_1() } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
    let x_23: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)).len() as u64));
    let x_24: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)).len() as u64));
    let x_25: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_23)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_24)));
    (
        match x_25 as usize { 0 => {  x_25 } 1 => { let x_26: u8 = call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_1_redarg(
        &x_3, &x_11, x_23.clone()); match x_26 as usize { 0 => {  x_26 } 1 => { let x_27: u8 = u8::from(
        lean_types::derive::BEq::beq(<lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)), <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_12))));
        match x_27 as usize { 0 => {  x_27 } 1 => { let x_28: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_13)));
        match x_28 as usize { 0 => {  x_28 } 1 => { let x_29: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_14)));
        match x_29 as usize { 0 => {  x_29 } 1 => { let x_30: u8 = call_l_lean_instbeqoptionflags_beq(x_7, x_15);
        match x_30 as usize { 0 => {  x_30 } 1 => {  match x_16 as usize { 0 => {  match x_8 as usize { 0 => {  jp_2() } 1 => {  x_16 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match x_8 as usize { 0 => {  x_8 } 1 => {  jp_2() } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }) != 0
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
/// `Lean.Meta.instHashableSynthInstanceCacheKey.hash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Meta.instHashableSynthInstanceCacheKey.hash",
    boxed,
    slot,
    types(x0 = "&lean_types::lean::meta::basic::SynthInstanceCacheKey")
)]
pub fn lean_meta_inst_hashable_synth_instance_cache_key_hash<A1: lean_obj::Value>(x_1: &A1) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_6: u16 = { let c = x_1.ctor().expect("a constructor"); c.u16(8 * (5 - c.num_objs()) + 0) };
    let x_7: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 2) };
    let x_8: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (5 - c.num_objs()) + 3) };
    let x_9: lean_obj::Obj = x_1.ctor().expect("a constructor").field(4).clone();
    let jp_1 = |x_10: u64, x_11: u64| { let x_12: u64 = lean_types::hash_eq::mix_hash(x_10, x_11); let x_13: u64 = 7u64;
        let x_14: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_15: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9)).len() as u64)); let x_16: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_14)) < <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_15)));
        match x_16 as usize { 0 => { let x_17: u64 = lean_types::hash_eq::mix_hash(x_12, x_13);
        x_17 } 1 => { let x_18: usize = 0usize; let x_19: usize = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_15)).land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect(
        "masked") as usize; let x_20: u64 = { let (i1_1, i1_2, i1_3, i1_4,): (lean_obj::Obj, usize, usize, u64,) = (
        x_9.clone(), x_18, x_19, x_13,); let i1_5: u8 = u8::from(i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: u64 = call_l_lean_expr_hash(&i1_6); let i1_8: u64 = lean_types::hash_eq::mix_hash(i1_4, i1_7);
        let i1_9: usize = 1usize; let i1_10: usize = i1_2.wrapping_add(i1_9); let i1_11: u64 = { let (i2_1, i2_2, i2_3,
        i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_10, i1_3, i1_8,); let i2_5: u8 = u8::from(
        i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: u64 = call_l_lean_expr_hash(&i2_6); let i2_8: u64 = lean_types::hash_eq::mix_hash(i2_4, i2_7);
        let i2_9: usize = 1usize; let i2_10: usize = i2_2.wrapping_add(i2_9);
        let i2_11: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_0(
        &i2_1, i2_10, i2_3, i2_8); i2_11 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_11 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } };
        let x_21: u64 = lean_types::hash_eq::mix_hash(x_12, x_20); x_21 } _ => unreachable!(
        "a constructor the case lists") } };
    let jp_2 = |x_22: u64, x_23: u64| { let x_24: u64 = lean_types::hash_eq::mix_hash(x_22, x_23);
        match x_8 as usize { 0 => { let x_25: u64 = 13u64; jp_1(x_24, x_25) } 1 => { let x_26: u64 = 11u64; jp_1(x_24,
        x_26) } _ => unreachable!("a constructor the case lists") } };
    let x_27: u64 = 0u64;
    let jp_3 = |x_28: u64| { let x_29: u64 = lean_types::hash_eq::mix_hash(x_27, x_28);
        let x_30: u64 = call_l_lean_expr_hash(&x_3); let x_31: u64 = lean_types::hash_eq::mix_hash(x_29, x_30);
        let x_32: u64 = <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)).land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect("masked") as u64;
        let x_33: u64 = lean_types::hash_eq::mix_hash(x_31, x_32);
        let x_34: u64 = <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_5)).land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect("masked") as u64;
        let x_35: u64 = lean_types::hash_eq::mix_hash(x_33, x_34);
        let x_36: u64 = call_l_lean_insthashableoptionflags_hash(x_6); let x_37: u64 = lean_types::hash_eq::mix_hash(x_35,
        x_36); match x_7 as usize { 0 => { let x_38: u64 = 13u64; jp_2(x_37, x_38) } 1 => { let x_39: u64 = 11u64; jp_2(
        x_37, x_39) } _ => unreachable!("a constructor the case lists") } };
    let x_40: u64 = 7u64;
    let x_41: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_42: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).len() as u64));
    let x_43: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_41)) < <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_42)));
    match x_43 as usize { 0 => {  jp_3(x_40) } 1 => { let x_44: usize = 0usize;
        let x_45: usize = <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_42)).land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect("masked") as usize; let x_46: u64 = { let (i1_1,
        i1_2, i1_3, i1_4,): (lean_obj::Obj, usize, usize, u64,) = (x_2.clone(), x_44, x_45, x_40,);
        let i1_5: u8 = u8::from(i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(1).clone();
        let i1_8: u64 = call_l_lean_expr_hash(&i1_7); let i1_9: u64 = lean_types::hash_eq::mix_hash(i1_4, i1_8);
        let i1_10: usize = 1usize; let i1_11: usize = i1_2.wrapping_add(i1_10); let i1_12: u64 = { let (i2_1, i2_2, i2_3,
        i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_11, i1_3, i1_9,); let i2_5: u8 = u8::from(
        i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(1).clone();
        let i2_8: u64 = call_l_lean_expr_hash(&i2_7); let i2_9: u64 = lean_types::hash_eq::mix_hash(i2_4, i2_8);
        let i2_10: usize = 1usize; let i2_11: usize = i2_2.wrapping_add(i2_10); let i2_12: u64 = { let (i3_1, i3_2, i3_3,
        i3_4,): (lean_obj::Obj, usize, usize, u64,) = (i2_1.clone(), i2_11, i2_3, i2_9,); let i3_5: u8 = u8::from(
        i3_2 == i3_3);
        match i3_5 as usize { 0 => { let i3_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).get(i3_2).expect("an index in bounds").clone();
        let i3_7: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(1).clone();
        let i3_8: u64 = call_l_lean_expr_hash(&i3_7); let i3_9: u64 = lean_types::hash_eq::mix_hash(i3_4, i3_8);
        let i3_10: usize = 1usize; let i3_11: usize = i3_2.wrapping_add(i3_10);
        let i3_12: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_1(
        &i3_1, i3_11, i3_3, i3_9); i3_12 } 1 => {  i3_4 } _ => unreachable!("a constructor the case lists") } };
        i2_12 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_12 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } }; jp_3(x_46) } _ => unreachable!(
        "a constructor the case lists") }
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
/// `Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_0._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_0._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lean_meta_inst_beq_synth_instance_cache_key_beq_spec_0_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_10: u8 = u8::from(
        lean_types::derive::BEq::beq(<lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)), <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9))));
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_0_redarg(
        x_1, x_2, x_7.clone()); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_1._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Meta.instBEqSynthInstanceCacheKey.beq.spec_1._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lean_meta_inst_beq_synth_instance_cache_key_beq_spec_1_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone(); let x_9: lean_obj::Obj = x_8.ctor().expect(
        "a constructor").field(1).clone(); let x_10: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_11: lean_obj::Obj = x_10.ctor().expect(
        "a constructor").field(1).clone(); let x_12: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9)),
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11))));
        match x_12 as usize { 0 => {  x_12 } 1 => { let x_13: u8 = call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_1_redarg(
        x_1, x_2, x_7.clone()); x_13 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "usize", x2 = "usize", x3 = "u64")
)]
pub fn _private_init_data_array_basic_0_array_foldl_munsafe_fold_at_lean_meta_inst_hashable_synth_instance_cache_key_hash_spec_0<A1: lean_obj::Value,
        A2: lean_types::BoxedScalar, A3: lean_types::BoxedScalar, A4: lean_types::BoxedScalar>(x_1: &A1, x_2: A2, x_3: A3,
        x_4: A4) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: usize = lean_types::BoxedScalar::to_bits(x_3) as usize;
    let x_4: u64 = lean_types::BoxedScalar::to_bits(x_4) as u64;
    let x_5: u8 = u8::from(x_2 == x_3);
    match x_5 as usize { 0 => { let x_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)).get(x_2).expect("an index in bounds").clone();
        let x_7: u64 = call_l_lean_expr_hash(&x_6); let x_8: u64 = lean_types::hash_eq::mix_hash(x_4, x_7);
        let x_9: usize = 1usize; let x_10: usize = x_2.wrapping_add(x_9); let x_11: u64 = { let (i1_1, i1_2, i1_3,
        i1_4,): (lean_obj::Obj, usize, usize, u64,) = (x_1.clone(), x_10, x_3, x_8,); let i1_5: u8 = u8::from(
        i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: u64 = call_l_lean_expr_hash(&i1_6); let i1_8: u64 = lean_types::hash_eq::mix_hash(i1_4, i1_7);
        let i1_9: usize = 1usize; let i1_10: usize = i1_2.wrapping_add(i1_9); let i1_11: u64 = { let (i2_1, i2_2, i2_3,
        i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_10, i1_3, i1_8,); let i2_5: u8 = u8::from(
        i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: u64 = call_l_lean_expr_hash(&i2_6); let i2_8: u64 = lean_types::hash_eq::mix_hash(i2_4, i2_7);
        let i2_9: usize = 1usize; let i2_10: usize = i2_2.wrapping_add(i2_9);
        let i2_11: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_0(
        &i2_1, i2_10, i2_3, i2_8); i2_11 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_11 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } };
        x_11 } 1 => {  x_4 } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Meta.instHashableSynthInstanceCacheKey.hash.spec_1",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "usize", x2 = "usize", x3 = "u64")
)]
pub fn _private_init_data_array_basic_0_array_foldl_munsafe_fold_at_lean_meta_inst_hashable_synth_instance_cache_key_hash_spec_1<A1: lean_obj::Value,
        A2: lean_types::BoxedScalar, A3: lean_types::BoxedScalar, A4: lean_types::BoxedScalar>(x_1: &A1, x_2: A2, x_3: A3,
        x_4: A4) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: usize = lean_types::BoxedScalar::to_bits(x_3) as usize;
    let x_4: u64 = lean_types::BoxedScalar::to_bits(x_4) as u64;
    let x_5: u8 = u8::from(x_2 == x_3);
    match x_5 as usize { 0 => { let x_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)).get(x_2).expect("an index in bounds").clone();
        let x_7: lean_obj::Obj = x_6.ctor().expect("a constructor").field(1).clone();
        let x_8: u64 = call_l_lean_expr_hash(&x_7); let x_9: u64 = lean_types::hash_eq::mix_hash(x_4, x_8);
        let x_10: usize = 1usize; let x_11: usize = x_2.wrapping_add(x_10); let x_12: u64 = { let (i1_1, i1_2, i1_3,
        i1_4,): (lean_obj::Obj, usize, usize, u64,) = (x_1.clone(), x_11, x_3, x_9,); let i1_5: u8 = u8::from(
        i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(1).clone();
        let i1_8: u64 = call_l_lean_expr_hash(&i1_7); let i1_9: u64 = lean_types::hash_eq::mix_hash(i1_4, i1_8);
        let i1_10: usize = 1usize; let i1_11: usize = i1_2.wrapping_add(i1_10); let i1_12: u64 = { let (i2_1, i2_2, i2_3,
        i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_11, i1_3, i1_9,); let i2_5: u8 = u8::from(
        i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(1).clone();
        let i2_8: u64 = call_l_lean_expr_hash(&i2_7); let i2_9: u64 = lean_types::hash_eq::mix_hash(i2_4, i2_8);
        let i2_10: usize = 1usize; let i2_11: usize = i2_2.wrapping_add(i2_10); let i2_12: u64 = { let (i3_1, i3_2, i3_3,
        i3_4,): (lean_obj::Obj, usize, usize, u64,) = (i2_1.clone(), i2_11, i2_3, i2_9,); let i3_5: u8 = u8::from(
        i3_2 == i3_3);
        match i3_5 as usize { 0 => { let i3_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).get(i3_2).expect("an index in bounds").clone();
        let i3_7: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(1).clone();
        let i3_8: u64 = call_l_lean_expr_hash(&i3_7); let i3_9: u64 = lean_types::hash_eq::mix_hash(i3_4, i3_8);
        let i3_10: usize = 1usize; let i3_11: usize = i3_2.wrapping_add(i3_10);
        let i3_12: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_1(
        &i3_1, i3_11, i3_3, i3_9); i3_12 } 1 => {  i3_4 } _ => unreachable!("a constructor the case lists") } };
        i2_12 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_12 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } };
        x_12 } 1 => {  x_4 } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_0_redarg(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lean_Meta_instBEqSynthInstanceCacheKey_beq_spec__0___redArg";
    fn call_l_array_iseqvaux_at_00lean_meta_instbeqsynthinstancecachekey_beq_spec_1_redarg(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lean_Meta_instBEqSynthInstanceCacheKey_beq_spec__1___redArg";
    fn call_l_lean_expr_hash(a0: &lean_obj::Obj) -> u64 = "l_Lean_Expr_hash";
    fn call_l_lean_instbeqoptionflags_beq(a0: u16, a1: u16) -> u8 = "l_Lean_instBEqOptionFlags_beq";
    fn call_l_lean_insthashableoptionflags_hash(a0: u16) -> u64 = "l_Lean_instHashableOptionFlags_hash";
    fn call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_0(
        a0: &lean_obj::Obj, a1: usize, a2: usize,
        a3: u64) -> u64 = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_instHashableSynthInstanceCacheKey_hash_spec__0";
    fn call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_meta_insthashablesynthinstancecachekey_hash_spec_1(
        a0: &lean_obj::Obj, a1: usize, a2: usize,
        a3: u64) -> u64 = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_instHashableSynthInstanceCacheKey_hash_spec__1";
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
