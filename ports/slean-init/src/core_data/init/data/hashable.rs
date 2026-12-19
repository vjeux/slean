//! Init/Data/Hashable.lean (Lean 4, Apache 2.0): the compiled lambda of `Hashable (α × β)`
//! (spec 002 FR29), untyped as compiled lambdas are.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};

/// `instHashableProd`'s `hash (a, b)` (`_redArg._lam_0`): `mixHash (hash a) (hash b)`.
#[lean_obj::lean_export("instHashableProd._redArg._lam_0", boxed)]
pub fn inst_hashable_prod_lam(h1: Obj, h2: Obj, p: Obj) -> u64 {
    let p = Prod::<Obj, Obj>::from_obj(p);
    let a = Boxed::<u64>::from_obj(Closure::cast_ref(&h1).apply1(p.fst().clone())).get();
    let b = Boxed::<u64>::from_obj(Closure::cast_ref(&h2).apply1(p.snd().clone())).get();
    slean_base::hash::mix_hash(a, b)
}

/// `instHashableBool`'s `hash` (`_lam_0`): `true` hashes to 11, `false` to 13.
#[lean_obj::lean_export("instHashableBool._lam_0", boxed)]
pub fn inst_hashable_bool_lam(b: u8) -> u64 {
    if b == 0 { 13 } else { 11 }
}

/// `UInt64.ofNat n`: `n` modulo `2^64` (its lowest limb when big).
fn uint64_of_nat(n: &lean_obj::Nat) -> u64 {
    n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
}

/// `instHashableInt`'s `hash` (`_lam_0`): `UInt64.ofNat (2 * n)` for `Int.ofNat n`,
/// `UInt64.ofNat (2 * n + 1)` for `Int.negSucc n`.
#[lean_obj::lean_export("instHashableInt._lam_0", boxed)]
pub fn inst_hashable_int_lam(i: &Obj) -> u64 {
    use lean_obj::{Int, Nat};
    let i = Int::cast_ref(i);
    let two = Nat::small(2);
    if *i < Int::from_i64(0) {
        // `negSucc n` is `-(n + 1)`: `n = natAbs i - 1`.
        let n = i.nat_abs().sub(&Nat::small(1));
        uint64_of_nat(&two.mul(&n).add(&Nat::small(1)))
    } else {
        uint64_of_nat(&two.mul(&i.nat_abs()))
    }
}

/// `instHashablePEmpty`'s `hash` (`_lam_0`): `nomatch x`, never called (`PEmpty` has no value).
#[lean_obj::lean_export("instHashablePEmpty._lam_0", boxed)]
pub fn inst_hashable_pempty_lam(_x: u8) -> u64 {
    unreachable!("instHashablePEmpty: PEmpty has no value")
}

/// `instHashablePUnit`'s `hash` (`_lam_0`): 11.
#[lean_obj::lean_export("instHashablePUnit._lam_0", boxed)]
pub fn inst_hashable_punit_lam(_u: Obj) -> u64 {
    11
}

/// `instHashableUInt64`'s `hash` (`_lam_0`): the number itself (`UInt64.toUInt64`).
#[lean_obj::lean_export("instHashableUInt64._lam_0", boxed)]
pub fn inst_hashable_uint64_lam(n: u64) -> u64 {
    n
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insthashablebool_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashableBool___lam__0___boxed" / 1;
        pap fn p_l_insthashableint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashableInt___lam__0___boxed" / 1;
        pap fn p_l_insthashablepempty_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashablePEmpty___lam__0___boxed" / 1;
        pap fn p_l_insthashablepunit_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashablePUnit___lam__0___boxed" / 1;
        pap fn p_l_insthashableuint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instHashableUInt64___lam__0___boxed" / 1;
        pap fn p_l_uint16_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_toUInt64___boxed" / 1;
        pap fn p_l_uint32_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_toUInt64___boxed" / 1;
        pap fn p_l_uint64_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_ofNat___boxed" / 1;
        pap fn p_l_uint8_touint64_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_toUInt64___boxed" / 1;
        pap fn p_l_usize_touint64_boxed_0() -> lean_obj::closure::Closure = "l_USize_toUInt64___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableBool", module = "Init.Data.Hashable")] pub c_l_insthashablebool "instHashableBool" = { obj(p_l_insthashablebool_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableChar", module = "Init.Data.Hashable")] pub c_l_insthashablechar "instHashableChar" = { c_l_insthashableuint32_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableInt", module = "Init.Data.Hashable")] pub c_l_insthashableint "instHashableInt" = { obj(p_l_insthashableint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableNat", module = "Init.Data.Hashable")] pub c_l_insthashablenat "instHashableNat" = { obj(p_l_uint64_ofnat_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashablePEmpty", module = "Init.Data.Hashable")] pub c_l_insthashablepempty "instHashablePEmpty" = { obj(p_l_insthashablepempty_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashablePUnit", module = "Init.Data.Hashable")] pub c_l_insthashablepunit "instHashablePUnit" = { obj(p_l_insthashablepunit_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableUInt16", module = "Init.Data.Hashable")] pub c_l_insthashableuint16 "instHashableUInt16" = { obj(p_l_uint16_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableUInt32", module = "Init.Data.Hashable")] pub c_l_insthashableuint32 "instHashableUInt32" = { c_l_insthashableuint32_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_insthashableuint32_closed_0 "instHashableUInt32._closed_0" = { obj(p_l_uint32_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableUInt64", module = "Init.Data.Hashable")] pub c_l_insthashableuint64 "instHashableUInt64" = { obj(p_l_insthashableuint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableUInt8", module = "Init.Data.Hashable")] pub c_l_insthashableuint8 "instHashableUInt8" = { obj(p_l_uint8_touint64_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instHashableUSize", module = "Init.Data.Hashable")] pub c_l_insthashableusize "instHashableUSize" = { obj(p_l_usize_touint64_boxed_0()) } }
}
