//! Port of Lean v4.38.0-rc2's `src/Init/Data/Nat/Big/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! its computed constants and the `Res` monad they build (`Res α` has the runtime representation
//! of `α`: its `ok` field is erased).

use lean_obj::Obj;
use lean_obj::Value;
use lean_obj::closure::Closure;

/// `Lean.Runtime.maxSmallNat`: `((0 : USize) - 1) >>> 1`.
#[lean_obj::lean_export("Lean.Runtime.maxSmallNat", module = "Init.Data.Nat.BigRuntime")]
pub fn max_small_nat() -> usize {
    usize::MAX >> 1
}

/// `Lean.Runtime.smallIntBound`: `LEAN_MAX_SMALL_INT + 1`.
#[lean_obj::lean_export("Lean.Runtime.smallIntBound", module = "Init.Data.Nat.BigRuntime")]
pub fn small_int_bound() -> u64 {
    if usize::BITS == 64 {
        0x8000_0000
    } else {
        0x4000_0000
    }
}

/// `Lean.Runtime.uintMax`: `0xFFFFFFFF`.
#[lean_obj::lean_export("Lean.Runtime.uintMax", module = "Init.Data.Nat.BigRuntime")]
pub fn uint_max() -> usize {
    0xFFFF_FFFF
}

/// `Lean.Runtime.Big.Res.pure`: `⟨a, True⟩`, which is `a` at run time.
#[lean_obj::lean_export(
    "Lean.Runtime.Big.Res.pure",
    erased = [0],
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn res_pure(a: &Obj) -> Obj {
    a.clone()
}

/// `Lean.Runtime.Big.Res.map`: `⟨f x.get, x.ok⟩`, which is `f x` at run time.
#[lean_obj::lean_export("Lean.Runtime.Big.Res.map", erased = [0, 1], red_arg(x2, x3))]
pub fn res_map(f: Obj, x: Obj) -> Obj {
    Closure::from_obj(f).apply1(x)
}

/// `Lean.Runtime.Big.Res.bind`: `⟨(f x.get).get, x.ok ∧ (f x.get).ok⟩`, which is `f x` at run time.
#[lean_obj::lean_export("Lean.Runtime.Big.Res.bind", erased = [0, 1], red_arg(x2, x3))]
pub fn res_bind(x: Obj, f: Obj) -> Obj {
    Closure::from_obj(f).apply1(x)
}

/// `Lean.Runtime.Big.instMonadRes._lam_0`: the derived `mapConst`, `fun a _ => a`.
#[lean_obj::lean_export("Lean.Runtime.Big.instMonadRes._lam_0", erased = [0, 1], boxed)]
pub fn inst_monad_res_lam_0(a: &Obj, _x: &Obj) -> Obj {
    a.clone()
}

/// `Lean.Runtime.Big.instMonadRes._lam_1`: the derived `seq`, `fun f x => f (x ())`.
#[lean_obj::lean_export("Lean.Runtime.Big.instMonadRes._lam_1", erased = [0, 1])]
pub fn inst_monad_res_lam_1(f: Obj, x: Obj) -> Obj {
    Closure::from_obj(f).apply1(Closure::from_obj(x).apply1(Obj::boxed(0)))
}

/// `Lean.Runtime.Big.instMonadRes._lam_2`: the derived `seqLeft`, `fun a _ => a`.
#[lean_obj::lean_export("Lean.Runtime.Big.instMonadRes._lam_2", erased = [0, 1], boxed)]
pub fn inst_monad_res_lam_2(a: &Obj, _x: &Obj) -> Obj {
    a.clone()
}

/// `Lean.Runtime.Big.instMonadRes._lam_3`: the derived `seqRight`, `fun _ x => x ()`.
#[lean_obj::lean_export("Lean.Runtime.Big.instMonadRes._lam_3", erased = [0, 1], boxed)]
pub fn inst_monad_res_lam_3(_a: &Obj, x: Obj) -> Obj {
    Closure::from_obj(x).apply1(Obj::boxed(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        fn f_lean_byte_array_replicate(a0: &lean_obj::Obj, a1: u8) -> lean_obj::Obj = "lean_byte_array_replicate";
        pap fn p_l_lean_runtime_big_instmonadres_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_instMonadRes___lam__0___boxed" / 4;
        pap fn p_l_lean_runtime_big_instmonadres_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_instMonadRes___lam__1" / 4;
        pap fn p_l_lean_runtime_big_instmonadres_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_instMonadRes___lam__2___boxed" / 4;
        pap fn p_l_lean_runtime_big_instmonadres_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_instMonadRes___lam__3___boxed" / 4;
        pap fn p_l_lean_runtime_big_res_bind_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_Res_bind" / 4;
        pap fn p_l_lean_runtime_big_res_map_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_Res_map" / 4;
        pap fn p_l_lean_runtime_big_res_pure_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Runtime_Big_Res_pure___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.BigNat.empty", module = "Init.Data.Nat.Big.Basic")] pub c_l_lean_runtime_big_bignat_empty "Lean.Runtime.Big.BigNat.empty" = {
        let x_1 = boxed(0);
        let x_2 = 0u8;
        let x_3 = f_lean_byte_array_replicate(&x_1, x_2);
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.BigNat.instInhabited", module = "Init.Data.Nat.Big.Basic")] pub c_l_lean_runtime_big_bignat_instinhabited "Lean.Runtime.Big.BigNat.instInhabited" = {
        let x_1 = boxed(0);
        let x_2 = 0u8;
        let x_3 = f_lean_byte_array_replicate(&x_1, x_2);
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.maxBytes", module = "Init.Data.Nat.Big.Basic")] pub c_l_lean_runtime_big_maxbytes "Lean.Runtime.Big.maxBytes" = {
        // `2 ^ (System.Platform.numBits - 4)`, as the IR decides it: `numBits = 64` or not.
        nat(if usize::BITS == 64 { 1 << 60 } else { 1 << 28 })
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Runtime.Big.instMonadRes", module = "Init.Data.Nat.Big.Basic")] pub c_l_lean_runtime_big_instmonadres "Lean.Runtime.Big.instMonadRes" = {
        let x_1 = obj(p_l_lean_runtime_big_instmonadres_lam_0_boxed_0());
        let x_2 = obj(p_l_lean_runtime_big_instmonadres_lam_1_0());
        let x_3 = obj(p_l_lean_runtime_big_instmonadres_lam_2_boxed_0());
        let x_4 = obj(p_l_lean_runtime_big_instmonadres_lam_3_boxed_0());
        let x_5 = obj(p_l_lean_runtime_big_res_map_0());
        let x_6 = ctor(0, [x_5.clone(), x_1.clone()], 0).finish();
        let x_7 = obj(p_l_lean_runtime_big_res_pure_boxed_0());
        let x_8 = ctor(0, [x_6.clone(), x_7.clone(), x_2.clone(), x_3.clone(), x_4.clone()], 0).finish();
        let x_9 = obj(p_l_lean_runtime_big_res_bind_0());
        let x_10 = ctor(0, [x_8.clone(), x_9.clone()], 0).finish();
        x_10
    } }
}
