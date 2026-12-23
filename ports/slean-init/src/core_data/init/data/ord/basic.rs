//! Init/Data/Ord/Basic.lean (Lean 4, Apache 2.0): `compareOn` and the compiled lambdas of
//! `Ord Bool` and `Ord Nat` (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::data::ord::basic::{Ord, OrdApi};

/// `Ordering`'s constructors' indices: `lt`, `eq`, `gt`.
const LT: u8 = 0;
const EQ: u8 = 1;
const GT: u8 = 2;

/// `compareOn f a b`: `compare (f a) (f b)` through the instance (an `Ord` is its `compare`).
#[lean_obj::lean_export("compareOn", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed, ret_repr = u8)]
pub fn compare_on(ord: Ord<Obj>, f: Obj, a: Obj, b: Obj) -> u8 {
    let f = Closure::cast_ref(&f);
    let (fa, fb) = (f.apply1(a), f.apply1(b));
    Closure::cast_ref(ord.compare())
        .apply2(fa, fb)
        .unbox()
        .unwrap_or(0) as u8
}

/// `instOrdBool`'s `compare a b` (`_lam_0`): `false < true`.
#[lean_obj::lean_export("instOrdBool._lam_0", boxed)]
pub fn inst_ord_bool_lam(a: u8, b: u8) -> u8 {
    match (a != 0, b != 0) {
        (false, true) => LT,
        (true, false) => GT,
        _ => EQ,
    }
}

/// `instOrdNat`'s `compare a b` (`_lam_0`).
#[lean_obj::lean_export("instOrdNat._lam_0", boxed)]
pub fn inst_ord_nat_lam(a: &Obj, b: &Obj) -> u8 {
    let (a, b) = (Nat::cast_ref(a), Nat::cast_ref(b));
    if a < b {
        LT
    } else if a == b {
        EQ
    } else {
        GT
    }
}

/// `compareLex cmp₁ cmp₂ a b`: `cmp₁ a b`, then `cmp₂ a b` on a tie (`Ordering`: `lt` 0, `eq` 1,
/// `gt` 2).
#[lean_obj::lean_export("compareLex", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed, ret_repr = u8)]
pub fn compare_lex(cmp1: Obj, cmp2: Obj, a: Obj, b: Obj) -> u8 {
    let r = Closure::from_obj(cmp1)
        .into_apply2(a.clone(), b.clone())
        .unbox()
        .expect("an Ordering") as u8;
    if r == 1 {
        Closure::from_obj(cmp2)
            .into_apply2(a, b)
            .unbox()
            .expect("an Ordering") as u8
    } else {
        r
    }
}

lean_obj::import! {
    pap fn p_compare_on_boxed() -> Closure = "l_compareOn___boxed" / 6;
    pap fn p_compare_lex_boxed() -> Closure = "l_compareLex___boxed" / 6;
}

/// `lexOrd : Ord (α × β)`: `compareLex (compareOn Prod.fst) (compareOn Prod.snd)`, as the
/// partial applications compiled code builds (an `Ord` is its `compare`).
#[lean_obj::lean_export("lexOrd", erased = [0, 1], red_arg(x2, x3))]
pub fn lex_ord(ord1: Ord<Obj>, ord2: Ord<Obj>) -> Ord<lean_types::Prod<Obj, Obj>> {
    use lean_types::{Prod, ProdApi as _};
    let fst = Closure::from_fn(1, |a| Prod::<Obj, Obj>::cast_ref(&a[0]).fst().clone());
    let snd = Closure::from_fn(1, |a| Prod::<Obj, Obj>::cast_ref(&a[0]).snd().clone());
    let e = || Obj::boxed(0);
    let c1 = p_compare_on_boxed().apply(vec![e(), e(), ord1.into_obj(), fst.into_obj()]);
    let c2 = p_compare_on_boxed().apply(vec![e(), e(), ord2.into_obj(), snd.into_obj()]);
    Ord::from_obj(p_compare_lex_boxed().apply(vec![e(), e(), c1, c2]))
}

/// `Ordering`'s index (`lt` 0, `eq` 1, `gt` 2) of a comparison.
fn ordering_index(o: std::cmp::Ordering) -> u8 {
    match o {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `instOrdChar`'s `compare` (`_lam_0`): the code points compared.
#[lean_obj::lean_export("instOrdChar._lam_0", boxed)]
pub fn inst_ord_char_lam(x: u32, y: u32) -> u8 {
    ordering_index(x.cmp(&y))
}

/// `instOrdInt`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("instOrdInt._lam_0", boxed)]
pub fn inst_ord_int_lam(x: &Obj, y: &Obj) -> u8 {
    ordering_index(lean_obj::Int::cast_ref(x).cmp(lean_obj::Int::cast_ref(y)))
}

/// `Ordering.ctorIdx`, `instOrdOrdering`'s `compareOn` key: the constructor's index as a `Nat`.
#[lean_obj::lean_export("Ordering.ctorIdx", boxed, repr(x0 = u8))]
pub fn ordering_ctor_idx(x: lean_types::init::data::ord::basic::Ordering) -> Obj {
    Nat::small(x as usize).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_compareon_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_compareOn___boxed" / 6;
        pap fn p_l_instordbool_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instOrdBool___lam__0___boxed" / 2;
        pap fn p_l_instordchar_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instOrdChar___lam__0___boxed" / 2;
        pap fn p_l_instordint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instOrdInt___lam__0___boxed" / 2;
        pap fn p_l_instordnat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instOrdNat___lam__0___boxed" / 2;
        pap fn p_l_ordering_ctoridx_boxed_0() -> lean_obj::closure::Closure = "l_Ordering_ctorIdx___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrdBool", module = "Init.Data.Ord.Basic")] pub c_l_instordbool "instOrdBool" = { obj(p_l_instordbool_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrdChar", module = "Init.Data.Ord.Basic")] pub c_l_instordchar "instOrdChar" = { obj(p_l_instordchar_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrdInt", module = "Init.Data.Ord.Basic")] pub c_l_instordint "instOrdInt" = { obj(p_l_instordint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrdNat", module = "Init.Data.Ord.Basic")] pub c_l_instordnat "instOrdNat" = { c_l_instordnat_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_instordnat_closed_0 "instOrdNat._closed_0" = { obj(p_l_instordnat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOrdOrdering", module = "Init.Data.Ord.Basic")] pub c_l_instordordering "instOrdOrdering" = {
        let v485_x_1 = obj(p_l_ordering_ctoridx_boxed_0());
        let v485_x_2 = c_l_instordnat_closed_0();
        obj(p_l_compareon_boxed_4(boxed(0), boxed(0), v485_x_2.clone(), v485_x_1.clone()))
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
