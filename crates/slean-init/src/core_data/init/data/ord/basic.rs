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
pub fn compare_on(ord: Ord<Obj>, f: Obj, a: Obj, b: Obj) -> u8 {
    let f = Closure::cast_ref(&f);
    let (fa, fb) = (f.apply1(a), f.apply1(b));
    Closure::cast_ref(ord.compare())
        .apply2(fa, fb)
        .unbox()
        .unwrap_or(0) as u8
}

/// `instOrdBool`'s `compare a b` (`_lam_0`): `false < true`.
pub fn inst_ord_bool_lam(a: u8, b: u8) -> u8 {
    match (a != 0, b != 0) {
        (false, true) => LT,
        (true, false) => GT,
        _ => EQ,
    }
}

/// `instOrdNat`'s `compare a b` (`_lam_0`).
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
