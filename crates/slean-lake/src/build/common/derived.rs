//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lake.SavedTrace.invalid.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.SavedTrace.invalid.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_saved_trace_invalid_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.SavedTrace.ok.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.SavedTrace.ok.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_saved_trace_ok_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.SavedTrace.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.SavedTrace.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_obj::Obj", x4 = "lean_obj::Obj"))] pub fn lake_saved_trace_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.SavedTrace.missing.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.SavedTrace.missing.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_saved_trace_missing_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
}
