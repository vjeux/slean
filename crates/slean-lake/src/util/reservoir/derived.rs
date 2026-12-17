//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lake.ReservoirResp.error.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ReservoirResp.error.elim", erased = [0, 1, 3], red_arg(x2, x4), types(x2 = "lean_obj::Obj", x4 = "lean_obj::Obj"))] pub fn lake_reservoir_resp_error_elim<A3, A5>(x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => (0), 1 => (0, 1), _ => unreachable
}
lean_types::lean_elim! {
    /// `Lake.ReservoirResp.data.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ReservoirResp.data.elim", erased = [0, 1, 3], red_arg(x2, x4), types(x2 = "lean_obj::Obj", x4 = "lean_obj::Obj"))] pub fn lake_reservoir_resp_data_elim<A3, A5>(x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    0 => (0), 1 => (0, 1), _ => unreachable
}
lean_types::lean_elim! {
    /// `Lake.ReservoirResp.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ReservoirResp.ctorElim", erased = [0, 1, 4], boxed, red_arg(x3, x5), types(x2 = "&lean_obj::Nat", x3 = "lean_obj::Obj", x5 = "lean_obj::Obj"))] pub fn lake_reservoir_resp_ctor_elim<A3, A4, A6>(_x_3: &A3, x_4: A4, x_6: A6);
    case x_4 owned, k x_6 owned;
    0 => (0), 1 => (0, 1), _ => unreachable
}
}
