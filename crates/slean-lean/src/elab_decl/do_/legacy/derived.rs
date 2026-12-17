//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Term.Do.instInhabitedAlt`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Term.Do.instInhabitedAlt", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_elab_term_do_inst_inhabited_alt<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_LEAN_ELAB_TERM_DO_INSTINHABITEDALT_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_1.clone()],
        0).finish(); i1_4 };
    x_3
}
/// `Lean.Elab.Term.Do.instInhabitedAlt.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Term.Do.instInhabitedAlt.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_elab_term_do_inst_inhabited_alt_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_LEAN_ELAB_TERM_DO_INSTINHABITEDALT_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_1.clone()],
        0).finish(); i1_4 };
    x_3
}
/// `Lean.Elab.Term.Do.instInhabitedAltExpr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Term.Do.instInhabitedAltExpr", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_elab_term_do_inst_inhabited_alt_expr<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_4: lean_obj::Obj = K_L_LEAN_ELAB_TERM_DO_INSTINHABITEDALT_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_4.clone(),
        i1_1.clone()], 0).finish(); i1_5 };
    x_3
}
/// `Lean.Elab.Term.Do.instInhabitedAltExpr.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Term.Do.instInhabitedAltExpr.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_elab_term_do_inst_inhabited_alt_expr_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_4: lean_obj::Obj = K_L_LEAN_ELAB_TERM_DO_INSTINHABITEDALT_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_4.clone(),
        i1_1.clone()], 0).finish(); i1_5 };
    x_3
}
}
lean_types::lean_items! {
/// `Lean.Elab.Term.Do.instInhabitedAlt.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_TERM_DO_INSTINHABITEDALT_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
}
