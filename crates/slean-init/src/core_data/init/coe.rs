//! Init/Coe.lean (Lean 4, Apache 2.0): the lambda the coercion chain's instances
//! (`instCoeTCOfCoe_1` and the others) are partial applications of (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `instCoeTCOfCoe_1._redArg._lam_0 coe a`: `coe a` (untyped, as compiled lambdas are).
#[lean_obj::lean_export("instCoeTCOfCoe_1._redArg._lam_0")]
pub fn coe_apply_lam(coe: Obj, a: Obj) -> Obj {
    Closure::cast_ref(&coe).apply1(a)
}

lean_obj::import! {
    pap fn p_coe_apply_lam() -> Closure = "l_instCoeTCOfCoe__1___redArg___lam__0" / 2;
}

/// The coercion instances over one more link of the chain (`⟨fun a => inst.coe a⟩`): each is
/// `instCoeTCOfCoe_1._redArg._lam_0` partially applied to the instance it wraps, as compiled.
fn coe_link(inst: Obj) -> Obj {
    p_coe_apply_lam().apply1(inst)
}

/// `instCoeTCOfCoe_1 : [Coe β γ] → CoeTC β γ` (the `Coe` instance's link).
#[lean_obj::lean_export("instCoeTCOfCoe_1", erased = [0, 1], red_arg(x2))]
pub fn inst_coe_tc_of_coe_1(
    inst: lean_types::init::coe::Coe<Obj>,
) -> lean_types::init::coe::CoeTC<Obj, Obj> {
    lean_types::init::coe::CoeTC::from_obj(coe_link(inst.into_obj()))
}

/// `instCoeOTCOfCoeTC : [CoeTC α β] → CoeOTC α β`.
#[lean_obj::lean_export("instCoeOTCOfCoeTC", erased = [0, 1], red_arg(x2))]
pub fn inst_coe_otc_of_coe_tc(
    inst: lean_types::init::coe::CoeTC<Obj, Obj>,
) -> lean_types::init::coe::CoeOTC<Obj, Obj> {
    lean_types::init::coe::CoeOTC::from_obj(coe_link(inst.into_obj()))
}

/// `instCoeHTCOfCoeOTC : [CoeOTC α β] → CoeHTC α β`.
#[lean_obj::lean_export("instCoeHTCOfCoeOTC", erased = [0, 1], red_arg(x2))]
pub fn inst_coe_htc_of_coe_otc(
    inst: lean_types::init::coe::CoeOTC<Obj, Obj>,
) -> lean_types::init::coe::CoeHTC<Obj, Obj> {
    lean_types::init::coe::CoeHTC::from_obj(coe_link(inst.into_obj()))
}

/// `instCoeHTCTOfCoeHTC : [CoeHTC α β] → CoeHTCT α β`.
#[lean_obj::lean_export("instCoeHTCTOfCoeHTC", erased = [0, 1], red_arg(x2))]
pub fn inst_coe_htct_of_coe_htc(
    inst: lean_types::init::coe::CoeHTC<Obj, Obj>,
) -> lean_types::init::coe::CoeHTCT<Obj, Obj> {
    lean_types::init::coe::CoeHTCT::from_obj(coe_link(inst.into_obj()))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("boolToProp", module = "Init.Coe")] pub c_l_booltoprop "boolToProp" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("boolToSort", module = "Init.Coe")] pub c_l_booltosort "boolToSort" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("coeFunNotation", module = "Init.Coe")] pub c_l_coefunnotation "coeFunNotation" = {
        let v162_x_1 = c_l_coenotation_closed_8();
        let v161_x_1 = s("⇑");
        let v162_x_2 = ctor(5, [v161_x_1.clone()], 0).finish();
        let v162_x_3 = c_l_coenotation_closed_3();
        let v163_x_1 = ctor(2, [v162_x_3.clone(), v162_x_2.clone(), v162_x_1.clone()], 0).finish();
        let v163_x_2 = nat(1024);
        let v159_x_1 = s("coeFunNotation");
        let v163_x_3 = f_l_lean_name_mkstr1(v159_x_1.clone());
        ctor(3, [v163_x_3.clone(), v163_x_2.clone(), v163_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("coeNotation", module = "Init.Coe")] pub c_l_coenotation "coeNotation" = {
        let v172_x_1 = c_l_coenotation_closed_8();
        let v169_x_1 = s("↑");
        let v172_x_2 = ctor(5, [v169_x_1.clone()], 0).finish();
        let v172_x_3 = c_l_coenotation_closed_3();
        let v166_x_1 = ctor(2, [v172_x_3.clone(), v172_x_2.clone(), v172_x_1.clone()], 0).finish();
        let v166_x_2 = nat(1024);
        let v165_x_1 = s("coeNotation");
        let v166_x_3 = f_l_lean_name_mkstr1(v165_x_1.clone());
        ctor(3, [v166_x_3.clone(), v166_x_2.clone(), v166_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_coenotation_closed_3 "coeNotation._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_coenotation_closed_8 "coeNotation._closed_8" = {
        let x_1 = nat(1024);
        let v171_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v171_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("coeSortNotation", module = "Init.Coe")] pub c_l_coesortnotation "coeSortNotation" = {
        let v177_x_1 = c_l_coenotation_closed_8();
        let v176_x_1 = s("↥");
        let v177_x_2 = ctor(5, [v176_x_1.clone()], 0).finish();
        let v177_x_3 = c_l_coenotation_closed_3();
        let v178_x_1 = ctor(2, [v177_x_3.clone(), v177_x_2.clone(), v177_x_1.clone()], 0).finish();
        let v178_x_2 = nat(1024);
        let v174_x_1 = s("coeSortNotation");
        let v178_x_3 = f_l_lean_name_mkstr1(v174_x_1.clone());
        ctor(3, [v178_x_3.clone(), v178_x_2.clone(), v178_x_1.clone()], 0).finish()
    } }
}
