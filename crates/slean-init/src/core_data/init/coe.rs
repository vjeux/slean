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
