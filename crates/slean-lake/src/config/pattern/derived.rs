//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedPattern`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPattern", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lake_inst_inhabited_pattern() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedPattern.default_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPattern.default_1", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lake_inst_inhabited_pattern_default_1() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedPatternDescr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPatternDescr", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lake_inst_inhabited_pattern_descr() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERNDESCR_DEFAULT__1___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedPatternDescr.default_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPatternDescr.default_1", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lake_inst_inhabited_pattern_descr_default_1() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERNDESCR_DEFAULT__1___CLOSED__0.get().clone();
    x_3
}
}
lean_obj::import! {
    pap fn pap_l_lake_instinhabitedpattern_default_1_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedPattern_default__1___redArg___lam__0___boxed" / 1;
}
lean_types::lean_items! {
/// `Lake.instInhabitedPatternDescr.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPATTERNDESCR_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERNDESCR_DEFAULT__1___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lake.instInhabitedPatternDescr.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPATTERNDESCR_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instInhabitedPattern.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lake.instInhabitedPattern.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instinhabitedpattern_default_1_redarg_lam_0_boxed_0());
    x_1
});
/// `Lake.instInhabitedPattern.default_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPATTERN_DEFAULT__1___REDARG___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
    x_4
});
}
