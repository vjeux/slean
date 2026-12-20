//! Std/Http/Data/Body/Any.lean (Lean 4, Apache 2.0): `instance : Http.Body Any`'s compiler-made
//! lambdas, and the public constants compiled programs read, transcribed from its IR by
//! `cargo xtask const-check --emit` (spec 016, spec 035 FR10).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

/// The `k`th field of a `Body.Any` (`recv`, `close`, `isClosed`, `recvSelector`, `tryRecv`,
/// `getKnownSize`, `setKnownSize`).
fn field(any: &Obj, k: usize) -> Obj {
    any.ctor().expect("Body.Any").field(k).clone()
}

/// `IO`'s run of the action `k`th field of `any`, applied to `args` first.
fn run_field(any: Obj, k: usize, mut args: Vec<Obj>) -> Obj {
    args.push(Obj::boxed(0));
    Closure::from_obj(field(&any, k)).apply(args)
}

/// `instance : Http.Body Any`'s `recv := Any.recv` (`_lam_0`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_0", world, boxed)]
pub fn inst_any_lam_0(any: Obj) -> Obj {
    run_field(any, 0, Vec::new())
}

/// `instance : Http.Body Any`'s `close := Any.close` (`_lam_1`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_1", world, boxed)]
pub fn inst_any_lam_1(any: Obj) -> Obj {
    run_field(any, 1, Vec::new())
}

/// `instance : Http.Body Any`'s `isClosed := Any.isClosed` (`_lam_2`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_2", world, boxed)]
pub fn inst_any_lam_2(any: Obj) -> Obj {
    run_field(any, 2, Vec::new())
}

/// `instance : Http.Body Any`'s `recvSelector := Any.recvSelector` (`_lam_3`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_3", boxed)]
pub fn inst_any_lam_3(any: &Obj) -> Obj {
    field(any, 3)
}

/// `instance : Http.Body Any`'s `tryRecv := Any.tryRecv` (`_lam_4`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_4", world, boxed)]
pub fn inst_any_lam_4(any: Obj) -> Obj {
    run_field(any, 4, Vec::new())
}

/// `instance : Http.Body Any`'s `getKnownSize := Any.getKnownSize` (`_lam_5`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_5", world, boxed)]
pub fn inst_any_lam_5(any: Obj) -> Obj {
    run_field(any, 5, Vec::new())
}

/// `instance : Http.Body Any`'s `setKnownSize := Any.setKnownSize` (`_lam_6`).
#[lean_obj::lean_export("Std.Http.Body.instAny._lam_6", world, boxed)]
pub fn inst_any_lam_6(any: Obj, size: Obj) -> Obj {
    run_field(any, 6, vec![size])
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_id_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_id___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__0___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__1___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__2___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__3___boxed" / 1;
        pap fn p_l_std_http_body_instany_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__4___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__5___boxed" / 2;
        pap fn p_l_std_http_body_instany_lam_6_boxed_0() -> lean_obj::closure::Closure = "l_Std_Http_Body_instAny___lam__6___boxed" / 3;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Body.instAny", module = "Std.Http.Data.Body.Any")] pub c_l_std_http_body_instany "Std.Http.Body.instAny" = {
        let x_1 = c_l_std_http_body_instany_closed_7();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_0 "Std.Http.Body.instAny._closed_0" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_1 "Std.Http.Body.instAny._closed_1" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_1_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_2 "Std.Http.Body.instAny._closed_2" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_2_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_3 "Std.Http.Body.instAny._closed_3" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_3_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_4 "Std.Http.Body.instAny._closed_4" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_4_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_5 "Std.Http.Body.instAny._closed_5" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_5_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_6 "Std.Http.Body.instAny._closed_6" = {
        let x_1 = obj(p_l_std_http_body_instany_lam_6_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instany_closed_7 "Std.Http.Body.instAny._closed_7" = {
        let x_1 = c_l_std_http_body_instany_closed_6();
        let x_2 = c_l_std_http_body_instany_closed_5();
        let x_3 = c_l_std_http_body_instany_closed_4();
        let x_4 = c_l_std_http_body_instany_closed_3();
        let x_5 = c_l_std_http_body_instany_closed_2();
        let x_6 = c_l_std_http_body_instany_closed_1();
        let x_7 = c_l_std_http_body_instany_closed_0();
        let x_8 = ctor(0, [x_7.clone(), x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_8
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Http.Body.instCoeAny", module = "Std.Http.Data.Body.Any")] pub c_l_std_http_body_instcoeany "Std.Http.Body.instCoeAny" = {
        let x_1 = c_l_std_http_body_instcoeany_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_http_body_instcoeany_closed_0 "Std.Http.Body.instCoeAny._closed_0" = {
        let x_1 = obj(p_l_id_boxed_1(boxed(0)));
        x_1
    } }
}
