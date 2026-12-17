//! Startup code of `Lean.PostprocessTraces.StoredTraces`
//! (src/Lean/PostprocessTraces/StoredTraces.lean, olean/db's): `storedTracesExt`'s `initFn` and its
//! `mkInitial` lambda, each its own exported entry (spec 002 FR26).

// spec 036 FR4: `Lean.PostprocessTraces.StoredTraces` was added in v4.34.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Shared, Value as _};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};

lean_obj::import! {
    /// `pure {}`, `storedTracesExt`'s initial state (`initFn._lam_0`, given `{}`).
    pap fn stored_traces_ext_mk_initial_pap(empty: Obj) -> Closure = "l___private_Lean_PostprocessTraces_StoredTraces_0__Lean_PostprocessTraces_initFn___lam__0_00___x40_Lean_PostprocessTraces_StoredTraces_3838848863____hygCtx___hyg_2____boxed" / 2;
}

/// `private meta initialize storedTracesExt : EnvExtension (NameMap StoredTrace) ←
/// registerEnvExtension (pure {})`: its `initFn`, the defaults spelled out (no `replay?`,
/// `asyncMode := .mainOnly`, `name := decl_name%`, `trackGen := false`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.PostprocessTraces.StoredTraces.0.Lean.PostprocessTraces.initFn._@.Lean.PostprocessTraces.StoredTraces.3838848863._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_stored_traces_ext() -> Result<Obj, IoError> {
    let n = ["_private", "Lean", "PostprocessTraces", "StoredTraces"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let n = Name::num(n, Nat::from_u64(0));
    let n = ["Lean", "PostprocessTraces", "storedTracesExt"]
        .iter()
        .fold(n, |n, s| Name::str(n, LString::new(s)));
    let mk_initial = Shared::new(
        stored_traces_ext_mk_initial_pap(lean_containers::tree_map::raw::empty()).into_obj(),
    )
    .into_inner();
    let _ = &n;

    crate::env::environment::register_env_extension(
        mk_initial,
        lean_types::Option::none(),
        AsyncMode::main_only(),
        Shared::new(n).into_inner(),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `pure {}`: an `IO` action returning its `EST.Out` cell.
#[lean_obj::lean_export(
    "_private.Lean.PostprocessTraces.StoredTraces.0.Lean.PostprocessTraces.initFn._lam_0._@.Lean.PostprocessTraces.StoredTraces.3838848863._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn stored_traces_ext_mk_initial(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PostprocessTraces.postprocessStoredTracesCmd", module = "Lean.PostprocessTraces.StoredTraces")] pub c_l_lean_postprocesstraces_postprocessstoredtracescmd "Lean.PostprocessTraces.postprocessStoredTracesCmd" = {
        let v1559_x_1 = nat(0);
        let v1558_x_1 = s("term");
        let v1559_x_2 = f_l_lean_name_mkstr1(v1558_x_1.clone());
        let v1560_x_1 = ctor(7, [v1559_x_2.clone(), v1559_x_1.clone()], 0).finish();
        let v1566_x_1 = s("ppSpace");
        let v1567_x_1 = f_l_lean_name_mkstr1(v1566_x_1.clone());
        let v1568_x_1 = ctor(0, [v1567_x_1.clone()], 0).finish();
        let v1564_x_1 = c_l_lean_postprocesstraces_storetracesascmd_closed_10();
        let v1563_x_1 = s("#postprocess_traces ");
        let v1564_x_2 = ctor(5, [v1563_x_1.clone()], 0).finish();
        let v1564_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1568_x_2 = ctor(2, [v1564_x_3.clone(), v1564_x_2.clone(), v1564_x_1.clone()], 0).finish();
        let v1568_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1560_x_2 = ctor(2, [v1568_x_3.clone(), v1568_x_2.clone(), v1568_x_1.clone()], 0).finish();
        let v1560_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1561_x_1 = ctor(2, [v1560_x_3.clone(), v1560_x_2.clone(), v1560_x_1.clone()], 0).finish();
        let v1561_x_2 = nat(1022);
        let v1557_x_1 = s("postprocessStoredTracesCmd");
        let v1557_x_2 = c_l_lean_postprocesstraces_storetracesascmd_closed_1();
        let v1557_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_0();
        let v1561_x_3 = f_l_lean_name_mkstr3(v1557_x_3.clone(), v1557_x_2.clone(), v1557_x_1.clone());
        ctor(3, [v1561_x_3.clone(), v1561_x_2.clone(), v1561_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PostprocessTraces.storeTracesAsCmd", module = "Lean.PostprocessTraces.StoredTraces")] pub c_l_lean_postprocesstraces_storetracesascmd "Lean.PostprocessTraces.storeTracesAsCmd" = {
        let v1604_x_1 = nat(0);
        let v1603_x_1 = s("command");
        let v1604_x_2 = f_l_lean_name_mkstr1(v1603_x_1.clone());
        let v1605_x_1 = ctor(7, [v1604_x_2.clone(), v1604_x_1.clone()], 0).finish();
        let v1598_x_1 = s("ppLine");
        let v1599_x_1 = f_l_lean_name_mkstr1(v1598_x_1.clone());
        let v1600_x_1 = ctor(0, [v1599_x_1.clone()], 0).finish();
        let v1595_x_1 = s(" in");
        let v1596_x_1 = ctor(5, [v1595_x_1.clone()], 0).finish();
        let v1593_x_1 = c_l_lean_postprocesstraces_storetracesascmd_closed_10();
        let v1610_x_1 = s("store_traces_as ");
        let v1593_x_2 = ctor(5, [v1610_x_1.clone()], 0).finish();
        let v1593_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1596_x_2 = ctor(2, [v1593_x_3.clone(), v1593_x_2.clone(), v1593_x_1.clone()], 0).finish();
        let v1596_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1600_x_2 = ctor(2, [v1596_x_3.clone(), v1596_x_2.clone(), v1596_x_1.clone()], 0).finish();
        let v1600_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1605_x_2 = ctor(2, [v1600_x_3.clone(), v1600_x_2.clone(), v1600_x_1.clone()], 0).finish();
        let v1605_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_5();
        let v1606_x_1 = ctor(2, [v1605_x_3.clone(), v1605_x_2.clone(), v1605_x_1.clone()], 0).finish();
        let v1606_x_2 = nat(1022);
        let v1607_x_1 = s("storeTracesAsCmd");
        let v1607_x_2 = c_l_lean_postprocesstraces_storetracesascmd_closed_1();
        let v1607_x_3 = c_l_lean_postprocesstraces_storetracesascmd_closed_0();
        let v1606_x_3 = f_l_lean_name_mkstr3(v1607_x_3.clone(), v1607_x_2.clone(), v1607_x_1.clone());
        ctor(3, [v1606_x_3.clone(), v1606_x_2.clone(), v1606_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_postprocesstraces_storetracesascmd_closed_0 "Lean.PostprocessTraces.storeTracesAsCmd._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_postprocesstraces_storetracesascmd_closed_1 "Lean.PostprocessTraces.storeTracesAsCmd._closed_1" = { s("PostprocessTraces") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_postprocesstraces_storetracesascmd_closed_10 "Lean.PostprocessTraces.storeTracesAsCmd._closed_10" = {
        let v1612_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1612_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_postprocesstraces_storetracesascmd_closed_5 "Lean.PostprocessTraces.storeTracesAsCmd._closed_5" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
