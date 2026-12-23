//! Port of Lake's `Lake.Config.Script` (`src/lake/Lake/Config/Script.lean`): running a script.
//!
//! Layout: `Script.mk name fn doc?`; `ScriptM` is `LakeT IO` (the context, then the world).

#![forbid(unsafe_code)]

use lean_obj::{Obj, Value};

/// `Lake.Script.run args self`: `self.fn args` (in `ScriptM`, on the context).
#[lean_obj::lean_export("Lake.Script.run", io, boxed, types(ret = "u32"))]
pub fn script_run(
    args: lean_types::List<lean_obj::LString>,
    script: Obj,
    ctx: &Obj,
) -> Result<lean_types::Boxed<u32>, Obj> {
    let f = script.ctor().expect("a Script").field(1).clone();
    // (what it changes isn't changed twice, should a build that it starts break)
    slean_rt::runs::targets_run();
    let r = lean_obj::closure::Closure::from_obj(f).into_apply(vec![
        args.into_obj(),
        ctx.clone(),
        Obj::boxed(0),
    ]);
    lean_obj::closure::decode_est_out(r).map(lean_types::Boxed::from_obj)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        pap fn p_l_lake_instinhabitedscript_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedScript_default___lam__0___boxed" / 3;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedScript", module = "Lake.Config.Script")] pub c_l_lake_instinhabitedscript "Lake.instInhabitedScript" = { c_l_lake_instinhabitedscript_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedScript.default", module = "Lake.Config.Script")] pub c_l_lake_instinhabitedscript_default "Lake.instInhabitedScript.default" = {
        let v252_x_1 = boxed(0);
        let v252_x_2 = obj(p_l_lake_instinhabitedscript_default_lam_0_boxed_0());
        let v252_x_3 = s("");
        ctor(0, [v252_x_3.clone(), v252_x_2.clone(), v252_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instTypeNameScriptFn", module = "Lake.Config.Script")] pub c_l_lake_insttypenamescriptfn "Lake.instTypeNameScriptFn" = { c_l_lake_insttypenamescriptfn_unsafe_1_closed_2() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instTypeNameScriptFn.unsafe_1", module = "Lake.Config.Script")] pub c_l_lake_insttypenamescriptfn_unsafe_1 "Lake.instTypeNameScriptFn.unsafe_1" = { c_l_lake_insttypenamescriptfn_unsafe_1_closed_2() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_insttypenamescriptfn_unsafe_1_closed_2 "Lake.instTypeNameScriptFn.unsafe_1._closed_2" = {
        let x_1 = s("ScriptFn");
        let x_2 = s("Lake");
        f_l_lean_name_mkstr2(x_2.clone(), x_1.clone())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "script/derived.rs"]
pub mod derived;
