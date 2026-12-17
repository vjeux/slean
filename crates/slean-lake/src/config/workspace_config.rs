//! Port of Lake's `Lake.Config.WorkspaceConfig` (`src/lake/Lake/Config/WorkspaceConfig.lean`,
//! Copyright Mac Malone, Apache 2.0): the closures of `packagesDir._proj`, the `ConfigProj` the
//! `configuration` command makes for its one field (Lake/Config/Meta.lean). A `WorkspaceConfig`
//! has that one field, so it is represented as its `packagesDir`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `get cfg := cfg.packagesDir` (`packagesDir._proj._lam_0`).
#[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir._proj._lam_0", boxed)]
pub fn packages_dir_get(cfg: &Obj) -> Obj {
    cfg.clone()
}

/// `set val cfg := {cfg with packagesDir := val}` (`packagesDir._proj._lam_1`).
#[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir._proj._lam_1", boxed)]
pub fn packages_dir_set(val: &Obj, _cfg: &Obj) -> Obj {
    val.clone()
}

/// `modify f cfg := {cfg with packagesDir := f cfg.packagesDir}` (`packagesDir._proj._lam_2`).
#[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir._proj._lam_2")]
pub fn packages_dir_modify(f: Obj, cfg: Obj) -> Obj {
    Closure::from_obj(f).apply1(cfg)
}

/// `mkDefault := fun {..} => defaultPackagesDir` (`packagesDir._proj._lam_3`).
#[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir._proj._lam_3", boxed)]
pub fn packages_dir_default(_cfg: &Obj) -> Obj {
    crate::config::defaults::default_packages_dir().into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: usize, a7: usize, a8: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold";
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lake_workspaceconfig_instconfiginfo_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_instConfigInfo___lam__0" / 2;
        pap fn p_l_lake_workspaceconfig_packagesdir_proj_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_packagesDir___proj___lam__0___boxed" / 1;
        pap fn p_l_lake_workspaceconfig_packagesdir_proj_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_packagesDir___proj___lam__1___boxed" / 2;
        pap fn p_l_lake_workspaceconfig_packagesdir_proj_lam_2_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_packagesDir___proj___lam__2" / 2;
        pap fn p_l_lake_workspaceconfig_packagesdir_proj_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lake_WorkspaceConfig_packagesDir___proj___lam__3___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_LAKE_DEFAULTPACKAGESDIR: lean_obj::Obj = "l_Lake_defaultPackagesDir";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig._fields", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_fields "Lake.WorkspaceConfig._fields" = {
        let v384_x_1 = 0u8;
        let v384_x_2 = 1u8;
        let v383_x_1 = s("packagesDir");
        let v384_x_3 = f_l_lean_name_mkstr1(v383_x_1.clone());
        let v385_x_1 = ctor(0, [v384_x_3.clone(), v384_x_3.clone()], 2).u8(0, v384_x_2).u8(1, v384_x_1).finish();
        let _x_1 = nat(0);
        let v385_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v385_x_2.clone()).push(v385_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.instConfigFields", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_instconfigfields "Lake.WorkspaceConfig.instConfigFields" = { c_l_lake_workspaceconfig_fields() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.instConfigInfo", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_instconfiginfo "Lake.WorkspaceConfig.instConfigInfo" = {
        let x_1 = c_l_lake_workspaceconfig_instconfiginfo_closed_11();
        match x_1 {
        0 => {
        c_l_lake_workspaceconfig_instconfiginfo_closed_12()
        }
        1 => {
        c_l_lake_workspaceconfig_instconfiginfo_closed_16()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_workspaceconfig_instconfiginfo_closed_0 "Lake.WorkspaceConfig.instConfigInfo._closed_0" = {
        let x_1 = c_l_lake_workspaceconfig_fields();
        nat(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(&x_1).len() as u64)
    } }
    /// `Lake.WorkspaceConfig.instConfigInfo._closed_11`
    pub(crate) fn c_l_lake_workspaceconfig_instconfiginfo_closed_11() -> u8 {
        let x_1 = c_l_lake_workspaceconfig_instconfiginfo_closed_0();
        let x_2 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        (<lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2)
            < <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_1)) as u8
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_workspaceconfig_instconfiginfo_closed_12 "Lake.WorkspaceConfig.instConfigInfo._closed_12" = {
        let x_1 = nat(0);
        let x_2 = boxed(1);
        let x_3 = c_l_lake_workspaceconfig_fields();
        ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_workspaceconfig_instconfiginfo_closed_16 "Lake.WorkspaceConfig.instConfigInfo._closed_16" = {
        let x_1 = nat(0);
        let v390_x_1 = boxed(1);
        let v389_x_1 = c_l_lake_workspaceconfig_instconfiginfo_closed_0();
        let v390_x_2 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v389_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) as usize };
        let v390_x_3 = 0usize;
        let v390_x_4 = c_l_lake_workspaceconfig_fields();
        let v390_x_5 = obj(p_l_lake_workspaceconfig_instconfiginfo_lam_0_0());
        let v387_x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v398_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v398_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v398_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v398_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v397_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v397_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v398_x_5 = ctor(0, [v397_x_2.clone(), v397_x_1.clone()], 0).finish();
        let v387_x_2 = ctor(0, [v398_x_5.clone(), v398_x_4.clone(), v398_x_3.clone(), v398_x_2.clone(), v398_x_1.clone()], 0).finish();
        let v390_x_6 = ctor(0, [v387_x_2.clone(), v387_x_1.clone()], 0).finish();
        let x_2 = f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(boxed(0), boxed(0), boxed(0), v390_x_6.clone(), v390_x_5.clone(), v390_x_4.clone(), v390_x_3, v390_x_2, v390_x_1.clone());
        let x_3 = c_l_lake_workspaceconfig_fields();
        ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.instEmptyCollection", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_instemptycollection "Lake.WorkspaceConfig.instEmptyCollection" = { G_L_LAKE_DEFAULTPACKAGESDIR.get().clone() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir.instConfigField", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_packagesdir_instconfigfield "Lake.WorkspaceConfig.packagesDir.instConfigField" = { c_l_lake_workspaceconfig_packagesdir_proj() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.WorkspaceConfig.packagesDir._proj", module = "Lake.Config.WorkspaceConfig")] pub c_l_lake_workspaceconfig_packagesdir_proj "Lake.WorkspaceConfig.packagesDir._proj" = {
        let v405_x_1 = obj(p_l_lake_workspaceconfig_packagesdir_proj_lam_3_boxed_0());
        let v405_x_2 = obj(p_l_lake_workspaceconfig_packagesdir_proj_lam_2_0());
        let v405_x_3 = obj(p_l_lake_workspaceconfig_packagesdir_proj_lam_1_boxed_0());
        let v405_x_4 = obj(p_l_lake_workspaceconfig_packagesdir_proj_lam_0_boxed_0());
        ctor(0, [v405_x_4.clone(), v405_x_3.clone(), v405_x_2.clone(), v405_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "workspace_config/derived.rs"]
pub mod derived;
