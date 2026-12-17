//! Port of Lake's `Lake.Config.InputFileConfig` (`src/lake/Lake/Config/InputFileConfig.lean`):
//! what `configuration` generates for the input file and input directory target configurations
//! that the generated TOML decoders and encoders read by symbol: each field's `ConfigProj` and
//! `instConfigField`, and the empty configurations. The fields' closures are the compiled lambdas,
//! translated from their IR (spec 016 FR53). Lake code is not under a heartbeat budget.
//!
//! An `InputFileConfig` holds `path` (object 0) and `text` (byte 0); an `InputDirConfig` holds
//! `path` (object 0), `filter` (object 1) and `text` (byte 0).

#![forbid(unsafe_code)]

use crate::config::lean_config::config_proj_fn;
use lean_obj::{LString, Obj, Value};
use lean_types::init::core::EmptyCollection;
use lean_types::init::prelude::Name;

lean_obj::import! {
    /// `Lean.Name.toString n escape`
    fn name_to_string(n: Name, escape: u8) -> LString = "l_Lean_Name_toString";
    pap fn dir_path_get() -> lean_obj::closure::Closure = "l_Lake_InputDirConfig_path___proj___lam__0___boxed" / 1;
    pap fn dir_path_set() -> lean_obj::closure::Closure = "l_Lake_InputDirConfig_path___proj___lam__1" / 2;
    pap fn dir_path_modify() -> lean_obj::closure::Closure = "l_Lake_InputDirConfig_path___proj___lam__2" / 2;
    pap fn dir_path_default(name: Obj) -> lean_obj::closure::Closure = "l_Lake_InputDirConfig_path___proj___lam__3___boxed" / 2;
    pap fn file_path_get() -> lean_obj::closure::Closure = "l_Lake_InputFileConfig_path___proj___lam__0___boxed" / 1;
    pap fn file_path_set() -> lean_obj::closure::Closure = "l_Lake_InputFileConfig_path___proj___lam__1" / 2;
    pap fn file_path_modify() -> lean_obj::closure::Closure = "l_Lake_InputFileConfig_path___proj___lam__2" / 2;
    pap fn file_path_default(name: Obj) -> lean_obj::closure::Closure = "l_Lake_InputFileConfig_path___proj___lam__3___boxed" / 2;
    /// `filter`'s default (`Pattern.star`: every path), a closed term.
    fn dir_filter_default_value(cfg: &Obj) -> Obj = "l_Lake_InputDirConfig_filter___proj___redArg___lam__3";
}

config_proj_fn! {
    /// `Lake.InputDirConfig.filter._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.InputDirConfig.filter._proj._redArg", world, boxed)] dir_filter_proj_red_arg: dir_filter_get = "l_Lake_InputDirConfig_filter___proj___redArg___lam__0___boxed", dir_filter_set = "l_Lake_InputDirConfig_filter___proj___redArg___lam__1", dir_filter_modify = "l_Lake_InputDirConfig_filter___proj___redArg___lam__2", dir_filter_default = "l_Lake_InputDirConfig_filter___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.InputDirConfig.text._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.InputDirConfig.text._proj._redArg", world, boxed)] dir_text_proj_red_arg: dir_text_get = "l_Lake_InputDirConfig_text___proj___redArg___lam__0___boxed", dir_text_set = "l_Lake_InputDirConfig_text___proj___redArg___lam__1___boxed", dir_text_modify = "l_Lake_InputDirConfig_text___proj___redArg___lam__2", dir_text_default = "l_Lake_InputDirConfig_text___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.InputFileConfig.text._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.InputFileConfig.text._proj._redArg", world, boxed)] file_text_proj_red_arg: file_text_get = "l_Lake_InputFileConfig_text___proj___redArg___lam__0___boxed", file_text_set = "l_Lake_InputFileConfig_text___proj___redArg___lam__1___boxed", file_text_modify = "l_Lake_InputFileConfig_text___proj___redArg___lam__2", file_text_default = "l_Lake_InputFileConfig_text___proj___redArg___lam__3___boxed";
}

/// `Lake.InputDirConfig.path._proj name`: its default (`name.toString (escape := false)`)
/// closes over the target's name.
#[lean_obj::lean_export("Lake.InputDirConfig.path._proj")]
pub fn dir_path_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        dir_path_get().into_obj(),
        dir_path_set().into_obj(),
        dir_path_modify().into_obj(),
        dir_path_default(name.into_obj()).into_obj(),
    )
}

/// `Lake.InputFileConfig.path._proj name`: its default (`name.toString (escape := false)`)
/// closes over the target's name.
#[lean_obj::lean_export("Lake.InputFileConfig.path._proj")]
pub fn file_path_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        file_path_get().into_obj(),
        file_path_set().into_obj(),
        file_path_modify().into_obj(),
        file_path_default(name.into_obj()).into_obj(),
    )
}

/// `Lake.InputDirConfig.filter.instConfigField name`: [`dir_filter_proj_red_arg`].
#[lean_obj::lean_export(
    "Lake.InputDirConfig.filter.instConfigField",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn dir_filter_inst_config_field(_name: &Name) -> Obj {
    dir_filter_proj_red_arg()
}

/// `Lake.InputDirConfig.text.instConfigField name`: [`dir_text_proj_red_arg`].
#[lean_obj::lean_export(
    "Lake.InputDirConfig.text.instConfigField",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn dir_text_inst_config_field(_name: &Name) -> Obj {
    dir_text_proj_red_arg()
}

/// `Lake.InputDirConfig.path.instConfigField name`: [`dir_path_proj`].
#[lean_obj::lean_export("Lake.InputDirConfig.path.instConfigField")]
pub fn dir_path_inst_config_field(name: Name) -> Obj {
    dir_path_proj(name)
}

/// `Lake.InputFileConfig.text.instConfigField name`: [`file_text_proj_red_arg`].
#[lean_obj::lean_export(
    "Lake.InputFileConfig.text.instConfigField",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn file_text_inst_config_field(_name: &Name) -> Obj {
    file_text_proj_red_arg()
}

/// `Lake.InputFileConfig.path.instConfigField name`: [`file_path_proj`].
#[lean_obj::lean_export("Lake.InputFileConfig.path.instConfigField")]
pub fn file_path_inst_config_field(name: Name) -> Obj {
    file_path_proj(name)
}

/// `Lake.InputDirConfig.instEmptyCollection name` (`{}`): `path` the name's string,
/// `filter` its default (`Pattern.star`), `text := false`.
#[lean_obj::lean_export("Lake.InputDirConfig.instEmptyCollection")]
pub fn dir_inst_empty_collection(name: Name) -> EmptyCollection<Obj> {
    let path = name_to_string(name, 0).into_obj();
    let filter = dir_filter_default_value(&Obj::boxed(0));
    EmptyCollection::from_obj(Obj::new_ctor(0, [path, filter], 1).u8(0, 0).finish())
}

/// `Lake.InputFileConfig.instEmptyCollection name` (`{}`): `path` the name's string,
/// `text := false`.
#[lean_obj::lean_export("Lake.InputFileConfig.instEmptyCollection")]
pub fn file_inst_empty_collection(name: Name) -> EmptyCollection<Obj> {
    let path = name_to_string(name, 0).into_obj();
    EmptyCollection::from_obj(Obj::new_ctor(0, [path], 1).u8(0, 0).finish())
}

/// The input file and directory configurations' field closures (`_proj` / `_proj._redArg`'s
/// `_lam_0` get, `_lam_1` set, `_lam_2` modify, `_lam_3` default), exported for the paps above (an
/// image's closure finds its function by symbol): `InputFileConfig` holds `path` (object 0) and
/// `text` (byte 0), `InputDirConfig` `path` (object 0), `filter` (object 1) and `text` (byte 0).
pub mod input_config_lams {
    use crate::config::lean_config::{obj_field_lams, u8_field_lams};
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::Name;

    obj_field_lams!("InputDirConfig.path": #[lean_obj::lean_export("Lake.InputDirConfig.path._proj._lam_0", boxed)] dir_path_get, #[lean_obj::lean_export("Lake.InputDirConfig.path._proj._lam_1")] dir_path_set, #[lean_obj::lean_export("Lake.InputDirConfig.path._proj._lam_2")] dir_path_modify = 0);
    obj_field_lams!("InputDirConfig.filter": #[lean_obj::lean_export("Lake.InputDirConfig.filter._proj._redArg._lam_0", boxed)] dir_filter_get, #[lean_obj::lean_export("Lake.InputDirConfig.filter._proj._redArg._lam_1")] dir_filter_set, #[lean_obj::lean_export("Lake.InputDirConfig.filter._proj._redArg._lam_2")] dir_filter_modify = 1);
    u8_field_lams!("InputDirConfig.text": #[lean_obj::lean_export("Lake.InputDirConfig.text._proj._redArg._lam_0", boxed)] dir_text_get, #[lean_obj::lean_export("Lake.InputDirConfig.text._proj._redArg._lam_1", boxed)] dir_text_set, #[lean_obj::lean_export("Lake.InputDirConfig.text._proj._redArg._lam_2")] dir_text_modify = 0);
    obj_field_lams!("InputFileConfig.path": #[lean_obj::lean_export("Lake.InputFileConfig.path._proj._lam_0", boxed)] file_path_get, #[lean_obj::lean_export("Lake.InputFileConfig.path._proj._lam_1")] file_path_set, #[lean_obj::lean_export("Lake.InputFileConfig.path._proj._lam_2")] file_path_modify = 0);
    u8_field_lams!("InputFileConfig.text": #[lean_obj::lean_export("Lake.InputFileConfig.text._proj._redArg._lam_0", boxed)] file_text_get, #[lean_obj::lean_export("Lake.InputFileConfig.text._proj._redArg._lam_1", boxed)] file_text_set, #[lean_obj::lean_export("Lake.InputFileConfig.text._proj._redArg._lam_2")] file_text_modify = 0);

    /// `path`'s default, both configurations' (`name.toString (escape := false)`, over the
    /// target's name).
    #[lean_obj::lean_export("Lake.InputFileConfig.path._proj._lam_3", boxed)]
    #[lean_obj::lean_export("Lake.InputDirConfig.path._proj._lam_3", boxed)]
    pub fn path_default(name: Obj, _cfg: &Obj) -> Obj {
        let name = Name::from_obj(name);
        slean_init::core_data::init::data::to_string::name::name_to_string(name, false).into_obj()
    }

    /// `InputDirConfig.filter`'s default (`Pattern.star`: every path).
    #[lean_obj::lean_export("Lake.InputDirConfig.filter._proj._redArg._lam_3", boxed)]
    pub fn dir_filter_default(_cfg: &Obj) -> Obj {
        crate::config::pattern::pattern_star_red_arg()
    }

    /// `text`'s default, both configurations' (`false`).
    #[lean_obj::lean_export("Lake.InputFileConfig.text._proj._redArg._lam_3", boxed)]
    #[lean_obj::lean_export("Lake.InputDirConfig.text._proj._redArg._lam_3", boxed)]
    pub fn text_default(_cfg: &Obj) -> u8 {
        0
    }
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
        pap fn p_l_lake_inputfileconfig_instconfiginfo_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_InputFileConfig_instConfigInfo___lam__0" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.InputDirConfig._fields", module = "Lake.Config.InputFileConfig")] pub c_l_lake_inputdirconfig_fields "Lake.InputDirConfig._fields" = {
        let v181_x_1 = 0u8;
        let v181_x_2 = 1u8;
        let v180_x_1 = s("filter");
        let v181_x_3 = f_l_lean_name_mkstr1(v180_x_1.clone());
        let v182_x_1 = ctor(0, [v181_x_3.clone(), v181_x_3.clone()], 2).u8(0, v181_x_2).u8(1, v181_x_1).finish();
        let v182_x_2 = c_l_lake_inputfileconfig_fields_closed_8();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v182_x_2.clone()).push(v182_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.InputDirConfig.instConfigInfo", module = "Lake.Config.InputFileConfig")] pub c_l_lake_inputdirconfig_instconfiginfo "Lake.InputDirConfig.instConfigInfo" = {
        let x_1 = c_l_lake_inputdirconfig_fields();
        let x_5 = boxed(1);
        let x_6 = c_l_lake_inputdirconfig_instconfiginfo_closed_1();
        match x_6 {
        0 => {
        let x_2 = x_5.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        1 => {
        let x_7 = c_l_lake_inputdirconfig_instconfiginfo_closed_3();
        let x_2 = x_7.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputdirconfig_instconfiginfo_closed_0 "Lake.InputDirConfig.instConfigInfo._closed_0" = {
        let x_1 = c_l_lake_inputdirconfig_fields();
        nat(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(&x_1).len() as u64)
    } }
    /// `Lake.InputDirConfig.instConfigInfo._closed_1`
    pub(crate) fn c_l_lake_inputdirconfig_instconfiginfo_closed_1() -> u8 {
        let x_1 = c_l_lake_inputdirconfig_instconfiginfo_closed_0();
        let x_2 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        (<lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2)
            < <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_1)) as u8
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputdirconfig_instconfiginfo_closed_3 "Lake.InputDirConfig.instConfigInfo._closed_3" = {
        let x_1 = boxed(1);
        let v183_x_1 = c_l_lake_inputdirconfig_instconfiginfo_closed_0();
        let x_2 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v183_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) as usize };
        let x_3 = 0usize;
        let x_4 = c_l_lake_inputdirconfig_fields();
        let x_5 = c_l_lake_inputfileconfig_instconfiginfo_closed_12();
        let x_6 = c_l_lake_inputfileconfig_instconfiginfo_closed_10();
        f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(boxed(0), boxed(0), boxed(0), x_6.clone(), x_5.clone(), x_4.clone(), x_3, x_2, x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.InputFileConfig._fields", module = "Lake.Config.InputFileConfig")] pub c_l_lake_inputfileconfig_fields "Lake.InputFileConfig._fields" = { c_l_lake_inputfileconfig_fields_closed_8() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputfileconfig_fields_closed_8 "Lake.InputFileConfig._fields._closed_8" = {
        let v191_x_1 = 0u8;
        let v191_x_2 = 1u8;
        let v190_x_1 = s("text");
        let v191_x_3 = f_l_lean_name_mkstr1(v190_x_1.clone());
        let x_1 = ctor(0, [v191_x_3.clone(), v191_x_3.clone()], 2).u8(0, v191_x_2).u8(1, v191_x_1).finish();
        let v187_x_1 = 0u8;
        let v187_x_2 = 1u8;
        let v186_x_1 = s("path");
        let v187_x_3 = f_l_lean_name_mkstr1(v186_x_1.clone());
        let v188_x_1 = ctor(0, [v187_x_3.clone(), v187_x_3.clone()], 2).u8(0, v187_x_2).u8(1, v187_x_1).finish();
        let _x_1 = nat(0);
        let v188_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v188_x_2.clone()).push(v188_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.InputFileConfig.instConfigInfo", module = "Lake.Config.InputFileConfig")] pub c_l_lake_inputfileconfig_instconfiginfo "Lake.InputFileConfig.instConfigInfo" = {
        let x_1 = c_l_lake_inputfileconfig_fields();
        let x_5 = boxed(1);
        let x_6 = c_l_lake_inputfileconfig_instconfiginfo_closed_11();
        match x_6 {
        0 => {
        let x_2 = x_5.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        1 => {
        let x_7 = c_l_lake_inputfileconfig_instconfiginfo_closed_14();
        let x_2 = x_7.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputfileconfig_instconfiginfo_closed_0 "Lake.InputFileConfig.instConfigInfo._closed_0" = {
        let x_1 = c_l_lake_inputfileconfig_fields();
        nat(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(&x_1).len() as u64)
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputfileconfig_instconfiginfo_closed_10 "Lake.InputFileConfig.instConfigInfo._closed_10" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v201_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v201_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v201_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v201_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v200_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v200_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v201_x_5 = ctor(0, [v200_x_2.clone(), v200_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v201_x_5.clone(), v201_x_4.clone(), v201_x_3.clone(), v201_x_2.clone(), v201_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    /// `Lake.InputFileConfig.instConfigInfo._closed_11`
    pub(crate) fn c_l_lake_inputfileconfig_instconfiginfo_closed_11() -> u8 {
        let x_1 = c_l_lake_inputfileconfig_instconfiginfo_closed_0();
        let x_2 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        (<lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2)
            < <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_1)) as u8
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputfileconfig_instconfiginfo_closed_12 "Lake.InputFileConfig.instConfigInfo._closed_12" = { obj(p_l_lake_inputfileconfig_instconfiginfo_lam_0_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_inputfileconfig_instconfiginfo_closed_14 "Lake.InputFileConfig.instConfigInfo._closed_14" = {
        let x_1 = boxed(1);
        let v193_x_1 = c_l_lake_inputfileconfig_instconfiginfo_closed_0();
        let x_2 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v193_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) as usize };
        let x_3 = 0usize;
        let x_4 = c_l_lake_inputfileconfig_fields();
        let x_5 = c_l_lake_inputfileconfig_instconfiginfo_closed_12();
        let x_6 = c_l_lake_inputfileconfig_instconfiginfo_closed_10();
        f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(boxed(0), boxed(0), boxed(0), x_6.clone(), x_5.clone(), x_4.clone(), x_3, x_2, x_1.clone())
    } }
}
