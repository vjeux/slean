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
    dir_filter_proj_red_arg: dir_filter_get = "l_Lake_InputDirConfig_filter___proj___redArg___lam__0___boxed", dir_filter_set = "l_Lake_InputDirConfig_filter___proj___redArg___lam__1", dir_filter_modify = "l_Lake_InputDirConfig_filter___proj___redArg___lam__2", dir_filter_default = "l_Lake_InputDirConfig_filter___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.InputDirConfig.text._proj._redArg`: the field's `ConfigProj`.
    dir_text_proj_red_arg: dir_text_get = "l_Lake_InputDirConfig_text___proj___redArg___lam__0___boxed", dir_text_set = "l_Lake_InputDirConfig_text___proj___redArg___lam__1___boxed", dir_text_modify = "l_Lake_InputDirConfig_text___proj___redArg___lam__2", dir_text_default = "l_Lake_InputDirConfig_text___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.InputFileConfig.text._proj._redArg`: the field's `ConfigProj`.
    file_text_proj_red_arg: file_text_get = "l_Lake_InputFileConfig_text___proj___redArg___lam__0___boxed", file_text_set = "l_Lake_InputFileConfig_text___proj___redArg___lam__1___boxed", file_text_modify = "l_Lake_InputFileConfig_text___proj___redArg___lam__2", file_text_default = "l_Lake_InputFileConfig_text___proj___redArg___lam__3___boxed";
}

/// `Lake.InputDirConfig.path._proj name`: its default (`name.toString (escape := false)`)
/// closes over the target's name.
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
pub fn file_path_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        file_path_get().into_obj(),
        file_path_set().into_obj(),
        file_path_modify().into_obj(),
        file_path_default(name.into_obj()).into_obj(),
    )
}

/// `Lake.InputDirConfig.filter.instConfigField name`: [`dir_filter_proj_red_arg`].
pub fn dir_filter_inst_config_field(_name: &Name) -> Obj {
    dir_filter_proj_red_arg()
}

/// `Lake.InputDirConfig.text.instConfigField name`: [`dir_text_proj_red_arg`].
pub fn dir_text_inst_config_field(_name: &Name) -> Obj {
    dir_text_proj_red_arg()
}

/// `Lake.InputDirConfig.path.instConfigField name`: [`dir_path_proj`].
pub fn dir_path_inst_config_field(name: Name) -> Obj {
    dir_path_proj(name)
}

/// `Lake.InputFileConfig.text.instConfigField name`: [`file_text_proj_red_arg`].
pub fn file_text_inst_config_field(_name: &Name) -> Obj {
    file_text_proj_red_arg()
}

/// `Lake.InputFileConfig.path.instConfigField name`: [`file_path_proj`].
pub fn file_path_inst_config_field(name: Name) -> Obj {
    file_path_proj(name)
}

/// `Lake.InputDirConfig.instEmptyCollection name` (`{}`): `path` the name's string,
/// `filter` its default (`Pattern.star`), `text := false`.
pub fn dir_inst_empty_collection(name: Name) -> EmptyCollection<Obj> {
    let path = name_to_string(name, 0).into_obj();
    let filter = dir_filter_default_value(&Obj::boxed(0));
    EmptyCollection::from_obj(Obj::new_ctor(0, [path, filter], 1).u8(0, 0).finish())
}

/// `Lake.InputFileConfig.instEmptyCollection name` (`{}`): `path` the name's string,
/// `text := false`.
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

    obj_field_lams!("InputDirConfig.path": dir_path_get, dir_path_set, dir_path_modify = 0);
    obj_field_lams!("InputDirConfig.filter": dir_filter_get, dir_filter_set, dir_filter_modify = 1);
    u8_field_lams!("InputDirConfig.text": dir_text_get, dir_text_set, dir_text_modify = 0);
    obj_field_lams!("InputFileConfig.path": file_path_get, file_path_set, file_path_modify = 0);
    u8_field_lams!("InputFileConfig.text": file_text_get, file_text_set, file_text_modify = 0);

    /// `path`'s default, both configurations' (`name.toString (escape := false)`, over the
    /// target's name).
    pub fn path_default(name: Obj, _cfg: &Obj) -> Obj {
        let name = Name::from_obj(name);
        slean_init::core_data::init::data::to_string::name::name_to_string(name, false).into_obj()
    }

    /// `InputDirConfig.filter`'s default (`Pattern.star`: every path).
    pub fn dir_filter_default(_cfg: &Obj) -> Obj {
        crate::config::pattern::pattern_star_red_arg()
    }

    /// `text`'s default, both configurations' (`false`).
    pub fn text_default(_cfg: &Obj) -> u8 {
        0
    }
}
