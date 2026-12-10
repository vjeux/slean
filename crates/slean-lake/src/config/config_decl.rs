//! Port of Lake's `Lake.Config.ConfigDecl` (`src/lake/Lake/Config/ConfigDecl.lean`): reading a
//! target declaration's configuration by kind. The `TypeName` instances are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! A `ConfigDecl` holds `pkg`, `name`, `kind` and `config` (fields 0–3; the well-formedness proof
//! is erased); `PConfigDecl`, `NConfigDecl` and `KConfigDecl` add only proofs, so they are the
//! `ConfigDecl` itself. The leading `Name` parameters are the erased indices' runtime values.

#![forbid(unsafe_code)]

use crate::config::glob::name_eq;
use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Name, NameView};

lean_obj::global! {
    pub static LEAN_LIB_CONFIG_KIND: Name = "l_Lake_LeanLib_configKind";
    pub static LEAN_EXE_CONFIG_KIND: Name = "l_Lake_LeanExe_configKind";
    pub static EXTERN_LIB_CONFIG_KIND: Name = "l_Lake_ExternLib_configKind";
}

fn field(d: &Obj, i: usize) -> &Obj {
    d.ctor().expect("a ConfigDecl is a structure").field(i)
}

fn config(d: &Obj) -> Obj {
    field(d, 3).clone()
}

/// `ConfigDecl.config? kind`: the configuration when the declaration has that kind.
fn config_of_kind(d: &Obj, kind: &Name) -> LOption<Obj> {
    if name_eq(Name::cast_ref(field(d, 2)), kind) {
        LOption::some(config(d))
    } else {
        LOption::none()
    }
}

fn opaque_config(d: &Obj) -> LOption<Obj> {
    if matches!(Name::cast_ref(field(d, 2)).view(), NameView::Anonymous) {
        LOption::some(config(d))
    } else {
        LOption::none()
    }
}

/// `Lake.ConfigDecl.config? kind self`.
pub fn config_decl_config_q(kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.PConfigDecl.config? kind self`.
pub fn p_config_decl_config_q(_p: &Name, kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.PConfigDecl.config?._redArg kind self`: without the package index.
pub fn p_config_decl_config_q_red_arg(kind: &Obj, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, Name::cast_ref(kind))
}

/// `Lake.NConfigDecl.config? kind self`.
pub fn n_config_decl_config_q(_p: &Name, _n: &Name, kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.NConfigDecl.config?._redArg kind self`: without the package and name indices.
pub fn n_config_decl_config_q_red_arg(kind: &Obj, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, Name::cast_ref(kind))
}

/// `Lake.PConfigDecl.config'`.
pub fn p_config_decl_config_prime(_p: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.config'`.
pub fn n_config_decl_config_prime(_p: &Name, _n: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.ConfigDecl.leanLibConfig?`.
pub fn config_decl_lean_lib_config_q(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanLibConfig?`.
pub fn n_config_decl_lean_lib_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.ConfigDecl.leanExeConfig?`.
pub fn config_decl_lean_exe_config_q(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanExeConfig?`.
pub fn n_config_decl_lean_exe_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.externLibConfig?`.
pub fn p_config_decl_extern_lib_config_q(_p: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.externLibConfig?`.
pub fn n_config_decl_extern_lib_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.opaqueTargetConfig self h`.
pub fn p_config_decl_opaque_target_config(_p: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig self h`.
pub fn n_config_decl_opaque_target_config(_p: &Name, _n: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.PConfigDecl.opaqueTargetConfig?`: the configuration of a custom (kindless) target.
pub fn p_config_decl_opaque_target_config_q(_p: &Name, d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig?`.
pub fn n_config_decl_opaque_target_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.ConfigDecl.partialKey`: `.packageTarget .anonymous name`.
pub fn config_decl_partial_key(d: &Obj) -> Obj {
    let anon = lean_obj::Obj::boxed(0);
    Obj::new_ctor(3, [anon, field(d, 1).clone()], 0).finish()
}

/// `Lake.PConfigDecl.config'._redArg`: without the index.
pub fn p_config_decl_config_prime_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.config'._redArg`: without the indices.
pub fn n_config_decl_config_prime_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.leanLibConfig?._redArg`: without the indices.
pub fn n_config_decl_lean_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanExeConfig?._redArg`: without the indices.
pub fn n_config_decl_lean_exe_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.externLibConfig?._redArg`: without the index.
pub fn p_config_decl_extern_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.externLibConfig?._redArg`: without the indices.
pub fn n_config_decl_extern_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.opaqueTargetConfig._redArg`: without the index and the proof.
pub fn p_config_decl_opaque_target_config_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig._redArg`: without the indices and the proof.
pub fn n_config_decl_opaque_target_config_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.PConfigDecl.opaqueTargetConfig?._redArg`: without the index.
pub fn p_config_decl_opaque_target_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig?._redArg`: without the indices.
pub fn n_config_decl_opaque_target_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}
