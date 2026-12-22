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
#[lean_obj::lean_export("Lake.ConfigDecl.config?", boxed)]
pub fn config_decl_config_q(kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.PConfigDecl.config? kind self`.
#[lean_obj::lean_export("Lake.PConfigDecl.config?", boxed)]
pub fn p_config_decl_config_q(_p: &Name, kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.PConfigDecl.config?._redArg kind self`: without the package index.
#[lean_obj::lean_export("Lake.PConfigDecl.config?._redArg", boxed)]
pub fn p_config_decl_config_q_red_arg(kind: &Obj, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, Name::cast_ref(kind))
}

/// `Lake.NConfigDecl.config? kind self`.
#[lean_obj::lean_export("Lake.NConfigDecl.config?", boxed)]
pub fn n_config_decl_config_q(_p: &Name, _n: &Name, kind: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, kind)
}

/// `Lake.NConfigDecl.config?._redArg kind self`: without the package and name indices.
#[lean_obj::lean_export("Lake.NConfigDecl.config?._redArg", boxed)]
pub fn n_config_decl_config_q_red_arg(kind: &Obj, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, Name::cast_ref(kind))
}

/// `Lake.PConfigDecl.config'`.
#[lean_obj::lean_export("Lake.PConfigDecl.config'", boxed)]
pub fn p_config_decl_config_prime(_p: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.config'`.
#[lean_obj::lean_export("Lake.NConfigDecl.config'", boxed)]
pub fn n_config_decl_config_prime(_p: &Name, _n: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.ConfigDecl.leanLibConfig?`.
#[lean_obj::lean_export("Lake.ConfigDecl.leanLibConfig?", boxed)]
pub fn config_decl_lean_lib_config_q(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanLibConfig?`.
#[lean_obj::lean_export("Lake.NConfigDecl.leanLibConfig?", boxed)]
pub fn n_config_decl_lean_lib_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.ConfigDecl.leanExeConfig?`.
#[lean_obj::lean_export("Lake.ConfigDecl.leanExeConfig?", boxed)]
pub fn config_decl_lean_exe_config_q(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanExeConfig?`.
#[lean_obj::lean_export("Lake.NConfigDecl.leanExeConfig?", boxed)]
pub fn n_config_decl_lean_exe_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.externLibConfig?`.
#[lean_obj::lean_export("Lake.PConfigDecl.externLibConfig?", boxed)]
pub fn p_config_decl_extern_lib_config_q(_p: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.externLibConfig?`.
#[lean_obj::lean_export("Lake.NConfigDecl.externLibConfig?", boxed)]
pub fn n_config_decl_extern_lib_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.opaqueTargetConfig self h`.
#[lean_obj::lean_export("Lake.PConfigDecl.opaqueTargetConfig", erased = [2], boxed)]
pub fn p_config_decl_opaque_target_config(_p: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig self h`.
#[lean_obj::lean_export("Lake.NConfigDecl.opaqueTargetConfig", erased = [3], boxed)]
pub fn n_config_decl_opaque_target_config(_p: &Name, _n: &Name, d: &Obj) -> Obj {
    config(d)
}

/// `Lake.PConfigDecl.opaqueTargetConfig?`: the configuration of a custom (kindless) target.
#[lean_obj::lean_export("Lake.PConfigDecl.opaqueTargetConfig?", boxed)]
pub fn p_config_decl_opaque_target_config_q(_p: &Name, d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig?`.
#[lean_obj::lean_export("Lake.NConfigDecl.opaqueTargetConfig?", boxed)]
pub fn n_config_decl_opaque_target_config_q(_p: &Name, _n: &Name, d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.ConfigDecl.partialKey`: `.packageTarget .anonymous name`.
#[lean_obj::lean_export("Lake.ConfigDecl.partialKey", boxed)]
pub fn config_decl_partial_key(d: &Obj) -> Obj {
    let anon = lean_obj::Obj::boxed(0);
    Obj::new_ctor(3, [anon, field(d, 1).clone()], 0).finish()
}

/// `Lake.PConfigDecl.config'._redArg`: without the index.
#[lean_obj::lean_export("Lake.PConfigDecl.config'._redArg", boxed)]
pub fn p_config_decl_config_prime_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.config'._redArg`: without the indices.
#[lean_obj::lean_export("Lake.NConfigDecl.config'._redArg", boxed)]
pub fn n_config_decl_config_prime_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.leanLibConfig?._redArg`: without the indices.
#[lean_obj::lean_export("Lake.NConfigDecl.leanLibConfig?._redArg", boxed)]
pub fn n_config_decl_lean_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.leanExeConfig?._redArg`: without the indices.
#[lean_obj::lean_export("Lake.NConfigDecl.leanExeConfig?._redArg", boxed)]
pub fn n_config_decl_lean_exe_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, LEAN_EXE_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.externLibConfig?._redArg`: without the index.
#[lean_obj::lean_export("Lake.PConfigDecl.externLibConfig?._redArg", boxed)]
pub fn p_config_decl_extern_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.NConfigDecl.externLibConfig?._redArg`: without the indices.
#[lean_obj::lean_export("Lake.NConfigDecl.externLibConfig?._redArg", boxed)]
pub fn n_config_decl_extern_lib_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    config_of_kind(d, EXTERN_LIB_CONFIG_KIND.get())
}

/// `Lake.PConfigDecl.opaqueTargetConfig._redArg`: without the index and the proof.
#[lean_obj::lean_export("Lake.PConfigDecl.opaqueTargetConfig._redArg", boxed)]
pub fn p_config_decl_opaque_target_config_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig._redArg`: without the indices and the proof.
#[lean_obj::lean_export("Lake.NConfigDecl.opaqueTargetConfig._redArg", boxed)]
pub fn n_config_decl_opaque_target_config_red_arg(d: &Obj) -> Obj {
    config(d)
}

/// `Lake.PConfigDecl.opaqueTargetConfig?._redArg`: without the index.
#[lean_obj::lean_export("Lake.PConfigDecl.opaqueTargetConfig?._redArg", boxed)]
pub fn p_config_decl_opaque_target_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

/// `Lake.NConfigDecl.opaqueTargetConfig?._redArg`: without the indices.
#[lean_obj::lean_export("Lake.NConfigDecl.opaqueTargetConfig?._redArg", boxed)]
pub fn n_config_decl_opaque_target_config_q_red_arg(d: &Obj) -> LOption<Obj> {
    opaque_config(d)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

/// A dotted name (`Lake.LeanLibDecl`).
fn dotted(s: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::NameApi;
    s.split('.')
        .fold(lean_types::init::prelude::Name::anonymous(), |n, c| {
            lean_types::init::prelude::Name::str(n, lean_obj::LString::new(c))
        })
}

/// `Lake.instTypeNameLeanLibDecl` (and its `unsafe_1`): `unsafe (.mk _ ``LeanLibDecl)`, at run
/// time the type's name.
#[lean_obj::lean_export(
    "Lake.instTypeNameLeanLibDecl.unsafe_1",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export("Lake.instTypeNameLeanLibDecl", module = "Lake.Config.ConfigDecl")]
pub fn inst_type_name_lean_lib_decl() -> Obj {
    dotted("Lake.LeanLibDecl").into_obj()
}

/// `Lake.instTypeNameLeanExeDecl` (and its `unsafe_1`).
#[lean_obj::lean_export(
    "Lake.instTypeNameLeanExeDecl.unsafe_1",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export("Lake.instTypeNameLeanExeDecl", module = "Lake.Config.ConfigDecl")]
pub fn inst_type_name_lean_exe_decl() -> Obj {
    dotted("Lake.LeanExeDecl").into_obj()
}

/// `Lake.instTypeNameInputFileDecl` (and its `unsafe_1`).
#[lean_obj::lean_export(
    "Lake.instTypeNameInputFileDecl.unsafe_1",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export("Lake.instTypeNameInputFileDecl", module = "Lake.Config.ConfigDecl")]
pub fn inst_type_name_input_file_decl() -> Obj {
    dotted("Lake.InputFileDecl").into_obj()
}

/// `Lake.instTypeNameInputDirDecl` (and its `unsafe_1`).
#[lean_obj::lean_export(
    "Lake.instTypeNameInputDirDecl.unsafe_1",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export("Lake.instTypeNameInputDirDecl", module = "Lake.Config.ConfigDecl")]
pub fn inst_type_name_input_dir_decl() -> Obj {
    dotted("Lake.InputDirDecl").into_obj()
}

/// `Lake.instTypeNameConfigDecl` (`deriving TypeName`, and its hygienic `instImpl`).
#[lean_obj::lean_export(
    "Lake.instImpl._@.Lake.Config.ConfigDecl.1050678479._hygCtx._hyg.43",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export("Lake.instTypeNameConfigDecl", module = "Lake.Config.ConfigDecl")]
pub fn inst_type_name_config_decl() -> Obj {
    dotted("Lake.ConfigDecl").into_obj()
}

/// The `by rfl` of `PConfigDecl.pkg_eq`, `NConfigDecl.name_eq` and `KConfigDecl.kind_eq`: their
/// `_autoParam`, the tactic block's syntax.
#[lean_obj::lean_export(
    "Lake.KConfigDecl.kind_eq._autoParam",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export(
    "Lake.NConfigDecl.name_eq._autoParam",
    module = "Lake.Config.ConfigDecl"
)]
#[lean_obj::lean_export(
    "Lake.PConfigDecl.pkg_eq._autoParam",
    module = "Lake.Config.ConfigDecl"
)]
pub fn by_rfl_auto_param() -> Obj {
    crate::util::insts::by_rfl_syntax()
}

lean_obj::import! {
    pap fn partial_key_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeOutKConfigDeclPartialBuildKey___redArg___lam__0___boxed" / 1;
}

/// `instance : CoeOut (KConfigDecl k) PartialBuildKey` (`.packageTarget .anonymous decl.name`).
#[lean_obj::lean_export(
    "Lake.instCoeOutKConfigDeclPartialBuildKey",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_coe_out_partial_build_key(
    _k: &lean_types::init::prelude::Name,
) -> lean_types::init::coe::CoeOut<Obj> {
    Value::from_obj(partial_key_pap().into_obj())
}

/// Its coercion: `BuildKey.packageTarget .anonymous decl.name` (constructor 3).
#[lean_obj::lean_export("Lake.instCoeOutKConfigDeclPartialBuildKey._redArg._lam_0", boxed)]
pub fn inst_coe_out_partial_build_key_lam_0(decl: &Obj) -> Obj {
    let n = decl.ctor().expect("a config declaration").field(1).clone();
    Obj::new_ctor(3, [Obj::boxed(0), n], 0).finish()
}
