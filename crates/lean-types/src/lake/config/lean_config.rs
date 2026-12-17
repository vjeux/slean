//! Lean module `Lake.Config.LeanConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.Backend")]
#[derive(LeanRepr)]
pub enum Backend {
    C,
    Llvm,
    Default,
}

#[lean_obj::lean_enum("Lake.BuildType")]
#[derive(LeanRepr, LeanInhabited, LeanOrd)]
#[lean(default = crate::lake::config::lean_config::BuildType::Debug)]
pub enum BuildType {
    Debug,
    RelWithDebInfo,
    MinSizeRel,
    Release,
}

#[lean_obj::lean_struct("Lake.LeanConfig")]
#[derive(LeanInhabited)]
#[lean(default = <LeanConfig as LeanConfigApi>::mk(crate::lake::config::lean_config::BuildType::Release, lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![])), lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![])), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), crate::lake::config::lean_config::Backend::Default, <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none(), false, lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![])), lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![])), false, false))]
pub struct LeanConfig {
    #[lean(scalar = u8)]
    build_type: BuildType,
    lean_options: lean_obj::LArray<crate::lean::util::lean_options::LeanOption>,
    more_lean_args: lean_obj::LArray<lean_obj::LString>,
    weak_lean_args: lean_obj::LArray<lean_obj::LString>,
    more_leanc_args: lean_obj::LArray<lean_obj::LString>,
    more_server_options: lean_obj::LArray<crate::lean::util::lean_options::LeanOption>,
    weak_leanc_args: lean_obj::LArray<lean_obj::LString>,
    more_link_objs: lean_obj::Obj,
    more_link_libs: lean_obj::Obj,
    more_link_args: lean_obj::LArray<lean_obj::LString>,
    weak_link_args: lean_obj::LArray<lean_obj::LString>,
    #[lean(scalar = u8)]
    backend: Backend,
    platform_independent: crate::Option<crate::Boxed<bool>>,
    precompile_imports: bool,
    dynlibs: lean_obj::Obj,
    plugins: lean_obj::Obj,
    requires_module_system: bool,
    allow_non_modules: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LeanConfig;
}
