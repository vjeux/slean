//! Typed forwards to the environment-extension ports (`Lean/Environment.lean`,
//! `Lean/EnvExtension.lean`, `Lean/ScopedEnvExtension.lean`, `Lean/Attributes.lean`) and a few
//! `Core.Context` helpers, used across the crate: each calls the port, its values retyped.

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::TagAttribute;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, EnvExtension, LeanEnvironment, PersistentEnvExtension,
};
use lean_types::lean::scoped_env_extension::ScopedEnvExtension;

/// `Lean.registerEnvExtension mkInitial replay? asyncMode`.
#[inline]
pub fn register_env_extension<T: Value>(
    mk_initial: Obj,
    replay_q: LOption<Obj>,
    async_mode: AsyncMode,
) -> Result<EnvExtension<T>, IoError> {
    ::lean_obj::retype_result(crate::env::environment::register_env_extension(
        mk_initial, replay_q, async_mode,
    ))
}

/// `Lean.mkTagDeclarationExtension name asyncMode`.
#[inline]
pub fn mk_tag_declaration_extension(name: Name, async_mode: AsyncMode) -> Result<Obj, IoError> {
    ::lean_obj::retype_result(crate::env::env_extension::mk_tag_declaration_extension(
        name, async_mode,
    ))
}

/// `Lean.mkMapDeclarationExtension name asyncMode exportEntriesFn`.
#[inline]
pub fn mk_map_declaration_extension<T: Value>(
    name: Name,
    async_mode: AsyncMode,
    export_entries_fn: Obj,
) -> Result<MapDeclarationExtension<T>, IoError> {
    ::lean_obj::retype_result(crate::env::env_extension::mk_map_declaration_extension(
        name,
        async_mode,
        export_entries_fn,
    ))
}

/// `Lean.registerTagAttribute name descr validate ref applicationTime asyncMode`.
#[inline]
pub fn register_tag_attribute(
    name: Name,
    descr: LString,
    validate: Obj,
    r#ref: Name,
    application_time: u8,
    async_mode: AsyncMode,
) -> Result<TagAttribute, IoError> {
    crate::env::attributes::register_tag_attribute(
        name,
        descr,
        validate,
        r#ref,
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(application_time),
        async_mode,
    )
}

/// `Lean.EnvExtension.getState ext env asyncMode asyncDecl` (`getStateUnsafe`).
#[inline]
pub fn env_ext_get_state_unsafe<T: Value>(
    inst: &Inhabited<T>,
    ext: &EnvExtension<T>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
) -> T {
    ::lean_obj::retype(crate::env::environment::get_state_unsafe_export(
        ::lean_obj::retype_ref(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        async_decl,
    ))
}

/// `Lean.PersistentEnvExtension.getState ext env asyncMode asyncDecl`.
#[inline]
pub fn persistent_ext_get_state<A: Value, B: Value, S: Value>(
    inst: Inhabited<S>,
    ext: &PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
) -> S {
    ::lean_obj::retype(crate::env::environment::persistent_get_state_export(
        ::lean_obj::retype(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        async_decl,
    ))
}

/// `Lean.PersistentEnvExtension.addEntry ext env b asyncMode asyncDecl`.
#[inline]
pub fn persistent_ext_add_entry<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    b: B,
    async_mode: &AsyncMode,
    async_decl: Name,
) -> LeanEnvironment {
    crate::env::environment::add_entry(
        ::lean_obj::retype(ext),
        env,
        b.into_obj(),
        async_mode,
        async_decl,
    )
}

/// `Lean.ScopedEnvExtension.getState ext env asyncMode`.
#[inline]
pub fn scoped_ext_get_state<A: Value, B: Value, S: Value>(
    inst: &Inhabited<S>,
    ext: &ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
) -> S {
    ::lean_obj::retype(crate::env::scoped_env_extension::get_state(
        ::lean_obj::retype_ref(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
    ))
}

/// `Lean.MapDeclarationExtension.insert ext env declName val`.
#[inline]
pub fn map_ext_insert<T: Value>(
    ext: MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
    val: T,
) -> LeanEnvironment {
    crate::env::env_extension::map_insert(::lean_obj::retype(ext), env, decl_name, val.into_obj())
}

/// `Lean.MapDeclarationExtension.contains ext env declName`.
#[inline]
pub fn map_ext_contains<T: Value>(
    inst: Inhabited<T>,
    ext: &MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
) -> bool {
    drop(inst);
    crate::env::env_extension::map_contains_ref(::lean_obj::retype_ref(ext), &env, &decl_name)
}

/// `Lean.registerParametricAttributeExt ref preserveOrder filterExport`.
#[inline]
pub fn register_parametric_attribute_ext<T: Value>(
    r#ref: Name,
    preserve_order: bool,
    filter_export: Obj,
) -> Result<
    PersistentEnvExtension<
        lean_types::Prod<Name, T>,
        lean_types::Prod<Name, T>,
        lean_types::Prod<lean_types::List<Name>, Obj>,
    >,
    IoError,
> {
    ::lean_obj::retype_result(crate::env::attributes::register_parametric_attribute_ext(
        r#ref,
        preserve_order,
        filter_export,
    ))
}

/// `Lean.EnvExtension.modifyState ext env f asyncMode asyncDecl`.
#[inline]
pub fn env_ext_modify_state<T: Value>(
    ext: EnvExtension<T>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
) -> LeanEnvironment {
    crate::env::environment::env_ext_modify_state_export(
        ::lean_obj::retype(ext),
        env,
        f,
        async_mode,
        async_decl,
    )
}

/// `Lean.PersistentEnvExtension.modifyState ext env f asyncMode asyncDecl`.
#[inline]
pub fn persistent_ext_modify_state<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
) -> LeanEnvironment {
    crate::env::environment::persistent_modify_state_export(
        ::lean_obj::retype(ext),
        env,
        f,
        async_mode,
        async_decl,
    )
}

/// The option flags of `ctx.options` (the flags `Core.Context` caches in v4.36 are computed from
/// the options here).
#[inline]
pub fn core_ctx_option_flags(ctx: &lean_types::lean::core_m::Context) -> u16 {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    super::imports::option_flags_of_options(ctx.to_cold().options())
}

/// `ctx.options`.
#[inline]
pub fn core_ctx_checked_options(
    ctx: &lean_types::lean::core_m::Context,
) -> lean_types::lean::data::options::Options {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    ctx.to_cold().options().clone()
}

/// `Lean.PPContext.runMetaM ppCtx x`.
#[inline]
pub fn pp_context_run_meta_m<T: Value>(
    ctx: lean_types::lean::data::pp_context::PPContext,
    x: Obj,
) -> Result<T, IoError> {
    ::lean_obj::retype_result(crate::meta::basic_misc::pp_context_run_meta_m(&ctx, x))
}

/// `Name.isImplementationDetail`'s test of a root string segment (`Lean/Data/Name.lean`): a `"__"`
/// prefix (a hygienic `inst._@._hyg.N` is not one).
#[inline]
pub fn root_segment_is_impl_detail(root: &str) -> bool {
    root.starts_with("__")
}

/// `Lean.LocalDeclKind.ofBinderName binderName` (`Lean/Elab/BindersUtil.lean`): `if
/// binderName.isImplementationDetail then .implDetail else .default`, where
/// `Name.isImplementationDetail` tests the root string segment.
#[inline]
pub fn local_decl_kind_of_binder_name(binder_name: &Name) -> u8 {
    use lean_types::init::prelude::NameView;
    let mut cur = binder_name;
    loop {
        match cur.view() {
            NameView::Anonymous => break 0,
            NameView::Str { pre, str } => {
                if matches!(pre.view(), NameView::Anonymous) {
                    break u8::from(root_segment_is_impl_detail(str.as_str()));
                }
                cur = pre;
            }
            NameView::Num { pre, .. } => cur = pre,
        }
    }
}

/// `{ ctx with options := opts }`.
#[inline]
pub fn core_ctx_set_options(
    ctx: lean_types::lean::core_m::Context,
    opts: lean_types::lean::data::options::Options,
) -> lean_types::lean::core_m::Context {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = ctx.to_cold().clone().with_options(opts);
    ctx.with_to_cold(cold)
}

/// `System.Uri.fileUriToPath? uri`.
#[inline]
pub fn file_uri_to_path_q(
    uri: &lean_obj::LString,
) -> lean_types::Option<lean_types::init::system::file_path::FilePath> {
    slean_init::system::init::system::uri::file_uri_to_path_q(uri)
}

#[cfg(test)]
mod tests {
    use super::root_segment_is_impl_detail;

    /// spec 036 FR4: `LocalDeclKind.ofBinderName` treats root `"__"` names as `implDetail` while
    /// keeping hygienic `inst` / `_x` binders as `default`.
    #[test]
    fn local_decl_kind_distinguishes_impl_detail_from_hygienic() {
        assert!(root_segment_is_impl_detail("__do_lift"));
        assert!(root_segment_is_impl_detail("__x"));
        assert!(!root_segment_is_impl_detail("inst"));
        assert!(!root_segment_is_impl_detail("_x"));
        assert!(!root_segment_is_impl_detail(""));
    }
}
