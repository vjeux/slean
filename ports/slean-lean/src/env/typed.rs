//! Typed forms of the environment-extension operations, which the environment exports over `Obj`
//! for Lean code, for Rust callers holding typed views: each calls the export, its values retyped.

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::TagAttribute;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, EnvExtension, LeanEnvironment, PersistentEnvExtension, WriteLog,
};
use lean_types::lean::scoped_env_extension::ScopedEnvExtension;

/// `Lean.registerEnvExtension`.
#[inline]
pub fn register_env_extension<T: Value>(
    mk_initial: Obj,
    replay_q: LOption<Obj>,
    async_mode: AsyncMode,
    name: Name,
    track_gen: bool,
    log_writes: bool,
) -> Result<EnvExtension<T>, IoError> {
    ::lean_obj::retype_result(crate::env::environment::register_env_extension(
        mk_initial, replay_q, async_mode, name, track_gen, log_writes,
    ))
}

/// `Lean.mkTagDeclarationExtension`.
#[inline]
pub fn mk_tag_declaration_extension(
    name: Name,
    async_mode: AsyncMode,
    log_writes: bool,
) -> Result<Obj, IoError> {
    ::lean_obj::retype_result(crate::env::env_extension::mk_tag_declaration_extension(
        name, async_mode, log_writes,
    ))
}

/// `Lean.mkMapDeclarationExtension`.
#[inline]
pub fn mk_map_declaration_extension<T: Value>(
    name: Name,
    async_mode: AsyncMode,
    log_writes: bool,
    export_entries_fn: Obj,
) -> Result<MapDeclarationExtension<T>, IoError> {
    ::lean_obj::retype_result(crate::env::env_extension::mk_map_declaration_extension(
        name,
        async_mode,
        log_writes,
        export_entries_fn,
    ))
}

/// `Lean.registerTagAttribute`, the application time as `AttributeApplicationTime`'s tag.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn register_tag_attribute(
    name: Name,
    descr: LString,
    validate: Obj,
    r#ref: Name,
    application_time: u8,
    async_mode: AsyncMode,
    log_writes: bool,
) -> Result<TagAttribute, IoError> {
    crate::env::attributes::register_tag_attribute(
        name,
        descr,
        validate,
        r#ref,
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(application_time),
        async_mode,
        log_writes,
    )
}

/// `Lean.EnvExtension.getStateUnsafe`.
#[inline]
pub fn env_ext_get_state_unsafe<T: Value>(
    inst: &Inhabited<T>,
    ext: &EnvExtension<T>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> T {
    ::lean_obj::retype(crate::env::environment::get_state_unsafe_export(
        ::lean_obj::retype_ref(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        async_decl,
        gen_recorded,
    ))
}

/// `Lean.PersistentEnvExtension.getState`.
#[inline]
pub fn persistent_ext_get_state<A: Value, B: Value, S: Value>(
    inst: Inhabited<S>,
    ext: &PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> S {
    ::lean_obj::retype(crate::env::environment::persistent_get_state_export(
        ::lean_obj::retype(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        async_decl,
        gen_recorded,
    ))
}

/// `Lean.PersistentEnvExtension.addEntry`.
#[inline]
pub fn persistent_ext_add_entry<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    b: B,
    async_mode: &AsyncMode,
    async_decl: Name,
    log: WriteLog,
) -> LeanEnvironment {
    crate::env::environment::add_entry(
        ::lean_obj::retype(ext),
        env,
        b.into_obj(),
        async_mode,
        async_decl,
        log,
    )
}

/// `Lean.ScopedEnvExtension.getState`.
#[inline]
pub fn scoped_ext_get_state<A: Value, B: Value, S: Value>(
    inst: &Inhabited<S>,
    ext: &ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    gen_recorded: bool,
) -> S {
    ::lean_obj::retype(crate::env::scoped_env_extension::get_state(
        ::lean_obj::retype_ref(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        gen_recorded,
    ))
}

/// `Lean.MapDeclarationExtension.insert`.
#[inline]
pub fn map_ext_insert<T: Value>(
    ext: MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
    val: T,
    allow_overwrite: bool,
) -> LeanEnvironment {
    crate::env::env_extension::map_insert(
        ::lean_obj::retype(ext),
        env,
        decl_name,
        val.into_obj(),
        allow_overwrite,
    )
}

/// `Lean.MapDeclarationExtension.contains` (`inst`, the `Inhabited` instance Lean passes, is unused).
#[inline]
pub fn map_ext_contains<T: Value>(
    inst: Inhabited<T>,
    ext: &MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
    async_mode: &AsyncMode,
) -> bool {
    drop(inst);
    crate::env::env_extension::map_contains_ref(
        ::lean_obj::retype_ref(ext),
        &env,
        &decl_name,
        async_mode,
    )
}

/// `Lean.EnvExtension.modifyState`.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn env_ext_modify_state<T: Value>(
    ext: EnvExtension<T>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: WriteLog,
) -> LeanEnvironment {
    crate::env::environment::env_ext_modify_state_export(
        ::lean_obj::retype(ext),
        env,
        f,
        async_mode,
        async_decl,
        bump_gen,
        log,
    )
}

/// `Lean.PersistentEnvExtension.modifyState`.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn persistent_ext_modify_state<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: WriteLog,
) -> LeanEnvironment {
    crate::env::environment::persistent_modify_state_export(
        ::lean_obj::retype(ext),
        env,
        f,
        async_mode,
        async_decl,
        bump_gen,
        log,
    )
}

/// `Lean.PPContext.runMetaM`.
#[inline]
pub fn pp_context_run_meta_m<T: Value>(
    ctx: lean_types::lean::data::pp_context::PPContext,
    x: Obj,
) -> Result<T, IoError> {
    ::lean_obj::retype_result(crate::meta::basic_misc::pp_context_run_meta_m(&ctx, x))
}
