//! Version-neutral wrappers around `lean_calls` environment/extension/attribute functions whose
//! C-ABI arity changed across Lean `v4.33`–`v4.37` (spec 036 FR4).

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

/// `Lean.registerEnvExtension` (drops `name`, `track_gen`, `log_writes` in <= v4.35; spec 036 FR4).
#[inline]
pub fn register_env_extension<T: Value>(
    mk_initial: Obj,
    replay_q: LOption<Obj>,
    async_mode: AsyncMode,
    name: Name,
    track_gen: bool,
    log_writes: bool,
) -> Result<EnvExtension<T>, IoError> {
    let _ = (&name, track_gen, log_writes);
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::register_env_extension(
            mk_initial, replay_q, async_mode, name, track_gen, log_writes,
        )
    } else {
        lean_calls::lean::environment::register_env_extension(mk_initial, replay_q, async_mode)
    })
}

/// `Lean.mkTagDeclarationExtension` (drops `log_writes` in <= v4.35; spec 036 FR4).
#[inline]
pub fn mk_tag_declaration_extension(
    name: Name,
    async_mode: AsyncMode,
    log_writes: bool,
) -> Result<Obj, IoError> {
    let _ = log_writes;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::env_extension::mk_tag_declaration_extension(name, async_mode, log_writes)
    } else {
        lean_calls::lean::env_extension::mk_tag_declaration_extension(name, async_mode)
    })
}

/// `Lean.mkMapDeclarationExtension` (drops `log_writes` in <= v4.35; spec 036 FR4).
#[inline]
pub fn mk_map_declaration_extension<T: Value>(
    name: Name,
    async_mode: AsyncMode,
    log_writes: bool,
    export_entries_fn: Obj,
) -> Result<MapDeclarationExtension<T>, IoError> {
    let _ = log_writes;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::env_extension::mk_map_declaration_extension(
            name,
            async_mode,
            log_writes,
            export_entries_fn,
        )
    } else {
        lean_calls::lean::env_extension::mk_map_declaration_extension(
            name,
            async_mode,
            export_entries_fn,
        )
    })
}

/// `Lean.registerTagAttribute` (drops `log_writes` in <= v4.35; spec 036 FR4).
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
    let _ = log_writes;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::attributes::register_tag_attribute(
            name,
            descr,
            validate,
            r#ref,
            application_time,
            async_mode,
            log_writes,
        )
    } else {
        lean_calls::lean::attributes::register_tag_attribute(
            name,
            descr,
            validate,
            r#ref,
            application_time,
            async_mode,
        )
    })
}

/// `Lean.EnvExtension.getStateUnsafe` (drops `gen_recorded` in <= v4.35; spec 036 FR4).
#[inline]
pub fn env_ext_get_state_unsafe<T: Value>(
    inst: &Inhabited<T>,
    ext: &EnvExtension<T>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> T {
    let _ = gen_recorded;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::get_state_unsafe(
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            gen_recorded,
        )
    } else {
        lean_calls::lean::environment::get_state_unsafe(inst, ext, env, async_mode, async_decl)
    })
}

/// `Lean.PersistentEnvExtension.getState` (drops `gen_recorded` in <= v4.35; spec 036 FR4).
#[inline]
pub fn persistent_ext_get_state<A: Value, B: Value, S: Value>(
    inst: Inhabited<S>,
    ext: &PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> S {
    let _ = gen_recorded;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::get_state(
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            gen_recorded,
        )
    } else {
        lean_calls::lean::environment::get_state(inst, ext, env, async_mode, async_decl)
    })
}

/// `Lean.PersistentEnvExtension.addEntry` (drops `write_log` in <= v4.35; spec 036 FR4).
#[inline]
pub fn persistent_ext_add_entry<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    b: B,
    async_mode: &AsyncMode,
    async_decl: Name,
    log: lean_types::compat::CompatWriteLog,
) -> LeanEnvironment {
    let _ = &log;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::add_entry(ext, env, b, async_mode, async_decl, log)
    } else {
        lean_calls::lean::environment::add_entry(ext, env, b, async_mode, async_decl)
    })
}

/// `Lean.ScopedEnvExtension.getState` (drops `gen_recorded` in <= v4.35; spec 036 FR4).
#[inline]
pub fn scoped_ext_get_state<A: Value, B: Value, S: Value>(
    inst: &Inhabited<S>,
    ext: &ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    gen_recorded: bool,
) -> S {
    let _ = gen_recorded;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::scoped_env_extension::get_state(inst, ext, env, async_mode, gen_recorded)
    } else {
        lean_calls::lean::scoped_env_extension::get_state(inst, ext, env, async_mode)
    })
}

/// `Lean.MapDeclarationExtension.insert` (drops `allow_overwrite` in <= v4.35; spec 036 FR4).
#[inline]
pub fn map_ext_insert<T: Value>(
    ext: MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
    val: T,
    allow_overwrite: bool,
) -> LeanEnvironment {
    let _ = allow_overwrite;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::env_extension::insert(ext, env, decl_name, val, allow_overwrite)
    } else {
        lean_calls::lean::env_extension::insert(ext, env, decl_name, val)
    })
}

/// `Lean.MapDeclarationExtension.contains` (drops `async_mode` in <= v4.35; spec 036 FR4).
#[inline]
pub fn map_ext_contains<T: Value>(
    inst: Inhabited<T>,
    ext: &MapDeclarationExtension<T>,
    env: LeanEnvironment,
    decl_name: Name,
    async_mode: &AsyncMode,
) -> bool {
    let _ = async_mode;
    slean_version::if_else_ge_4_37!({
        // v4.37 borrows the instance (`@&`).
        lean_calls::lean::env_extension::contains(&inst, ext, env, decl_name, async_mode)
    } else {
        slean_version::if_else_ge_4_36!({
            lean_calls::lean::env_extension::contains(inst, ext, env, decl_name, async_mode)
        } else {
            lean_calls::lean::env_extension::contains(inst, ext, env, decl_name)
        })
    })
}

/// `Lean.registerParametricAttributeExt` (drops `log_writes` in <= v4.35; spec 036 FR4).
#[inline]
pub fn register_parametric_attribute_ext<T: Value>(
    r#ref: Name,
    preserve_order: bool,
    filter_export: Obj,
    log_writes: bool,
) -> Result<
    PersistentEnvExtension<
        lean_types::Prod<Name, T>,
        lean_types::Prod<Name, T>,
        lean_types::Prod<lean_types::List<Name>, Obj>,
    >,
    IoError,
> {
    let _ = log_writes;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::attributes::register_parametric_attribute_ext(
            r#ref,
            preserve_order,
            filter_export,
            log_writes,
        )
    } else {
        lean_calls::lean::attributes::register_parametric_attribute_ext(
            r#ref,
            preserve_order,
            filter_export,
        )
    })
}

/// `Lean.EnvExtension.modifyState` (drops `bump_gen` + `log` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn env_ext_modify_state<T: Value>(
    ext: EnvExtension<T>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: lean_types::compat::CompatWriteLog,
) -> LeanEnvironment {
    let _ = (bump_gen, &log);
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::env_extension_modify_state(
            ext, env, f, async_mode, async_decl, bump_gen, log,
        )
    } else {
        lean_calls::lean::environment::env_extension_modify_state(
            ext, env, f, async_mode, async_decl,
        )
    })
}

/// `Lean.LocalContext.erase` (`&FVarId` in >= v4.36, owned `FVarId` in <= v4.35; spec 036 FR4).
#[inline]
pub fn local_context_erase(
    lctx: lean_types::lean::local_context::LocalContext,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> lean_types::lean::local_context::LocalContext {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::local_context::erase(lctx, fvar_id)
    } else {
        lean_calls::lean::local_context::erase(lctx, fvar_id.clone())
    })
}

/// `Core.Context.optionFlags` (>= v4.36) or computed 10-bit flags from `ctx.options` (<= v4.35)
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_option_flags(ctx: &lean_types::lean::core_m::Context) -> u16 {
    use lean_types::lean::core_m::ContextApi as _;
    slean_version::if_else_ge_4_36!({
        ctx.option_flags()
    } else {
        {
            use lean_types::lean::core_m::ColdApi as _;
            super::imports::option_flags_of_options(ctx.to_cold().options())
        }
    })
}

/// `Core.instMonadOptionsCoreM.checkedOptions ctx` (>= v4.36) or `ctx.options` (<= v4.35)
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_checked_options(
    ctx: &lean_types::lean::core_m::Context,
) -> lean_types::lean::data::options::Options {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::core_m::checked_options(ctx)
    } else {
        {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            ctx.to_cold().options().clone()
        }
    })
}

/// `Core.reportViolation` (>= v4.36) or identity (<= v4.35) (spec 036 FR4).
#[inline]
pub fn report_violation(
    opts: lean_types::lean::data::options::Options,
) -> lean_types::lean::data::options::Options {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::core_m::report_violation(opts)
    } else {
        opts
    })
}

/// `Lean.Meta.SavedState.restore` (owned `SavedState` in >= v4.36, `&SavedState` in <= v4.35;
/// spec 036 FR4).
#[inline]
pub fn meta_saved_state_restore(
    m: &mut lean_types::monad::MetaM<'_>,
    s: lean_types::lean::meta::basic::SavedState,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::meta::basic::restore(m, s)
    } else {
        lean_calls::lean::meta::basic::restore(m, &s)
    })
}

/// `Lean.PPContext.runMetaM` (owned `PPContext` in >= v4.36, `&PPContext` in <= v4.35; spec 036 FR4).
#[inline]
pub fn pp_context_run_meta_m<T: Value>(
    ctx: lean_types::lean::data::pp_context::PPContext,
    x: Obj,
) -> Result<T, IoError> {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::meta::basic::run_meta_m(ctx, x)
    } else {
        lean_calls::lean::meta::basic::run_meta_m(&ctx, x)
    })
}

/// `Lean.Meta.instantiateBetaRevRange` (`&Nat` in >= v4.36, owned `Nat` in <= v4.35; spec 036 FR4).
#[inline]
pub fn instantiate_beta_rev_range(
    e: lean_types::lean::expr::Expr,
    begin: &lean_obj::Nat,
    end: &lean_obj::Nat,
    subst: &lean_obj::LArray<lean_types::lean::expr::Expr>,
) -> lean_types::lean::expr::Expr {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::meta::infer_type::instantiate_beta_rev_range(e, begin, end, subst)
    } else {
        lean_calls::lean::meta::infer_type::instantiate_beta_rev_range(
            e,
            begin,
            end.clone(),
            subst,
        )
    })
}

/// `Lean.LocalDeclKind.ofBinderName` (>= v4.36); in <= v4.35 returns `ImplDetail` (1) iff
/// `Name.isInternalDetail`, else `Default` (0) (spec 036 FR4).
#[inline]
pub fn local_decl_kind_of_binder_name(binder_name: &Name) -> u8 {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::local_context::of_binder_name(binder_name)
    } else {
        if lean_calls::lean::data::name::is_internal_detail(binder_name.clone()) {
            1
        } else {
            0
        }
    })
}

/// `Core.Context.setOptions` (>= v4.36); in <= v4.35 updates `ctx.to_cold().with_options(opts)`
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_set_options(
    ctx: lean_types::lean::core_m::Context,
    opts: lean_types::lean::data::options::Options,
) -> lean_types::lean::core_m::Context {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::core_m::set_options(ctx, opts)
    } else {
        {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let cold = ctx.to_cold().clone().with_options(opts);
            ctx.with_to_cold(cold)
        }
    })
}

/// `Lean.PersistentEnvExtension.modifyState` (drops `bump_gen` + `log` in <= v4.35; spec 036 FR4).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn persistent_ext_modify_state<A: Value, B: Value, S: Value>(
    ext: PersistentEnvExtension<A, B, S>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: lean_types::compat::CompatWriteLog,
) -> LeanEnvironment {
    let _ = (bump_gen, &log);
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::persistent_env_extension_modify_state(
            ext, env, f, async_mode, async_decl, bump_gen, log,
        )
    } else {
        lean_calls::lean::environment::persistent_env_extension_modify_state(
            ext, env, f, async_mode, async_decl,
        )
    })
}

/// `Lean.Linter.mkSinceHint` (>= v4.36); empty `MessageData` in <= v4.35 (spec 036 FR4).
#[inline]
pub fn mk_since_hint(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::message::MessageData, lean_types::lean::exception::Exception> {
    let _ = (&m, &stx);
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::linter::deprecated::mk_since_hint(m, stx)
    } else {
        Ok(lean_calls::lean::message::of_format(
            <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::nil(),
        ))
    })
}

/// `System.Uri.fileUriToPath?` (owned `LString` in >= v4.36, `&LString` in <= v4.35; spec 036 FR4).
#[inline]
pub fn file_uri_to_path_q(
    uri: &lean_obj::LString,
) -> lean_types::Option<lean_types::init::system::file_path::FilePath> {
    slean_version::if_else_ge_4_36!({
        lean_calls::init::system::uri::file_uri_to_path_q(uri.clone())
    } else {
        lean_calls::init::system::uri::file_uri_to_path_q(uri)
    })
}

/// `Lean.LocalContext.isEmpty` (`&LocalContext` in >= v4.36, owned `LocalContext` in <= v4.35;
/// spec 036 FR4).
#[inline]
pub fn local_context_is_empty(lctx: &lean_types::lean::local_context::LocalContext) -> bool {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::local_context::is_empty(lctx)
    } else {
        lean_calls::lean::local_context::is_empty(lctx.clone())
    })
}
