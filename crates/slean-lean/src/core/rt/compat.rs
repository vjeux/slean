//! Compile-time Lean version adapters (`slean-core::rt::compat`) for `lean-calls` functions whose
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
        lean_calls::lean::environment::register_env_extension( // lean-calls: spec 036 FR4 (multi-version compat)
            mk_initial, replay_q, async_mode, name, track_gen, log_writes,
        )
    } else {
        lean_calls::lean::environment::register_env_extension(mk_initial, replay_q, async_mode) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::env_extension::mk_tag_declaration_extension(name, async_mode, log_writes) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::lean::env_extension::mk_tag_declaration_extension(name, async_mode) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::env_extension::mk_map_declaration_extension( // lean-calls: spec 036 FR4 (multi-version compat)
            name,
            async_mode,
            log_writes,
            export_entries_fn,
        )
    } else {
        lean_calls::lean::env_extension::mk_map_declaration_extension( // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::attributes::register_tag_attribute( // lean-calls: spec 036 FR4 (multi-version compat)
            name,
            descr,
            validate,
            r#ref,
            application_time,
            async_mode,
            log_writes,
        )
    } else {
        lean_calls::lean::attributes::register_tag_attribute( // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::environment::get_state_unsafe( // lean-calls: spec 036 FR4 (multi-version compat)
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            gen_recorded,
        )
    } else {
        lean_calls::lean::environment::get_state_unsafe(inst, ext, env, async_mode, async_decl) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::environment::get_state( // lean-calls: spec 036 FR4 (multi-version compat)
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            gen_recorded,
        )
    } else {
        lean_calls::lean::environment::get_state(inst, ext, env, async_mode, async_decl) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::environment::add_entry(ext, env, b, async_mode, async_decl, log) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::lean::environment::add_entry(ext, env, b, async_mode, async_decl) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::scoped_env_extension::get_state(inst, ext, env, async_mode, gen_recorded) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::lean::scoped_env_extension::get_state(inst, ext, env, async_mode) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::env_extension::insert(ext, env, decl_name, val, allow_overwrite) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::lean::env_extension::insert(ext, env, decl_name, val) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::env_extension::contains(&inst, ext, env, decl_name, async_mode) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        slean_version::if_else_ge_4_36!({
            lean_calls::lean::env_extension::contains(inst, ext, env, decl_name, async_mode) // lean-calls: spec 036 FR4 (multi-version compat)
        } else {
            lean_calls::lean::env_extension::contains(inst, ext, env, decl_name) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::attributes::register_parametric_attribute_ext( // lean-calls: spec 036 FR4 (multi-version compat)
            r#ref,
            preserve_order,
            filter_export,
            log_writes,
        )
    } else {
        slean_version::if_else_ge_4_35!({
            lean_calls::lean::attributes::register_parametric_attribute_ext( // lean-calls: spec 036 FR4 (multi-version compat)
                r#ref,
                preserve_order,
                filter_export,
            )
        } else {
            {
                let _ = (r#ref, preserve_order, filter_export);
                unreachable!("use crate::env::attributes::register_parametric_attribute_ext on <= v4.34")
            }
        })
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
        lean_calls::lean::environment::env_extension_modify_state( // lean-calls: spec 036 FR4 (multi-version compat)
            ext, env, f, async_mode, async_decl, bump_gen, log,
        )
    } else {
        lean_calls::lean::environment::env_extension_modify_state( // lean-calls: spec 036 FR4 (multi-version compat)
            ext, env, f, async_mode, async_decl,
        )
    })
}

/// `Core.Context.optionFlags` (>= v4.36) or computed 10-bit flags from `ctx.options` (<= v4.35)
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_option_flags(ctx: &lean_types::lean::core_m::Context) -> u16 {
    #[allow(unused_imports)]
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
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
    #[allow(unused_imports)]
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::core_m::checked_options(ctx) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::core_m::report_violation(opts) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        opts
    })
}

/// `Lean.PPContext.runMetaM` (owned `PPContext` in >= v4.36, `&PPContext` in <= v4.35; spec 036 FR4).
#[inline]
pub fn pp_context_run_meta_m<T: Value>(
    ctx: lean_types::lean::data::pp_context::PPContext,
    x: Obj,
) -> Result<T, IoError> {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::meta::basic::run_meta_m(ctx, x) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::lean::meta::basic::run_meta_m(&ctx, x) // lean-calls: spec 036 FR4 (multi-version compat)
    })
}

/// Whether a root `Name.str` segment denotes an implementation detail (`Lean/Data/Name.lean`:
/// `Name.isImplementationDetail`, checking `"__"` prefix, not hygienic `inst._@._hyg.N`;
/// spec 036 FR4).
#[inline]
pub(crate) fn v435_root_segment_is_impl_detail(root: &str) -> bool {
    root.starts_with("__")
}

/// `<= v4.35` implementation of `LocalDeclKind.ofBinderName` (`Name.isImplementationDetail`:
/// root string segment starts with `"__"`, NOT `isInternalDetail` which also matches hygienic
/// `inst✝` names; spec 036 FR4).
#[inline]
#[allow(dead_code)]
pub(crate) fn v435_local_decl_kind_of_binder_name(binder_name: &Name) -> u8 {
    use lean_types::init::prelude::NameView;
    let mut cur = binder_name;
    loop {
        match cur.view() {
            NameView::Anonymous => break 0,
            NameView::Str { pre, str } => {
                if matches!(pre.view(), NameView::Anonymous) {
                    break u8::from(v435_root_segment_is_impl_detail(str.as_str()));
                }
                cur = pre;
            }
            NameView::Num { pre, .. } => cur = pre,
        }
    }
}

/// `Lean.LocalDeclKind.ofBinderName` (>= v4.36); in <= v4.35 mirrors
/// `Lean/Elab/BindersUtil.lean` (`if binderName.isImplementationDetail then .implDetail else .default`,
/// where `Name.isImplementationDetail` checks if the root string segment starts with `"__"`)
/// (spec 036 FR4).
#[inline]
pub fn local_decl_kind_of_binder_name(binder_name: &Name) -> u8 {
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::local_context::of_binder_name(binder_name) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        v435_local_decl_kind_of_binder_name(binder_name)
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
        lean_calls::lean::core_m::set_options(ctx, opts) // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::environment::persistent_env_extension_modify_state( // lean-calls: spec 036 FR4 (multi-version compat)
            ext, env, f, async_mode, async_decl, bump_gen, log,
        )
    } else {
        lean_calls::lean::environment::persistent_env_extension_modify_state( // lean-calls: spec 036 FR4 (multi-version compat)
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
        lean_calls::lean::linter::deprecated::mk_since_hint(m, stx) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        Ok(crate::data::vocab::message::message_of_format(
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
        lean_calls::init::system::uri::file_uri_to_path_q(uri.clone()) // lean-calls: spec 036 FR4 (multi-version compat)
    } else {
        lean_calls::init::system::uri::file_uri_to_path_q(uri) // lean-calls: spec 036 FR4 (multi-version compat)
    })
}

#[cfg(test)]
mod tests {
    use super::v435_root_segment_is_impl_detail;

    /// spec 036 FR4: `LocalDeclKind.ofBinderName` on <= v4.35 treats root `"__"` names as
    /// `implDetail` while keeping hygienic `inst` / `_x` binders as `default`.
    #[test]
    fn local_decl_kind_distinguishes_impl_detail_from_hygienic() {
        assert!(v435_root_segment_is_impl_detail("__do_lift"));
        assert!(v435_root_segment_is_impl_detail("__x"));
        assert!(!v435_root_segment_is_impl_detail("inst"));
        assert!(!v435_root_segment_is_impl_detail("_x"));
        assert!(!v435_root_segment_is_impl_detail(""));
    }
}
