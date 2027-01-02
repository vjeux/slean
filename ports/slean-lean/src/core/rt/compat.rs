//! Compile-time Lean version adapters (`slean-core::rt::compat`) for ports whose signature changed
//! across Lean `v4.33`–`v4.37` (spec 036 FR4): each calls the port, its values retyped.

use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{AsyncMode, EnvExtension, LeanEnvironment};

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

    ::lean_obj::retype_result(crate::env::environment::register_env_extension(
        mk_initial, replay_q, async_mode, name, track_gen, log_writes,
    ))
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

    ::lean_obj::retype(crate::env::environment::get_state_unsafe_export(
        ::lean_obj::retype_ref(inst),
        ::lean_obj::retype_ref(ext),
        env,
        async_mode,
        async_decl,
        gen_recorded,
    ))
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

/// `System.Uri.fileUriToPath?` (owned `LString` in >= v4.36, `&LString` in <= v4.35; spec 036 FR4).
#[inline]
pub fn file_uri_to_path_q(
    uri: &lean_obj::LString,
) -> lean_types::Option<lean_types::init::system::file_path::FilePath> {
    slean_init::system::init::system::uri::file_uri_to_path_q(uri.clone())
}
