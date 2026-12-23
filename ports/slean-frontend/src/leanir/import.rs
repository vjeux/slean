//! `main`'s body after the setup file is read (`src/LeanIR.lean`): the options, the import of the
//! module (all of its private data, the IR of every module), the extensions `lean_initialize_minimal`
//! leaves uninitialized, the postponed compilation in `CoreM`, and the outputs.

use crate::leanir::leanir::{eprintln, mk_ir_data, mk_ir_sig_data, set_config_option};
use lean_obj::closure::Closure;
use lean_obj::monad::{Io, Layer};
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{LeanEnvironment as Environment, OLeanLevel};
use lean_types::lean::setup::{Import, ModuleSetup};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_lean::core::rt::core_m::CoreOps as _;

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;

fn user_error(msg: &str) -> IoError {
    slean_init::system::init::system::io_error::user_error(LString::new(msg))
}

lean_obj::import! {
    /// `Lean.Option.set opts opt val` over a `KVMap.Value` instance.
    fn option_set(inst: Obj, opts: Options, opt: Obj, val: Obj) -> Options = "l_Lean_Option_set___redArg";
}

lean_obj::global! {
    pub static INST_VALUE_BOOL: Obj = "l_Lean_KVMap_instValueBool";
    pub static INST_VALUE_NAT: Obj = "l_Lean_KVMap_instValueNat";
}

/// `opt.set opts v` for a `Bool` option.
fn set_bool(opts: Options, opt: &Obj, v: bool) -> Options {
    option_set(
        INST_VALUE_BOOL.get().clone(),
        opts,
        opt.clone(),
        Obj::boxed(usize::from(v)),
    )
}

/// `opt.set opts v` for a `Nat` option.
fn set_nat(opts: Options, opt: &Obj, v: u64) -> Options {
    option_set(
        INST_VALUE_NAT.get().clone(),
        opts,
        opt.clone(),
        Nat::from_u64(v).into_obj(),
    )
}
/// `profileitIO category opts act`: `act`, timed under the profiler's options.
fn profileit_io<T: Value>(
    category: &str,
    opts: &Options,
    act: impl FnOnce() -> IoResult<T> + Send + 'static,
) -> IoResult<T> {
    let act = slean_base::sync::Mutex::new(Some(act));
    let c = Closure::from_fn(1, move |_| {
        let f = act
            .lock()
            .ok()
            .and_then(|mut a| a.take())
            .expect("profileitIO runs its action once");
        lean_obj::closure::est_out(f().map(Value::into_obj).map_err(Value::into_obj))
    });
    ::lean_obj::retype_result(
        slean_lean::data::util::profile::profileit_io_unsafe(
            &LString::new(category),
            opts,
            c.into_obj(),
            Name::anonymous(),
        )
        .map(T::from_obj),
    )
}

lean_obj::import! {
    /// `Lean.withImporting act` (`IO`): `act` with the importing flag set.
    fn with_importing_raw(a: Obj, act: Obj) -> Obj = "l_Lean_withImporting___boxed"(a, act, _);
}

/// `withImporting act`.
fn with_importing<T: Value>(act: impl FnOnce() -> IoResult<T> + Send + 'static) -> IoResult<T> {
    let act = slean_base::sync::Mutex::new(Some(act));
    let c = Closure::from_fn(1, move |_| {
        let f = act
            .lock()
            .ok()
            .and_then(|mut a| a.take())
            .expect("withImporting runs its action once");
        lean_obj::closure::est_out(f().map(Value::into_obj).map_err(Value::into_obj))
    });
    match lean_obj::closure::decode_est_out(with_importing_raw(Obj::boxed(0), c.into_obj())) {
        Ok(v) => Ok(T::from_obj(v)),
        Err(e) => Err(IoError::from_obj(e)),
    }
}

/// The module, all of its private data and every module's IR: `importModulesCore` (exported
/// global level, IR signatures) with the module's IR phases set to `runtime`, then
/// `finalizeImport` (the environment leaked, extensions not loaded). With whether the module's data was
/// read from a pack (1, else 0).
fn import_env(
    setup: &ModuleSetup,
    mod_name: &Name,
    opts: &Options,
) -> IoResult<Prod<Environment, Obj>> {
    use lean_types::lean::environment::{ImportStateApi as _, ImportedModuleApi as _};
    use lean_types::lean::setup::ModuleSetupApi as _;
    use slean_rt::containers::HashMapExt as _;
    let imports = LArray::from_vec(vec![Import::mk(mod_name.clone(), true, true, false)]);
    let st = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(
        slean_lean::lean_globals::lean::environment::INST_INHABITED_IMPORT_STATE_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let st = lean_types::init::system::st::Ref::<Obj, lean_types::lean::environment::ImportState>::from_obj(st.into_obj());
    slean_lean::env::module_data::import_modules_core(
        &imports,
        OLeanLevel::Exported,
        setup.import_arts().clone().into_obj(),
        true,
        true,
        &st,
    )?;
    let s = lean_types::externs::init::system::st::r_ref_get_(&st);
    let own = s.module_name_map().get(mod_name);
    let in_pack = own.is_some_and(|m| {
        let data: Vec<&Obj> = m.parts().iter().map(|part| part.fst().as_obj()).collect();
        let packs = slean_lean::env::pack_read::packs_read(&data);
        packs.iter().any(Option::is_some)
    });
    let s = crate::leanir::exts::set_ir_phases_runtime(s, mod_name);
    // `isModule := level != .private`, so true at the exported level.
    let env = slean_lean::env::module_data::finalize_import(
        &s,
        imports,
        opts.clone(),
        0,
        true,
        false,
        lean_types::lean::environment::OLeanLevel::Exported,
        true,
        true,
    )?;
    Ok(Prod::new(env, Obj::boxed(usize::from(in_pack))))
}

pub(crate) fn run(
    setup: ModuleSetup,
    ir_file: &str,
    c_file: &str,
    opt_args: &[String],
) -> IoResult<u32> {
    use lean_types::lean::setup::ModuleSetupApi as _;
    let mod_name = setup.name().clone();
    let mut print_stats = false;
    let mut opts = slean_lean::data::util::lean_options::to_options(setup.options().clone());
    for arg in opt_args {
        if arg == "--stat" {
            print_stats = true;
        } else {
            opts = set_config_option(opts, arg)?;
        }
    }
    opts = set_bool(
        opts,
        slean_lean::lean_globals::lean::compiler::options::IN_LEAN_IR
            .get()
            .as_obj(),
        true,
    );
    opts = set_nat(
        opts,
        slean_lean::lean_globals::lean::core_m::MAX_HEARTBEATS
            .get()
            .as_obj(),
        0,
    );
    slean_lean::data::util::path::init_search_path_internal()?;
    let imported = {
        let (setup, mod_name, opts2) = (
            Shared::new(setup.clone()),
            Shared::new(mod_name.clone()),
            Shared::new(opts.clone()),
        );
        profileit_io("import", &opts, move || {
            with_importing(move || import_env(setup.get(), mod_name.get(), opts2.get()))
        })?
    };
    let (env, in_pack) = (imported.fst().clone(), imported.snd().unbox() == Some(1));
    let env = slean_lean::env::environment::set_main_module(env, mod_name.clone());
    let env = slean_lean::compiler_ir::compiler::mod_pkg_ext::environment_set_module_package(
        setup.package_q().clone(),
        env,
    );
    let env = crate::leanir::exts::init_extensions(env)?;
    let Some(mod_idx) = slean_lean::env::environment::get_module_idx_q(&env, &mod_name)
        .get()
        .cloned()
    else {
        return Err(user_error(&format!(
            "module '{}' not found",
            slean_init::core_data::init::data::to_string::name::name_to_string(
                mod_name.clone(),
                true
            )
            .as_str()
        )));
    };
    let env = crate::leanir::exts::add_extern_sigs(env, &mod_idx);
    let env = crate::leanir::exts::fill_decl_map(env, &mod_idx);
    let env = crate::leanir::exts::with_module_imports(env, &mod_idx);
    let (env, failed) = crate::leanir::compile::compile_postponed(env, ir_file, &opts, &mod_idx)?;
    if failed {
        return Ok(1);
    }
    // Save, basing `.ir` on top of `.ir.sig`.
    let ir_sig_file = slean_init::system::init::system::file_path::add_extension(
        FilePath::mk(LString::new(ir_file)),
        &LString::new("sig"),
    );
    let parts = LArray::from_vec(vec![
        Prod::new(ir_sig_file, mk_ir_sig_data(&env)?),
        Prod::new(FilePath::mk(LString::new(ir_file)), mk_ir_data(&env)?),
    ]);
    let main = slean_lean::env::environment::main_module(&env);
    slean_lean::env::module_data::write_module_code(&main, &parts, in_pack)?;
    let out = match lean_types::externs::init::system::io::mk(
        &FilePath::mk(LString::new(c_file)),
        IO_MODE_WRITE,
    ) {
        Ok(h) => h,
        Err(_) => {
            eprintln(&format!("failed to create '{c_file}'"))?;
            return Ok(1);
        }
    };
    {
        let (env, mod_name, out) = (
            Shared::new(env.clone()),
            Shared::new(mod_name.clone()),
            Shared::new(out),
        );
        let ir_file = ir_file.to_string();
        profileit_io("C code generation", &opts, move || -> IoResult<Obj> {
            let data = crate::leanir::compile::emit_c(
                env.get().clone(),
                mod_name.get().clone(),
                &ir_file,
            )?;
            lean_types::externs::init::system::io::write(
                out.get(),
                &lean_types::externs::init::prelude::string_to_byte_array(data.clone()),
            )?;
            Ok(Obj::boxed(0))
        })?;
    }
    lean_types::externs::lean::util::profile::display_cumulative_profiling_times();
    if print_stats {
        slean_lean::env::environment::display_stats(env)?;
    }
    Ok(0)
}

/// `IO.FS.Mode.write`.
const IO_MODE_WRITE: u8 = 1;

/// The `Core.Context` of `{ fileName, fileMap := default, options }` and `CoreM.run`'s
/// `withConsistentCtx` (the inherited trace options read; `withOptions id`).
pub(crate) fn core_run<R>(
    env: Environment,
    file_name: &str,
    opts: &Options,
    init_heartbeats: Nat,
    f: impl for<'b> FnOnce(&mut CoreM<'b>) -> R,
) -> (R, lean_types::lean::core_m::State) {
    use lean_types::lean::core_m::{ColdApi as _, Context, ContextApi as _, State};
    let cold = lean_types::lean::core_m::Cold::mk(
        LString::new(file_name),
        slean_lean::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        opts.clone(),
        Nat::from_u64(1000),
        Name::anonymous(),
        lean_types::List::from_vec(Vec::new()),
        init_heartbeats,
        slean_lean::env::core_m::get_max_heartbeats(opts),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(
            lean_types::externs::init::system::st::r_ref_get_(
                &lean_types::init::system::st::Ref::<Obj, Obj>::from_obj(
                    slean_lean::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
                        .get()
                        .clone(),
                ),
            ),
        ),
    );
    let flags = slean_lean::env::core_m::option_flags_of_options(opts);
    let ctx: Context = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::from_u64(0),
        lean_types::init::prelude::Syntax::from_obj(Obj::boxed(0)),
        flags,
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    let state = crate::leanir::exts::core_state_of_env(env);
    let (r, s) = Layer::run(&ctx, state, Io::new(), |m| {
        use lean_obj::monad::MonadHandle as _;
        let mut m = m.reborrow();
        m.with_options_unrestricted(|o| o, f)
    });
    (r, State::from_obj(s.into_obj()))
}
