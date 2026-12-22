//! The compilation `leanir` resumes (`src/LeanIR.lean`): the declarations `lean` postponed, each
//! compiled in `CoreM` with its traces turned into messages, and the C code of the module.

use crate::leanir::import::core_run;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{LeanEnvironment as Environment, PersistentEnvExtension};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use slean_lean::core::rt::core_m::CoreOps as _;
use slean_rt::containers::tree_map::TreeMapExt as _;

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;

lean_obj::import! {
    /// `SimplePersistentEnvExtension.setState ext env s`.
    fn simple_set_state(ext: Obj, env: Environment, s: Obj) -> Environment = "l_Lean_SimplePersistentEnvExtension_setState___redArg";
}

/// `addTraceAsMessages` in `CoreM` (slean-data's port at `CoreM`'s instances, as slean-env's
/// `wrapAsyncAsSnapshot` runs it).
fn add_trace_as_messages(m: &mut CoreM<'_>) -> Result<Obj, Exception> {
    use slean_lean::lean_globals::lean::core_m as c;
    let act = slean_lean::data::util::trace::add_trace_as_messages(
        c::INST_MONAD_OPTIONS_CORE_M.get().clone(),
        c::INST_MONAD_CORE_M.get().clone(),
        c::INST_MONAD_REF_CORE_M.get().clone(),
        c::INST_MONAD_LOG_CORE_M.get().clone(),
        c::INST_MONAD_TRACE_CORE_M.get().clone(),
    );
    lean_obj::closure::Closure::from_obj(act)
        .into_call(m, vec![])
        .map_err(Exception::from_obj)
}

/// `logError msg` in `CoreM` (Lean/Log.lean: `log msg .error`).
fn log_error(m: &mut CoreM<'_>, msg: Obj) -> Result<Obj, Exception> {
    slean_lean::core::rt::log::log_error(m, lean_types::lean::message::MessageData::from_obj(msg))?;
    Ok(Obj::boxed(0))
}

fn eprint_messages(msgs: &lean_types::lean::message::MessageLog) -> IoResult<()> {
    use lean_types::lean::message::MessageLogApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let mut err = Ok(());
    msgs.unreported().foldl((), |(), msg| {
        if err.is_ok() {
            let s =
                slean_lean::data::vocab::message_format::message_to_string_full(msg.clone(), false);
            err = crate::leanir::leanir::eprintln(s.as_str());
        }
    });
    err
}

/// The module's postponed declarations compiled (`resumeCompilation`) in `CoreM` over
/// `{ fileName := irFile, fileMap := default, options := opts }` and `{ env }`; the messages
/// printed as they come; an exception other than an interrupt logged. Returns the environment and
/// whether errors were logged.
pub(crate) fn compile_postponed(
    env: Environment,
    ir_file: &str,
    opts: &Options,
    mod_idx: &Nat,
) -> IoResult<(Environment, bool)> {
    use lean_types::lean::core_m::StateApi as _;
    let ext = slean_lean::lean_globals::lean::compiler::lcnf::main::POSTPONED_COMPILE_DECLS_EXT
        .get()
        .clone();
    let decls = slean_lean::env::environment::get_module_entries(
        lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(1)),
        &PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone()),
        &env,
        mod_idx,
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_EXPORTED),
    );
    let decls: Vec<Obj> = decls.iter().cloned().collect();
    let (r, s) = core_run(env, ir_file, opts, Nat::from_u64(0), |m| -> IoResult<()> {
        let body = |m: &mut CoreM<'_>| -> Result<IoResult<()>, Exception> {
            // The postponed declarations by name, as the extension's state.
            let mut map =
                lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::from_obj(
                    Obj::boxed(1),
                );
            for e in &decls {
                for n in decl_names(e).iter() {
                    map = map.insert(
                        |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
                        n.clone(),
                        e.clone(),
                    );
                }
            }
            let ext2 = ext.clone();
            m.modify_env(|env| simple_set_state(ext2, env, map.into_obj()));
            for e in &decls {
                for n in decl_names(e).iter() {
                    let opts = m.options().clone();
                    let r =
                        slean_lean::compiler::lcnf::main_decls::driver_entries::resume_compilation(
                            m,
                            n.clone(),
                            opts,
                        );
                    add_trace_as_messages(m)?;
                    r?;
                }
                let log = slean_lean::env::core_m_ops::get_and_empty_message_log(m)?;
                if let Err(e) = eprint_messages(&log) {
                    return Ok(Err(e));
                }
            }
            Ok(Ok(()))
        };
        match body(m) {
            Ok(r) => r,
            Err(e) => {
                if !slean_lean::env::exception::is_interrupt(&e) {
                    let msg = slean_lean::env::exception::to_message_data(e.clone());
                    // `logError` in `CoreM` does not throw.
                    let _ = log_error(m, msg.into_obj());
                }
                Ok(())
            }
        }
    });
    r?;
    eprint_messages(s.messages())?;
    let failed = slean_lean::data::vocab::message::has_errors(s.messages());
    Ok((s.env().clone(), failed))
}

/// `getModuleEntries`' default level: `OLeanLevel.exported`.
const OLEAN_EXPORTED: u8 = 0;

/// `PostponedCompileDecls.declNames`.
fn decl_names(e: &Obj) -> LArray<Name> {
    LArray::<Name>::cast_ref(e.ctor().expect("a PostponedCompileDecls").field(0)).clone()
}

/// `Compiler.LCNF.emitC modName |>.toIO' { fileName := irFile, fileMap := default } { env }`.
pub(crate) fn emit_c(env: Environment, mod_name: Name, ir_file: &str) -> IoResult<LString> {
    let opts = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let init = lean_types::externs::init::system::io::get_num_heartbeats();
    let (r, _) = core_run(env, ir_file, &opts, init, |m| {
        slean_lean::compiler::lcnf::impure::emit_c::emit_c(m, mod_name)
    });
    r.map_err(|e| {
        let msg = slean_lean::data::vocab::message_format::message_to_string(
            slean_lean::env::exception::to_message_data(e.clone()),
        );
        slean_init::system::init::system::io_error::user_error(msg)
    })
}

#[allow(dead_code)]
fn _value(_: impl Value) {}
