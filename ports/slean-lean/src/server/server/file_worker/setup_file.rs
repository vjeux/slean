//! Port of `Lean.Server.FileWorker.SetupFile` (`src/Lean/Server/FileWorker/SetupFile.lean`):
//! `lake setup-file` for a document's header.

use crate::server::server::server_task::{io_as_task, wait};
use crate::server::support;
use lean_obj::closure::est_out;
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io::{Child, SpawnArgs, Stdio, StdioConfig};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::extra::DependencyBuildMode;
use lean_types::lean::server::file_worker::setup_file::{FileSetupResult, LakeSetupFileOutput};
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::lean::setup::ModuleHeader;
use lean_types::prelude::*;

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `Lean.Server.FileWorker.runLakeSetupFile m lakePath filePath header handleStderr` (IO): runs
/// `lake setup-file <file> -` with the header on its stdin, `handleStderr` on each stderr line.
pub fn run_lake_setup_file(
    m: &DocumentMeta,
    lake_path: FilePath,
    file_path: FilePath,
    header: ModuleHeader,
    handle_stderr: Obj,
) -> Result<LakeSetupFileOutput, IoError> {
    let mut args = vec![
        LString::new("setup-file"),
        file_path.to_string().clone(),
        LString::new("-"),
    ];
    if m.dependency_build_mode() == DependencyBuildMode::Never {
        args.push(LString::new("--no-build"));
        args.push(LString::new("--no-cache"));
    }
    let args = LArray::from_vec(args);
    let cfg = StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Piped);
    let spawn_args = SpawnArgs::mk(
        cfg.clone(),
        lake_path.to_string().clone(),
        args.clone(),
        LOption::none(),
        LArray::new(),
        true,
        false,
    );
    let lake_proc = lean_types::externs::init::system::io::spawn(spawn_args.clone())?;
    let pr = lean_types::externs::init::system::io::take_stdin(&cfg, lake_proc)?;
    let (stdin, lake_proc) = {
        let (stdin, lake_proc) = pr.view();
        (stdin.clone(), lake_proc.clone())
    };
    drop(pr);
    let j = ::lean_types::lean::setup::lean_inst_to_json_module_header_to_json::<
        crate::data::derive_rt::Rt,
    >(header);
    slean_init::system::init::system::io::handle_put_str_ln(
        &stdin,
        crate::data::data::json::compress(j),
    )?;
    // The last reference to the pipe: dropping it closes it, so that `lake` sees the end of its
    // input (Lean frees it here too).
    drop(stdin);
    let (lp, hs, a, child) = (
        Shared::new(lake_path.clone()),
        Shared::new(handle_stderr.clone()),
        Shared::new(args.clone()),
        Shared::new(lake_proc.clone()),
    );
    let act = crate::server::support::closure_fn(1, move |_| {
        est_out(
            run_lake_setup_file_process_stderr(
                lp.get(),
                hs.get().clone(),
                a.get(),
                child.get(),
                LString::new(""),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj),
        )
    });
    let stderr_task = io_as_task(act.into_obj());
    let out = slean_init::system::init::system::io::handle_read_to_end(lake_proc.stdout())?;
    let stdout = LString::new(out.as_str().trim_matches(is_whitespace));
    let stderr = match Except::<IoError, LString>::from_obj(wait(stderr_task)).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Err(a0.clone()),
        _ => unreachable!(),
    };
    let exit_code =
        lean_types::externs::init::system::io::child_wait(&cfg_after_take(&cfg), &lake_proc)?;
    Ok(LakeSetupFileOutput::mk(
        spawn_args, exit_code, stdout, stderr,
    ))
}

/// `{ cfg with stdin := .null }`: the configuration of the child once its stdin is taken.
fn cfg_after_take(cfg: &StdioConfig) -> StdioConfig {
    StdioConfig::mk(Stdio::Null, cfg.stdout(), cfg.stderr())
}

/// `Lean.Server.FileWorker.runLakeSetupFile.processStderr acc` (IO): the child's stderr lines,
/// each passed to `handleStderr`, concatenated.
pub fn run_lake_setup_file_process_stderr(
    _lake_path: &FilePath,
    handle_stderr: Obj,
    _args: &LArray<LString>,
    lake_proc: &Child,
    acc: LString,
) -> Result<LString, IoError> {
    let mut acc = acc.as_str().to_string();
    loop {
        let line = lean_types::externs::init::system::io::get_line(lake_proc.stderr())?;
        if line.as_str().is_empty() {
            return Ok(LString::new(&acc));
        }
        support::run_io(&handle_stderr, vec![line.clone().into_obj()])
            .map_err(IoError::from_obj)?;
        acc.push_str(line.as_str());
    }
}

/// The property of `lake setup-file`'s answer that names a file's native imports (spec 015 FR78): slean's
/// Lake adds it when there are some, and stock Lean's `ModuleSetup` has no such field.
pub const NATIVE_IMPORTS: &str = "sleanNativeImports";

/// The modules `setup`, `lake setup-file`'s answer, names in [`NATIVE_IMPORTS`].
fn native_imports(setup: &lean_types::lean::data::json::basic::Json) -> Vec<String> {
    use lean_types::lean::data::json::basic::JsonView;
    let key = LString::new(NATIVE_IMPORTS);
    let listed = crate::data::data::json::get_obj_val_d(setup.clone(), &key);
    let JsonView::Arr { elems } = listed.view() else {
        return Vec::new();
    };
    let name = |j: &lean_types::lean::data::json::basic::Json| match j.view() {
        JsonView::Str { s } => Some(s.as_str().to_string()),
        _ => None,
    };
    elems.iter().filter_map(name).collect()
}

/// `Lean.Server.FileWorker.setupFile m header handleStderr` (IO): the module's setup from
/// `lake setup-file`, or why there is none.
pub fn setup_file(
    m: DocumentMeta,
    header: ModuleHeader,
    handle_stderr: Obj,
) -> Result<FileSetupResult, IoError> {
    let Some(file_path) = slean_init::system::init::system::uri::file_uri_to_path_q(
        lean_obj::LString::clone(m.uri()),
    )
    .get()
    .cloned() else {
        // Untitled files have no lakefile.
        return Ok(FileSetupResult::no_lakefile());
    };
    let lake_path = crate::data::util::misc::determine_lake_path()?;
    if !slean_init::system::init::system::io::path_exists(&lake_path) {
        return Ok(FileSetupResult::no_lakefile());
    }
    let result = run_lake_setup_file(&m, lake_path, file_path, header, handle_stderr)?;
    let sa = result.spawn_args();
    let mut parts = vec![sa.cmd().as_str().to_string()];
    parts.extend(sa.args().iter().map(|a| a.as_str().to_string()));
    let cmd_str = parts.join(" ");
    match result.exit_code() {
        0 => {
            let parsed = crate::data::data::json_parse::parse(result.stdout().clone());
            let setup = match parsed.view() {
                ExceptView::Ok { a0: j } => {
                    match ::lean_types::lean::setup::lean_inst_from_json_module_setup_from_json::<
                        crate::data::derive_rt::Rt,
                    >(j.clone())
                    .view()
                    {
                        ExceptView::Ok { a0 } => Some(a0.clone()),
                        _ => None,
                    }
                }
                _ => None,
            };
            // spec 015 FR78: the precompiled imports, which slean's Lake builds no library of.
            let natives = match parsed.view() {
                ExceptView::Ok { a0: j } => native_imports(j),
                _ => Vec::new(),
            };
            crate::compiler_ir::compiler::init_attr::set_native_imports(natives);
            let Some(setup) = setup else {
                return Ok(FileSetupResult::error(LString::new(&format!(
                    "Invalid output from `{}`:\n{}\nstderr:\n{}",
                    cmd_str,
                    result.stdout().as_str(),
                    result.stderr().as_str()
                ))));
            };
            for lib in setup.dynlibs().iter() {
                crate::env::load_dynlib::load_dynlib(lib.clone())?;
            }
            Ok(FileSetupResult::success(setup))
        }
        // Lake's exit code for "no lakefile".
        2 => Ok(FileSetupResult::no_lakefile()),
        // Lake's exit code for `--no-build`.
        3 => Ok(FileSetupResult::imports_out_of_date()),
        _ => Ok(FileSetupResult::error(LString::new(&format!(
            "`{}` failed:\n{}\nstderr:\n{}",
            cmd_str,
            result.stdout().as_str(),
            result.stderr().as_str()
        )))),
    }
}
