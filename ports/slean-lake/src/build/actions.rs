//! Port of Lake's `Lake.Build.Actions` (`src/lake/Lake/Build/Actions.lean`): the external
//! commands that build Lean artifacts (`leanir`, the C compiler and linker, `ar`, `curl`, `tar`)
//! and the response files of long command lines. `compileLeanModule` (Lean's JSON messages) is
//! the original's. Lake code is not under a heartbeat budget.
//!
//! `LogIO` functions take the log and return the `EResult` (crate::util::elog).

#![forbid(unsafe_code)]

use crate::util::elog::{Failed, Log};
use crate::util::path_ops::add_extension;
use crate::util::proc::proc_in;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi};
use lean_types::{List, Prod};

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `{cmd, args, env}` with the other `SpawnArgs` fields at their defaults (inherited standard
/// streams and environment, no working directory, no new session).
fn spawn(cmd: &str, args: Vec<String>, env: Vec<(&str, String)>) -> SpawnArgs {
    let cfg = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    let args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect());
    let env = env
        .into_iter()
        .map(|(k, v)| Prod::new(LString::new(k), LOption::some(LString::new(&v))))
        .collect();
    SpawnArgs::mk(
        cfg,
        LString::new(cmd),
        args,
        LOption::none(),
        LArray::from_vec(env),
        true,
        false,
    )
}

/// spec 031 FR66, spec 044 FR1: `lean args` with `env` run as a session of a worker, as
/// `IO.Process.output` reports it; `None` when the module's `lean` must be spawned (on Linux, a
/// session of the per-user session server of the build's environment, spec 044 FR23): no worker
/// ran it, or its
/// output is not UTF-8 (which `IO.Process.output` reports as an error, which the spawned `lean` then
/// gives).
fn worker_output(
    lean: &str,
    args: &[String],
    env: &[(&str, String)],
) -> Option<lean_types::init::system::io::Output> {
    use lean_types::init::system::io::OutputApi as _;
    let ran = crate::build::lake_workers::run(lean, args, env)?;
    let stdout = String::from_utf8(ran.stdout).ok()?;
    let stderr = String::from_utf8(ran.stderr).ok()?;
    Some(lean_types::init::system::io::Output::mk(
        ran.exit,
        LString::new(&stdout),
        LString::new(&stderr),
    ))
}

/// spec 031 FR115: a module's name as the build's schedule knows it
/// ([`crate::build::lake_workers::schedule`]).
pub(crate) fn module_key(name: &lean_types::init::prelude::Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(name.clone(), false)
        .as_str()
        .to_string()
}

/// `SearchPath.toString`: the directories joined with the platform's separator.
fn search_path(dirs: &List<FilePath>) -> String {
    let sep = if cfg!(windows) { ";" } else { ":" };
    dirs.iter().map(s).collect::<Vec<_>>().join(sep)
}

fn create_parent_dirs(log: &mut Log, p: &FilePath) -> Result<(), Failed> {
    log.io(crate::util::io::create_parent_dirs(p.clone()))
}

fn run(log: Obj, body: impl FnOnce(&mut Log) -> Result<Obj, Failed>) -> Obj {
    let mut log = Log::of(log);
    let r = body(&mut log);
    log.finish(r)
}

fn unit(r: Result<(), Failed>) -> Result<Obj, Failed> {
    r.map(|()| Obj::boxed(0))
}

/// `Lake.compileO oFile srcFile moreArgs compiler`.
#[lean_obj::lean_export("Lake.compileO", world, boxed)]
pub fn compile_o(
    o: FilePath,
    src: FilePath,
    more: &LArray<LString>,
    compiler: FilePath,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &o)?;
        let mut args = vec!["-c".to_string(), "-o".to_string(), s(&o), s(&src)];
        args.extend(more.iter().map(|a| a.as_str().to_string()));
        unit(proc_in(
            log,
            &spawn(&s(&compiler), args, vec![]),
            false,
            &LOption::none(),
        ))
    })
}

/// `mkArgs`: the arguments in a response file `basePath.rsp`, each quoted with `\` and `"`
/// escaped, and `@` it as the only argument.
fn mk_args_in<'a>(
    log: &mut Log,
    base: &FilePath,
    args: impl Iterator<Item = &'a str>,
) -> Result<Vec<String>, Failed> {
    let rsp = add_extension(&s(base), "rsp");
    let rsp_path = FilePath::mk(LString::new(&rsp));
    let h = log.io(lean_types::externs::init::system::io::mk(&rsp_path, 1))?;
    for arg in args {
        let mut line = String::from("\"");
        for c in arg.chars() {
            if c == '\\' || c == '"' {
                line.push('\\');
            }
            line.push(c);
        }
        line.push_str("\"\n");
        log.io(lean_types::externs::init::system::io::put_str(
            &h,
            &LString::new(&line),
        ))?;
    }
    Ok(vec![format!("@{rsp}")])
}

/// `Lake.mkArgs basePath args`.
#[lean_obj::lean_export("Lake.mkArgs", world, boxed)]
pub fn mk_args(base: FilePath, args: &LArray<LString>, log: Obj) -> Obj {
    run(log, |log| {
        let r = mk_args_in(log, &base, args.iter().map(|a| a.as_str()))?;
        let r: Vec<LString> = r.iter().map(|a| LString::new(a)).collect();
        Ok(LArray::from_vec(r).into_obj())
    })
}

/// `Lake.compileStaticLib libFile oFiles ar thin`: `ar rcs [--thin]` of a fresh archive.
#[lean_obj::lean_export("Lake.compileStaticLib", world, boxed)]
pub fn compile_static_lib(
    lib: FilePath,
    o_files: LArray<FilePath>,
    ar: FilePath,
    thin: bool,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &lib)?;
        log.io(crate::util::io::remove_file_if_exists(&lib))?;
        let mut args = vec!["rcs".to_string()];
        if thin {
            args.push("--thin".to_string());
        }
        args.push(s(&lib));
        let files: Vec<String> = o_files.iter().map(s).collect();
        args.extend(mk_args_in(log, &lib, files.iter().map(String::as_str))?);
        unit(proc_in(
            log,
            &spawn(&s(&ar), args, vec![]),
            false,
            &LOption::none(),
        ))
    })
}

fn deployment_env(ver: &LOption<LString>) -> Vec<(&'static str, String)> {
    match ver.get() {
        Some(v) => vec![("MACOSX_DEPLOYMENT_TARGET", v.as_str().to_string())],
        None => vec![],
    }
}

fn link(
    log: &mut Log,
    out: &FilePath,
    head: Vec<String>,
    link_args: &LArray<LString>,
    linker: &FilePath,
    ver: &LOption<LString>,
) -> Result<Obj, Failed> {
    create_parent_dirs(log, out)?;
    let mut args = head;
    args.extend(mk_args_in(log, out, link_args.iter().map(|a| a.as_str()))?);
    let args = spawn(&s(linker), args, deployment_env(ver));
    unit(proc_in(log, &args, false, &LOption::none()))
}

/// `Lake.compileSharedLib libFile linkArgs linker macosxDeploymentTarget?`.
#[lean_obj::lean_export("Lake.compileSharedLib", world, boxed)]
pub fn compile_shared_lib(
    lib: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    run(log, |log| {
        let head = vec!["-shared".to_string(), "-o".to_string(), s(&lib)];
        link(log, &lib, head, link_args, &linker, &ver)
    })
}

/// `Lake.compileExe binFile linkArgs linker macosxDeploymentTarget?`, the link planned for slean's
/// toolchain first (spec 035 FR10: a program importing Lean or Lake on slean's `libleanshared`,
/// with its shim beside it).
#[lean_obj::lean_export("Lake.compileExe", world, boxed)]
pub fn compile_exe(
    bin: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &bin)?;
        let mut raw = vec!["-o".to_string(), s(&bin)];
        raw.extend(link_args.iter().map(|a| a.as_str().to_string()));
        let planned = slean_ir::exe_link::plan(&raw).map_err(|e| log.error(&e))?;
        // spec 017 DEC-10: on Linux the toolchain's `ld.lld` links it, as its C compiler runs it.
        if let Some(argv) =
            slean_ir::exe_link::lld_link(std::path::Path::new(&s(&linker)), &planned)
        {
            let args = mk_args_in(log, &bin, argv[1..].iter().map(String::as_str))?;
            let args = spawn(&argv[0], args, deployment_env(&ver));
            return unit(proc_in(log, &args, false, &LOption::none()));
        }
        let mut args = planned[..2].to_vec();
        args.extend(mk_args_in(
            log,
            &bin,
            planned[2..].iter().map(String::as_str),
        )?);
        let args = spawn(&s(&linker), args, deployment_env(&ver));
        unit(proc_in(log, &args, false, &LOption::none()))
    })
}

/// `Lake.download url file headers`: `curl` (or `CURL`) into a fresh file.
#[lean_obj::lean_export("Lake.download", world, boxed)]
pub fn download(url: LString, file: FilePath, headers: &LArray<LString>, log: Obj) -> Obj {
    run(log, |log| {
        {
            if slean_init::system::init::system::io::path_exists(&file) {
                log.io(lean_types::externs::init::system::io::remove_file(&file))?;
            } else {
                create_parent_dirs(log, &file)?;
            }
        };
        let mut args: Vec<String> = ["-s", "-S", "-f", "-o"].map(String::from).to_vec();
        args.extend([s(&file), "-L".to_string(), url.as_str().to_string()]);
        for h in headers.iter() {
            args.extend(["-H".to_string(), h.as_str().to_string()]);
        }
        let curl = lean_types::externs::init::system::io::get_env(&LString::new("CURL"))
            .get()
            .map_or("curl".to_string(), |c| c.as_str().to_string());
        unit(proc_in(
            log,
            &spawn(&curl, args, vec![]),
            true,
            &LOption::none(),
        ))
    })
}

/// `Lake.untar file dir gzip`.
#[lean_obj::lean_export("Lake.untar", world, boxed)]
pub fn untar(file: FilePath, dir: FilePath, gzip: bool, log: Obj) -> Obj {
    run(log, |log| {
        log.io(slean_init::system::init::system::io::create_dir_all(
            dir.clone(),
        ))?;
        let opts = if gzip { "-xvvz" } else { "-xvv" };
        let args = vec![
            opts.to_string(),
            "-f".to_string(),
            s(&file),
            "-C".to_string(),
            s(&dir),
        ];
        unit(proc_in(
            log,
            &spawn("tar", args, vec![]),
            true,
            &LOption::none(),
        ))
    })
}

/// `Lake.tar dir file gzip excludePaths`.
#[lean_obj::lean_export("Lake.tar", world, boxed)]
pub fn tar(dir: FilePath, file: FilePath, gzip: bool, exclude: &LArray<FilePath>, log: Obj) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &file)?;
        let mut args = vec!["-cvv".to_string()];
        if gzip {
            args.push("-z".to_string());
        }
        args.extend(exclude.iter().map(|p| format!("--exclude={}", s(p))));
        args.extend([
            "-f".to_string(),
            s(&file),
            "-C".to_string(),
            s(&dir),
            ".".to_string(),
        ]);
        let env = if cfg!(target_os = "macos") {
            vec![("COPYFILE_DISABLE", "true".to_string())]
        } else {
            vec![]
        };
        unit(proc_in(
            log,
            &spawn("tar", args, env),
            true,
            &LOption::none(),
        ))
    })
}

lean_obj::global! {
    pub static POSTPONE_COMPILE: Obj = "l_Lean_Compiler_compiler_postponeCompile";
}

lean_obj::import! {
    /// `Lean.LeanOptions.toOptions`.
    fn lean_options_to_options(o: Obj) -> Obj = "l_Lean_LeanOptions_toOptions";
    /// `ToJson ModuleSetup` (derived).
    fn module_setup_to_json(s: Obj) -> lean_types::lean::data::json::basic::Json = "l_Lean_instToJsonModuleSetup_toJson";
}

/// `Lean.Option.get opts opt` of a Boolean option: its `DataValue.ofBool` (constructor 1) in the
/// options' map, else its default.
fn bool_option(opts: &Obj, opt: &Obj) -> bool {
    use lean_types::init::prelude::Name;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let o = opt.ctor().expect("an Option");
    let name = Name::cast_ref(o.field(0));
    let default = o.field(1).unbox() == Some(1);
    let map = TreeMap::<Name, Obj>::cast_ref(opts.ctor().expect("an Options").field(0));
    match map.get(slean_rt::containers::name::quick_cmp, name) {
        Some(v) => match v.ctor() {
            Some(c) if c.tag() == 1 => c.u8(0) != 0,
            _ => default,
        },
        None => default,
    }
}

/// `Lake.compileLeanModule leanFile relLeanFile setup setupFile arts leanArgs leanPath lean`:
/// write the module's setup file, run `lean` on the file with the artifacts' output options and
/// `--json`, and log its messages (with the file shown by its relative path) and any other
/// output. A `ModuleSetup` holds `name`, `package?`, `imports?`, `importArts`, `dynlibs`,
/// `plugins` and `options`, then the byte `isModule`; `ModuleArtifacts` its optional `lean?`,
/// `olean?`, `oleanServer?`, `oleanPrivate?`, `ilean?`, `irSig?`, `ir?`, `c?` and `bc?` paths.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.compileLeanModule", world, boxed)]
pub fn compile_lean_module(
    lean_file: FilePath,
    rel_lean_file: FilePath,
    setup: lean_types::lean::setup::ModuleSetup,
    setup_file: FilePath,
    arts: lean_types::lean::setup::ModuleArtifacts,
    lean_args: LArray<LString>,
    lean_path: List<FilePath>,
    lean: FilePath,
    leanir: FilePath,
    log: Obj,
) -> Obj {
    run(log, |log| {
        let mut args: Vec<String> = lean_args.iter().map(|a| a.as_str().to_string()).collect();
        args.push(s(&lean_file));
        let art = |i: usize| -> Option<FilePath> {
            LOption::<FilePath>::cast_ref(arts.as_obj().ctor().expect("ModuleArtifacts").field(i))
                .get()
                .cloned()
        };
        let out_arg = |log: &mut Log, args: &mut Vec<String>, i: usize, flag: &str| {
            if let Some(f) = art(i) {
                create_parent_dirs(log, &f)?;
                args.push(flag.to_string());
                args.push(s(&f));
            }
            Ok::<(), Failed>(())
        };
        // spec 017 FR45: in native mode `lean` writes the module as its own `.slean` (all its parts),
        // in place of the `.olean` files, which are removed (`lean` reads a module's own `.slean`
        // only when its `.olean` does not exist).
        let native = matches!(art(1), Some(_) if crate::build::native_slean::enabled());
        match art(1) {
            Some(o) if native => {
                for f in crate::build::native_slean::olean_files(&o) {
                    // spec 031 FR117: a part's hash its module's pack holds (spec 017 FR60)
                    // is cleared there.
                    if slean_pack::lake_traces::clear(&f) {
                        continue;
                    }
                    crate::plan::obs::mutate("remove", std::path::Path::new(&f));
                    let _ = std::fs::remove_file(f);
                }
                let out = crate::build::native_slean::output_file(&o);
                crate::build::local_pack::note_module_built(std::path::Path::new(&s(&out)));
                create_parent_dirs(log, &out)?;
                args.push("-o".to_string());
                args.push(s(&out));
            }
            _ => out_arg(log, &mut args, 1, "-o")?,
        }
        out_arg(log, &mut args, 4, "-i")?;
        let sc = setup.as_obj().ctor().expect("a ModuleSetup");
        let is_module = sc.u8(0) != 0;
        let postpone = is_module && {
            let opts = lean_options_to_options(sc.field(6).clone());
            bool_option(&opts, POSTPONE_COMPILE.get())
        };
        // spec 017 FR63 (DEC-10 slice 3): in native mode a module's build writes no C; a target
        // that compiles C has it written on its own (`build_c_only`).
        if !postpone && !native {
            out_arg(log, &mut args, 7, "-c")?;
        }
        out_arg(log, &mut args, 8, "-b")?;
        create_parent_dirs(log, &setup_file)?;
        let json = module_setup_to_json(setup.as_obj().clone());
        let text = slean_lean::data::data::json::pretty(json, &lean_obj::Nat::from_u64(80));
        log.io(slean_init::system::init::system::io::write_file(&setup_file, &text).map(|_| ()))?;
        // spec 043 FR8: the module's elaboration snapshot, loaded when one saved after the last
        // build with the same imports is there.
        // Built before: its build trace is there (Lake rewrites it once this build succeeds).
        let rebuilt = art(1).is_some_and(|o| {
            let trace = std::path::Path::new(&s(&o)).with_extension("trace");
            slean_pack::lake_traces::get(&trace).is_some() || trace.exists()
        });
        // Lake's arguments for `lean` (`moreLeanArgs`, a lint's options): what the snapshot's run
        // saw too.
        let lean_args_v: Vec<String> = lean_args.iter().map(|a| a.as_str().to_string()).collect();
        let incr = incr_snapshot_dir(
            &s(&lean),
            &s(&lean_file),
            text.as_str(),
            &lean_args_v,
            rebuilt,
        );
        // The foreground build only loads (the save, about 40% of a module's elaboration, runs
        // in the background after it, `refresh_incr_snapshot`), the current slot even while a
        // background save runs: that one writes the other slot.
        if let Some(dir) = &incr
            && let Some(snap) = current_incr_snapshot(dir)
        {
            // Used now: another build's trim (its share of the budget) spares an entry used in
            // the last ten minutes (`lru::YOUNG`).
            if let Ok(f) = std::fs::OpenOptions::new()
                .write(true)
                .open(dir.join("current"))
            {
                let _ = f.set_modified(std::time::SystemTime::now());
            }
            args.push(format!("--incr-load={}", snap.display()));
        }
        args.push("--setup".to_string());
        args.push(s(&setup_file));
        args.push("--json".to_string());
        // spec 015 FR21: the imports whose native initializers Lake would have loaded from
        // shared libraries that slean does not build (a pure-Lean precompiled library's).
        let natives = crate::build::native_precompile::native_imports(&s(&setup_file));
        let natives_file = if natives.is_empty() {
            None
        } else {
            match crate::build::native_precompile::write_native_imports(&natives) {
                Ok(f) => Some(f),
                Err(e) => return Err(log.error(&format!("writing the native imports: {e}"))),
            }
        };
        let ran = crate::util::elog::with_log_error_pos(log, |log| {
            let natives_env = natives_file.as_ref().map(|f| f.display().to_string());
            let mut env = vec![("LEAN_PATH", search_path(&lean_path))];
            if let Some(f) = &natives_env {
                env.push(("SLEAN_INTERNAL_NATIVE_IMPORTS", f.clone()));
            }
            // spec 043 FR13: the run leaves its reads of its imports and its exports in the
            // module's directory, for the cut-off across files.
            let native = natives_file.is_some() || loads_native_code(text.as_str());
            if let Some((var, dir)) = crate::build::cutoff::lean_env(&s(&lean_file), native) {
                env.push((var, dir));
            }
            // spec 031 FR105: the run records what it observes of the workspace, for the choice
            // to share the module with the package's other checkouts (a record left by an earlier
            // run removed first).
            if let Some(root) = crate::build::path_free::observing() {
                let _ = std::fs::remove_file(slean_rt::observe::result_file(
                    std::path::Path::new(&root),
                    std::path::Path::new(s(&lean_file).as_str()),
                ));
                env.push((slean_rt::observe::VAR, root));
            }
            let spawn_args = spawn(&s(&lean), args.clone(), env.clone());
            // spec 031 FR66: in a worker (logged as the command it stands for);
            // as a new process otherwise, or when the worker leaves it.
            // spec 043 FR8: a run that loads a snapshot takes its imports from it, not from a
            // worker's (a worker's would be loaded again beside them), and the AOT library its
            // closures were saved against, which only a process of its own loads.
            let loads = args.iter().any(|a| a.starts_with("--incr-load="));
            // spec 031 FR115: its process slot goes first to the module the longest chain of
            // the build's modules waits on.
            let priority = crate::build::lake_workers::schedule::priority(&module_key(
                lean_types::init::prelude::Name::cast_ref(
                    setup.as_obj().ctor().expect("a ModuleSetup").field(0),
                ),
            ));
            let out = crate::build::lake_workers::schedule::with_priority(priority, || {
                let worker = if loads {
                    None
                } else {
                    worker_output(&s(&lean), &args, &env)
                };
                match worker {
                    Some(out) => {
                        log.push(
                            crate::util::elog::TRACE,
                            &crate::util::proc::cmd_log(&spawn_args),
                        );
                        Ok(out)
                    }
                    None => {
                        crate::util::proc::raw_proc_in(log, &spawn_args, false, &LOption::none())
                    }
                }
            })?;
            use lean_types::init::system::io::OutputApi;
            let out_log_pos = log.pos();
            let stdout = out.stdout().as_str().to_string();
            if !stdout.is_empty() {
                let mut txt = String::new();
                for ln in stdout.split('\n') {
                    let msg = serial_message_of_line(ln);
                    if let Some(msg) = msg {
                        if !txt.is_empty() {
                            log.push(crate::util::elog::INFO, &format!("stdout:\n{txt}"));
                        }
                        let msg = with_file_name(
                            msg,
                            crate::util::file_path::mk_rel_path_string(rel_lean_file.clone()),
                        );
                        // `logSerialMessage`: silent messages are not logged.
                        let silent = msg
                            .as_obj()
                            .ctor()
                            .expect("a SerialMessage")
                            .field(0)
                            .ctor()
                            .expect("a BaseMessage")
                            .u8(2)
                            != 0;
                        if !silent {
                            log.push_entry(crate::util::log::entry_of_serial_message(msg));
                        }
                    } else if !(txt.is_empty() && ln.is_empty()) {
                        txt.push_str(ln);
                        txt.push('\n');
                    }
                }
                if !txt.is_empty() {
                    log.push(crate::util::elog::INFO, &format!("stdout:\n{txt}"));
                }
            }
            let stderr = out.stderr().as_str().to_string();
            if !stderr.is_empty() {
                log.push(
                    crate::util::elog::INFO,
                    &format!("stderr:\n{}", crate::util::elog::trim_ascii(&stderr)),
                );
            }
            let has_errors = log.has_error_from(out_log_pos);
            let code = out.exit_code();
            if code == 1 && has_errors {
                Err(Failed(log.pos()))
            } else if code != 0 || has_errors {
                Err(log.error(&format!("Lean exited with code {code}")))
            } else {
                Ok(Obj::boxed(0))
            }
        });
        if let Some(dir) = &incr
            && ran.is_ok()
        {
            // The setup as this build had it: Lake rewrites the module's setup file for its next
            // build of the module (another lint, other options) while the save may still start.
            let setup_copy = dir.join("setup.json");
            if std::fs::write(&setup_copy, text.as_str()).is_ok() {
                refresh_incr_snapshot(
                    dir,
                    &s(&lean),
                    &s(&lean_file),
                    &setup_copy.display().to_string(),
                    &lean_args_v,
                    &search_path(&lean_path),
                    natives_file.as_deref(),
                );
            }
            trim_incr_snapshots(dir);
        }
        ran?;
        if postpone && let (Some(ir_file), Some(c_file)) = (art(6), art(7)) {
            create_parent_dirs(log, &ir_file)?;
            create_parent_dirs(log, &c_file)?;
            let ir_args = spawn(
                &s(&leanir),
                vec![s(&setup_file), s(&ir_file), s(&c_file)],
                vec![("LEAN_PATH", search_path(&lean_path))],
            );
            if let Err(e) = proc_in(log, &ir_args, false, &LOption::none()) {
                if let Some(olean_file) = art(1) {
                    let _ = crate::util::io::remove_file_if_exists(&olean_file);
                }
                return Err(e);
            }
        }
        Ok(Obj::boxed(0))
    })
}

/// spec 043 FR16: whether a module's setup loads native code (`plugins`, `dynlibs`).
fn loads_native_code(setup_text: &str) -> bool {
    let Ok(v) = serde_json::from_str::<serde_json::Value>(setup_text) else {
        return true;
    };
    ["plugins", "dynlibs"].iter().any(|k| {
        v.get(*k)
            .and_then(|a| a.as_array())
            .is_none_or(|a| !a.is_empty())
    })
}

/// spec 043 FR8: the module's current snapshot in `dir`: the slot (`a` or `b`) its `current` file
/// names, when that slot's three files are all there.
fn current_incr_snapshot(dir: &std::path::Path) -> Option<std::path::PathBuf> {
    let slot = std::fs::read_to_string(dir.join("current")).ok()?;
    let slot = slot.trim();
    if slot != "a" && slot != "b" {
        return None;
    }
    let snap = dir.join(format!("{slot}.incr"));
    let complete = ["", ".deps", ".seal"].iter().all(|ext| {
        let mut p = snap.clone().into_os_string();
        p.push(ext);
        std::path::Path::new(&p).exists()
    });
    complete.then_some(snap)
}

/// Whether the background save Lake last started for `dir` still runs (its process, by the id it
/// left, is a `lean` saving there; where `/proc` cannot tell, it is taken as done).
fn refresh_running(dir: &std::path::Path) -> bool {
    let Ok(pid) = std::fs::read_to_string(dir.join("refresh.pid")) else {
        return false;
    };
    let Ok(cmdline) = std::fs::read(format!("/proc/{}/cmdline", pid.trim())) else {
        return false;
    };
    let needle = format!("--incr-save={}", dir.display());
    String::from_utf8_lossy(&cmdline)
        .split('\0')
        .any(|a| a.starts_with(&needle))
}

/// spec 043 FR8: starts, detached, a `lean` that elaborates the module's text as it is now and
/// saves its snapshot into the slot `current` does not name, then names that slot current
/// (`SLEAN_INTERNAL_INCR_PUBLISH`): the next build loads a snapshot of the last text built, never
/// one being written. None while the last one still runs (it writes that slot; its snapshot is of
/// an older text, which the next build's edit is computed against).
fn refresh_incr_snapshot(
    dir: &std::path::Path,
    lean: &str,
    lean_file: &str,
    setup_file: &str,
    lean_args: &[String],
    lean_path: &str,
    natives: Option<&std::path::Path>,
) {
    if refresh_running(dir) {
        return;
    }
    let current = std::fs::read_to_string(dir.join("current")).unwrap_or_default();
    let slot = if current.trim() == "a" { "b" } else { "a" };
    let snap = dir.join(format!("{slot}.incr"));
    let mut cmd = std::process::Command::new(lean);
    cmd.args(lean_args)
        .arg(lean_file)
        .arg("--setup")
        .arg(setup_file)
        .arg(format!("--incr-save={}", snap.display()))
        .env("LEAN_PATH", lean_path)
        .env(
            "SLEAN_INTERNAL_INCR_PUBLISH",
            format!("{}:{slot}", dir.join("current").display()),
        )
        // Not through a session server, whose sessions it would hold up (perf-corpus-lake: the next
        // module 0.55 s -> 1.0-3.6 s); it lowers its own priority to the lowest (slean-driver's
        // main, on `SLEAN_INTERNAL_INCR_PUBLISH`): the build comes first.
        .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        cmd.process_group(0);
    }
    // spec 015 FR21: the run's native imports, as the build's own run of the module had them
    if let Some(f) = natives {
        cmd.env("SLEAN_INTERNAL_NATIVE_IMPORTS", f);
    }
    if let Ok(child) = cmd.spawn() {
        let _ = std::fs::write(dir.join("refresh.pid"), child.id().to_string());
    }
}

/// spec 043 FR8: the cache directory of the elaboration snapshot of the module `lean_file`
/// (`$XDG_CACHE_HOME/slean/incr/<file>-<imports>/`, kept under its share of the caches' budget,
/// spec 007 FR9), when the file is the workspace's own (not under `.lake/packages/`), was built
/// before (`rebuilt`: an edit; a first build saves nothing) and the build is not a CI job's.
/// Its name holds what the snapshot's run saw: the `lean` binary, Lake's arguments for it, the
/// module's setup (its options, its imports' files) and each import's build trace (its inputs' hash, its
/// own imports' included, and its outputs' hashes), so a build whose imports changed finds no
/// snapshot (Lean's `--incr-load` reuses the loaded imports as they were). `None` when a trace is
/// missing.
fn incr_snapshot_dir(
    lean: &str,
    lean_file: &str,
    setup_text: &str,
    lean_args: &[String],
    rebuilt: bool,
) -> Option<std::path::PathBuf> {
    // A CI job's build (`CI` set, as CI services set it) leaves no process behind it.
    if !rebuilt || lean_file.contains("/.lake/packages/") || std::env::var_os("CI").is_some() {
        return None;
    }
    let root = slean_base::cache_dir("incr")?;
    let mut fp = Fnv::new();
    let meta = std::fs::metadata(lean).ok()?;
    fp.feed(lean.as_bytes());
    fp.feed(&meta.len().to_le_bytes());
    let mtime = meta
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?;
    fp.feed(&mtime.as_nanos().to_le_bytes());
    fp.feed(setup_text.as_bytes());
    for a in lean_args {
        fp.feed(a.as_bytes());
    }
    let setup: serde_json::Value = serde_json::from_str(setup_text).ok()?;
    let mut imports: Vec<(&String, &serde_json::Value)> =
        setup.get("importArts")?.as_object()?.iter().collect();
    imports.sort_by(|a, b| a.0.cmp(b.0));
    fn first_path(v: &serde_json::Value) -> Option<&str> {
        match v {
            serde_json::Value::String(s) => Some(s),
            serde_json::Value::Array(a) => a.iter().find_map(first_path),
            serde_json::Value::Object(o) => o.values().find_map(first_path),
            _ => None,
        }
    }
    for (module, arts) in imports {
        let trace = std::path::Path::new(first_path(arts)?).with_extension("trace");
        // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) reads them there.
        let bytes = match slean_pack::lake_traces::get(&trace) {
            Some(r) => r.data,
            None => std::fs::read(trace).ok()?,
        };
        let t: serde_json::Value = serde_json::from_slice(&bytes).ok()?;
        fp.feed(module.as_bytes());
        fp.feed(t.get("depHash")?.to_string().as_bytes());
        fp.feed(t.get("outputs")?.to_string().as_bytes());
    }
    let mut file = Fnv::new();
    file.feed(
        std::fs::canonicalize(lean_file)
            .ok()?
            .to_string_lossy()
            .as_bytes(),
    );
    let dir = root.join(format!("{:016x}-{:016x}", file.0, fp.0));
    std::fs::create_dir_all(&dir).ok()?;
    Some(dir)
}

/// The snapshots' cache under its budget, least recently used first, `keep` (the one just saved)
/// spared: `SLEAN_TUNE=incr-max-bytes`, else its share of the caches' budget (spec 007 FR9: the
/// import images' 8 parts, 2 GiB of the default 25).
fn trim_incr_snapshots(keep: &std::path::Path) {
    let Some(root) = slean_base::cache_dir("incr") else {
        return;
    };
    let budget = slean_base::tune::<u64>("incr-max-bytes")
        .unwrap_or_else(|| slean_base::lru::budget("incr"));
    let entries = slean_base::lru::entries(&root);
    let young = std::time::SystemTime::now() - slean_base::lru::YOUNG;
    for e in slean_base::lru::over_budget(&entries, budget, young, &[keep]) {
        let _ = std::fs::remove_dir_all(&e.path);
    }
}

/// FNV-1a, 64 bits: a cache key stable across runs and toolchains.
struct Fnv(u64);

impl Fnv {
    fn new() -> Fnv {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
    fn feed(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 ^= u64::from(*b);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
        // A separator, so that consecutive feeds do not run together.
        self.0 ^= 0xff;
        self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
    }
}

/// `{msg with fileName}`: a `SerialMessage` holds its `BaseMessage String` (whose field 0 is
/// the file name) and its kind.
fn with_file_name(
    msg: lean_types::lean::message::SerialMessage,
    file: LString,
) -> lean_types::lean::message::SerialMessage {
    let mut m = msg.into_obj();
    {
        let mut c = m.make_mut().expect("a SerialMessage");
        let mut base = c.take(0);
        base.make_mut()
            .expect("a BaseMessage")
            .set(0, file.into_obj());
        c.set(0, base);
    }
    lean_types::lean::message::SerialMessage::from_obj(m)
}

/// `Json.parse ln >>= fromJson?` of a `SerialMessage`.
fn serial_message_of_line(ln: &str) -> Option<lean_types::lean::message::SerialMessage> {
    use lean_types::init::prelude::ExceptView;
    let j = match slean_lean::data::data::json_parse::parse(LString::new(ln)).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { .. } => return None,
    };
    match lean_types::lean::message::lean_inst_from_json_serial_message_from_json::<
        slean_lean::data::derive_rt::Rt,
    >(j)
    .view()
    {
        ExceptView::Ok { a0 } => Some(a0.clone()),
        ExceptView::Error { .. } => None,
    }
}

/// The macOS bootstrap branch of `LeanLib.recBuildStatic`'s archive: the object files listed one
/// per line in `<lib>.filelist`, then `libtool -static -o <lib> -filelist <lib>.filelist`.
pub(crate) fn libtool_static(lib: FilePath, o_files: &LArray<FilePath>, log: Obj) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &lib)?;
        let lib_s = lib.to_string().as_str().to_string();
        let filelist = format!("{lib_s}.filelist");
        let mut contents = String::new();
        for f in o_files.iter() {
            contents.push_str(f.to_string().as_str());
            contents.push('\n');
        }
        let fl = FilePath::mk(LString::new(&filelist));
        log.io(
            slean_init::system::init::system::io::write_file(&fl, &LString::new(&contents))
                .map(|_| ()),
        )?;
        let args = spawn(
            "libtool",
            vec![
                "-static".into(),
                "-o".into(),
                lib_s,
                "-filelist".into(),
                filelist,
            ],
            vec![],
        );
        let r = crate::util::proc::proc(args, false, &lean_types::Option::none(), log.take());
        let c = r.ctor().expect("an EResult");
        *log = Log::of(c.field(1).clone());
        if c.tag() == 0 {
            Ok(c.field(0).clone())
        } else {
            Err(Failed(
                lean_obj::Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
            ))
        }
    })
}

/// `{cmd, args}` spawn arguments with inherited streams and no extra environment.
pub(crate) fn spawn_args(cmd: &str, args: Vec<String>) -> SpawnArgs {
    spawn(cmd, args, vec![])
}
