//! Ports of the target fetch functions of Lake's `Lake.Build.InputFile`
//! (`src/lake/Lake/Build/InputFile.lean`), `Lake.Build.ExternLib`
//! (`src/lake/Lake/Build/ExternLib.lean`) and `Lake.Build.Executable`
//! (`src/lake/Lake/Build/Executable.lean`). Their facet configurations (constants holding these
//! functions) stay compiled.
//!
//! A configuration target (`InputFile`, `ExternLib`, `LeanExe`) holds `[pkg, name, config]`. An
//! `InputFileConfig` holds its path, then the byte `text`. An `ExternLibConfig` is its `getPath`
//! function. A `ModuleLinkInfo` holds `[args, objs, libs]`.

use crate::build::common::{
    adopt_log, dynlib, job_action, lean_install, map_file_job, map_job_kind, strings,
};
use crate::build::job_m::{JobM, Store};
use crate::build::register::with_register_job_rs;
use crate::util::elog::Failed;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use std::env::consts::DLL_EXTENSION;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

lean_obj::global! {
    pub static DATA_KIND_FILE_PATH_T: Obj = "l_Lake_instDataKindFilePath";
    pub static DATA_KIND_DYNLIB_T: Obj = "l_Lake_instDataKindDynlib";
}

lean_obj::import! {
    /// `System.FilePath.withExtension p ext`.
    fn with_extension_t(p: FilePath, ext: &LString) -> FilePath = "l_System_FilePath_withExtension";
    /// `System.FilePath.fileStem p`.
    fn file_stem_t(p: FilePath) -> LOption<LString> = "l_System_FilePath_fileStem";
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// The `BuildTrace` a `SpawnM` action lifted into `FetchM` reads: the default job state's
/// (`BuildTrace.nil`).
fn nil_trace() -> Obj {
    crate::build::trace::build_trace_nil(LString::new("<nil>"))
}

/// A fetch of `info` in `FetchM`, its job given back with the log.
#[allow(clippy::too_many_arguments)]
fn fetch_info(
    info: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let r = crate::build::fetch::build_info_fetch(info, fetch.clone(), pkg, stack, store, ctx, log);
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// `InputFile.recFetch t`: the input file job (`inputFile`), registered under the target's name.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.InputFile.0.Lake.InputFile.recFetch",
    world,
    boxed
)]
pub fn input_file_rec_fetch(
    t: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (p, name, config) = (field(&t, 0), Name::cast_ref(field(&t, 1)), field(&t, 2));
    let dir = FilePath::cast_ref(field(p, 4)).clone();
    let file = crate::util::file_path::join_relative_port(
        dir,
        FilePath::cast_ref(field(config, 0)).clone(),
    );
    let text = config.ctor().expect("an InputFileConfig").u8(0) != 0;
    let caption = LString::new(&name_str(name));
    with_register_job_rs(
        DATA_KIND_FILE_PATH_T.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let job = crate::build::job_monad::input_file(
                file,
                text,
                fetch,
                pkg,
                stack,
                store,
                ctx,
                &nil_trace(),
            );
            eresult(0, job, log)
        },
    )
}

/// `ExternLib.recBuildStatic lib`: the library's `<name>:static` target fetched, mapped by the
/// configuration's `getPath`, registered as `<static target>:static`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.ExternLib.0.Lake.ExternLib.recBuildStatic",
    world,
    boxed
)]
pub fn extern_lib_rec_build_static(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let target = crate::config::config_target::static_target_name(lib.clone());
    let caption = LString::new(&format!("{}:static", name_str(&target)));
    let get_path = crate::config::config_target::extern_lib_config(&lib);
    let info = crate::build::infos::target(target, field(&lib, 0).clone());
    with_register_job_rs(
        DATA_KIND_FILE_PATH_T.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| match fetch_info(info, &fetch, pkg, stack, store, ctx, log) {
            Ok((job, log)) => eresult(0, Closure::cast_ref(&get_path).apply1(job), log),
            Err(r) => r,
        },
    )
}

/// `buildLeanSharedLibOfStatic` within the mapped job: Lean's trace, `traceArgs` (captioned
/// `pure`) and the platform, then the static library linked whole into a shared library of the
/// same stem by the toolchain's cc, unless up to date.
fn shared_of_static_in(
    m: &mut JobM<'_>,
    static_lib: FilePath,
    weak: &[String],
    tr: &[String],
) -> Result<Obj, Failed> {
    let lt = m.lean_trace();
    m.add_trace(lt);
    crate::build::common::add_pure_strings_trace(m, tr, "pure");
    m.add_trace(crate::build::common::maker_trace());
    m.add_trace(crate::build::common::platform_trace());
    let dynlib_path = with_extension_t(static_lib.clone(), &LString::new(DLL_EXTENSION));
    let (dl, sl) = (
        lean_obj::Shared::new(dynlib_path.clone()),
        lean_obj::Shared::new(static_lib),
    );
    let (weak, tr) = (weak.to_vec(), tr.to_vec());
    let build = job_action(move |m| {
        let lean = lean_install(m);
        let l = lean.ctor().expect("a LeanInstall");
        let sp = sl.get().to_string().as_str().to_string();
        let mut args: Vec<String> = if cfg!(target_os = "macos") {
            vec![format!("-Wl,-force_load,{sp}")]
        } else {
            vec![
                "-Wl,--whole-archive".to_string(),
                sp,
                "-Wl,--no-whole-archive".to_string(),
            ]
        };
        args.extend(weak.iter().cloned());
        args.extend(tr.iter().cloned());
        args.push("-L".to_string());
        args.push(
            FilePath::cast_ref(l.field(3))
                .to_string()
                .as_str()
                .to_string(),
        );
        args.extend(strings(LArray::<LString>::cast_ref(l.field(20))));
        let cc = FilePath::cast_ref(l.field(14)).clone();
        let args = LArray::from_vec(args.iter().map(|s| LString::new(s)).collect());
        let r = crate::build::actions::compile_shared_lib(
            dl.get().clone(),
            &args,
            cc,
            LOption::none(),
            m.log.take(),
        );
        adopt_log(m, r)
    });
    crate::build::common::build_file_prime_in(m, dynlib_path.clone(), build, false)?;
    Ok(dynlib_path.into_obj())
}

/// `Lake.buildLeanSharedLibOfStatic staticLibJob weakArgs traceArgs`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanSharedLibOfStatic", world, boxed)]
pub fn build_lean_shared_lib_of_static(
    static_lib_job: Obj,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, s: Obj, _: &LOption<Obj>| {
        shared_of_static_in(m, FilePath::from_obj(s), &weak, &tr)
    };
    map_file_job(static_lib_job, body, fetch, pkg, stack, store, ctx, trace)
}

/// `ExternLib.recBuildShared lib`: the static library's shared form, registered as
/// `<static target>:shared`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.ExternLib.0.Lake.ExternLib.recBuildShared",
    world,
    boxed
)]
pub fn extern_lib_rec_build_shared(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let target = crate::config::config_target::static_target_name(lib.clone());
    let caption = LString::new(&format!("{}:shared", name_str(&target)));
    let link_args = crate::config::config_target::extern_lib_link_args(&lib);
    let info = crate::build::infos::extern_lib_static(lib);
    with_register_job_rs(
        DATA_KIND_FILE_PATH_T.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| match fetch_info(info, &fetch, pkg, stack, store, ctx, log) {
            Ok((job, log)) => {
                let j = build_lean_shared_lib_of_static(
                    job,
                    link_args,
                    LArray::new(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    &nil_trace(),
                );
                eresult(0, j, log)
            }
            Err(r) => r,
        },
    )
}

/// `computeDynlibOfShared sharedLibTarget`: the shared library as a `Dynlib` named by its stem
/// without `lib` (the whole stem on Windows).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.ExternLib.0.Lake.computeDynlibOfShared",
    world,
    boxed
)]
pub fn compute_dynlib_of_shared(
    shared: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let body = |m: &mut JobM<'_>, s: Obj, _: &LOption<Obj>| -> Result<Obj, Failed> {
        let p = FilePath::from_obj(s);
        let shown = p.to_string().as_str().to_string();
        let Some(stem) = file_stem_t(p.clone()).get().cloned() else {
            return Err(m
                .log
                .error(&format!("shared library `{shown}` has no file name")));
        };
        let stem = stem.as_str();
        let name = if cfg!(windows) {
            stem.to_string()
        } else if let Some(rest) = stem.strip_prefix("lib") {
            rest.to_string()
        } else {
            return Err(m.log.error(&format!(
                "shared library `{shown}` does not start with `lib`; this is not supported on Unix"
            )));
        };
        Ok(dynlib(
            LString::new(&name),
            p.into_obj(),
            LArray::<Obj>::new().into_obj(),
            false,
        ))
    };
    map_job_kind(
        DATA_KIND_DYNLIB_T.get().clone(),
        shared,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `ExternLib.recComputeDynlib lib`: the shared library's `Dynlib`, registered as
/// `<static target>:dynlib`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.ExternLib.0.Lake.ExternLib.recComputeDynlib",
    world,
    boxed
)]
pub fn extern_lib_rec_compute_dynlib(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let target = crate::config::config_target::static_target_name(lib.clone());
    let caption = LString::new(&format!("{}:dynlib", name_str(&target)));
    let info = crate::build::infos::extern_lib_shared(lib);
    with_register_job_rs(
        DATA_KIND_DYNLIB_T.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| match fetch_info(info, &fetch, pkg, stack, store, ctx, log) {
            Ok((job, log)) => {
                let j = compute_dynlib_of_shared(
                    job,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    &nil_trace(),
                );
                eresult(0, j, log)
            }
            Err(r) => r,
        },
    )
}

/// `ExternLib.recBuildDefault lib`: its static library.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.ExternLib.0.Lake.ExternLib.recBuildDefault",
    world,
    boxed
)]
pub fn extern_lib_rec_build_default(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = crate::build::infos::extern_lib_static(lib);
    crate::build::fetch::build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// `LeanExe.recBuildExe self`: in the executable's package, its root's link information
/// (exported symbols when it supports the interpreter), then the executable linked with the
/// executable-only arguments (traced) before the link information's; registered as
/// `<name>:exe`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Executable.0.Lake.LeanExe.recBuildExe",
    world,
    boxed
)]
pub fn lean_exe_rec_build_exe(
    exe: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = LString::new(&format!("{}:exe", name_str(Name::cast_ref(field(&exe, 1)))));
    let cur = LOption::some(field(&exe, 0).clone());
    let root = crate::config::config_target::root(exe.clone());
    let info = if crate::config::config_target::support_interpreter(&exe) {
        crate::build::infos::module_link_info_export(root)
    } else {
        crate::build::infos::module_link_info_no_export(root)
    };
    let only = strings(&crate::config::lean_exe::exe_only_link_args(&exe));
    let file = lean_obj::Shared::new(crate::config::lean_exe::file(exe.clone()));
    let shared_lean = crate::config::config_target::shared_lean(&exe);
    with_register_job_rs(
        DATA_KIND_FILE_PATH_T.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| match fetch_info(info, &fetch, &cur, stack, store, ctx, log) {
            Ok((job, log)) => {
                let body = move |m: &mut JobM<'_>, info: Obj, _: &LOption<Obj>| {
                    let c = info.ctor().expect("a ModuleLinkInfo");
                    let mut args = only.clone();
                    args.extend(strings(LArray::<LString>::cast_ref(c.field(0))));
                    crate::build::common::add_pure_strings_trace(
                        m,
                        &only,
                        "LeanExe.exeOnlyLinkArgs",
                    );
                    crate::build::common::build_lean_exe_sync_in(
                        m,
                        file.get(),
                        LArray::<FilePath>::cast_ref(c.field(1)).clone(),
                        LArray::<Obj>::cast_ref(c.field(2)).clone(),
                        args,
                        shared_lean,
                        &LOption::none(),
                    )
                };
                let j = map_file_job(
                    job,
                    body,
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    &nil_trace(),
                );
                eresult(0, j, log)
            }
            Err(r) => r,
        },
    )
}

/// `LeanExe.recBuildDefault lib`: its executable.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Executable.0.Lake.LeanExe.recBuildDefault",
    world,
    boxed
)]
pub fn lean_exe_rec_build_default(
    exe: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = crate::build::infos::lean_exe_exe(exe);
    crate::build::fetch::build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// `InputDir.recFetch t`: the directory's files (`inputDir` over its path, text mode and
/// filter), registered under the target's name.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.InputFile.0.Lake.InputDir.recFetch", world, boxed)]
pub fn input_dir_rec_fetch(
    t: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = LString::new(&name_str(Name::cast_ref(field(&t, 1))));
    let path = crate::config::config_target::input_dir_path(t.clone());
    let text = crate::config::config_target::input_dir_text(&t);
    let ts = lean_obj::Shared::new(t);
    let filter = lean_obj::closure::Closure::from_fn(1, move |args| {
        let p = FilePath::cast_ref(&args[0]).clone();
        Obj::boxed(usize::from(crate::config::config_target::input_dir_filter(
            ts.get().clone(),
            p,
        )))
    })
    .into_obj();
    with_register_job_rs(Obj::boxed(0), caption, false, ctx, log, |log| {
        let job = crate::build::job_monad::input_dir(
            path,
            text,
            filter,
            fetch,
            pkg,
            stack,
            store,
            ctx,
            &nil_trace(),
        );
        eresult(0, job, log)
    })
}
