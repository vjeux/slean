//! Lake's probes of the libraries slean asks about (spec 031 FR20), from Lake's exported
//! functions only: what slean's Lean answers in `sleanProbes` with `Workspace.sleanProbe`
//! (Lake/CLI/Serve.lean, Lake/Build/Run.lean in slean's Lean), which Lake's stock code lacks. A
//! library's probe runs its `extraDep` fetch without building (`noBuild`), or, for a build that
//! builds, with building, so that Lake's own code builds the targets only Lake evaluates (a custom
//! target compiling C, say) before slean builds the library's modules; it reports whether it is
//! stale (a target needs building that it did not build, or a job failed), its trace's hash, and
//! each job the fetch registered (caption, verb, log, build time).
//!
//! Layouts (Lean v4.36's Lake): a `Workspace` holds its packages at field 4, a `Package` its
//! directory at 4; a `LeanLib` its name at 1 and its `LeanLibConfig` at 2, whose `needs` is field
//! 5; a job's result is an `EResult` (`ok`: the value, the state; `error`: the position, the
//! state); a `JobState` holds its log (an array of entries) at 0, its trace at 1 and its build time
//! (a `Nat`, milliseconds) at 2, and its action as its first byte; a `BuildTrace` holds its hash as
//! its first `UInt64`; an opaque job its caption at 2; a `LogEntry` its message at 0 and its level
//! as its byte.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::system::file_path::FilePath;

lean_obj::import! {
    /// `Lake.Package.leanLibs pkg`.
    fn package_lean_libs(pkg: Obj) -> LArray<Obj> = "l_Lake_Package_leanLibs";
    /// `Lake.Package.isRoot pkg`.
    fn package_is_root(pkg: &Obj) -> bool = "l_Lake_Package_isRoot";
    /// `Lake.Package.buildDir pkg`.
    fn package_build_dir(pkg: Obj) -> FilePath = "l_Lake_Package_buildDir";
    /// `Lake.LeanLib.extraDepTargets lib`.
    fn lean_lib_extra_dep_targets(lib: &Obj) -> LArray<Obj> = "l_Lake_LeanLib_extraDepTargets";
    /// `Lake.Package.extraDepTargets pkg`.
    fn package_extra_dep_targets(pkg: &Obj) -> LArray<Obj> = "l_Lake_Package_extraDepTargets";
    /// `Lake.LeanLib.extraDep lib` (a `BuildInfo`).
    fn lean_lib_extra_dep(lib: Obj) -> Obj = "l_Lake_LeanLib_extraDep";
    /// `Lake.BuildInfo.fetch info` (`FetchM`: its six arguments).
    fn build_info_fetch(alpha: Obj, info: Obj, inst: Obj, a0: Obj, a1: &Obj, a2: &Obj, a3: &Obj, a4: &Obj, a5: Obj) -> Obj = "l_Lake_BuildInfo_fetch";
    /// `Lake.mkJobQueue` (`BaseIO`).
    fn mk_job_queue() -> Obj = "l_Lake_mkJobQueue";
    /// `Lake.Workspace.startBuild bctx build caption` (Lake/Build/Run.lean, private; `BaseIO`).
    fn start_build(alpha: Obj, bctx: &Obj, build: Obj, caption: Obj) -> Obj = "l___private_Lake_Build_Run_0__Lake_Workspace_startBuild";
    /// `Lake.Job.wait job` (`BaseIO`).
    fn job_wait(alpha: Obj, job: Obj) -> Obj = "l_Lake_Job_wait";
    /// `Lake.JobAction.verb failed action`.
    fn job_action_verb(failed: bool, action: u8) -> LString = "l_Lake_JobAction_verb";
    /// `Lake.Hash.hex h`.
    fn hash_hex(h: u64) -> LString = "l_Lake_Hash_hex";
    /// `Lake.LogLevel.toString lv`.
    fn log_level_to_string(lv: u8) -> LString = "l_Lake_LogLevel_toString";
    /// `ST.Prim.Ref.get`.
    fn st_ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `System.FilePath.pathExists p`.
    fn path_exists(p: &FilePath) -> bool = "l_System_FilePath_pathExists";
}

// spec 036 FR4: Lean 4.35 renamed private `Lake.mkBuildContext'` (3 args) to `Lake.mkBuildContext`
// (4 args, adding `cancelTk?`).
slean_version::if_ge_4_35! {
    lean_obj::import! {
        /// `Lake.mkBuildContext ws cfg jobs cancelTk?` (Lake/Build/Run.lean, private; `BaseIO`).
        fn mk_build_context_raw(ws: Obj, cfg: Obj, jobs: Obj, cancel: Obj) -> Obj = "l___private_Lake_Build_Run_0__Lake_mkBuildContext";
    }
    fn mk_build_context(ws: Obj, cfg: Obj, jobs: Obj) -> Obj {
        mk_build_context_raw(ws, cfg, jobs, Obj::boxed(0))
    }
}
slean_version::if_lt_4_35! {
    lean_obj::import! {
        /// `Lake.mkBuildContext' ws cfg jobs` (Lake/Build/Run.lean <= v4.34, private; `BaseIO`).
        fn mk_build_context(ws: Obj, cfg: Obj, jobs: Obj) -> Obj = "l___private_Lake_Build_Run_0__Lake_mkBuildContext_x27";
    }
}

/// `Lake.Hash.nil` (Lake/Build/Trace.lean: `mk 1723`, as `Name.anonymous`).
const HASH_NIL: u64 = 1723;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// A `Name` as `Name.toString` writes it (escaped).
fn name_string(n: &Obj) -> String {
    let n = lean_types::init::prelude::Name::cast_ref(n).clone();
    lean_calls::init::data::to_string::name::to_string(n, true)
        .as_str()
        .to_string()
}

/// The default `BuildConfig` with `noBuild` as given (Lake/Build/Context.lean, v4.36): its
/// `LogConfig` (the stream `stderr`, then the bytes `failLv` error, `outLv` info, `ansiMode`
/// auto), then `outputsFile?` none, `outputsIdx` 0, `leanOptOverrides` an empty map (a leaf), and
/// the bytes `oldMode`, `trustHash`, `noBuild`, `failFast`, `verbosity` (normal), `showSuccess`.
fn build_config(no_build: bool) -> Obj {
    let log_cfg = Obj::new_ctor(0, [Obj::boxed(1)], 3)
        .u8(0, 3)
        .u8(1, 1)
        .u8(2, 0)
        .finish();
    Obj::new_ctor(
        0,
        [
            log_cfg,
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(1),
            Obj::boxed(0),
        ],
        6,
    )
    .u8(0, 0)
    .u8(1, 1)
    .u8(2, u8::from(no_build))
    .u8(3, 0)
    .u8(4, 1)
    .u8(5, 0)
    .finish()
}

/// `Workspace.sleanProbe ws lib.extraDep.fetch`, as JSON fields: without building, or with
/// building when `building` (spec 031 FR20: the targets only Lake evaluates are built by Lake's own
/// code then, their jobs reported as Lake's monitor would report them, with their build times).
fn probe(ws: &Obj, lib: &Obj, building: bool) -> serde_json::Map<String, serde_json::Value> {
    use serde_json::{Value as J, json};
    let info = lean_obj::Shared::new(lean_lib_extra_dep(lib.clone()));
    let build = Closure::from_fn(7, move |a| {
        build_info_fetch(
            Obj::boxed(0),
            info.get().clone(),
            Obj::boxed(0),
            a[0].clone(),
            &a[1],
            &a[2],
            &a[3],
            &a[4],
            a[5].clone(),
        )
    })
    .into_obj();
    let jobs = mk_job_queue();
    let bctx = mk_build_context(ws.clone(), build_config(!building), jobs.clone());
    let root = start_build(
        Obj::boxed(0),
        &bctx,
        build,
        LString::new("job computation").into_obj(),
    );
    // The computation's job, then the job it computed.
    let r = job_wait(Obj::boxed(0), root);
    let mut stale = r.tag() != Some(0);
    let mut hash = HASH_NIL;
    if !stale {
        let inner = job_wait(Obj::boxed(0), field(&r, 0).clone());
        stale = inner.tag() != Some(0);
        if !stale {
            let trace = field(field(&inner, 1), 1);
            hash = trace.ctor().expect("a BuildTrace").u64(0);
        }
    }
    let mut out = Vec::new();
    for j in LArray::<Obj>::cast_ref(&st_ref_get(&jobs)).iter() {
        let jr = job_wait(Obj::boxed(0), j.clone());
        let failed = jr.tag() != Some(0);
        stale |= failed;
        let st = field(&jr, 1);
        let action = st.ctor().expect("a JobState").u8(0);
        let log: Vec<J> = LArray::<Obj>::cast_ref(field(st, 0))
            .iter()
            .map(|e| {
                let c = e.ctor().expect("a LogEntry");
                json!({
                    "level": log_level_to_string(c.u8(0)).as_str(),
                    "message": LString::cast_ref(c.field(0)).as_str(),
                })
            })
            .collect();
        let ms = field(st, 2).unbox().unwrap_or(0);
        out.push(json!({
            "caption": LString::cast_ref(field(j, 2)).as_str(),
            "verb": job_action_verb(failed, action).as_str(),
            "log": log,
            "ms": ms,
        }));
    }
    let mut m = serde_json::Map::new();
    m.insert("stale".into(), J::Bool(stale));
    m.insert(
        "trace".into(),
        J::String(hash_hex(hash).as_str().to_string()),
    );
    m.insert("jobs".into(), J::Array(out));
    m
}

/// The probe of a library slean may not build natively.
fn stale() -> serde_json::Map<String, serde_json::Value> {
    use serde_json::Value as J;
    let mut m = serde_json::Map::new();
    m.insert("stale".into(), J::Bool(true));
    m.insert(
        "trace".into(),
        J::String(hash_hex(HASH_NIL).as_str().to_string()),
    );
    m.insert("jobs".into(), J::Array(Vec::new()));
    m
}

/// `sleanProbes ws request`: `request` names a library per line, its package's directory and its
/// name separated by a tab; `build` when the build builds (the probe then builds what it needs,
/// [`probe`]); the answer is a JSON array of each library's probe with the directory and the
/// name. A library not found, that needs no target only Lake evaluates, or whose package is
/// neither the root nor built (fetching its `extraDep` may download its build archive first), is
/// `stale`.
pub fn probes(ws: &Obj, request: &str, build: bool) -> String {
    let packages = LArray::<Obj>::cast_ref(field(ws, 4));
    let canonical = |p: &str| std::fs::canonicalize(p).ok();
    let mut out = Vec::new();
    for line in request.split('\n') {
        let parts: Vec<&str> = line.split('\t').collect();
        let [dir, lib_name] = parts[..] else {
            continue;
        };
        let want = canonical(dir);
        let mut found = None;
        for pkg in packages.iter() {
            if want.is_none() || canonical(LString::cast_ref(field(pkg, 4)).as_str()) != want {
                continue;
            }
            let built = package_is_root(pkg) || path_exists(&package_build_dir(pkg.clone()));
            let libs = package_lean_libs(pkg.clone());
            if let Some(lib) = libs.iter().find(|l| name_string(field(l, 1)) == lib_name) {
                let needs_lake = !LArray::<Obj>::cast_ref(field(field(lib, 2), 5)).is_empty()
                    || !lean_lib_extra_dep_targets(lib).is_empty()
                    || !package_extra_dep_targets(pkg).is_empty();
                if built && needs_lake {
                    found = Some(lib.clone());
                }
            }
        }
        let mut entry = serde_json::Map::new();
        entry.insert("dir".into(), dir.into());
        entry.insert("lib".into(), lib_name.into());
        entry.extend(match &found {
            Some(lib) => probe(ws, lib, build),
            None => stale(),
        });
        out.push(serde_json::Value::Object(entry));
    }
    serde_json::Value::Array(out).to_string()
}
