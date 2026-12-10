//! Port of the simple facet builds of Lake's `Lake.Build.Library`
//! (`src/lake/Lake/Build/Library.lean`): a library's elaboration and IR artifacts (the mix of
//! its modules' facet jobs) and its default facets. Module collection, static and shared
//! libraries and extra dependency targets stay compiled for now.

use crate::build::fetch::build_info_fetch;
use crate::build::infos;
use crate::build::job_m::Store;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

/// An `EResult`'s value and log, or the failure itself.
fn parts(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// `do let mods ← (← self.modules.fetch).await; mods.foldlM (init := Job.nil) fun job mod =>
/// return job.mix (← (facet mod).fetch)`.
#[allow(clippy::too_many_arguments)]
fn mix_module_facets(
    lib: Obj,
    facet: fn(Obj) -> Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<Obj, Obj> {
    let (job, log) = parts(build_info_fetch(
        infos::modules(lib),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    ))?;
    let (mods, mut log) = parts(crate::build::job_monad::job_await(job, log))?;
    let mut acc = crate::build::job_basic::nil(LString::new("<nil>"));
    for m in LArray::<Obj>::cast_ref(&mods).iter() {
        let (j, l) = parts(build_info_fetch(
            facet(m.clone()),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
        acc = crate::build::job_monad::mix(acc, j);
        log = l;
    }
    Ok(eresult(0, acc, log))
}

/// `LeanLib.recBuildElabArts self`: the mix of the library's modules' `elabArts` jobs.
#[allow(clippy::too_many_arguments)]
pub fn lean_lib_rec_build_elab_arts(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    mix_module_facets(
        lib,
        infos::module_elab_arts,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
    .unwrap_or_else(|r| r)
}

/// `LeanLib.recBuildIRArts self`: the mix of the library's modules' `irArts` jobs.
#[allow(clippy::too_many_arguments)]
pub fn lean_lib_rec_build_ir_arts(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    mix_module_facets(
        lib,
        infos::module_ir_arts,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
    .unwrap_or_else(|r| r)
}

/// `LeanLib.recBuildDefaultFacets self`: `Job.mixArray` of the library's default facets' jobs.
#[allow(clippy::too_many_arguments)]
pub fn lean_lib_rec_build_default_facets(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let facets = crate::config::lean_lib::default_facets(&lib);
    let mut jobs = Vec::new();
    let mut log = log;
    for f in facets.iter() {
        let info = infos::lean_lib_facet_core(f.clone(), lib.clone());
        match parts(build_info_fetch(
            info,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        )) {
            Ok((j, l)) => {
                jobs.push(crate::build::job_basic::to_opaque(j));
                log = l;
            }
            Err(r) => return r,
        }
    }
    let jobs = LArray::from_vec(jobs);
    eresult(
        0,
        crate::build::job_monad::mix_array(&jobs, LString::new("<collection>")),
        log,
    )
}

fn name_str(n: &Obj) -> String {
    lean_calls::init::data::to_string::name::to_string(
        lean_types::init::prelude::Name::cast_ref(n).clone(),
        true,
    )
    .as_str()
    .to_string()
}

/// `LeanLib.recBuildExtraDepTargets self`: `Job.nil "<package>/<library>:extraDep"` mixed with the
/// package's `extraDep` job, the library's extra dependency targets and its `needs` (fetched in
/// its package). A `LeanLibConfig` holds `needs` at field 5.
#[allow(clippy::too_many_arguments)]
pub fn lean_lib_rec_build_extra_dep_targets(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let run = || -> Result<Obj, Obj> {
        let p = lib.ctor().expect("a LeanLib").field(0).clone();
        let caption = format!(
            "{}/{}:extraDep",
            name_str(p.ctor().expect("a Package").field(1)),
            name_str(lib.ctor().expect("a LeanLib").field(1))
        );
        let mut job = crate::build::job_basic::nil(LString::new(&caption));
        let info = infos::package_extra_dep(p.clone());
        let (j, mut log) = parts(build_info_fetch(
            info,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
        job = crate::build::job_monad::mix(job, j);
        for target in crate::config::lean_lib::extra_dep_targets(&lib).iter() {
            let r = crate::build::targets_fetch::fetch_target_job(
                p.clone(),
                target.clone(),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            );
            let (j, l) = parts(r)?;
            job = crate::build::job_monad::mix(job, j);
            log = l;
        }
        let cfg = lib.ctor().expect("a LeanLib").field(2).clone();
        for key in LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig").field(5)).iter() {
            let r = crate::build::target_fetch::partial_build_key_fetch_in(
                p.clone(),
                key.clone(),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            );
            let (j, l) = parts(r)?;
            job = crate::build::job_monad::mix(job, j);
            log = l;
        }
        Ok(eresult(0, job, log))
    };
    run().unwrap_or_else(|r| r)
}

lean_obj::import! {
    /// `Lake.LeanLib.getModuleArray self`.
    fn get_module_array_l(lib: Obj) -> Result<LArray<Obj>, lean_types::init::system::io_error::Error> = "l_Lake_LeanLib_getModuleArray";
}

/// A module's name, ordered by `Name.quickCmp` (equal exactly when the names are), as
/// `ModuleSet` compares modules.
struct ModKey(lean_types::init::prelude::Name);

impl PartialEq for ModKey {
    fn eq(&self, o: &Self) -> bool {
        lean_containers::name::quick_cmp(&self.0, &o.0) == std::cmp::Ordering::Equal
    }
}
impl Eq for ModKey {}
impl PartialOrd for ModKey {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for ModKey {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        lean_containers::name::quick_cmp(&self.0, &o.0)
    }
}

/// `ModuleCollection`: the modules in order, the set seen, and whether one failed.
#[derive(Default)]
struct Collection {
    mods: Vec<Obj>,
    seen: std::collections::BTreeSet<ModKey>,
    has_errors: bool,
}

fn mod_name(m: &Obj) -> lean_types::init::prelude::Name {
    lean_types::init::prelude::Name::cast_ref(m.ctor().expect("a Module").field(1)).clone()
}

/// The `FetchM` context of a port.
struct FCx<'a> {
    fetch: &'a Obj,
    pkg: &'a LOption<Obj>,
    stack: &'a Obj,
    store: &'a Store,
    ctx: &'a Obj,
}

/// `recCollectLocalModules.go root col viaImport`: the root's local imports first (depth first,
/// in import order), then the root. A root whose imports failed marks the collection and is kept
/// only when not reached by an import. A canceled imports job cancels the walk.
fn collect_go(
    c: &FCx<'_>,
    lib_name: &Obj,
    root: &Obj,
    col: &mut Collection,
    via_import: bool,
    log: Obj,
) -> Result<Obj, Obj> {
    if !col.seen.insert(ModKey(mod_name(root))) {
        return Ok(log);
    }
    let r = build_info_fetch(
        infos::imports(root.clone()),
        c.fetch.clone(),
        c.pkg,
        c.stack,
        c.store,
        c.ctx,
        log,
    );
    let (job, log) = parts(r)?;
    // `waitUnlessCanceled?` lifted into `FetchM`: a canceled job fails the fetch.
    let res = crate::build::job_monad::wait(job);
    let rc = res.ctor().expect("a JobResult");
    if rc.tag() != 0 {
        if crate::build::job_basic::job_result_is_canceled(&res) {
            let pos = crate::util::log::log_size(&log).into_obj();
            return Err(Obj::new_ctor(1, [pos, log], 0).finish());
        }
        col.has_errors = true;
        if !via_import {
            col.mods.push(root.clone());
        }
        return Ok(log);
    }
    let mut log = log;
    for m in LArray::<Obj>::cast_ref(rc.field(0)).iter() {
        let lib = m.ctor().expect("a Module").field(0);
        if lean_calls::init::prelude::name_beq(
            lean_types::init::prelude::Name::cast_ref(lib.ctor().expect("a LeanLib").field(1)),
            lean_types::init::prelude::Name::cast_ref(lib_name),
        ) {
            log = collect_go(c, lib_name, m, col, true, log)?;
        }
    }
    col.mods.push(root.clone());
    Ok(log)
}

/// `LeanLib.recCollectLocalModules self`: the library's modules and their local imports, imports
/// first, each once; when some failed, an error that some modules have bad imports.
#[allow(clippy::too_many_arguments)]
pub fn lean_lib_rec_collect_local_modules(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = FCx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    crate::build::register::ensure_job_rs(Obj::boxed(0), log, |log| {
        let lib_name = lib.ctor().expect("a LeanLib").field(1).clone();
        let mut l = crate::util::elog::Log::of(log);
        let mods = match l.io(get_module_array_l(lib.clone())) {
            Ok(m) => m,
            Err(f) => return l.finish(Err(f)),
        };
        let mut log = l.take();
        let mut col = Collection::default();
        for m in mods.iter() {
            match collect_go(&c, &lib_name, m, &mut col, false, log) {
                Ok(l) => log = l,
                Err(r) => return r,
            }
        }
        let mut l = crate::util::elog::Log::of(log);
        if col.has_errors {
            l.push(
                crate::util::elog::ERROR,
                &format!(
                    "{}: some modules have bad imports or could not be read",
                    name_str(&lib_name)
                ),
            );
        }
        let job = job_pure_anon(LArray::from_vec(col.mods).into_obj());
        eresult(0, job, l.take())
    })
}

/// `Job.pure a` of an anonymous data kind, in a new state, without a caption.
fn job_pure_anon(a: Obj) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s)).into_obj();
    Obj::new_ctor(0, [task, Obj::boxed(0), LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}
