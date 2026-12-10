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
