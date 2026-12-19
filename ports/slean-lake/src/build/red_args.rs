//! The reduced-arity (`_redArg`) entry points of ported declarations. Lean's compiler calls them
//! directly where it dropped erased and unused parameters, with untyped objects. Each forwards
//! to the declaration's port: typed views of its arguments, and placeholders for the reader
//! arguments it dropped (the body never reads them: no fetch, current package, call stack,
//! store or build context).

use crate::build::job_m::Store;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io::SystemTime;

use crate::build::{
    common, data, fetch, infos, job_basic, job_monad, register, target_fetch, targets_fetch,
};

/// The dropped reader arguments: unread placeholders (`box(0)`, also `none`).
fn with_dropped<R>(f: impl FnOnce(&Obj, &LOption<Obj>, &Obj, &Store) -> R) -> R {
    let z = Obj::boxed(0);
    f(&z, LOption::<Obj>::cast_ref(&z), &z, Store::cast_ref(&z))
}

fn pkg(o: &Obj) -> &LOption<Obj> {
    LOption::<Obj>::cast_ref(o)
}

fn store(o: &Obj) -> &Store {
    Store::cast_ref(o)
}

/// `Lake.SavedTrace.replayIfUpToDate._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.SavedTrace.replayIfUpToDate._redArg", world, boxed)]
pub fn replay_if_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    saved: Obj,
    old: &Obj,
    fetch: &Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    common::replay_if_up_to_date(
        ce,
        gm,
        info,
        dep_trace,
        saved,
        SystemTime::cast_ref(old),
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        state,
    )
}

/// `Lake.addLeanTrace._redArg`.
#[lean_obj::lean_export("Lake.addLeanTrace._redArg", world, boxed)]
pub fn add_lean_trace(ctx: &Obj, state: Obj) -> Obj {
    with_dropped(|f, p, s, st| common::add_lean_trace(f, p, s, st, ctx, state))
}

/// `Lake.addPlatformTrace._redArg`.
#[lean_obj::lean_export("Lake.addPlatformTrace._redArg", world, boxed)]
pub fn add_platform_trace(state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| common::add_platform_trace(f, p, s, st, &z, state))
}

/// `Lake.addPureTrace._redArg`.
#[lean_obj::lean_export("Lake.addPureTrace._redArg", world, boxed)]
pub fn add_pure_trace(to_string: Obj, compute_hash: Obj, a: Obj, caption: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    let to_string = lean_types::init::data::to_string::basic::ToString::<Obj>::from_obj(to_string);
    with_dropped(|f, p, s, st| {
        common::add_pure_trace(
            to_string,
            compute_hash,
            a,
            LString::from_obj(caption),
            f,
            p,
            s,
            st,
            &z,
            state,
        )
    })
}

/// `Lake.buildFileAfterDep._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildFileAfterDep._redArg", world, boxed)]
pub fn build_file_after_dep(
    file: Obj,
    dep: Obj,
    build: Obj,
    extra: Obj,
    text: u8,
    fetch: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    common::build_file_after_dep(
        FilePath::from_obj(file),
        dep,
        build,
        extra,
        text != 0,
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        trace,
    )
}

/// `Lake.buildUnlessUpToDate._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildUnlessUpToDate._redArg", world, boxed)]
pub fn build_unless_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    trace_file: Obj,
    build: Obj,
    action: u8,
    old: &Obj,
    fetch: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    common::build_unless_up_to_date(
        ce,
        gm,
        info,
        dep_trace,
        FilePath::from_obj(trace_file),
        build,
        action,
        SystemTime::cast_ref(old),
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        state,
    )
}

/// `Lake.buildUnlessUpToDate?._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildUnlessUpToDate?._redArg", world, boxed)]
pub fn build_unless_up_to_date_q(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    trace_file: Obj,
    build: Obj,
    action: u8,
    old: &Obj,
    fetch: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    common::build_unless_up_to_date_q(
        ce,
        gm,
        info,
        dep_trace,
        FilePath::from_obj(trace_file),
        build,
        action,
        SystemTime::cast_ref(old),
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        state,
    )
}

/// `Lake.checkHashUpToDate._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.checkHashUpToDate._redArg", world, boxed)]
pub fn check_hash_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    dep_hash: Obj,
    old: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let dep_hash = LOption::<lean_types::Boxed<u64>>::from_obj(dep_hash);
    with_dropped(|f, p, s, st| {
        common::check_hash_up_to_date(
            ce,
            gm,
            info,
            dep_trace,
            dep_hash,
            SystemTime::cast_ref(old),
            f,
            p,
            s,
            st,
            ctx,
            state,
        )
    })
}

/// `Lake.getArtifacts?._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.getArtifacts?._redArg", world, boxed)]
pub fn get_artifacts_q(
    inst: Obj,
    input_hash: u64,
    saved: Obj,
    p: Obj,
    fetch: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    common::get_artifacts_q(
        inst,
        input_hash,
        saved,
        p,
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        state,
    )
}

/// `Lake.inputFile._redArg` (no trace reader).
#[lean_obj::lean_export("Lake.inputFile._redArg", world, boxed)]
pub fn input_file(
    path: Obj,
    text: u8,
    fetch: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
) -> Obj {
    let z = Obj::boxed(0);
    job_monad::input_file(
        FilePath::from_obj(path),
        text != 0,
        fetch,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        &z,
    )
}

/// `Lake.mkLinkArgs._redArg`.
#[lean_obj::lean_export("Lake.mkLinkArgs._redArg", world, boxed)]
pub fn mk_link_args(objs: &Obj, libs: &Obj, link_deps: u8, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| {
        job_monad::mk_link_args(
            LArray::<FilePath>::cast_ref(objs),
            LArray::<Obj>::cast_ref(libs),
            link_deps != 0,
            f,
            p,
            s,
            st,
            &z,
            state,
        )
    })
}

/// `Lake.OptDataKind.anonymous._redArg`.
#[lean_obj::lean_export("Lake.OptDataKind.anonymous._redArg", world, boxed)]
pub fn anonymous() -> Obj {
    data::anonymous()
}

/// `Lake.OptDataKind.isAnonymous._redArg`.
#[lean_obj::lean_export("Lake.OptDataKind.isAnonymous._redArg", boxed)]
pub fn is_anonymous(k: &Obj) -> u8 {
    u8::from(data::is_anonymous(k))
}

/// `Lake.BuildInfo.fetch._redArg`.
#[lean_obj::lean_export("Lake.BuildInfo.fetch._redArg", world, boxed)]
pub fn build_info_fetch(
    info: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    fetch::build_info_fetch(info, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.FetchM.ofFn._redArg`.
#[lean_obj::lean_export("Lake.FetchM.ofFn._redArg", world, boxed)]
pub fn fetch_m_of_fn(
    x: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    fetch::fetch_m_of_fn(x, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.FetchM.toFn._redArg`.
#[lean_obj::lean_export("Lake.FetchM.toFn._redArg", world, boxed)]
pub fn fetch_m_to_fn(x: Obj, f: Obj, pkg_q: Obj, stack: Obj, st: Obj, ctx: Obj, log: Obj) -> Obj {
    fetch::fetch_m_to_fn(x, f, LOption::from_obj(pkg_q), stack, st, ctx, log)
}

/// `Lake.ConfigTarget.key._redArg` (no kind).
#[lean_obj::lean_export("Lake.ConfigTarget.key._redArg", boxed)]
pub fn config_target_key(t: &Obj) -> Obj {
    let z = Obj::boxed(0);
    infos::config_target_key(Name::cast_ref(&z), t)
}

/// `Lake.JobResult.isCanceled._redArg`.
#[lean_obj::lean_export("Lake.JobResult.isCanceled._redArg", boxed)]
pub fn job_result_is_canceled(r: &Obj) -> u8 {
    u8::from(job_basic::job_result_is_canceled(r))
}

/// `Lake.Job.cast._redArg`.
#[lean_obj::lean_export("Lake.Job.cast._redArg", boxed)]
pub fn job_cast(j: &Obj) -> Obj {
    job_basic::cast(j)
}

/// `Lake.Job.error._redArg`.
#[lean_obj::lean_export("Lake.Job.error._redArg")]
pub fn job_error(kind: Obj, log: Obj, caption: Obj) -> Obj {
    job_basic::job_error(kind, log, LString::from_obj(caption))
}

/// `Lake.Job.getTrace._redArg`.
#[lean_obj::lean_export("Lake.Job.getTrace._redArg")]
pub fn job_get_trace(j: Obj) -> Obj {
    job_basic::get_trace(j)
}

/// `Lake.Job.ofTask._redArg`.
#[lean_obj::lean_export("Lake.Job.ofTask._redArg")]
pub fn job_of_task(kind: Obj, task: Obj, caption: Obj) -> Obj {
    job_basic::of_task(kind, task, LString::from_obj(caption))
}

/// `Lake.Job.setCaption._redArg`.
#[lean_obj::lean_export("Lake.Job.setCaption._redArg")]
pub fn job_set_caption(caption: Obj, j: Obj) -> Obj {
    job_basic::set_caption(LString::from_obj(caption), j)
}

/// `Lake.Job.setCaption?._redArg`.
#[lean_obj::lean_export("Lake.Job.setCaption?._redArg")]
pub fn job_set_caption_q(caption: Obj, j: Obj) -> Obj {
    job_basic::set_caption_q(LString::from_obj(caption), j)
}

/// `Lake.FetchM.runJobM._redArg`.
#[lean_obj::lean_export("Lake.FetchM.runJobM._redArg", world, boxed)]
pub fn run_job_m(x: Obj, f: Obj, pkg_q: &Obj, stack: &Obj, st: &Obj, ctx: &Obj, log: Obj) -> Obj {
    job_monad::run_job_m(x, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.JobM.ofFn._redArg`.
#[lean_obj::lean_export("Lake.JobM.ofFn._redArg", world, boxed)]
pub fn job_m_of_fn(
    x: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    job_monad::job_m_of_fn(x, f, pkg(pkg_q), stack, store(st), ctx, state)
}

/// `Lake.JobM.runFetchM._redArg`.
#[lean_obj::lean_export("Lake.JobM.runFetchM._redArg", world, boxed)]
pub fn run_fetch_m(
    x: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    job_monad::run_fetch_m(x, f, pkg(pkg_q), stack, store(st), ctx, state)
}

/// `Lake.JobM.runSpawnM._redArg`.
#[lean_obj::lean_export("Lake.JobM.runSpawnM._redArg", world, boxed)]
pub fn run_spawn_m(
    x: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    job_monad::run_spawn_m(x, f, pkg(pkg_q), stack, store(st), ctx, state)
}

/// `Lake.JobM.toFn._redArg`.
#[lean_obj::lean_export("Lake.JobM.toFn._redArg", world, boxed)]
pub fn job_m_to_fn(x: Obj, f: Obj, pkg_q: Obj, stack: Obj, st: Obj, ctx: Obj, state: Obj) -> Obj {
    job_monad::job_m_to_fn(x, f, LOption::from_obj(pkg_q), stack, st, ctx, state)
}

/// `Lake.Job.wait._redArg`.
#[lean_obj::lean_export("Lake.Job.wait._redArg", world, boxed)]
pub fn job_wait(j: Obj) -> Obj {
    job_monad::wait(j)
}

/// `Lake.Job.zipResultWith._redArg`.
#[lean_obj::lean_export("Lake.Job.zipResultWith._redArg", boxed)]
pub fn zip_result_with(kind: Obj, f: Obj, x: Obj, y: Obj, prio: Obj, sync: u8) -> Obj {
    job_monad::zip_result_with(kind, f, x, y, Nat::from_obj(prio), sync != 0)
}

/// `Lake.Job.zipWith._redArg`.
#[lean_obj::lean_export("Lake.Job.zipWith._redArg", boxed)]
pub fn zip_with(kind: Obj, f: Obj, x: Obj, y: Obj, prio: Obj, sync: u8) -> Obj {
    job_monad::zip_with(kind, f, x, y, Nat::from_obj(prio), sync != 0)
}

/// `Lake.addSubTrace._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.addSubTrace._redArg", world, boxed)]
pub fn add_sub_trace(
    caption: Obj,
    x: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    job_monad::add_sub_trace(
        LString::from_obj(caption),
        x,
        f,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        state,
    )
}

/// `Lake.addTrace._redArg`.
#[lean_obj::lean_export("Lake.addTrace._redArg", world, boxed)]
pub fn add_trace(trace: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::add_trace(trace, f, p, s, st, &z, state))
}

/// `Lake.getTrace._redArg`.
#[lean_obj::lean_export("Lake.getTrace._redArg", world, boxed)]
pub fn get_trace(state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::get_trace(f, p, s, st, &z, state))
}

/// `Lake.modifyTrace._redArg`.
#[lean_obj::lean_export("Lake.modifyTrace._redArg", world, boxed)]
pub fn modify_trace(fun: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::modify_trace(fun, f, p, s, st, &z, state))
}

/// `Lake.newTrace._redArg`.
#[lean_obj::lean_export("Lake.newTrace._redArg", world, boxed)]
pub fn new_trace(caption: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| {
        job_monad::new_trace(LString::from_obj(caption), f, p, s, st, &z, state)
    })
}

/// `Lake.setTraceCaption._redArg`.
#[lean_obj::lean_export("Lake.setTraceCaption._redArg", world, boxed)]
pub fn set_trace_caption(caption: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| {
        job_monad::set_trace_caption(LString::from_obj(caption), f, p, s, st, &z, state)
    })
}

/// `Lake.setTrace._redArg`.
#[lean_obj::lean_export("Lake.setTrace._redArg", world, boxed)]
pub fn set_trace(trace: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::set_trace(trace, f, p, s, st, &z, state))
}

/// `Lake.swapTrace._redArg`.
#[lean_obj::lean_export("Lake.swapTrace._redArg", world, boxed)]
pub fn swap_trace(trace: Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::swap_trace(trace, f, p, s, st, &z, state))
}

/// `Lake.takeTrace._redArg`.
#[lean_obj::lean_export("Lake.takeTrace._redArg", world, boxed)]
pub fn take_trace(state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::take_trace(f, p, s, st, &z, state))
}

/// `Lake.updateAction._redArg`.
#[lean_obj::lean_export("Lake.updateAction._redArg", world, boxed)]
pub fn update_action(action: u8, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| job_monad::update_action(action, f, p, s, st, &z, state))
}

/// `Lake.maybeRegisterJob._redArg`.
#[lean_obj::lean_export("Lake.maybeRegisterJob._redArg", world, boxed)]
pub fn maybe_register_job(caption: Obj, job: Obj, ctx: &Obj, log: Obj) -> Obj {
    with_dropped(|f, p, s, st| {
        register::maybe_register_job(LString::from_obj(caption), job, f, p, s, st, ctx, log)
    })
}

/// `Lake.withRegisterJob._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.withRegisterJob._redArg", world, boxed)]
pub fn with_register_job(
    kind: Obj,
    caption: Obj,
    x: Obj,
    optional: u8,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    register::with_register_job(
        kind,
        LString::from_obj(caption),
        x,
        optional != 0,
        f,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        log,
    )
}

/// `Lake.BuildKey.fetch._redArg`.
#[lean_obj::lean_export("Lake.BuildKey.fetch._redArg", world, boxed)]
pub fn build_key_fetch(
    this: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    target_fetch::build_key_fetch(this, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.LibraryFacetDecl.fetch._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.LibraryFacetDecl.fetch._redArg", world, boxed)]
pub fn library_facet_decl_fetch(
    lib: Obj,
    this: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    targets_fetch::library_facet_decl_fetch(lib, this, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.ModuleFacetDecl.fetch._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.ModuleFacetDecl.fetch._redArg", world, boxed)]
pub fn module_facet_decl_fetch(
    m: Obj,
    this: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    targets_fetch::module_facet_decl_fetch(m, this, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.PackageFacetDecl.fetch._redArg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.PackageFacetDecl.fetch._redArg", world, boxed)]
pub fn package_facet_decl_fetch(
    p: Obj,
    this: &Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    targets_fetch::package_facet_decl_fetch(p, this, f, pkg(pkg_q), stack, store(st), ctx, log)
}

/// `Lake.Job.mapResult._redArg`.
#[lean_obj::lean_export("Lake.Job.mapResult._redArg", boxed)]
pub fn job_map_result(kind: Obj, f: Obj, this: Obj, prio: Obj, sync: u8) -> Obj {
    job_monad::job_map_result(kind, f, this, Nat::from_obj(prio), sync != 0)
}

/// `Lake.Job.mapOk._redArg`.
#[lean_obj::lean_export("Lake.Job.mapOk._redArg", boxed)]
pub fn job_map_ok(kind: Obj, f: Obj, this: Obj, prio: Obj, sync: u8) -> Obj {
    job_monad::job_map_ok(kind, f, this, Nat::from_obj(prio), sync != 0)
}

/// `Lake.Job.map._redArg`.
#[lean_obj::lean_export("Lake.Job.map._redArg", boxed)]
pub fn job_map(kind: Obj, f: Obj, this: Obj, prio: Obj, sync: u8) -> Obj {
    job_monad::job_map(kind, f, this, Nat::from_obj(prio), sync != 0)
}

/// `Lake.Job.pure._redArg`.
#[lean_obj::lean_export("Lake.Job.pure._redArg")]
pub fn job_pure(kind: Obj, a: Obj, log: Obj, caption: Obj) -> Obj {
    job_monad::job_pure(kind, a, log, LString::from_obj(caption))
}

/// `Lake.Job.traceRoot._redArg`.
#[lean_obj::lean_export("Lake.Job.traceRoot._redArg")]
pub fn job_trace_root(a: Obj, caption: Obj) -> Obj {
    job_monad::job_trace_root(a, LString::from_obj(caption))
}

/// `Lake.BuildMetadata.ofBuild._redArg`.
#[lean_obj::lean_export("Lake.BuildMetadata.ofBuild._redArg", boxed)]
pub fn of_build(to_json: Obj, dep_trace: &Obj, outputs: Obj, log: Obj) -> Obj {
    common::of_build(to_json, dep_trace, outputs, log)
}

/// `Lake.writeBuildTrace._redArg`.
#[lean_obj::lean_export("Lake.writeBuildTrace._redArg", world, boxed)]
pub fn write_build_trace(to_json: Obj, path: Obj, dep_trace: &Obj, outputs: Obj, log: Obj) -> Obj {
    let r = common::write_build_trace(to_json, FilePath::from_obj(path), dep_trace, outputs, log);
    lean_obj::closure::est_out(r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj()))
}

/// `Lake.Internal.getOutputsRef?._redArg`.
#[lean_obj::lean_export("Lake.Internal.getOutputsRef?._redArg")]
pub fn get_outputs_ref_q(functor: Obj, inst: Obj, p: Obj) -> Obj {
    common::get_outputs_ref_q(functor, inst, p)
}

/// `Lake.SavedTrace.replayOrFetchIfUpToDate._redArg` (no readers).
#[lean_obj::lean_export("Lake.SavedTrace.replayOrFetchIfUpToDate._redArg", world, boxed)]
pub fn replay_or_fetch_if_up_to_date(input_hash: u64, saved: &Obj, state: Obj) -> Obj {
    let z = Obj::boxed(0);
    with_dropped(|f, p, s, st| {
        common::replay_or_fetch_if_up_to_date(input_hash, saved, f, p, s, st, &z, state)
    })
}

fn io_out(r: Result<Obj, lean_types::init::system::io_error::Error>) -> Obj {
    lean_obj::closure::est_out(r.map_err(|e| e.into_obj()))
}

/// `Lake.Workspace.runFetchM._redArg`.
pub fn workspace_run_fetch_m(ws: Obj, build: Obj, cfg: Obj, caption: Obj) -> Obj {
    io_out(crate::build::run::workspace_run_fetch_m(
        ws,
        build,
        cfg,
        LString::from_obj(caption),
    ))
}

/// `Lake.Workspace.runBuild._redArg`.
pub fn workspace_run_build(ws: Obj, build: Obj, cfg: Obj) -> Obj {
    io_out(crate::build::run::workspace_run_build(ws, build, cfg))
}

/// `Lake.Workspace.checkNoBuild._redArg`.
pub fn workspace_check_no_build(ws: Obj, build: Obj) -> u8 {
    u8::from(crate::build::run::workspace_check_no_build(ws, build))
}

/// `Lake.runBuild._redArg`.
#[lean_obj::lean_export("Lake.runBuild._redArg", world, boxed)]
pub fn lake_run_build(build: Obj, cfg: Obj, ctx: &Obj) -> Obj {
    io_out(crate::build::run::lake_run_build(build, cfg, ctx))
}

/// `Lake.Job.collectVector._redArg`.
pub fn job_collect_vector(n: Obj, jobs: Obj, caption: Obj) -> Obj {
    job_monad::job_collect_vector(Nat::from_obj(n), jobs, LString::from_obj(caption))
}

/// `Lake.Package.afterBuildCacheAsync._redArg`.
#[allow(clippy::too_many_arguments)]
pub fn package_after_build_cache_async(
    p: Obj,
    build: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    crate::build::package::package_after_build_cache_async(
        p,
        build,
        f,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        log,
    )
}

/// `Lake.Package.afterBuildCacheSync._redArg`.
#[allow(clippy::too_many_arguments)]
pub fn package_after_build_cache_sync(
    p: Obj,
    build: Obj,
    f: Obj,
    pkg_q: &Obj,
    stack: &Obj,
    st: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    crate::build::package::package_after_build_cache_sync(
        p,
        build,
        f,
        pkg(pkg_q),
        stack,
        store(st),
        ctx,
        log,
    )
}

/// `Lake.BuildStore.collectSharedExternLibs._redArg`.
pub fn collect_shared_extern_libs(st: Obj) -> Obj {
    crate::build::store::collect_shared_extern_libs(Value::from_obj(st)).into_obj()
}

/// `Lake.BuildTrace.compute._redArg` (the raw `IO` result).
pub fn build_trace_compute(to_string: Obj, ch: Obj, lift: Obj, get_mtime: Obj, info: Obj) -> Obj {
    let r = crate::build::trace_generics::build_trace_compute(to_string, ch, lift, get_mtime, info);
    lean_obj::closure::est_out(r.map_err(|e| e.into_obj()))
}

/// `Lake.BuildTrace.checkAgainstTime._redArg` (the `Bool` result as a byte).
#[lean_obj::lean_export("Lake.BuildTrace.checkAgainstTime._redArg", world, boxed)]
pub fn check_against_time(get_mtime: Obj, info: Obj, this: &Obj) -> u8 {
    u8::from(crate::build::trace_generics::check_against_time(
        get_mtime, info, this,
    ))
}
