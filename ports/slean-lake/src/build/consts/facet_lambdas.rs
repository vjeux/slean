//! The lambdas of Lake's facet configurations (`Lake/Build/{Module,Library,Package}.lean`),
//! ported and exported: the facet configurations in `facets_*` close over these symbols.

use lean_obj::{LString, Obj};

/// `formatQuery fmt a` for an output whose `QueryText` is empty and whose `QueryJson` is
/// `null` (`Unit` and the opaque outputs): `""` as text, `"null"` as JSON.
fn format_null(fmt: u8) -> LString {
    LString::new(if fmt == 0 { "" } else { "null" })
}

macro_rules! null_formats {
    ($($(#[$doc:meta])* $f:ident;)*) => {$(
        $(#[$doc])*
        pub fn $f(fmt: u8, _a: &Obj) -> LString {
            format_null(fmt)
        }
    )*};
}

null_formats! {
    /// `Lake.Module.inputFacetConfig._lam_0`: the input's format.
    #[lean_obj::lean_export("Lake.Module.inputFacetConfig._lam_0", boxed)] module_input_format_lam_0;
    /// `Lake.Module.depsFacetConfig._lam_1`: the dependencies' format.
    #[lean_obj::lean_export("Lake.Module.depsFacetConfig._lam_1", boxed)] module_deps_format_lam_1;
    /// `Lake.Module.depTraceFacetConfig._lam_0`: the dependency trace's format.
    #[lean_obj::lean_export("Lake.Module.depTraceFacetConfig._lam_0", boxed)] module_dep_trace_format_lam_0;
    /// `Lake.Module.elabArtsFacetConfig._lam_0`: the elaboration artifacts' format.
    #[lean_obj::lean_export("Lake.Module.elabArtsFacetConfig._lam_0", boxed)] module_elab_arts_format_lam_0;
    /// `Lake.Module.exportInfoFacetConfig._lam_0`: the export info's format.
    #[lean_obj::lean_export("Lake.Module.exportInfoFacetConfig._lam_0", boxed)] module_export_info_format_lam_0;
    /// `Lake.Module.importInfoFacetConfig._lam_0`: the import info's format (v4.37).
    #[lean_obj::lean_export("Lake.Module.importInfoFacetConfig._lam_0", boxed)] module_import_info_format_lam_0;
    /// `Lake.Module.linkInfoExportFacetConfig._lam_1`: the link info's format.
    #[lean_obj::lean_export("Lake.Module.linkInfoExportFacetConfig._lam_1", boxed)] module_link_info_format_lam_1;
    /// `Lake.Module.metaExportInfoFacetConfig._lam_0`: the meta export info's format.
    #[lean_obj::lean_export("Lake.Module.metaExportInfoFacetConfig._lam_0", boxed)] module_meta_export_info_format_lam_0;
    /// `Lake.Module.presetupFacetConfig._lam_0`: the pre-setup's format.
    #[lean_obj::lean_export("Lake.Module.presetupFacetConfig._lam_0", boxed)] module_presetup_format_lam_0;
}

/// `Lake.LeanLib.elabArtsFacetConfig._lam_0`: a library's `Unit` output's format.
#[lean_obj::lean_export("Lake.LeanLib.elabArtsFacetConfig._lam_0", boxed)]
pub fn lean_lib_unit_format_lam_0(fmt: u8, _a: Obj) -> LString {
    format_null(fmt)
}

/// `Lake.Package.extraDepFacetConfig._lam_0`: a package's `Unit` output's format.
#[lean_obj::lean_export("Lake.Package.extraDepFacetConfig._lam_0", boxed)]
pub fn package_unit_format_lam_0(fmt: u8, _a: Obj) -> LString {
    format_null(fmt)
}

// ----- Result mappers: `Job.map f (sync := true)` and `Job.mapOk` apply these to the job's
// result (`ok a s`, tag 0; `error e s`, tag 1, passed through).

/// `ok a s` to `ok (f a) (g s a)`, an error passed through.
fn map_ok(r: Obj, f: impl FnOnce(&Obj) -> Obj, g: impl FnOnce(Obj, &Obj) -> Obj) -> Obj {
    let c = r.ctor().expect("a JobResult");
    if c.tag() != 0 {
        return r;
    }
    let (a, s) = (c.field(0).clone(), c.field(1).clone());
    let s = g(s, &a);
    Obj::new_ctor(0, [f(&a), s], 0).finish()
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// The job state with its trace replaced.
fn with_trace(mut s: Obj, trace: Obj) -> Obj {
    s.make_mut().expect("a JobState").set(1, trace);
    s
}

/// `Lake.Module.leanFacetConfig._lam_0`: the input's path (`(·.path)`).
#[lean_obj::lean_export("Lake.Module.leanFacetConfig._lam_0")]
pub fn module_lean_map_lam_0(r: Obj) -> Obj {
    map_ok(r, |a| field(a, 0), |s, _| s)
}

/// `Lake.Module.headerFacetConfig._lam_0`: the input's header (`(·.header)`).
#[lean_obj::lean_export("Lake.Module.headerFacetConfig._lam_0")]
pub fn module_header_map_lam_0(r: Obj) -> Obj {
    map_ok(r, |a| field(a, 2), |s, _| s)
}

/// `Lake.Module.depTraceFacetConfig._lam_1`: the pre-setup's trace (`(·.trace)`).
#[lean_obj::lean_export("Lake.Module.depTraceFacetConfig._lam_1")]
pub fn module_dep_trace_map_lam_1(r: Obj) -> Obj {
    map_ok(r, |a| field(a, 0), |s, _| s)
}

/// `Lake.Module.depHashFacetConfig._lam_0`: the pre-setup's trace's hash (`(·.trace.hash)`).
#[lean_obj::lean_export("Lake.Module.depHashFacetConfig._lam_0")]
pub fn module_dep_hash_map_lam_0(r: Obj) -> Obj {
    map_ok(
        r,
        |a| {
            use lean_types::containers::BoxedApi;
            lean_types::Boxed::<u64>::new(crate::build::trace::fields(&field(a, 0)).3).into_obj()
        },
        |s, _| s,
    )
}

/// `Lake.Module.importArtsFacetConfig._lam_0`: `fun i s => .ok i.arts {s with trace :=
/// i.artsTrace}`.
#[lean_obj::lean_export("Lake.Module.importArtsFacetConfig._lam_0")]
pub fn module_import_arts_map_lam_0(r: Obj) -> Obj {
    map_ok(r, |i| field(i, 1), |s, i| with_trace(s, field(i, 2)))
}

/// `Lake.Module.importAllArtsFacetConfig._lam_0`: `fun i s => .ok i.arts {s with trace :=
/// i.allArtsTrace}` (the arts of the meta export info's export info on >= v4.36, or exportInfo
/// directly on <= v4.35).
#[lean_obj::lean_export("Lake.Module.importAllArtsFacetConfig._lam_0")]
pub fn module_import_all_arts_map_lam_0(r: Obj) -> Obj {
    map_ok(
        r,
        |i| field(&field(i, 0), 1),
        |s, i| with_trace(s, field(i, 4)),
    )
}

// ----- Facet fetches: `mkFacetJobConfig fun mod => return (← mod.<facet>.fetch).map f`.

lean_obj::global! {
    /// `Lake.Module.presetupFacet`.
    pub static MODULE_PRESETUP: lean_types::init::prelude::Name = "l_Lake_Module_presetupFacet";
}

lean_obj::import! {
    /// `Task.map f t prio sync` (not kept alive).
    fn task_map(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
}

/// The module's `facet` fetched, its job's task mapped by the result mapper `f` (synchronously)
/// and its kind set to `kind`; a failed fetch passed through.
#[allow(clippy::too_many_arguments)]
fn fetch_mapped(
    facet: &lean_types::init::prelude::Name,
    f: Obj,
    kind: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let info = crate::build::infos::module_facet_core(facet.clone(), m);
    let pkg = lean_types::Option::<Obj>::cast_ref(pkg);
    let store = crate::build::job_m::Store::cast_ref(store);
    let r = crate::build::fetch::build_info_fetch(info, fetch, pkg, stack, store, ctx, log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let (job, log) = (c.field(0).clone(), c.field(1).clone());
    let j = job.ctor().expect("a Job");
    let task = task_map(f, j.field(0).clone(), 0, 1, 0);
    let job = Obj::new_ctor(0, [task, kind, j.field(2).clone()], 1)
        .u8(0, j.u8(0))
        .finish();
    Obj::new_ctor(0, [job, log], 0).finish()
}

macro_rules! fetch_mapped_lambdas {
    ($($(#[$doc:meta])* $f:ident = $facet:expr;)*) => {$(
        $(#[$doc])*
        #[allow(clippy::too_many_arguments)]
        pub fn $f(f: Obj, kind: Obj, m: Obj, fetch: Obj, pkg: &Obj, stack: &Obj, store: &Obj, ctx: &Obj, log: Obj) -> Obj {
            fetch_mapped($facet, f, kind, m, fetch, pkg, stack, store, ctx, log)
        }
    )*};
}

fetch_mapped_lambdas! {
    /// `Lake.Module.leanFacetConfig._lam_1`: the input's path.
    #[lean_obj::lean_export("Lake.Module.leanFacetConfig._lam_1", world, boxed)] module_lean_fetch_lam_1 = crate::build::infos::MODULE_INPUT.get();
    /// `Lake.Module.headerFacetConfig._lam_1`: the input's header.
    #[lean_obj::lean_export("Lake.Module.headerFacetConfig._lam_1", world, boxed)] module_header_fetch_lam_1 = crate::build::infos::MODULE_INPUT.get();
    /// `Lake.Module.depTraceFacetConfig._lam_2`: the pre-setup's trace.
    #[lean_obj::lean_export("Lake.Module.depTraceFacetConfig._lam_2", world, boxed)] module_dep_trace_fetch_lam_2 = MODULE_PRESETUP.get();
    /// `Lake.Module.depHashFacetConfig._lam_1`: the pre-setup's trace's hash.
    #[lean_obj::lean_export("Lake.Module.depHashFacetConfig._lam_1", world, boxed)] module_dep_hash_fetch_lam_1 = MODULE_PRESETUP.get();
    /// `Lake.Module.importArtsFacetConfig._lam_1`: the export info's artifacts.
    #[lean_obj::lean_export("Lake.Module.importArtsFacetConfig._lam_1", world, boxed)] module_import_arts_fetch_lam_1 = crate::build::infos::MODULE_EXPORT_INFO.get();
    /// `Lake.Module.importAllArtsFacetConfig._lam_1`: the meta export info's artifacts.
    #[lean_obj::lean_export("Lake.Module.importAllArtsFacetConfig._lam_1", world, boxed)] module_import_all_arts_fetch_lam_1 =
        crate::build::infos::MODULE_META_EXPORT_INFO.get()
    ;
}

// ----- Artifact facets: `fetchOLeanCore`, `fetchIRArtCore` and the `ilean`, `c`, `bc` facets.

/// `(← mod.<src>.fetch).mapM (sync := true) fun arts => do let some art := pick arts | error
/// err; newTrace s!"{mod.name}:{facet}"; addTrace art.trace; [addLeanTrace]; return art.path`.
#[allow(clippy::too_many_arguments)]
fn fetch_art_core(
    src: &lean_types::init::prelude::Name,
    facet: &'static str,
    pick: fn(&Obj) -> Option<Obj>,
    err: LString,
    add_lean: bool,
    data_kind: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    let name =
        lean_types::init::prelude::Name::cast_ref(m.ctor().expect("a Module").field(1)).clone();
    let caption = format!(
        "{}:{facet}",
        slean_init::core_data::init::data::to_string::name::name_to_string(name, true).as_str()
    );
    let info = crate::build::infos::module_facet_core(src.clone(), m);
    let pkg = lean_types::Option::<Obj>::cast_ref(pkg);
    let store = crate::build::job_m::Store::cast_ref(store);
    let r = crate::build::fetch::build_info_fetch(info, fetch.clone(), pkg, stack, store, ctx, log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let (job, log) = (c.field(0).clone(), c.field(1).clone());
    let err = lean_obj::Shared::new(err.into_obj());
    // The JobM continuation: `(arts, fetch, pkg, stack, store, ctx, state, world)`.
    let k = Closure::from_fn(8, move |args| {
        let mut state = args[6].clone();
        let Some(art) = pick(&args[0]) else {
            let log = lean_obj::LArray::<Obj>::cast_ref(state.ctor().expect("a JobState").field(0))
                .clone();
            let pos = lean_obj::Nat::from_u64(log.len() as u64).into_obj();
            let entry = Obj::new_ctor(0, [err.get().clone()], 1).u8(0, 3).finish();
            state
                .make_mut()
                .expect("a JobState")
                .set(0, log.push(entry).into_obj());
            return Obj::new_ctor(1, [pos, state], 0).finish();
        };
        let mut t = crate::build::trace::build_trace_nil(LString::new(&caption));
        t = crate::build::trace::build_trace_mix(t, crate::config::artifact::artifact_trace(&art));
        if add_lean {
            t = crate::build::trace::build_trace_mix(
                t,
                args[5].ctor().expect("a BuildContext").field(2).clone(),
            );
        }
        state.make_mut().expect("a JobState").set(1, t);
        Obj::new_ctor(
            0,
            [art.ctor().expect("an Artifact").field(1).clone(), state],
            0,
        )
        .finish()
    })
    .into_obj();
    let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let job = crate::build::job_monad::map_m(
        data_kind,
        job,
        k,
        lean_obj::Nat::from_u64(0),
        true,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &nil,
    );
    Obj::new_ctor(0, [job, log], 0).finish()
}

fn arts_field(i: usize) -> impl Fn(&Obj) -> Obj {
    move |arts| {
        arts.ctor()
            .expect("a ModuleOutputArtifacts")
            .field(i)
            .clone()
    }
}

fn olean(a: &Obj) -> Option<Obj> {
    Some(arts_field(0)(a))
}
fn ilean(a: &Obj) -> Option<Obj> {
    Some(arts_field(3)(a))
}
fn opt(o: Obj) -> Option<Obj> {
    {
        use lean_types::containers::OptionApi;
        lean_types::Option::<Obj>::from_obj(o).get().cloned()
    }
}
fn olean_server(a: &Obj) -> Option<Obj> {
    opt(arts_field(1)(a))
}
fn olean_private(a: &Obj) -> Option<Obj> {
    opt(arts_field(2)(a))
}
fn ir_sig(a: &Obj) -> Option<Obj> {
    opt(arts_field(4)(a))
}
fn ir(a: &Obj) -> Option<Obj> {
    opt(arts_field(5)(a))
}
fn c_file(a: &Obj) -> Option<Obj> {
    opt(arts_field(6)(a))
}
fn bc_file(a: &Obj) -> Option<Obj> {
    opt(arts_field(7)(a))
}

use crate::build::infos::{MODULE_ELAB_ARTS, MODULE_IR_ARTS};

/// `Lake.Module.oleanFacetConfig._lam_1`: `fetchOLeanCore "olean" (·.olean) "No olean
/// generated. This is likely an error in Lean or Lake."`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.oleanFacetConfig._lam_1", world, boxed)]
pub fn module_olean_fetch_lam_1(
    _ext: Obj,
    _kind: Obj,
    dk: Obj,
    m: Obj,
    fetch: Obj,
    pkg: Obj,
    stack: Obj,
    store: Obj,
    ctx: Obj,
    log: Obj,
) -> Obj {
    let err = LString::new("No olean generated. This is likely an error in Lean or Lake.");
    fetch_art_core(
        MODULE_ELAB_ARTS.get(),
        "olean",
        olean,
        err,
        false,
        dk,
        m,
        fetch,
        &pkg,
        &stack,
        &store,
        &ctx,
        log,
    )
}

macro_rules! art_fetches {
    ($($(#[$doc:meta])* $f:ident = $src:ident, $facet:literal, $pick:ident;)*) => {$(
        $(#[$doc])*
        #[allow(clippy::too_many_arguments)]
        pub fn $f(_ext: Obj, err: Obj, _kind: Obj, dk: Obj, m: Obj, fetch: Obj, pkg: Obj, stack: Obj, store: Obj, ctx: Obj, log: Obj) -> Obj {
            use lean_obj::Value;
            fetch_art_core($src.get(), $facet, $pick, LString::from_obj(err), false, dk, m, fetch, &pkg, &stack, &store, &ctx, log)
        }
    )*};
}

art_fetches! {
    /// `Lake.Module.oleanServerFacetConfig._lam_1`: `fetchOLeanCore "olean.server" (·.oleanServer?)`.
    #[lean_obj::lean_export("Lake.Module.oleanServerFacetConfig._lam_1", world, boxed)] module_olean_server_fetch_lam_1 = MODULE_ELAB_ARTS, "olean.server", olean_server;
    /// `Lake.Module.oleanPrivateFacetConfig._lam_1`: `fetchOLeanCore "olean.private" (·.oleanPrivate?)`.
    #[lean_obj::lean_export("Lake.Module.oleanPrivateFacetConfig._lam_1", world, boxed)] module_olean_private_fetch_lam_1 = MODULE_ELAB_ARTS, "olean.private", olean_private;
    /// `Lake.Module.irSigFacetConfig._lam_1`: `fetchIRArtCore "ir.sig" (·.irSig?)`.
    #[lean_obj::lean_export("Lake.Module.irSigFacetConfig._lam_1", world, boxed)] module_ir_sig_fetch_lam_1 = MODULE_IR_ARTS, "ir.sig", ir_sig;
    /// `Lake.Module.irFacetConfig._lam_1`: `fetchIRArtCore "ir" (·.ir?)`.
    #[lean_obj::lean_export("Lake.Module.irFacetConfig._lam_1", world, boxed)] module_ir_fetch_lam_1 = MODULE_IR_ARTS, "ir", ir;
}

/// `Lake.Module.ileanFacetConfig._lam_1`: the elaboration's `.ilean`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.ileanFacetConfig._lam_1", world, boxed)]
pub fn module_ilean_fetch_lam_1(
    dk: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    fetch_art_core(
        MODULE_ELAB_ARTS.get(),
        "ilean",
        ilean,
        LString::new(""),
        false,
        dk,
        m,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Module.cFacetConfig._lam_1`: the IR's `.c`, with Lean's trace.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.cFacetConfig._lam_1", world, boxed)]
pub fn module_c_fetch_lam_1(
    dk: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let err = LString::new("No `.c` generated. This may be a bug in Lean or Lake.");
    fetch_art_core(
        MODULE_IR_ARTS.get(),
        "c",
        c_file,
        err,
        true,
        dk,
        m,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Module.bcFacetConfig._lam_1`: the IR's LLVM bitcode.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.bcFacetConfig._lam_1", world, boxed)]
pub fn module_bc_fetch_lam_1(
    dk: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let err = LString::new(
        "No LLVM bitcode generated. Ensure your Lean version supports the LLVM backend.",
    );
    fetch_art_core(
        MODULE_IR_ARTS.get(),
        "bc",
        bc_file,
        err,
        false,
        dk,
        m,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

// ----- Facet dispatches: a facet that fetches another, chosen by the platform or the module's
// backend (`Backend`: c 0, llvm 1, default 2).

/// The module's `facet` fetched (`mod.facetCore facet |>.fetch`).
#[allow(clippy::too_many_arguments)]
fn fetch_module_facet(
    facet: &lean_types::init::prelude::Name,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let info = crate::build::infos::module_facet_core(facet.clone(), m);
    let pkg = lean_types::Option::<Obj>::cast_ref(pkg);
    let store = crate::build::job_m::Store::cast_ref(store);
    crate::build::fetch::build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

use crate::build::infos::{MODULE_BCO, MODULE_CO, MODULE_CO_EXPORT, MODULE_CO_NO_EXPORT};

/// `Lake.Module.coFacetConfig._lam_0`: `coNoExport` on Windows, else `coExport`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.coFacetConfig._lam_0", world, boxed)]
pub fn module_co_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let facet = if cfg!(windows) {
        MODULE_CO_NO_EXPORT.get()
    } else {
        MODULE_CO_EXPORT.get()
    };
    fetch_module_facet(facet, m, fetch, pkg, stack, store, ctx, log)
}

fn is_llvm(m: &Obj) -> bool {
    crate::config::module::module_backend(m) == 1
}

/// `Lake.Module.oExportFacetConfig._lam_0`: `bco` for the LLVM backend, else `coExport`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.oExportFacetConfig._lam_0", world, boxed)]
pub fn module_o_export_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let facet = if is_llvm(&m) {
        MODULE_BCO.get()
    } else {
        MODULE_CO_EXPORT.get()
    };
    fetch_module_facet(facet, m, fetch, pkg, stack, store, ctx, log)
}

/// `Lake.Module.oFacetConfig._lam_0`: `bco` for the LLVM backend, else `co`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.oFacetConfig._lam_0", world, boxed)]
pub fn module_o_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let facet = if is_llvm(&m) {
        MODULE_BCO.get()
    } else {
        MODULE_CO.get()
    };
    fetch_module_facet(facet, m, fetch, pkg, stack, store, ctx, log)
}

/// `Lake.Module.oNoExportFacetConfig._lam_0`: `coNoExport`, or for the LLVM backend the error
/// "the LLVM backend only supports exporting Lean symbols" (logged, failing at its position).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.oNoExportFacetConfig._lam_0", world, boxed)]
pub fn module_o_no_export_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    if is_llvm(&m) {
        let log = lean_obj::LArray::<Obj>::from_obj(log);
        let pos = lean_obj::Nat::from_u64(log.len() as u64).into_obj();
        let msg = LString::new("the LLVM backend only supports exporting Lean symbols").into_obj();
        let entry = Obj::new_ctor(0, [msg], 1).u8(0, 3).finish();
        return Obj::new_ctor(1, [pos, log.push(entry).into_obj()], 0).finish();
    }
    fetch_module_facet(
        MODULE_CO_NO_EXPORT.get(),
        m,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Module.leanArtsFacetConfig._lam_0`: `(·.irArts.fetch)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.leanArtsFacetConfig._lam_0", world, boxed)]
pub fn module_lean_arts_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    fetch_module_facet(MODULE_IR_ARTS.get(), m, fetch, pkg, stack, store, ctx, log)
}

/// `Lake.Module.depsFacetConfig._lam_0`: `(·.toOpaque) <$> mod.presetup.fetch`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.depsFacetConfig._lam_0", world, boxed)]
pub fn module_deps_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let r = fetch_module_facet(MODULE_PRESETUP.get(), m, fetch, pkg, stack, store, ctx, log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let job = crate::build::job_basic::to_opaque(c.field(0).clone());
    Obj::new_ctor(0, [job, c.field(1).clone()], 0).finish()
}

/// `Lake.Module.linkInfoExportFacetConfig._lam_0`: `recComputeModuleLinkInfo (shouldExport := true)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.linkInfoExportFacetConfig._lam_0", world, boxed)]
pub fn module_link_info_export_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let (pkg, store) = (
        lean_types::Option::<Obj>::cast_ref(pkg),
        crate::build::job_m::Store::cast_ref(store),
    );
    crate::build::module_imports::rec_compute_module_link_info(
        m, true, fetch, pkg, stack, store, ctx, log,
    )
}

/// `Lake.Module.linkInfoNoExportFacetConfig._lam_0`: `recComputeModuleLinkInfo (shouldExport :=
/// false)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.linkInfoNoExportFacetConfig._lam_0", world, boxed)]
pub fn module_link_info_no_export_fetch_lam_0(
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let (pkg, store) = (
        lean_types::Option::<Obj>::cast_ref(pkg),
        crate::build::job_m::Store::cast_ref(store),
    );
    crate::build::module_imports::rec_compute_module_link_info(
        m, false, fetch, pkg, stack, store, ctx, log,
    )
}

// ----- The library's facet lambdas.

/// `Lake.LeanLib.leanArtsFacetConfig._lam_0`: `(·.irArts.fetch)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.LeanLib.leanArtsFacetConfig._lam_0", world, boxed)]
pub fn lean_lib_lean_arts_fetch_lam_0(
    lib: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let info = crate::build::infos::lean_lib_facet_core(
        crate::build::infos::LEAN_LIB_IR_ARTS.get().clone(),
        lib,
    );
    let pkg = lean_types::Option::<Obj>::cast_ref(pkg);
    let store = crate::build::job_m::Store::cast_ref(store);
    crate::build::fetch::build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// `Lake.LeanLib.staticFacetConfig._lam_0`: `(LeanLib.recBuildStatic · false)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.LeanLib.staticFacetConfig._lam_0", world, boxed)]
pub fn lean_lib_static_fetch_lam_0(
    lib: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let (pkg, store) = (
        lean_types::Option::<Obj>::cast_ref(pkg),
        crate::build::job_m::Store::cast_ref(store),
    );
    crate::build::library::lean_lib_rec_build_static(lib, false, fetch, pkg, stack, store, ctx, log)
}

/// `Lake.LeanLib.staticExportFacetConfig._lam_0`: `(LeanLib.recBuildStatic · true)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.LeanLib.staticExportFacetConfig._lam_0", world, boxed)]
pub fn lean_lib_static_export_fetch_lam_0(
    lib: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_obj::Value;
    let (pkg, store) = (
        lean_types::Option::<Obj>::cast_ref(pkg),
        crate::build::job_m::Store::cast_ref(store),
    );
    crate::build::library::lean_lib_rec_build_static(lib, true, fetch, pkg, stack, store, ctx, log)
}

// ----- The package's build-cache facets (`mkOptBuildCacheFacetConfig`,
// `mkOptBuildArchiveFacetConfig`, `mkBuildCacheFacetConfig`).

fn name_str(n: &Obj) -> String {
    use lean_obj::Value;
    let n = lean_types::init::prelude::Name::cast_ref(n).clone();
    slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
        .as_str()
        .to_string()
}

/// `s!"{pkg.baseName}:{Name.eraseHead facet}"`, a build-archive job's caption.
fn archive_caption(p: &Obj, facet: &Obj) -> LString {
    use lean_obj::Value;
    let base = p.ctor().expect("a Package").field(1).clone();
    let head =
        crate::util::name::erase_head(lean_types::init::prelude::Name::cast_ref(facet).clone())
            .into_obj();
    LString::new(&format!("{}:{}", name_str(&base), name_str(&head)))
}

fn state_parts(r: &Obj) -> (u8, Obj, Obj) {
    let c = r.ctor().expect("an EResult");
    (c.tag(), c.field(0).clone(), c.field(1).clone())
}

/// What an optional build-cache facet's job fetches (v4.37's `mkOptBuildCacheFacetConfig fetch`):
/// a build archive (`mkOptBuildArchiveFacetConfig`: the Reservoir barrel or the GitHub release)
/// or the package's artifact cache (`Package.fetchArtifactCache`).
#[derive(Clone, Copy)]
enum OptBuildCache {
    Barrel,
    Release,
    ArtifactCache,
}

/// `mkOptBuildCacheFacetConfig fetch`: an optional job (registered with the package's caption)
/// that runs asynchronously `try fetch pkg; return true catch _ => updateAction .fetch; return
/// false`. A build archive's `fetch` is `let url ← getUrl pkg; pkg.fetchBuildArchive url
/// (archiveFile pkg) headers` (`mkOptBuildArchiveFacetConfig archiveFile getUrl headers`).
#[allow(clippy::too_many_arguments)]
fn opt_build_cache(
    kind: OptBuildCache,
    headers: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::build::job_m::Store;
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    let caption = archive_caption(&p, &facet);
    let (ps, hs) = (
        lean_obj::Shared::new(p.clone()),
        lean_obj::Shared::new(headers),
    );
    // The JobM body: `(fetch, pkg, stack, store, ctx, state, world)`.
    let body = Closure::from_fn(7, move |args| {
        let (fetch, pkg, stack, store, ctx) = (
            &args[0],
            LOpt::cast_ref(&args[1]),
            &args[2],
            Store::cast_ref(&args[3]),
            &args[4],
        );
        let p = ps.get().clone();
        // The fetch's final state, `Ok` when it succeeded.
        let fetched = match kind {
            OptBuildCache::ArtifactCache => {
                let r = crate::build::package::package_fetch_artifact_cache(
                    p,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    args[5].clone(),
                );
                let (tag, _, s) = state_parts(&r);
                if tag == 0 { Ok(s) } else { Err(s) }
            }
            OptBuildCache::Barrel | OptBuildCache::Release => {
                let barrel = matches!(kind, OptBuildCache::Barrel);
                let r = if barrel {
                    crate::build::package::package_get_barrel_url(
                        p.clone(),
                        fetch,
                        pkg,
                        stack,
                        store,
                        ctx,
                        args[5].clone(),
                    )
                } else {
                    crate::build::package::package_get_release_url(
                        p.clone(),
                        fetch,
                        pkg,
                        stack,
                        store,
                        ctx,
                        args[5].clone(),
                    )
                };
                let (tag, url, s) = state_parts(&r);
                if tag == 0 {
                    let file = if barrel {
                        crate::config::package::barrel_file(p.clone())
                    } else {
                        crate::config::package::build_archive_file(p.clone())
                    };
                    let headers = lean_obj::LArray::<LString>::cast_ref(hs.get());
                    let r = crate::build::package::package_fetch_build_archive(
                        p,
                        LString::from_obj(url),
                        file,
                        headers,
                        fetch,
                        pkg,
                        stack,
                        store,
                        ctx,
                        s,
                    );
                    let (tag, _, s) = state_parts(&r);
                    if tag == 0 { Ok(s) } else { Err(s) }
                } else {
                    Err(s)
                }
            }
        };
        // A JobM run's state, on its error side when the fetch failed (Lake logs the failure; JobM's
        // errors are log positions).
        // not a Lean exception: a job state
        match fetched {
            Ok(s) => Obj::new_ctor(0, [Obj::boxed(1), s], 0).finish(),
            // `catch _ => updateAction .fetch; return false`.
            Err(mut s) => {
                let action = s.ctor().expect("a JobState").u8(0);
                s.make_mut()
                    .expect("a JobState")
                    .set_u8(0, crate::build::job_basic::job_action_merge(action, 4));
                Obj::new_ctor(0, [Obj::boxed(0), s], 0).finish()
            }
        }
    })
    .into_obj();
    let (bs, dks) = (
        lean_obj::Shared::new(body),
        lean_obj::Shared::new(dk.clone()),
    );
    // The registered FetchM action: `Job.async body`, `(fetch, pkg, stack, store, ctx, log, world)`.
    let x = Closure::from_fn(7, move |args| {
        let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
        let (pkg, store) = (LOpt::cast_ref(&args[1]), Store::cast_ref(&args[3]));
        let job = crate::build::job_monad::job_async(
            dks.get().clone(),
            bs.get().clone(),
            lean_obj::Nat::from_u64(0),
            LString::new(""),
            args[0].clone(),
            pkg,
            &args[2],
            store,
            &args[4],
            &nil,
        );
        Obj::new_ctor(0, [job, args[5].clone()], 0).finish()
    })
    .into_obj();
    let (pkg, store) = (LOpt::cast_ref(pkg), Store::cast_ref(store));
    crate::build::register::with_register_job(
        dk, caption, x, true, fetch, pkg, stack, store, ctx, log,
    )
}

type LOpt = lean_types::Option<Obj>;

/// `Lake.Package.optBarrelFacetConfig._lam_2`: the Reservoir barrel (`barrelFile`,
/// `getBarrelUrl`, Reservoir's headers).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.optBarrelFacetConfig._lam_2", world, boxed)]
pub fn package_opt_barrel_fetch_lam_2(
    headers: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    opt_build_cache(
        OptBuildCache::Barrel,
        headers,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Package.optGitHubReleaseFacetConfig._lam_2`: the GitHub release archive
/// (`buildArchiveFile`, `getReleaseUrl`, no headers).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.optGitHubReleaseFacetConfig._lam_2", world, boxed)]
pub fn package_opt_github_release_fetch_lam_2(
    headers: Obj,
    facet: Obj,
    dk: Obj,
    _prio: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    opt_build_cache(
        OptBuildCache::Release,
        headers,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Package.optArtifactCacheFacetConfig._lam_2` (v4.37): `mkOptBuildCacheFacetConfig
/// fetchArtifactCache`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.optArtifactCacheFacetConfig._lam_2", world, boxed)]
pub fn package_opt_artifact_cache_fetch_lam_2(
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    opt_build_cache(
        OptBuildCache::ArtifactCache,
        Obj::boxed(0),
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `mkBuildCacheFacetConfig optFacet what` (v4.37; `mkBuildArchiveFacetConfig` before): a job
/// (registered with the package's caption) that fetches the optional facet and fails with
/// `failed to fetch <what><details>` when it did not succeed.
#[allow(clippy::too_many_arguments)]
fn build_archive(
    what: &'static str,
    opt_facet: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::build::job_m::Store;
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    let caption = archive_caption(&p, &facet);
    let info = crate::build::infos::package_facet_core(
        lean_types::init::prelude::Name::cast_ref(&opt_facet).clone(),
        p.clone(),
    );
    let (ps, os) = (lean_obj::Shared::new(p), lean_obj::Shared::new(opt_facet));
    // The mapM step: `(success, fetch, pkg, stack, store, ctx, state, world)`.
    let k = Closure::from_fn(8, move |args| {
        let s = args[6].clone();
        if args[0].unbox() == Some(1) {
            return Obj::new_ctor(0, [Obj::boxed(0), s], 0).finish();
        }
        let (fetch, pkg, stack, store, ctx) = (
            &args[1],
            LOpt::cast_ref(&args[2]),
            &args[3],
            Store::cast_ref(&args[4]),
            &args[5],
        );
        let facet = lean_types::init::prelude::Name::cast_ref(os.get()).clone();
        let r = crate::build::package::package_opt_facet_details(
            ps.get().clone(),
            facet,
            fetch,
            pkg,
            stack,
            store,
            ctx,
            s,
        );
        let (_, details, mut s) = state_parts(&r);
        let msg = LString::new(&format!(
            "failed to fetch {what}{}",
            LString::from_obj(details).as_str()
        ));
        let log = lean_obj::LArray::<Obj>::cast_ref(s.ctor().expect("a JobState").field(0)).clone();
        let pos = lean_obj::Nat::from_u64(log.len() as u64).into_obj();
        let entry = Obj::new_ctor(0, [msg.into_obj()], 1).u8(0, 3).finish();
        s.make_mut()
            .expect("a JobState")
            .set(0, log.push(entry).into_obj());
        Obj::new_ctor(1, [pos, s], 0).finish()
    })
    .into_obj();
    let (is, ks, dks) = (
        lean_obj::Shared::new(info),
        lean_obj::Shared::new(k),
        lean_obj::Shared::new(dk.clone()),
    );
    // The registered FetchM action: `(← fetch info).mapM k`.
    let x = Closure::from_fn(7, move |args| {
        let (pkg, store) = (LOpt::cast_ref(&args[1]), Store::cast_ref(&args[3]));
        let r = crate::build::fetch::build_info_fetch(
            is.get().clone(),
            args[0].clone(),
            pkg,
            &args[2],
            store,
            &args[4],
            args[5].clone(),
        );
        let (tag, job, log) = state_parts(&r);
        if tag != 0 {
            return r;
        }
        let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
        let job = crate::build::job_monad::map_m(
            dks.get().clone(),
            job,
            ks.get().clone(),
            lean_obj::Nat::from_u64(0),
            false,
            args[0].clone(),
            pkg,
            &args[2],
            store,
            &args[4],
            &nil,
        );
        Obj::new_ctor(0, [job, log], 0).finish()
    })
    .into_obj();
    let (pkg, store) = (LOpt::cast_ref(pkg), Store::cast_ref(store));
    crate::build::register::with_register_job(
        dk, caption, x, false, fetch, pkg, stack, store, ctx, log,
    )
}

/// `Lake.Package.buildCacheFacetConfig._lam_2`: `mkBuildCacheFacetConfig optBuildCacheFacet
/// "build cache"`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.buildCacheFacetConfig._lam_2", world, boxed)]
pub fn package_build_cache_fetch_lam_2(
    opt: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    build_archive(
        "build cache",
        opt,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Package.artifactCacheFacetConfig._lam_2` (v4.37): `mkBuildCacheFacetConfig
/// optArtifactCacheFacet "artifact cache"`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.artifactCacheFacetConfig._lam_2", world, boxed)]
pub fn package_artifact_cache_fetch_lam_2(
    opt: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    build_archive(
        "artifact cache",
        opt,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Package.barrelFacetConfig._lam_2`: `mkBuildCacheFacetConfig optReservoirBarrelFacet
/// "Reservoir build"`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.barrelFacetConfig._lam_2", world, boxed)]
pub fn package_barrel_fetch_lam_2(
    opt: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    build_archive(
        "Reservoir build",
        opt,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Package.gitHubReleaseFacetConfig._lam_2`: `mkBuildCacheFacetConfig
/// optGitHubReleaseFacet "GitHub release"`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.gitHubReleaseFacetConfig._lam_2", world, boxed)]
pub fn package_github_release_fetch_lam_2(
    opt: Obj,
    facet: Obj,
    dk: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    build_archive(
        "GitHub release",
        opt,
        facet,
        dk,
        p,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Lake.Module.importInfoFacetConfig._lam_2` (v4.37: the fetch under `ensureJob`, over the job's
/// data kind): the module's header awaited, then its import info fetched (`fetchImportInfo
/// mod.relLeanFile.toString mod.pkg.keyName mod.name header (allowNonModules :=
/// mod.allowNonModules)`); a failure is a failed job.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Module.importInfoFacetConfig._lam_2", world, boxed)]
pub fn module_import_info_fetch_lam_2(
    kind: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::build::infos::MODULE_HEADER;
    use lean_obj::Value;
    crate::build::register::ensure_job_rs(kind, log, |log| {
        let r = fetch_module_facet(
            MODULE_HEADER.get(),
            m.clone(),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        );
        let (tag, job, log) = state_parts(&r);
        if tag != 0 {
            return r;
        }
        let r = crate::build::job_monad::job_await(job, log);
        let (tag, header, log) = state_parts(&r);
        if tag != 0 {
            return r;
        }
        let file =
            LString::from_obj(crate::config::module::module_rel_lean_file(m.clone()).into_obj());
        let c = m.ctor().expect("a Module");
        let name = lean_types::init::prelude::Name::cast_ref(c.field(1)).clone();
        let p = c.field(0).ctor().expect("a LeanLib").field(0).clone();
        let key = lean_types::init::prelude::Name::cast_ref(p.ctor().expect("a Package").field(2))
            .clone();
        let allow = crate::config::module::module_allow_non_modules(&m);
        let header = lean_types::lean::setup::ModuleHeader::cast_ref(&header);
        let (pkg, store) = (
            LOpt::cast_ref(pkg),
            crate::build::job_m::Store::cast_ref(store),
        );
        crate::build::module_imports::fetch_import_info(
            file, &key, name, header, allow, false, false, fetch, pkg, stack, store, ctx, log,
        )
    })
}

/// `Lake.Module.elabImportInfoFacetConfig._lam_2` (v4.38 `Lake/Build/Module.lean:600`):
/// fetches `header`, uses `fetchImportInfo` with `elabOnly := true` for modules, or delegates to
/// `importInfoFacet`.
#[lean_obj::lean_export("Lake.Module.elabImportInfoFacetConfig._lam_2", world, boxed)]
pub fn module_elab_import_info_fetch_lam_2(
    kind: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::build::infos::{MODULE_HEADER, MODULE_IMPORT_INFO};
    use lean_obj::Value;
    crate::build::register::ensure_job_rs(kind, log, |log| {
        let r = fetch_module_facet(
            MODULE_HEADER.get(),
            m.clone(),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        );
        let (tag, job, log) = state_parts(&r);
        if tag != 0 {
            return r;
        }
        let r = crate::build::job_monad::job_await(job, log);
        let (tag, header, log) = state_parts(&r);
        if tag != 0 {
            return r;
        }
        let is_module = header.ctor().is_some_and(|c| c.u8(0) != 0);
        if is_module {
            let file = LString::from_obj(
                crate::config::module::module_rel_lean_file(m.clone()).into_obj(),
            );
            let c = m.ctor().expect("a Module");
            let name = lean_types::init::prelude::Name::cast_ref(c.field(1)).clone();
            let p = c.field(0).ctor().expect("a LeanLib").field(0).clone();
            let key =
                lean_types::init::prelude::Name::cast_ref(p.ctor().expect("a Package").field(2))
                    .clone();
            let allow = crate::config::module::module_allow_non_modules(&m);
            let header = lean_types::lean::setup::ModuleHeader::cast_ref(&header);
            let (pkg, store) = (
                LOpt::cast_ref(pkg),
                crate::build::job_m::Store::cast_ref(store),
            );
            crate::build::module_imports::fetch_import_info(
                file, &key, name, header, allow, true, true, fetch, pkg, stack, store, ctx, log,
            )
        } else {
            fetch_module_facet(
                MODULE_IMPORT_INFO.get(),
                m,
                fetch,
                pkg,
                stack,
                store,
                ctx,
                log,
            )
        }
    })
}
