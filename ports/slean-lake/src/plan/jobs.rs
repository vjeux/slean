//! spec 031 FR112: an edit below a root module's imports reuses the recorded build's jobs.
//!
//! The root package's jobs fetch few keys outside the package: in row 8's project (a library
//! requiring Mathlib, 91 215 keys), its 24 keys fetch 2 others when nothing is rebuilt and 18 235
//! (each imported module's `input` and `metaExportInfo`) when a root module is. A build that
//! ends well keeps, with its plan:
//! - the results of those *boundary* keys (their objects in one table, equal objects once, with
//!   references to the workspace's packages for what the workspace itself holds);
//! - the state of every job registered outside the root package (caption, kind, log, action,
//!   flags, build time), so that the monitor counts and reports them as the build would;
//! - the parsed header of each root module.
//!
//! A later `lake build` whose plan's observations all hold but root modules' sources whose headers
//! did not change runs Lake with the boundary keys' fetches answered by their results and those
//! jobs registered as finished: only the root package's jobs run, the rest of the workspace
//! (Mathlib's 18 000 jobs) is neither fetched nor checked.

use lean_obj::graph::{Node, node};
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use slean_base::sync::Mutex;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};

// ===== Recording =====

#[derive(Default)]
struct Rec {
    /// The build's store reference and build context.
    build: Option<(Shared<Obj>, Shared<Obj>)>,
    /// Keys outside the root package a root key fetched (repeats included).
    boundary: Vec<Shared<Obj>>,
    /// The jobs registered through slean's `registerJob` ports, by address, with whether the
    /// root package registered them (the objects kept alive in `regs`, so that no address is
    /// reused).
    hooked: HashMap<usize, bool>,
    regs: Vec<Shared<Obj>>,
    /// Every registered job the monitor took, in order (a lakefile's own code may register a
    /// job without the ports: Lean inlines `registerJob`).
    drained: Vec<Shared<Obj>>,
    /// Each root module's source path and parsed header, and its name.
    headers: Vec<(Vec<u8>, Shared<Obj>, Shared<Obj>)>,
    /// The root module each job a root module's key registered belongs to (its name), by the
    /// job's address.
    modules: HashMap<usize, Shared<Obj>>,
    /// The root package's key name.
    root: Option<Shared<Obj>>,
}

static REC: Mutex<Option<Rec>> = Mutex::new(None);
static RECORDING: AtomicBool = AtomicBool::new(false);
/// The current build's root package name and workspace, for classifying keys without the lock (a
/// run builds more than once: loading the configuration builds in a workspace of its own).
static ROOT_WS: slean_base::sync::RwLock<Option<(Shared<Obj>, Shared<Obj>)>> =
    slean_base::sync::RwLock::new(None);

fn root_ws() -> Option<(Shared<Obj>, Shared<Obj>)> {
    ROOT_WS.read().unwrap_or_else(|e| e.into_inner()).clone()
}

thread_local! {
    /// The keys whose build functions run on this thread, innermost last.
    static CURRENT: RefCell<Vec<Obj>> = const { RefCell::new(Vec::new()) };
    /// spec 031 FR112, root keys: the module jobs being registered on this thread ([`registering`]),
    /// innermost last: each module's name and its job's caption.
    static REGISTERING: RefCell<Vec<(Obj, String)>> = const { RefCell::new(Vec::new()) };
}

/// spec 031 FR112, root keys: a module's build function about to register its job captioned
/// `caption` (a module facet's: Lake registers it from a job's continuation, on whatever thread runs
/// it, where no key is current): while the guard lives, the registration of that caption on this
/// thread is the module `m`'s (a registration its body makes first, of another caption, is not).
pub fn registering(m: &Obj, caption: &LString) -> Registering {
    if RECORDING.load(Ordering::Relaxed) {
        let name = field(m, 1).clone();
        REGISTERING.with(|r| r.borrow_mut().push((name, caption.as_str().to_string())));
        Registering(true)
    } else {
        Registering(false)
    }
}

/// [`registering`]'s guard.
pub struct Registering(bool);

impl Drop for Registering {
    fn drop(&mut self) {
        if self.0 {
            REGISTERING.with(|r| {
                r.borrow_mut().pop();
            });
        }
    }
}

fn rec() -> std::sync::MutexGuard<'static, Option<Rec>> {
    REC.lock().unwrap_or_else(|e| e.into_inner())
}

/// Starts recording the build's jobs (with the plan's observations, spec 031 FR106).
pub(super) fn start_recording() {
    *rec() = Some(Rec::default());
    RECORDING.store(true, Ordering::Release);
}

/// Whether the build's jobs are recorded (spec 031 FR123: they still are once the plan's
/// observations stopped, as after a CDN install).
pub(super) fn recording() -> bool {
    RECORDING.load(Ordering::Acquire)
}

/// The build `start_build` started: its store and build context.
pub fn saw_build(store: &Obj, bctx: &Obj) {
    if !RECORDING.load(Ordering::Acquire) {
        return;
    }
    let ws = field(bctx, 1).clone();
    let root = key_name(&crate::config::workspace::root(&ws));
    // `ws.lakeCache.dir` (field 2; `Cache` is a trivial structure).
    {
        use lean_types::init::system::file_path::{FilePath, FilePathApi};
        super::record::lake_cache(
            FilePath::cast_ref(field(&ws, 2))
                .to_string()
                .as_str()
                .as_bytes(),
        );
    }
    *ROOT_WS.write().unwrap_or_else(|e| e.into_inner()) = Some((
        Shared::new(root.clone().into_obj()),
        Shared::new(ws.clone()),
    ));
    // A new build: what an earlier one (the configuration's) recorded is not this one's.
    if let Some(r) = rec().as_mut() {
        *r = Rec {
            build: Some((Shared::new(store.clone()), Shared::new(bctx.clone()))),
            root: Some(Shared::new(root.into_obj())),
            ..Rec::default()
        };
    }
}

/// The key `key`'s build function starts on this thread.
pub fn enter(key: &Obj) {
    if RECORDING.load(Ordering::Relaxed) {
        CURRENT.with(|c| c.borrow_mut().push(key.clone()));
    }
}

/// The innermost key's build function ended on this thread.
pub fn leave() {
    if RECORDING.load(Ordering::Relaxed) {
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }
}

/// A fetch of `key` from the build function of the key on the call stack's top.
pub fn saw_fetch(stack: &Obj, key: &Obj) {
    if !RECORDING.load(Ordering::Relaxed) {
        return;
    }
    let Some(parent) = stack.ctor().filter(|c| c.tag() == 1).map(|c| c.field(0)) else {
        return;
    };
    // Under the read lock, without taking references: every fetch of the build passes here.
    let boundary = {
        let g = ROOT_WS.read().unwrap_or_else(|e| e.into_inner());
        let Some((root, ws)) = g.as_ref() else {
            return;
        };
        is_root(parent, root.get(), ws.get()) && !is_root(key, root.get(), ws.get())
    };
    if boundary && let Some(r) = rec().as_mut() {
        r.boundary.push(Shared::new(key.clone()));
    }
    // spec 031 FR112, root keys: the facets of root modules another module's key, or a key of
    // none, fetches (the only ones a reusing build answers).
    if !boundary
        && let Some(c) = key.ctor().filter(|c| c.tag() == 4)
        && let Some(km) = module_of(key)
        && module_of(parent).is_none_or(|pm| !name_eq(pm, km))
    {
        let facet = c.field(1);
        let known = CROSS_FACETS
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .any(|f| name_eq(f.get(), facet));
        if !known {
            CROSS_FACETS
                .write()
                .unwrap_or_else(|e| e.into_inner())
                .push(Shared::new(facet.clone()));
        }
    }
}

/// spec 031 FR112, root keys: the facets [`saw_fetch`] saw fetched across root modules.
static CROSS_FACETS: slean_base::sync::RwLock<Vec<Shared<Obj>>> =
    slean_base::sync::RwLock::new(Vec::new());

/// A job registered with the build (its monitor's queue).
pub fn saw_register(job: &Obj) {
    if !RECORDING.load(Ordering::Relaxed) {
        return;
    }
    let key = CURRENT.with(|c| c.borrow().last().cloned());
    let root = match (&key, root_ws()) {
        (Some(k), Some((root, ws))) => is_root(k, root.get(), ws.get()),
        _ => true,
    };
    // spec 031 FR112, root keys: a module facet's build function registers it (`registering`).
    let caption = LString::cast_ref(field(job, 2)).as_str();
    let module = REGISTERING.with(|g| {
        g.borrow()
            .last()
            .filter(|(_, c)| c == caption)
            .map(|(m, _)| m.clone())
    });
    if let Some(r) = rec().as_mut() {
        r.hooked.insert(job.addr(), root);
        r.regs.push(Shared::new(job.clone()));
        if root && let Some(m) = module {
            r.modules.insert(job.addr(), Shared::new(m));
        }
    }
}

/// The jobs the monitor took from the build's queue, in order.
pub fn saw_drained(jobs: &LArray<Obj>) {
    if !RECORDING.load(Ordering::Relaxed) || jobs.is_empty() {
        return;
    }
    if let Some(r) = rec().as_mut() {
        r.drained
            .extend(jobs.iter().map(|j| Shared::new(j.clone())));
    }
}

/// Whether the root package registered the job captioned `caption` that no port saw registered:
/// a lakefile's target (`<package>/<target>`), by its package's name; `None` when the caption names
/// no package.
fn root_by_caption(caption: &str, ws: &Obj, root: &Obj) -> Option<bool> {
    let (pkg, _) = caption.split_once('/')?;
    let s = |n: &Obj| {
        slean_init::core_data::init::data::to_string::name::name_to_string(
            Name::cast_ref(n).clone(),
            false,
        )
        .as_str()
        .to_string()
    };
    let mut found = None;
    for p in crate::config::workspace::packages(ws).iter() {
        if s(field(p, 1)) == pkg {
            if found.is_some() {
                return None;
            }
            found = Some(name_eq(field(p, 2), root));
        }
    }
    found
}

/// A module's source parsed: its path and header, kept for a root module.
pub fn saw_header(m: &Obj, path: &str, header: &Obj) {
    if !RECORDING.load(Ordering::Relaxed) {
        return;
    }
    let pkg = key_name(&crate::config::module::module_pkg(m));
    let mut guard = rec();
    let Some(r) = guard.as_mut() else {
        return;
    };
    if r.root
        .as_ref()
        .is_some_and(|root| name_eq(root.get(), pkg.as_obj()))
    {
        r.headers.push((
            path.as_bytes().to_vec(),
            Shared::new(header.clone()),
            Shared::new(field(m, 1).clone()),
        ));
    }
}

/// The module a build key is of (`module`, `packageModule`, or a facet of one), by its name.
fn module_of(key: &Obj) -> Option<&Obj> {
    let c = key.ctor()?;
    match c.tag() {
        0 => Some(c.field(0)),
        2 => Some(c.field(1)),
        4 => module_of(c.field(0)),
        _ => None,
    }
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// A package's key name (`Package.keyName`, field 2: its base name and workspace index), which
/// build keys name it by.
fn key_name(pkg: &Obj) -> Name {
    Name::cast_ref(field(pkg, 2)).clone()
}

fn name_eq(a: &Obj, b: &Obj) -> bool {
    lean_types::externs::init::prelude::name_beq(Name::cast_ref(a), Name::cast_ref(b))
}

/// Whether the root package owns the build key `key` (`BuildKey`: `module` 0, `package` 1,
/// `packageModule` 2, `packageTarget` 3, `facet` 4 of a target key).
fn is_root(key: &Obj, root: &Obj, ws: &Obj) -> bool {
    let Some(c) = key.ctor() else {
        return false;
    };
    match c.tag() {
        0 => {
            let found = crate::config::config_target::workspace_find_module_q(
                Name::cast_ref(c.field(0)).clone(),
                ws,
            );
            use lean_types::containers::OptionApi;
            found.get().is_some_and(|m| {
                let pkg = key_name(&crate::config::module::module_pkg(m));
                name_eq(root, pkg.as_obj())
            })
        }
        1..=3 => name_eq(root, c.field(0)),
        4 => is_root(c.field(0), root, ws),
        _ => false,
    }
}

lean_obj::import! {
    /// `ST.Ref.get r`.
    fn st_ref_get_j(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_j(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set`.
    fn st_ref_put_j(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
}

/// What [`capture`] leaves for a later build.
pub(super) enum Captured {
    /// The jobs, encoded: the plan's jobs file.
    New(Vec<u8>),
    /// The reused plan's jobs file as it is: this build fetched no boundary key the plan lacks
    /// and registered no other job outside the root package, and its root headers are the
    /// plan's.
    Same,
}

/// The jobs the recorded build leaves for a later build (spec 031 FR112), or why it leaves none;
/// also the root modules' sources. A build that failed (`ok` false) leaves only a reused plan's
/// jobs as they were: the root package's failure changes nothing outside it.
pub(super) fn capture(ok: bool) -> Result<(Captured, Vec<Vec<u8>>), String> {
    let t_capture = std::time::Instant::now();
    RECORDING.store(false, Ordering::Release);
    let Some(r) = rec().take() else {
        return Err("no build".into());
    };
    let Some((store, bctx)) = r.build else {
        return Err("no build".into());
    };
    let ws = field(bctx.get(), 1).clone();
    let root_name = r
        .root
        .as_ref()
        .map(|n| n.get().clone())
        .ok_or("no root package")?;
    // The registered jobs outside the root package, in the monitor's order, and how many the
    // root package registered.
    let mut outside = Vec::new();
    let mut roots = 0u32;
    for job in &r.drained {
        let root = match r.hooked.get(&job.get().addr()) {
            Some(root) => *root,
            None => {
                let caption = LString::cast_ref(field(job.get(), 2)).as_str().to_string();
                root_by_caption(&caption, &ws, &root_name).ok_or_else(|| {
                    format!("the registered job '{caption}': its package is not known")
                })?
            }
        };
        if root {
            roots += 1;
        } else {
            outside.push(job.get().clone());
        }
    }
    // spec 031 FR112, root keys: the jobs root modules' keys registered (the monitor's order),
    // each with its module's name.
    let module_jobs: Vec<(Obj, Obj)> = r
        .drained
        .iter()
        .filter_map(|j| {
            Some((
                r.modules.get(&j.get().addr())?.get().clone(),
                j.get().clone(),
            ))
        })
        .collect();
    let modules = root_modules(&r.headers, &module_jobs)?;
    let sources: Vec<Vec<u8>> = modules.iter().map(|m| m.path.clone()).collect();
    if let Some(m) = memo_guard().as_ref()
        && active()
        && r.headers.is_empty()
    {
        let all_memo = r
            .boundary
            .iter()
            .all(|k| canonical(k.get()).is_ok_and(|kb| m.boundary.contains_key(&kb)));
        let same_outside = outside.len() == m.registered.len()
            && outside
                .iter()
                .all(|j| m.registered_addrs.contains(&j.addr()));
        let same_sources = m.plan.headers.len() == sources.len()
            && m.plan.headers.iter().all(|(p, _)| sources.contains(p));
        if all_memo && same_outside && same_sources && roots == m.plan.roots {
            super::record::log("jobs kept: the reused plan's");
            return Ok((Captured::Same, sources));
        }
    }
    if !ok {
        // spec 031 FR112, root keys: a failed build that reused a plan's root keys leaves that
        // plan's jobs, the root modules it ran past `replay` (the failed one, and any it built)
        // marked built: their outputs are no observations of the plan, so a later build runs them.
        if let Some(m) = memo_guard().as_ref()
            && active()
            && !m.root.is_empty()
        {
            let mut built = std::collections::HashSet::new();
            for (name, j) in &module_jobs {
                if job_action(j).is_some_and(|a| a > super::record::REPLAY) {
                    built.insert(canonical(name)?);
                }
            }
            let mut plan = m.plan.clone();
            for rec in &mut plan.modules {
                rec.built |= built.contains(&rec.name);
            }
            let sources = plan.headers.iter().map(|(p, _)| p.clone()).collect();
            super::record::log("jobs kept: the reused plan's, its built modules marked");
            return Ok((Captured::New(plan.to_bytes()), sources));
        }
        return Err("the build failed".into());
    }
    let refs = WsRefs::of(&ws);
    let map = st_ref_get_j(store.get());
    // spec 031 FR112, root keys: a reused plan's table, its objects kept (those of the jobs this
    // build answered from it written as they were), unless it grew by a quarter since a build wrote
    // it whole (its objects no job holds any more).
    let seed = match memo_guard().as_mut() {
        Some(m) if active() && m.nodes.is_some() => {
            let base = m.plan.table_base;
            let grown = table_len(&m.plan.table) as u64 * 4 > base as u64 * 5;
            let pre = m.pre.take().and_then(|h| h.join().ok().flatten());
            pre.filter(|_| !grown)
                .map(|pre| (m.plan.table.clone(), pre, base))
        }
        _ => None,
    };
    let (mut table, base) = match seed {
        Some((bytes, pre, base)) => match Table::continuing(&refs, bytes, pre) {
            Some(t) => (t, Some(base)),
            None => (Table::new(&refs), None),
        },
        None => (Table::new(&refs), None),
    };
    // The plan's nodes of the jobs this build may have run again (the root modules that ran, the
    // dependencies' jobs), found by their bytes: their objects built anew are those nodes.
    if table.continues()
        && let Some(m) = memo_guard().as_ref()
    {
        let ran = |ix: u32| m.affected.get(ix as usize).copied().unwrap_or(true);
        table.index(
            m.plan
                .root_keys
                .iter()
                .filter(|k| ran(k.module))
                .map(|k| (k.rec.as_slice(), true))
                .chain(
                    m.plan
                        .root_registered
                        .iter()
                        .filter(|(ix, _)| ran(*ix))
                        .map(|(_, r)| (r.as_slice(), false)),
                )
                .chain(m.plan.root_other.iter().map(|r| (r.as_slice(), false)))
                .chain(m.plan.boundary.iter().map(|(_, r)| (r.as_slice(), true)))
                .chain(m.plan.registered.iter().map(|r| (r.as_slice(), false))),
        );
    }
    // A table written whole: room for about as many objects as the store holds jobs times 16
    // (Mathlib's: 692,565 for 43,564 keys), its maps never grown again.
    if base.is_none() {
        let mut jobs = 0usize;
        for_each_entry(&map, &mut |_, _| jobs += 1);
        table.reserve(jobs * 16);
    }
    let mut plan = JobPlan {
        roots,
        ..JobPlan::default()
    };
    let mut keys_seen = std::collections::HashSet::new();
    for k in &r.boundary {
        let kb = canonical(k.get())?;
        if !keys_seen.insert(kb.clone()) {
            continue;
        }
        let name = || {
            crate::build::key::to_string_port(k.get().clone())
                .as_str()
                .to_string()
        };
        let job = match slean_rt::containers::tree_map::raw::get_entry(
            &crate::build::key::quick_cmp_ord,
            &map,
            k.get(),
        ) {
            Some((_, job)) => job.clone(),
            // A reused plan's boundary job, answered before the store.
            None => memo_of(&kb).ok_or_else(|| format!("{}: no job", name()))?,
        };
        let mut rec = Vec::new();
        table
            .job(&job, true, &mut rec)
            .map_err(|e| format!("{}: {e}", name()))?;
        plan.boundary.push((kb, rec));
    }
    // The keys a root module's rebuild fetches that this build may not have (nothing was
    // rebuilt): Lake's `fetchTransImportArts` (`trans_import_arts`) fetches each transitively
    // imported module's `input` and `metaExportInfo` facets; those of every module outside the
    // root package the store holds.
    let wanted = [
        crate::build::infos::MODULE_INPUT.get().as_obj().clone(),
        crate::build::infos::MODULE_META_EXPORT_INFO
            .get()
            .as_obj()
            .clone(),
    ];
    let mut seeded = Vec::new();
    for_each_entry(&map, &mut |k, job| {
        if let Some(c) = k.ctor()
            && c.tag() == 4
            && wanted.iter().any(|f| name_eq(f, c.field(1)))
            && c.field(0).ctor().is_some_and(|t| t.tag() == 2)
            && !is_root(k, &root_name, &ws)
        {
            seeded.push((k.clone(), job.clone()));
        }
    });
    for (k, job) in seeded {
        let kb = canonical(&k)?;
        if !keys_seen.insert(kb.clone()) {
            continue;
        }
        let mut rec = Vec::new();
        table.job(&job, true, &mut rec).map_err(|e| {
            format!(
                "{}: {e}",
                crate::build::key::to_string_port(k.clone()).as_str()
            )
        })?;
        plan.boundary.push((kb, rec));
    }
    // A reused plan's boundary keys this build did not fetch (its root modules were not
    // rebuilt): kept, so that a later edit finds them.
    let carried: Vec<(Vec<u8>, Obj)> = match memo_guard().as_ref() {
        Some(m) if active() => m
            .boundary
            .iter()
            .filter(|(k, _)| !keys_seen.contains(*k))
            .map(|(k, j)| (k.clone(), j.get().clone()))
            .collect(),
        _ => Vec::new(),
    };
    for (kb, job) in carried {
        let mut rec = Vec::new();
        table.job(&job, true, &mut rec)?;
        plan.boundary.push((kb, rec));
    }
    for job in &outside {
        let mut rec = Vec::new();
        table.job(job, false, &mut rec).map_err(|e| {
            format!(
                "the registered job '{}': {e}",
                LString::cast_ref(field(job, 2)).as_str()
            )
        })?;
        plan.registered.push(rec);
    }
    // spec 031 FR112, root keys: every root module's key the store holds, and those of a reused
    // plan's modules its build answered before the store, each with its module's index; the jobs
    // each root module's keys registered.
    let index: rustc_hash::FxHashMap<&[u8], u32> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_slice(), i as u32))
        .collect();
    // The facets kept: those this build fetched across root modules, and those a reused plan kept
    // (a root module's rebuild fetches the `input` of every module it imports, Lake's
    // `fetchTransImportArts`: kept once a build rebuilt one).
    let mut facets: Vec<Vec<u8>> = CROSS_FACETS
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .map(|f| canonical(f.get()))
        .collect::<Result<_, _>>()?;
    if let Some(m) = memo_guard().as_ref()
        && active()
    {
        facets.extend(m.plan.root_facets.iter().cloned());
    }
    facets.sort();
    facets.dedup();
    let mut stored: Vec<(Obj, Obj)> = Vec::new();
    for_each_entry(&map, &mut |k, job| {
        if let Some(c) = k.ctor().filter(|c| c.tag() == 4)
            && module_of(k).is_some()
            && canonical(c.field(1)).is_ok_and(|f| facets.binary_search(&f).is_ok())
            && is_root(k, &root_name, &ws)
        {
            stored.push((k.clone(), job.clone()));
        }
    });
    plan.root_pkg = canonical(&root_name)?;
    let mut root_seen = rustc_hash::FxHashSet::default();
    for (k, job) in stored {
        let (Some(m), kb) = (module_of(&k), canonical(&k)?) else {
            continue;
        };
        let Some(&ix) = index.get(canonical(m)?.as_slice()) else {
            continue;
        };
        let c = k.ctor().expect("a facet key");
        let form = c.field(0).tag().unwrap_or(0);
        let Ok(facet) = facets.binary_search(&canonical(c.field(1))?) else {
            continue;
        };
        if !root_seen.insert(kb) {
            continue;
        }
        let mut rec = Vec::new();
        table.job(&job, true, &mut rec).map_err(|e| {
            format!(
                "{}: {e}",
                crate::build::key::to_string_port(k.clone()).as_str()
            )
        })?;
        plan.root_keys.push(RootKey {
            module: ix,
            form,
            facet: facet as u16,
            rec,
        });
    }
    // The keys this build answered from the reused plan, in its order, their records as it kept
    // them (the table continues its: their objects are its nodes), their module and facet
    // numbered anew.
    if let Some(m) = memo_guard().as_mut()
        && active()
    {
        let continues = table.continues();
        let modules: Vec<Option<u32>> = m
            .plan
            .modules
            .iter()
            .map(|r| index.get(r.name.as_slice()).copied())
            .collect();
        let facet_ix: Vec<Option<u16>> = m
            .plan
            .root_facets
            .iter()
            .map(|f| facets.binary_search(f).ok().map(|i| i as u16))
            .collect();
        let mut answered: Vec<(usize, Option<Obj>)> = m
            .root
            .iter()
            .filter(|(kb, _)| !root_seen.contains(*kb))
            .map(|(_, (_, j, at))| (*at, (!continues).then(|| j.get().clone())))
            .collect();
        answered.sort_unstable_by_key(|(at, _)| *at);
        let mut old = std::mem::take(&mut m.plan.root_keys);
        for (at, job) in answered {
            let Some(k) = old.get_mut(at) else {
                continue;
            };
            let (Some(Some(ix)), Some(Some(facet))) = (
                modules.get(k.module as usize),
                facet_ix.get(k.facet as usize),
            ) else {
                continue;
            };
            let rec = match job {
                None => std::mem::take(&mut k.rec),
                Some(job) => {
                    let mut rec = Vec::new();
                    table.job(&job, true, &mut rec)?;
                    rec
                }
            };
            plan.root_keys.push(RootKey {
                module: *ix,
                form: k.form,
                facet: *facet,
                rec,
            });
        }
    }
    plan.root_facets = facets;
    // The jobs the root modules' keys registered; one the reused plan registered keeps its record
    // when the table continues its.
    let mut kept = match memo_guard().as_mut() {
        Some(m) if active() && table.continues() => Some((
            std::mem::take(&mut m.reg_recs),
            std::mem::take(&mut m.plan.root_registered),
        )),
        _ => None,
    };
    for (m, job) in &module_jobs {
        let Some(&ix) = index.get(canonical(m)?.as_slice()) else {
            continue;
        };
        let old = kept
            .as_mut()
            .and_then(|(at_of, regs)| regs.get_mut(*at_of.get(&job.addr())?))
            .map(|(_, rec)| std::mem::take(rec))
            .filter(|rec| !rec.is_empty());
        let rec = match old {
            Some(rec) => rec,
            None => {
                let mut rec = Vec::new();
                table.job(job, false, &mut rec).map_err(|e| {
                    format!(
                        "the registered job '{}': {e}",
                        LString::cast_ref(field(job, 2)).as_str()
                    )
                })?;
                rec
            }
        };
        plan.root_registered.push((ix, rec));
    }
    // The root package's other jobs (its package's and libraries', a lakefile's), which a reusing
    // build registers at its end when none of its keys did (`ending`).
    for job in &r.drained {
        let addr = job.get().addr();
        if r.hooked.get(&addr).copied().unwrap_or(true) && !r.modules.contains_key(&addr) {
            let mut rec = Vec::new();
            table.job(job.get(), false, &mut rec).map_err(|e| {
                format!(
                    "the registered job '{}': {e}",
                    LString::cast_ref(field(job.get(), 2)).as_str()
                )
            })?;
            plan.root_other.push(rec);
        }
    }
    for m in &modules {
        plan.headers.push((m.path.clone(), m.header.clone()));
        plan.modules.push(ModRec {
            name: m.name.clone(),
            imports: m
                .imports
                .iter()
                .filter_map(|n| index.get(n.as_slice()).copied())
                .collect(),
            built: m.built,
        });
    }
    plan.table_base = base.unwrap_or(table.len());
    plan.table = std::sync::Arc::new(table.finish());
    super::record::log(&format!(
        "jobs kept: {} boundary keys, {} jobs registered outside the root package, {} in it ({} by root modules' keys, {} registered as answered), {} root sources, {} root module keys, {} objects; {} ms",
        plan.boundary.len(),
        plan.registered.len(),
        plan.roots,
        plan.root_registered.len(),
        ANSWERED_REGS.load(Ordering::Relaxed),
        plan.headers.len(),
        plan.root_keys.len(),
        table_len(&plan.table),
        t_capture.elapsed().as_millis()
    ));
    Ok((Captured::New(plan.to_bytes()), sources))
}

/// A root module as a plan keeps it (spec 031 FR112, root keys): its source, parsed header and
/// name (canonical bytes), the names of the modules it imports, and whether a build ran its jobs
/// past `replay` (its outputs are then no observations of the plan).
struct Module {
    path: Vec<u8>,
    header: Vec<u8>,
    name: Vec<u8>,
    imports: Vec<Vec<u8>>,
    built: bool,
}

/// The root modules a plan keeps: those whose headers this build parsed (`parsed`: path, header,
/// name), built when a job their keys registered (`jobs`: module name, job) ran past `replay`;
/// then, when this build answered a reused plan's root keys, that plan's other modules, as it
/// kept them (not built: their keys were answered).
fn root_modules(
    parsed: &[(Vec<u8>, Shared<Obj>, Shared<Obj>)],
    jobs: &[(Obj, Obj)],
) -> Result<Vec<Module>, String> {
    let mut built = std::collections::HashSet::new();
    for (m, j) in jobs {
        if job_action(j).is_some_and(|a| a > super::record::REPLAY) {
            built.insert(canonical(m)?);
        }
    }
    let mut out = Vec::with_capacity(parsed.len());
    let mut names = std::collections::HashSet::new();
    for (path, header, name) in parsed {
        let name = canonical(name.get())?;
        if !names.insert(name.clone()) {
            continue;
        }
        let imports = LArray::<Obj>::cast_ref(field(header.get(), 0))
            .iter()
            .map(|imp| canonical(field(imp, 0)))
            .collect::<Result<Vec<_>, _>>()?;
        out.push(Module {
            path: path.clone(),
            header: header_digest(&canonical(header.get())?),
            built: built.contains(&name),
            name,
            imports,
        });
    }
    if let Some(m) = memo_guard().as_ref()
        && active()
        && !m.root.is_empty()
    {
        for (i, rec) in m.plan.modules.iter().enumerate() {
            if names.contains(&rec.name) {
                continue;
            }
            let (path, header) = &m.plan.headers[i];
            out.push(Module {
                path: path.clone(),
                header: header.clone(),
                name: rec.name.clone(),
                imports: rec
                    .imports
                    .iter()
                    .filter_map(|&j| Some(m.plan.modules.get(j as usize)?.name.clone()))
                    .collect(),
                built: false,
            });
        }
    }
    Ok(out)
}

/// A job's action (`Lake.JobAction`'s index) once it finished, from its state.
fn job_action(job: &Obj) -> Option<u8> {
    let c = job.ctor()?;
    let result = crate::build::job_basic::task_result(c.field(0));
    Some(result.ctor()?.field(1).ctor()?.u8(0))
}

/// spec 031 FR123: whether this build took a table another workspace recorded that lacked a
/// boundary key the build fetched (its table is then recorded again, with them).
pub(super) fn cdn_missed() -> bool {
    if !reusing_cdn() {
        return false;
    }
    // One lock at a time (the build takes the memo's and the recording's in either order).
    let fetched: Vec<Vec<u8>> = match rec().as_ref() {
        Some(r) => r
            .boundary
            .iter()
            .filter_map(|k| canonical(k.get()).ok())
            .collect(),
        None => return false,
    };
    let memo = memo_guard();
    let Some(m) = memo.as_ref() else {
        return false;
    };
    fetched.iter().any(|kb| !m.boundary.contains_key(kb))
}

/// spec 031 FR123: this build's jobs outside its root package as a table another workspace may
/// take ([`install_cdn`]): every boundary key a root key fetched and every module outside the
/// root package's `input` and `metaExportInfo` the store holds, with their jobs (a table this
/// build took answered some: those, and the rest of its keys, kept from it), and the jobs
/// registered outside the root package; the dependency packages' objects named by package name,
/// and `root` (this workspace's directory) at the start of a string by [`ROOT_MARKER`].
pub(super) fn capture_cdn(root: &str) -> Result<Vec<u8>, String> {
    // The taken table's jobs, read before the recording's lock is taken (one lock at a time).
    let taken: HashMap<Vec<u8>, Obj> = match memo_guard().as_ref() {
        Some(m) if active() => m
            .boundary
            .iter()
            .map(|(k, j)| (k.clone(), j.get().clone()))
            .collect(),
        _ => HashMap::new(),
    };
    let guard = rec();
    let r = guard.as_ref().ok_or("no build")?;
    let (store, bctx) = r.build.as_ref().ok_or("no build")?;
    let ws = field(bctx.get(), 1).clone();
    let root_name = r
        .root
        .as_ref()
        .map(|n| n.get().clone())
        .ok_or("no root package")?;
    let refs = WsRefs::of_cdn(&ws, root);
    let map = st_ref_get_j(store.get());
    let mut table = Table::new(&refs);
    let mut plan = JobPlan::default();
    let mut keys_seen = std::collections::HashSet::new();
    let mut keyed: Vec<(Obj, Obj)> = Vec::new();
    for k in &r.boundary {
        let job = slean_rt::containers::tree_map::raw::get_entry(
            &crate::build::key::quick_cmp_ord,
            &map,
            k.get(),
        )
        .map(|(_, j)| j.clone())
        .or_else(|| taken.get(&canonical(k.get()).ok()?).cloned())
        .ok_or("a boundary key without a job")?;
        keyed.push((k.get().clone(), job));
    }
    let wanted = [
        crate::build::infos::MODULE_INPUT.get().as_obj().clone(),
        crate::build::infos::MODULE_META_EXPORT_INFO
            .get()
            .as_obj()
            .clone(),
    ];
    for_each_entry(&map, &mut |k, job| {
        if let Some(c) = k.ctor()
            && c.tag() == 4
            && wanted.iter().any(|f| name_eq(f, c.field(1)))
            && c.field(0).ctor().is_some_and(|t| t.tag() == 2)
            && !is_root(k, &root_name, &ws)
        {
            keyed.push((k.clone(), job.clone()));
        }
    });
    for (k, job) in keyed {
        let kb = canonical(&k)?;
        if !keys_seen.insert(kb.clone()) {
            continue;
        }
        let mut rec = Vec::new();
        table.job(&job, true, &mut rec).map_err(|e| {
            format!(
                "{}: {e}",
                crate::build::key::to_string_port(k.clone()).as_str()
            )
        })?;
        plan.boundary.push((kb, rec));
    }
    // The taken table's keys this build did not fetch.
    let mut carried: Vec<(&Vec<u8>, &Obj)> = taken
        .iter()
        .filter(|(k, _)| !keys_seen.contains(*k))
        .collect();
    carried.sort_by(|a, b| a.0.cmp(b.0));
    for (kb, job) in carried {
        let (kb, job) = (kb.clone(), job.clone());
        let mut rec = Vec::new();
        table.job(&job, true, &mut rec)?;
        plan.boundary.push((kb, rec));
    }
    for job in &r.drained {
        let root = match r.hooked.get(&job.get().addr()) {
            Some(root) => *root,
            None => {
                let caption = LString::cast_ref(field(job.get(), 2)).as_str().to_string();
                root_by_caption(&caption, &ws, &root_name).ok_or_else(|| {
                    format!("the registered job '{caption}': its package is not known")
                })?
            }
        };
        if root {
            continue;
        }
        let mut rec = Vec::new();
        table.job(job.get(), false, &mut rec).map_err(|e| {
            format!(
                "the registered job '{}': {e}",
                LString::cast_ref(field(job.get(), 2)).as_str()
            )
        })?;
        plan.registered.push(rec);
    }
    if plan.boundary.is_empty() {
        return Err("the build fetched no job outside the root package".into());
    }
    plan.table = std::sync::Arc::new(table.finish());
    Ok(plan.to_bytes())
}

/// Each entry of a build store's tree (`DTreeMap`: a leaf, or `[size, key, value, left,
/// right]`), in order.
fn for_each_entry(t: &Obj, f: &mut impl FnMut(&Obj, &Obj)) {
    let mut stack = vec![t.clone()];
    while let Some(t) = stack.pop() {
        if let Some(c) = t.ctor() {
            f(c.field(1), c.field(2));
            stack.push(c.field(3).clone());
            stack.push(c.field(4).clone());
        }
    }
}

fn push_blob(w: &mut Vec<u8>, b: &[u8]) {
    w.extend_from_slice(&(b.len() as u32).to_le_bytes());
    w.extend_from_slice(b);
}

fn take_blob<'a>(r: &mut &'a [u8]) -> Option<&'a [u8]> {
    let n = take_u32(r)? as usize;
    let b = r.get(..n)?;
    *r = &r[n..];
    Some(b)
}

fn take_u8(r: &mut &[u8]) -> Option<u8> {
    let b = *r.first()?;
    *r = &r[1..];
    Some(b)
}

fn take_u16(r: &mut &[u8]) -> Option<u16> {
    let v = u16::from_le_bytes(r.get(..2)?.try_into().ok()?);
    *r = &r[2..];
    Some(v)
}

fn take_u32(r: &mut &[u8]) -> Option<u32> {
    let v = u32::from_le_bytes(r.get(..4)?.try_into().ok()?);
    *r = &r[4..];
    Some(v)
}

fn take_u64(r: &mut &[u8]) -> Option<u64> {
    let v = u64::from_le_bytes(r.get(..8)?.try_into().ok()?);
    *r = &r[8..];
    Some(v)
}

/// The jobs a build leaves for a later one: its objects in one table, then the jobs' records
/// (their objects as references into the table).
#[derive(Default, Clone)]
struct JobPlan {
    /// The objects ([`Table`]).
    table: std::sync::Arc<Vec<u8>>,
    /// Boundary keys (their canonical bytes) and their jobs' records (values and states).
    boundary: Vec<(Vec<u8>, Vec<u8>)>,
    /// The jobs registered outside the root package, in order (records of their states).
    registered: Vec<Vec<u8>>,
    /// Root modules' source paths and their headers' digests ([`header_digest`]).
    headers: Vec<(Vec<u8>, Vec<u8>)>,
    /// How many jobs the root package registered.
    roots: u32,
    /// spec 031 FR112, root keys: each root module of `headers` (in the same order): its name,
    /// the root modules it imports and whether the build ran its jobs past `replay`.
    modules: Vec<ModRec>,
    /// The root modules' keys the store held, each by its module, form and facet ([`RootKey`]).
    root_keys: Vec<RootKey>,
    /// The root package's key name (canonical bytes): a `packageModule` key's package.
    root_pkg: Vec<u8>,
    /// The jobs root modules' keys registered (module index, record), in the monitor's order.
    root_registered: Vec<(u32, Vec<u8>)>,
    /// The facets of `root_keys` (canonical names, sorted).
    root_facets: Vec<Vec<u8>>,
    /// The jobs the root package registered but by its modules' keys, in the monitor's order.
    root_other: Vec<Vec<u8>>,
    /// How many objects the table held when a build last wrote it whole (a build that reused it
    /// adds its own to it: `Table::continuing`).
    table_base: u32,
}

/// spec 031 FR112, root keys: a key of a root module's facet as a plan keeps it: the module's
/// index, the key's target's form (`module` 0 or `packageModule` 2, Lake's `BuildKey` tags), the
/// facet's index in the plan's `root_facets`, and its job's record. Its canonical bytes are made
/// again from them ([`root_kb`]): 280 bytes a key less of Mathlib's jobs file.
#[derive(Default, Clone)]
struct RootKey {
    module: u32,
    form: u8,
    facet: u16,
    rec: Vec<u8>,
}

/// The canonical bytes ([`canonical`]) of the key of the facet `facet` (a name's canonical bytes)
/// of the module `module` (likewise), its target of form `form` (`module`, or `packageModule` of
/// the package `pkg`).
fn root_kb(form: u8, pkg: &[u8], module: &[u8], facet: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + pkg.len() + module.len() + facet.len());
    // `.facet target facet`: a constructor of tag 4, its two fields, no scalars
    out.extend_from_slice(&[1, 4, 2, 0, 0, 0]);
    if form == 2 {
        out.extend_from_slice(&[1, 2, 2, 0, 0, 0]);
        out.extend_from_slice(pkg);
    } else {
        out.extend_from_slice(&[1, 0, 1, 0, 0, 0]);
    }
    out.extend_from_slice(module);
    out.extend_from_slice(facet);
    out
}

/// spec 031 FR112: a root module header's digest, which a plan keeps of it (whether a changed
/// source's header is the recorded one): 16 bytes of BLAKE3 of its canonical bytes.
fn header_digest(canonical: &[u8]) -> Vec<u8> {
    blake3::hash(canonical).as_bytes()[..16].to_vec()
}

/// spec 031 FR112, root keys: a root module of a plan.
#[derive(Default, Clone)]
struct ModRec {
    /// Its name, canonical bytes.
    name: Vec<u8>,
    /// The root modules it imports, by index.
    imports: Vec<u32>,
    /// Whether the build ran its jobs past `replay` (wrote its outputs).
    built: bool,
}

impl JobPlan {
    fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        push_blob(&mut w, &self.table);
        w.extend_from_slice(&(self.boundary.len() as u32).to_le_bytes());
        for (k, j) in &self.boundary {
            push_blob(&mut w, k);
            push_blob(&mut w, j);
        }
        w.extend_from_slice(&(self.registered.len() as u32).to_le_bytes());
        for j in &self.registered {
            push_blob(&mut w, j);
        }
        w.extend_from_slice(&(self.headers.len() as u32).to_le_bytes());
        for (p, h) in &self.headers {
            push_blob(&mut w, p);
            push_blob(&mut w, h);
        }
        w.extend_from_slice(&self.roots.to_le_bytes());
        w.extend_from_slice(&(self.modules.len() as u32).to_le_bytes());
        for m in &self.modules {
            push_blob(&mut w, &m.name);
            w.extend_from_slice(&(m.imports.len() as u32).to_le_bytes());
            for i in &m.imports {
                w.extend_from_slice(&i.to_le_bytes());
            }
            w.push(u8::from(m.built));
        }
        w.extend_from_slice(&(self.root_keys.len() as u32).to_le_bytes());
        for k in &self.root_keys {
            w.extend_from_slice(&k.module.to_le_bytes());
            w.push(k.form);
            w.extend_from_slice(&k.facet.to_le_bytes());
            push_blob(&mut w, &k.rec);
        }
        push_blob(&mut w, &self.root_pkg);
        w.extend_from_slice(&(self.root_registered.len() as u32).to_le_bytes());
        for (i, j) in &self.root_registered {
            w.extend_from_slice(&i.to_le_bytes());
            push_blob(&mut w, j);
        }
        w.extend_from_slice(&(self.root_facets.len() as u32).to_le_bytes());
        for f in &self.root_facets {
            push_blob(&mut w, f);
        }
        w.extend_from_slice(&self.table_base.to_le_bytes());
        w.extend_from_slice(&(self.root_other.len() as u32).to_le_bytes());
        for j in &self.root_other {
            push_blob(&mut w, j);
        }
        w
    }

    fn of_bytes(mut r: &[u8]) -> Option<JobPlan> {
        let mut p = JobPlan {
            table: std::sync::Arc::new(take_blob(&mut r)?.to_vec()),
            ..JobPlan::default()
        };
        for _ in 0..take_u32(&mut r)? {
            let k = take_blob(&mut r)?.to_vec();
            p.boundary.push((k, take_blob(&mut r)?.to_vec()));
        }
        for _ in 0..take_u32(&mut r)? {
            p.registered.push(take_blob(&mut r)?.to_vec());
        }
        for _ in 0..take_u32(&mut r)? {
            let path = take_blob(&mut r)?.to_vec();
            p.headers.push((path, take_blob(&mut r)?.to_vec()));
        }
        p.roots = take_u32(&mut r)?;
        for _ in 0..take_u32(&mut r)? {
            let name = take_blob(&mut r)?.to_vec();
            let mut imports = Vec::new();
            for _ in 0..take_u32(&mut r)? {
                imports.push(take_u32(&mut r)?);
            }
            let built = take_u8(&mut r)? != 0;
            p.modules.push(ModRec {
                name,
                imports,
                built,
            });
        }
        for _ in 0..take_u32(&mut r)? {
            let module = take_u32(&mut r)?;
            let form = take_u8(&mut r)?;
            let facet = take_u16(&mut r)?;
            let rec = take_blob(&mut r)?.to_vec();
            p.root_keys.push(RootKey {
                module,
                form,
                facet,
                rec,
            });
        }
        p.root_pkg = take_blob(&mut r)?.to_vec();
        for _ in 0..take_u32(&mut r)? {
            let i = take_u32(&mut r)?;
            p.root_registered.push((i, take_blob(&mut r)?.to_vec()));
        }
        for _ in 0..take_u32(&mut r)? {
            p.root_facets.push(take_blob(&mut r)?.to_vec());
        }
        p.table_base = take_u32(&mut r)?;
        for _ in 0..take_u32(&mut r)? {
            p.root_other.push(take_blob(&mut r)?.to_vec());
        }
        // the modules are the headers' (an older plan's jobs file has none: not reused)
        (r.is_empty() && p.modules.len() == p.headers.len()).then_some(p)
    }
}

// ===== Objects, pointer-free =====

/// The workspace's objects a job's result may share (its packages and what they hold, a few
/// levels down: a library's configuration, which holds closures, is a target declaration's), by
/// address, with their place: the package's index and the field path.
struct WsRefs {
    by_addr: rustc_hash::FxHashMap<usize, (u16, Vec<u16>)>,
    /// spec 031 FR123: for a table another workspace takes, each package's name (references name
    /// their package by it) and the recording workspace's root.
    cdn: Option<Cdn>,
}

/// spec 031 FR123: how a table another workspace takes names what this one holds: its
/// dependency packages by name (the root package is not referenced), and its root directory, which
/// a string may only start with, by [`ROOT_MARKER`].
struct Cdn {
    names: Vec<String>,
    root: String,
}

/// spec 031 FR123: the recording workspace's root at the start of a string of a table another
/// workspace takes, which that workspace's root replaces (a path holds no NUL).
const ROOT_MARKER: &str = "\u{0}slean-workspace-root\u{0}";

/// spec 031 FR123: the package index [`WsRefs`] gives the root package's objects in a table for
/// another workspace, which may hold none of them.
const ROOT_PACKAGE: u16 = u16::MAX;

/// How deep below a package, and how wide (an array or constructor's fields), [`WsRefs`] looks:
/// a package's own objects, not the environment its configuration was elaborated in.
const REF_DEPTH: usize = 4;
const REF_WIDTH: usize = 256;

fn children(o: &Obj) -> Option<&[Obj]> {
    match node(o) {
        Node::Ctor { fields, .. } | Node::Array(fields) => Some(fields),
        Node::Closure { fixed, .. } => Some(fixed),
        _ => None,
    }
}

impl WsRefs {
    fn of(ws: &Obj) -> WsRefs {
        Self::walk(ws, None)
    }

    /// spec 031 FR123: the references of a table another workspace takes: the dependency packages'
    /// objects, by package name, and `root`, the workspace's root directory.
    fn of_cdn(ws: &Obj, root: &str) -> WsRefs {
        let names = crate::config::workspace::packages(ws)
            .iter()
            .map(package_name)
            .collect();
        Self::walk(
            ws,
            Some(Cdn {
                names,
                root: root.to_string(),
            }),
        )
    }

    fn walk(ws: &Obj, cdn: Option<Cdn>) -> WsRefs {
        let mut by_addr = rustc_hash::FxHashMap::default();
        let root = crate::config::workspace::root(ws);
        let mut order: Vec<(u16, Obj)> = crate::config::workspace::packages(ws)
            .iter()
            .enumerate()
            .map(|(i, p)| (i as u16, p.clone()))
            .collect();
        // spec 031 FR123: for another workspace, the root package's objects are walked last, as
        // the ones no table may hold (another workspace's root package is not this one's): what
        // only the root package reaches fails the recording.
        if cdn.is_some()
            && let Some(at) = order.iter().position(|(_, p)| p.ptr_eq(&root))
        {
            let (_, r) = order.remove(at);
            order.push((ROOT_PACKAGE, r));
        }
        // Each package's own walk (a package reached from another's, its dependent's, is walked
        // from itself too, to the full depth); the first place found names an object.
        for (i, pkg) in order {
            let mut seen = std::collections::HashSet::new();
            let mut queue = std::collections::VecDeque::new();
            queue.push_back((pkg.clone(), Vec::<u16>::new()));
            while let Some((o, path)) = queue.pop_front() {
                if o.tag().is_none() || !seen.insert(o.addr()) {
                    continue;
                }
                by_addr.entry(o.addr()).or_insert_with(|| (i, path.clone()));
                if path.len() >= REF_DEPTH {
                    continue;
                }
                if let Some(cs) = children(&o)
                    && cs.len() <= REF_WIDTH
                {
                    for (j, c) in cs.iter().enumerate() {
                        let mut p = path.clone();
                        p.push(j as u16);
                        queue.push_back((c.clone(), p));
                    }
                }
            }
        }
        WsRefs { by_addr, cdn }
    }
}

/// A package's name (`Package.name`), as written.
fn package_name(pkg: &Obj) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        crate::config::package::name(pkg),
        false,
    )
    .as_str()
    .to_string()
}

/// spec 031 FR123: `s` as a table another workspace takes holds it: the recording workspace's
/// root at its start replaced by [`ROOT_MARKER`]; an error when the root is anywhere else in it
/// (or `s` holds the marker), which would not be relocated exactly.
fn cdn_string(s: &[u8], root: &str) -> Result<Vec<u8>, String> {
    let (r, m) = (root.as_bytes(), ROOT_MARKER.as_bytes());
    let holds = |hay: &[u8], needle: &[u8]| hay.windows(needle.len()).any(|w| w == needle);
    if holds(s, m) {
        return Err("a string holding the root marker".into());
    }
    if let Some(rest) = s.strip_prefix(r)
        && (rest.is_empty() || rest[0] == b'/')
    {
        if holds(rest, r) {
            return Err(format!(
                "a string holding the workspace's root twice: {}",
                String::from_utf8_lossy(s)
            ));
        }
        let mut out = m.to_vec();
        out.extend_from_slice(rest);
        return Ok(out);
    }
    if holds(s, r) {
        return Err(format!(
            "a string holding the workspace's root other than at its start: {}",
            String::from_utf8_lossy(s)
        ));
    }
    Ok(s.to_vec())
}

/// The object at `path` below the workspace's package `pkg`.
fn resolve(ws: &Obj, pkg: u16, path: &[u16]) -> Option<Obj> {
    let mut o = crate::config::workspace::packages(ws)
        .iter()
        .nth(pkg as usize)?
        .clone();
    for &i in path {
        o = children(&o)?.get(i as usize)?.clone();
    }
    Some(o)
}

/// Objects, pointer-free and shared structurally: each distinct constructor, array, scalar array
/// or string once (two equal objects are one entry, whatever their addresses: a library's
/// modules, found anew at each lookup, are one), the workspace's objects ([`WsRefs`]) by their
/// place. A closure, thunk, reference, task, big number or external object anywhere else is an
/// error. A node's fields are references to earlier nodes, or scalars in place.
/// spec 031 FR112, root keys: what a table continuing a reused plan's ([`Table::continuing`])
/// starts from, made on a thread of its own while the build runs: the plan's decoded objects'
/// node by address, and where each node starts in the plan's table (and its end).
struct Pre {
    by_addr: rustc_hash::FxHashMap<usize, u32>,
    starts: Vec<u32>,
}

impl Pre {
    /// `addrs`: each node's object's address (0: a scalar's); `table`: the plan's table.
    fn of(addrs: &[usize], table: &[u8]) -> Option<Pre> {
        let mut by_addr = rustc_hash::FxHashMap::default();
        by_addr.reserve(addrs.len());
        for (i, a) in addrs.iter().enumerate() {
            if *a != 0 {
                by_addr.entry(*a).or_insert(i as u32);
            }
        }
        let mut r = table.get(4..)?;
        let len = r.len();
        let mut starts = Vec::with_capacity(addrs.len() + 1);
        for _ in 0..addrs.len() {
            starts.push((len - r.len()) as u32);
            skip_node(&mut r)?;
        }
        starts.push((len - r.len()) as u32);
        Some(Pre { by_addr, starts })
    }

    /// [`Pre::of`] of `nodes` (decoded from `table`) on a thread of its own.
    fn spawn(
        nodes: &[Obj],
        table: std::sync::Arc<Vec<u8>>,
    ) -> std::thread::JoinHandle<Option<Pre>> {
        let addrs: Vec<usize> = nodes
            .iter()
            .map(|o| if o.tag().is_some() { o.addr() } else { 0 })
            .collect();
        std::thread::spawn(move || Pre::of(&addrs, &table))
    }
}

struct Table<'a> {
    refs: &'a WsRefs,
    by_addr: rustc_hash::FxHashMap<usize, u32>,
    /// A hash of a node's bytes to the latest node of that hash, and each node's previous one of
    /// its hash (`u32::MAX`: none): equal nodes found without a key allocated per node. A
    /// continued plan's nodes ([`Table::index`]) chain in `old_chain`.
    by_hash: rustc_hash::FxHashMap<u64, u32>,
    chain: Vec<u32>,
    old_chain: rustc_hash::FxHashMap<u32, u32>,
    /// Where each of a continued plan's nodes starts in `prefix` (and its end).
    old_starts: Vec<u32>,
    /// Where each node's bytes start in `out`.
    starts: Vec<usize>,
    out: Vec<u8>,
    /// A node's bytes as they are made.
    scratch: Vec<u8>,
    /// [`Table::add`]'s walk, kept from one object to the next.
    stack: Vec<(Obj, bool)>,
    /// spec 031 FR112, root keys: a reused plan's table this one continues ([`Table::continuing`]),
    /// and how many nodes it holds, this table's numbered after them.
    prefix: std::sync::Arc<Vec<u8>>,
    base: u32,
}

impl<'a> Table<'a> {
    fn new(refs: &'a WsRefs) -> Table<'a> {
        Table {
            refs,
            by_addr: Default::default(),
            by_hash: Default::default(),
            chain: Vec::new(),
            old_chain: Default::default(),
            old_starts: Vec::new(),
            starts: Vec::new(),
            out: Vec::new(),
            scratch: Vec::new(),
            stack: Vec::new(),
            prefix: Default::default(),
            base: 0,
        }
    }

    /// spec 031 FR112, root keys: a table that continues a reused plan's (`table`, a
    /// [`Table::finish`]), whose decoded objects are its nodes already (`pre`: [`Pre::of`] them),
    /// numbered after them: the plan's records stay valid as they are, and writing a job whose
    /// objects are the plan's adds nothing. An equal object built anew is found by its bytes among
    /// the nodes [`Table::index`] gave, and written again otherwise: the table is written whole
    /// once it grew a quarter.
    fn continuing(refs: &'a WsRefs, table: std::sync::Arc<Vec<u8>>, pre: Pre) -> Option<Table<'a>> {
        let count = table_len(&table);
        if pre.starts.len() != count as usize + 1 {
            return None;
        }
        let mut t = Table::new(refs);
        t.by_addr = pre.by_addr;
        t.old_starts = pre.starts;
        t.prefix = table;
        t.base = count;
        Some(t)
    }

    /// spec 031 FR112, root keys: the continued plan's nodes `recs` reach (records of jobs this
    /// build ran again, `true` for a value job's), found by their bytes again: an object of such
    /// a job built anew, equal to the one the plan kept, is that node, not a new one.
    fn index<'r>(&mut self, recs: impl Iterator<Item = (&'r [u8], bool)>) {
        use std::hash::Hasher;
        let mut todo: Vec<u32> = Vec::new();
        for (rec, value) in recs {
            record_refs(rec, value, &mut todo);
        }
        let mut seen = vec![false; self.base as usize];
        while let Some(i) = todo.pop() {
            let Some(s) = seen.get_mut(i as usize).filter(|s| !**s) else {
                continue;
            };
            *s = true;
            let bytes = self.old_node(i);
            node_refs(bytes, &mut todo);
            let mut h = rustc_hash::FxHasher::default();
            h.write(bytes);
            let prev = self.by_hash.insert(h.finish(), i).unwrap_or(u32::MAX);
            self.old_chain.insert(i, prev);
        }
    }

    /// A continued plan's node's bytes.
    fn old_node(&self, i: u32) -> &[u8] {
        let (s, e) = (
            self.old_starts[i as usize] as usize,
            self.old_starts[i as usize + 1] as usize,
        );
        &self.prefix[4 + s..4 + e]
    }

    /// Whether the table continues a reused plan's ([`Table::continuing`]).
    fn continues(&self) -> bool {
        self.base > 0
    }

    /// How many nodes the table holds.
    fn len(&self) -> u32 {
        self.base + self.starts.len() as u32
    }

    /// Room for `n` more objects.
    fn reserve(&mut self, n: usize) {
        self.by_addr.reserve(n);
        self.by_hash.reserve(n);
        self.chain.reserve(n);
        self.starts.reserve(n);
        self.out.reserve(n * 64);
    }

    /// The node of `bytes` (an existing equal one, else a new one).
    fn node(&mut self, bytes: &[u8]) -> u32 {
        use std::hash::Hasher;
        let mut h = rustc_hash::FxHasher::default();
        h.write(bytes);
        let h = h.finish();
        let mut i = self.by_hash.get(&h).copied().unwrap_or(u32::MAX);
        while i != u32::MAX {
            if i < self.base {
                if self.old_node(i) == bytes {
                    return i;
                }
                i = self.old_chain.get(&i).copied().unwrap_or(u32::MAX);
                continue;
            }
            let l = (i - self.base) as usize;
            let s = self.starts[l];
            let e = self.starts.get(l + 1).copied().unwrap_or(self.out.len());
            if &self.out[s..e] == bytes {
                return i;
            }
            i = self.chain[l];
        }
        let new = self.base + self.starts.len() as u32;
        self.starts.push(self.out.len());
        self.out.extend_from_slice(bytes);
        self.chain
            .push(self.by_hash.insert(h, new).unwrap_or(u32::MAX));
        new
    }

    /// `o` added, written as a reference into `w`: `0` then a scalar's raw word, or `1` then
    /// its node.
    fn put(&mut self, o: &Obj, w: &mut Vec<u8>) -> Result<(), String> {
        if o.tag().is_none() {
            w.push(0);
            w.extend_from_slice(&(o.addr() as u64).to_le_bytes());
            return Ok(());
        }
        let i = self.add(o)?;
        w.push(1);
        w.extend_from_slice(&i.to_le_bytes());
        Ok(())
    }

    /// `o`'s node, its subobjects first (post-order, without recursion): an object is written once
    /// every field it holds is, at its first visit when they all were already (spec 031 FR112: a
    /// Mathlib plan's 690,000 objects, most of them sharing fields written before).
    fn add(&mut self, o: &Obj) -> Result<u32, String> {
        if let Some(&i) = self.by_addr.get(&o.addr()) {
            return Ok(i);
        }
        let mut stack = std::mem::take(&mut self.stack);
        stack.clear();
        stack.push((o.clone(), false));
        let r = self.add_all(&mut stack);
        stack.clear();
        self.stack = stack;
        r?;
        self.by_addr
            .get(&o.addr())
            .copied()
            .ok_or_else(|| "an object not added".into())
    }

    fn add_all(&mut self, stack: &mut Vec<(Obj, bool)>) -> Result<(), String> {
        while let Some((o, expanded)) = stack.pop() {
            if self.by_addr.contains_key(&o.addr()) {
                continue;
            }
            let mut b = std::mem::take(&mut self.scratch);
            b.clear();
            if !expanded && let Some((pkg, path)) = self.refs.by_addr.get(&o.addr()) {
                match &self.refs.cdn {
                    None => {
                        b.push(4);
                        b.extend_from_slice(&pkg.to_le_bytes());
                    }
                    // spec 031 FR123: the package by its name.
                    Some(_) if *pkg == ROOT_PACKAGE => {
                        self.scratch = b;
                        return Err(
                            "an object of the root package, which another workspace's is not"
                                .into(),
                        );
                    }
                    Some(cdn) => {
                        let name = cdn.names[*pkg as usize].as_bytes();
                        b.push(6);
                        b.extend_from_slice(&(name.len() as u16).to_le_bytes());
                        b.extend_from_slice(name);
                    }
                }
                b.push(path.len() as u8);
                for p in path {
                    b.extend_from_slice(&p.to_le_bytes());
                }
                let i = self.node(&b);
                self.scratch = b;
                self.by_addr.insert(o.addr(), i);
                continue;
            }
            let n = node(&o);
            // The fields not written yet first (this object again below them).
            if !expanded && let Node::Ctor { fields, .. } | Node::Array(fields) = &n {
                let at = stack.len();
                for f in fields.iter().rev() {
                    if f.tag().is_some() && !self.by_addr.contains_key(&f.addr()) {
                        stack.push((f.clone(), false));
                    }
                }
                if stack.len() > at {
                    stack.insert(at, (o.clone(), true));
                    self.scratch = b;
                    continue;
                }
            }
            match n {
                Node::Ctor {
                    tag,
                    fields,
                    scalars,
                } => {
                    b.extend_from_slice(&[1, tag]);
                    b.extend_from_slice(&(fields.len() as u16).to_le_bytes());
                    for f in fields {
                        self.field_ref(f, &mut b)?;
                    }
                    b.extend_from_slice(&(scalars.len() as u16).to_le_bytes());
                    b.extend_from_slice(scalars);
                }
                Node::Array(elems) => {
                    b.push(2);
                    b.extend_from_slice(&(elems.len() as u32).to_le_bytes());
                    for f in elems {
                        self.field_ref(f, &mut b)?;
                    }
                }
                Node::String(s) => {
                    let s = &s[..s.len().saturating_sub(1)];
                    b.push(3);
                    match &self.refs.cdn {
                        None => {
                            b.extend_from_slice(&(s.len() as u32).to_le_bytes());
                            b.extend_from_slice(s);
                        }
                        Some(cdn) => {
                            let s = cdn_string(s, &cdn.root)?;
                            b.extend_from_slice(&(s.len() as u32).to_le_bytes());
                            b.extend_from_slice(&s);
                        }
                    }
                }
                Node::ScalarArray { elem: 1, data } => {
                    b.push(5);
                    b.extend_from_slice(&(data.len() as u32).to_le_bytes());
                    b.extend_from_slice(data);
                }
                Node::ScalarArray { .. } => return Err("a scalar array of wide elements".into()),
                Node::Closure { .. } => return Err("a closure outside the workspace".into()),
                Node::Thunk(_) => return Err("a thunk".into()),
                Node::Ref(_) => return Err("a reference".into()),
                Node::Opaque(t) => return Err(format!("an object of kind {t}")),
                Node::Scalar(_) => return Err("a scalar node".into()),
            }
            let i = self.node(&b);
            self.scratch = b;
            self.by_addr.insert(o.addr(), i);
        }
        Ok(())
    }

    /// A field already added (its node) or a scalar, as a reference.
    fn field_ref(&self, f: &Obj, b: &mut Vec<u8>) -> Result<(), String> {
        if f.tag().is_none() {
            b.push(0);
            b.extend_from_slice(&(f.addr() as u64).to_le_bytes());
        } else {
            b.push(1);
            let i = self
                .by_addr
                .get(&f.addr())
                .ok_or("a field written after its object")?;
            b.extend_from_slice(&i.to_le_bytes());
        }
        Ok(())
    }

    /// A job's record: its result's tag, whether it is optional, its kind and caption; then its
    /// value and state (`value`), or its state's part the monitor reads (log, build time,
    /// action and flags, and an error's log position) for a registered job.
    fn job(&mut self, job: &Obj, value: bool, w: &mut Vec<u8>) -> Result<(), String> {
        let c = job.ctor().ok_or("a job that is not a constructor")?;
        let result = crate::build::job_basic::task_result(c.field(0));
        let rc = result
            .ctor()
            .ok_or("a job result that is not a constructor")?;
        let state = rc.field(1);
        let sc = state
            .ctor()
            .ok_or("a job state that is not a constructor")?;
        w.push(rc.tag());
        w.push(c.u8(0));
        self.put(c.field(1), w)?;
        self.put(c.field(2), w)?;
        if value {
            self.put(rc.field(0), w)?;
            self.put(state, w)?;
        } else {
            self.put(sc.field(0), w)?;
            self.put(sc.field(2), w)?;
            w.extend_from_slice(&[sc.u8(0), sc.u8(1), sc.u8(2)]);
            if rc.tag() != 0 {
                self.put(rc.field(0), w)?;
            }
        }
        Ok(())
    }

    fn finish(self) -> Vec<u8> {
        let prefix = self.prefix.get(4..).unwrap_or_default();
        let mut w = Vec::with_capacity(prefix.len() + self.out.len() + 4);
        w.extend_from_slice(&self.len().to_le_bytes());
        w.extend_from_slice(prefix);
        w.extend_from_slice(&self.out);
        w
    }
}

fn table_len(table: &[u8]) -> u32 {
    table
        .get(..4)
        .and_then(|b| b.try_into().ok())
        .map_or(0, u32::from_le_bytes)
}

/// The objects of a [`Table`], its workspace references resolved in `ws`; a table another
/// workspace recorded (spec 031 FR123) has its root marker replaced by `root`.
fn decode_table(bytes: &[u8], ws: &Obj, root: Option<&str>) -> Option<Vec<Obj>> {
    let mut r = bytes;
    let count = take_u32(&mut r)? as usize;
    let mut nodes: Vec<Obj> = Vec::with_capacity(count);
    // spec 031 FR123: the workspace's packages by name, once a reference names one.
    let mut names: Option<HashMap<String, u16>> = None;
    for _ in 0..count {
        let o = match take_u8(&mut r)? {
            1 => {
                let tag = take_u8(&mut r)?;
                let n = take_u16(&mut r)? as usize;
                let mut fields = Vec::with_capacity(n);
                for _ in 0..n {
                    fields.push(get_ref(&mut r, &nodes)?);
                }
                let ns = take_u16(&mut r)? as usize;
                let scalars = r.get(..ns)?;
                r = &r[ns..];
                Obj::new_ctor_from(tag, fields, scalars)
            }
            2 => {
                let n = take_u32(&mut r)? as usize;
                let mut elems = Vec::with_capacity(n);
                for _ in 0..n {
                    elems.push(get_ref(&mut r, &nodes)?);
                }
                LArray::from_vec(elems).into_obj()
            }
            3 => {
                let n = take_u32(&mut r)? as usize;
                let s = std::str::from_utf8(r.get(..n)?).ok()?;
                r = &r[n..];
                match (root, s.strip_prefix(ROOT_MARKER)) {
                    (Some(root), Some(rest)) => LString::new(&format!("{root}{rest}")).into_obj(),
                    _ => LString::new(s).into_obj(),
                }
            }
            4 => {
                let pkg = take_u16(&mut r)?;
                let len = take_u8(&mut r)? as usize;
                let mut path = Vec::with_capacity(len);
                for _ in 0..len {
                    path.push(take_u16(&mut r)?);
                }
                resolve(ws, pkg, &path)?
            }
            5 => {
                let n = take_u32(&mut r)? as usize;
                let data = r.get(..n)?;
                r = &r[n..];
                lean_obj::LByteArray::from_slice(data).into_obj()
            }
            // spec 031 FR123: a package of the taking workspace by name.
            6 => {
                let n = take_u16(&mut r)? as usize;
                let name = std::str::from_utf8(r.get(..n)?).ok()?.to_string();
                r = &r[n..];
                let len = take_u8(&mut r)? as usize;
                let mut path = Vec::with_capacity(len);
                for _ in 0..len {
                    path.push(take_u16(&mut r)?);
                }
                let names = names.get_or_insert_with(|| {
                    crate::config::workspace::packages(ws)
                        .iter()
                        .enumerate()
                        .map(|(i, p)| (package_name(p), i as u16))
                        .collect::<HashMap<String, u16>>()
                });
                resolve(ws, *names.get(&name)?, &path)?
            }
            _ => return None,
        };
        nodes.push(o);
    }
    r.is_empty().then_some(nodes)
}

/// Moves past a node of a [`Table`] (as [`decode_table`] reads it, building nothing).
/// The nodes a job's record ([`Table::job`]; `value`: a value job's) refers to, pushed on `out`.
fn record_refs(mut r: &[u8], value: bool, out: &mut Vec<u32>) -> Option<()> {
    let mut one = |r: &mut &[u8]| -> Option<()> {
        match take_u8(r)? {
            0 => take_u64(r).map(|_| ()),
            1 => take_u32(r).map(|i| out.push(i)),
            _ => None,
        }
    };
    let tag = take_u8(&mut r)?;
    take_u8(&mut r)?;
    one(&mut r)?;
    one(&mut r)?;
    one(&mut r)?;
    one(&mut r)?;
    if !value {
        r = r.get(3..)?;
        if tag != 0 {
            one(&mut r)?;
        }
    }
    Some(())
}

/// The nodes a node's bytes ([`Table::add`]) refer to, pushed on `out`.
fn node_refs(mut r: &[u8], out: &mut Vec<u32>) -> Option<()> {
    let n = match take_u8(&mut r)? {
        1 => {
            take_u8(&mut r)?;
            take_u16(&mut r)? as u32
        }
        2 => take_u32(&mut r)?,
        _ => return Some(()),
    };
    for _ in 0..n {
        match take_u8(&mut r)? {
            0 => {
                take_u64(&mut r)?;
            }
            1 => out.push(take_u32(&mut r)?),
            _ => return None,
        }
    }
    Some(())
}

fn skip_node(r: &mut &[u8]) -> Option<()> {
    let skip = |r: &mut &[u8], n: usize| -> Option<()> {
        *r = r.get(n..)?;
        Some(())
    };
    let skip_ref = |r: &mut &[u8]| -> Option<()> {
        match take_u8(r)? {
            0 => take_u64(r).map(|_| ()),
            1 => take_u32(r).map(|_| ()),
            _ => None,
        }
    };
    match take_u8(r)? {
        1 => {
            take_u8(r)?;
            for _ in 0..take_u16(r)? {
                skip_ref(r)?;
            }
            let ns = take_u16(r)? as usize;
            skip(r, ns)
        }
        2 => {
            for _ in 0..take_u32(r)? {
                skip_ref(r)?;
            }
            Some(())
        }
        3 | 5 => {
            let n = take_u32(r)? as usize;
            skip(r, n)
        }
        4 => {
            take_u16(r)?;
            let len = take_u8(r)? as usize;
            skip(r, 2 * len)
        }
        6 => {
            let n = take_u16(r)? as usize;
            skip(r, n)?;
            let len = take_u8(r)? as usize;
            skip(r, 2 * len)
        }
        _ => None,
    }
}

/// A reference [`Table::put`] wrote.
fn get_ref(r: &mut &[u8], nodes: &[Obj]) -> Option<Obj> {
    match take_u8(r)? {
        0 => Some(Obj::boxed((take_u64(r)? >> 1) as usize)),
        1 => nodes.get(take_u32(r)? as usize).cloned(),
        _ => None,
    }
}

/// `o` as a tree, whatever its sharing: the canonical bytes of a build key or a header, which two
/// equal objects share (constructors, arrays, strings and scalars only).
fn canonical(o: &Obj) -> Result<Vec<u8>, String> {
    fn go(o: &Obj, out: &mut Vec<u8>) -> Result<(), String> {
        if o.tag().is_none() {
            out.push(0);
            out.extend_from_slice(&(o.addr() as u64).to_le_bytes());
            return Ok(());
        }
        match node(o) {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                out.push(1);
                out.push(tag);
                out.extend_from_slice(&(fields.len() as u16).to_le_bytes());
                out.extend_from_slice(&(scalars.len() as u16).to_le_bytes());
                out.extend_from_slice(scalars);
                for f in fields {
                    go(f, out)?;
                }
            }
            Node::Array(elems) => {
                out.push(2);
                out.extend_from_slice(&(elems.len() as u32).to_le_bytes());
                for f in elems {
                    go(f, out)?;
                }
            }
            Node::String(b) => {
                out.push(3);
                out.extend_from_slice(&(b.len() as u32).to_le_bytes());
                out.extend_from_slice(b);
            }
            _ => return Err("not plain data".into()),
        }
        Ok(())
    }
    let mut out = Vec::new();
    go(o, &mut out)?;
    Ok(out)
}

/// A job a record of [`Table::job`] describes, finished (a registered job's value is `()` and its
/// trace empty: the monitor reads neither).
fn decode_job(mut r: &[u8], nodes: &[Obj], value: bool) -> Option<Obj> {
    let tag = take_u8(&mut r)?;
    let optional = take_u8(&mut r)? != 0;
    let kind = get_ref(&mut r, nodes)?;
    let caption = get_ref(&mut r, nodes)?;
    let result = if value {
        let v = get_ref(&mut r, nodes)?;
        let state = get_ref(&mut r, nodes)?;
        Obj::new_ctor(tag, [v, state], 0).finish()
    } else {
        let log = get_ref(&mut r, nodes)?;
        let time = get_ref(&mut r, nodes)?;
        let (action, wants_rebuild, canceled) = (
            take_u8(&mut r)?,
            take_u8(&mut r)? != 0,
            take_u8(&mut r)? != 0,
        );
        let state = crate::build::job_basic::job_state(
            log,
            crate::build::trace::build_trace_nil(LString::new("<nil>")),
            time,
            action,
            wants_rebuild,
            canceled,
        );
        let first = if tag == 0 {
            Obj::boxed(0)
        } else {
            get_ref(&mut r, nodes)?
        };
        Obj::new_ctor(tag, [first, state], 0).finish()
    };
    if !r.is_empty() {
        return None;
    }
    let task = lean_obj::LTask::pure(result).into_obj();
    Some(crate::build::job_basic::job(task, kind, caption, optional))
}

// ===== Reuse (a later build) =====

struct Memo {
    plan: JobPlan,
    /// The root sources whose stamps changed (their headers are checked once Lean runs).
    changed: Vec<Vec<u8>>,
    /// Once checked: the boundary keys' jobs, by canonical key.
    boundary: HashMap<Vec<u8>, Shared<Obj>>,
    /// Once checked: the jobs registered outside the root package, in order.
    registered: Vec<Shared<Obj>>,
    /// Their addresses, and how many of each caption a job outside the root package that runs
    /// anyway (a boundary key the plan lacks) may register again without the monitor counting it.
    registered_addrs: std::collections::HashSet<usize>,
    pending: HashMap<String, u32>,
    /// spec 031 FR123: a table another workspace recorded, for this one's root.
    cdn_root: Option<String>,
    /// spec 031 FR112, root keys: the jobs of the keys of root modules this build need not run
    /// (neither changed nor importing a changed module, nor built by the recorded run), by
    /// canonical key, with their module's index and their place in the plan's `root_keys`.
    root: HashMap<Vec<u8>, (u32, Shared<Obj>, usize)>,
    /// The jobs each of those modules' keys registered, registered as finished when the build
    /// first fetches one of its keys (where stock registers them).
    root_regs: HashMap<u32, Vec<Shared<Obj>>>,
    /// Those jobs' records in the plan, by the job's address: the next plan keeps them as they
    /// are when its table continues this one's.
    reg_recs: rustc_hash::FxHashMap<usize, usize>,
    /// The modules whose jobs are registered.
    root_done: std::collections::HashSet<u32>,
    /// Which root modules run (a change reaches them, or the recorded run built them).
    affected: Vec<bool>,
    /// The plan's table's objects, as decoded (an array): the next plan's table continues this
    /// one (`Table::continuing`), from what a thread of its own makes of them meanwhile.
    nodes: Option<Shared<Obj>>,
    pre: Option<std::thread::JoinHandle<Option<Pre>>>,
    /// The root package's jobs the recorded build registered but by its modules' keys.
    root_other: Vec<Shared<Obj>>,
    /// The captions of the jobs this build registered (the monitor took).
    seen: std::collections::HashSet<String>,
    /// Whether [`ending`] registered the recorded jobs no key of this build registered.
    ended: bool,
}

static MEMO: Mutex<Option<Memo>> = Mutex::new(None);
static ACTIVE: AtomicBool = AtomicBool::new(false);

fn memo_guard() -> std::sync::MutexGuard<'static, Option<Memo>> {
    MEMO.lock().unwrap_or_else(|e| e.into_inner())
}

/// spec 031 FR112: a later build may reuse the plan's jobs (`jobs`), its observations holding but
/// for the root sources `changed`, whose headers [`verify`] checks once Lean runs.
pub(super) fn install(jobs: &[u8], changed: Vec<Vec<u8>>) -> bool {
    install_for(jobs, changed, None)
}

fn install_for(jobs: &[u8], changed: Vec<Vec<u8>>, root: Option<String>) -> bool {
    let Some(plan) = JobPlan::of_bytes(jobs) else {
        return false;
    };
    *memo_guard() = Some(Memo {
        plan,
        changed,
        boundary: HashMap::new(),
        registered: Vec::new(),
        registered_addrs: Default::default(),
        pending: HashMap::new(),
        cdn_root: root,
        root: HashMap::new(),
        root_regs: HashMap::new(),
        reg_recs: Default::default(),
        pre: None,
        root_done: Default::default(),
        affected: Vec::new(),
        nodes: None,
        root_other: Vec::new(),
        seen: Default::default(),
        ended: false,
    });
    true
}

/// spec 031 FR123: a build reuses `jobs`, a table another workspace recorded (its dependency
/// packages' jobs, [`capture_cdn`]), in the workspace at `root`, when no plan of its own is reused;
/// [`verify`] then decodes it in the loaded workspace, as a plan's.
pub(super) fn install_cdn(jobs: &[u8], root: &str) -> bool {
    if memo_guard().is_some() {
        return false;
    }
    install_for(jobs, Vec::new(), Some(root.to_string()))
}

/// Whether the jobs this build reuses are a table another workspace recorded.
pub(super) fn reusing_cdn() -> bool {
    active() && memo_guard().as_ref().is_some_and(|m| m.cdn_root.is_some())
}

/// Whether this build reuses a plan's jobs.
pub fn active() -> bool {
    ACTIVE.load(Ordering::Relaxed)
}

/// The changed root sources of the reused plan (empty when none is reused).
pub(super) fn changed_sources() -> Vec<Vec<u8>> {
    if !active() {
        return Vec::new();
    }
    memo_guard()
        .as_ref()
        .map(|m| m.changed.clone())
        .unwrap_or_default()
}

/// spec 031 FR112: once Lean runs, before the build (`ws` its workspace): the changed root
/// sources' headers parsed (Lake's `parseImports'`) and compared with the recorded ones, then the
/// recorded jobs decoded. When every header is the same and every job decodes, the build reuses
/// the plan's jobs; else the plan is dropped and Lake builds as before.
pub fn verify(ws: &Obj) {
    let mut guard = memo_guard();
    let Some(m) = guard.as_mut() else {
        return;
    };
    let t0 = std::time::Instant::now();
    let why = (|| -> Result<usize, String> {
        for path in &m.changed {
            let recorded = m
                .plan
                .headers
                .iter()
                .find(|(p, _)| p == path)
                .map(|(_, h)| h);
            let parsed = std::str::from_utf8(path).ok().and_then(|p| {
                let contents = std::fs::read_to_string(p).ok()?;
                let header = slean_lean::elab::parse_imports_fast::parse_imports_prime(
                    LString::new(&contents),
                    LString::new(p),
                )
                .ok()?;
                canonical(header.as_obj()).ok().map(|c| header_digest(&c))
            });
            if parsed.is_none() || recorded != parsed.as_ref() {
                return Err(format!(
                    "{}'s header changed",
                    String::from_utf8_lossy(path)
                ));
            }
        }
        let nodes = decode_table(&m.plan.table, ws, m.cdn_root.as_deref())
            .ok_or("its objects did not decode")?;
        if m.cdn_root.is_none() {
            m.pre = Some(Pre::spawn(&nodes, m.plan.table.clone()));
            m.nodes = Some(Shared::new(LArray::from_vec(nodes.clone()).into_obj()));
        }
        for (k, rec) in &m.plan.boundary {
            let job = decode_job(rec, &nodes, true).ok_or("a boundary job did not decode")?;
            m.boundary.insert(k.clone(), Shared::new(job));
        }
        for rec in &m.plan.registered {
            let job = decode_job(rec, &nodes, false).ok_or("a registered job did not decode")?;
            let caption = LString::cast_ref(field(&job, 2)).as_str().to_string();
            *m.pending.entry(caption).or_default() += 1;
            m.registered_addrs.insert(job.addr());
            m.registered.push(Shared::new(job));
        }
        // spec 031 FR112, root keys: the root modules a changed source's module reaches through
        // the recorded imports (its importers, theirs, …), and those the recorded run built (its
        // outputs no observation of the plan), run; the other root modules' keys are answered.
        let affected = to_run(&m.plan.modules, &m.plan.headers, &m.changed);
        for (at, k) in m.plan.root_keys.iter().enumerate() {
            let ix = k.module;
            if affected.get(ix as usize).copied().unwrap_or(true) {
                continue;
            }
            let (Some(module), Some(facet)) = (
                m.plan.modules.get(ix as usize),
                m.plan.root_facets.get(k.facet as usize),
            ) else {
                return Err("a root module's key names no module or facet".into());
            };
            let kb = root_kb(k.form, &m.plan.root_pkg, &module.name, facet);
            let job =
                decode_job(&k.rec, &nodes, true).ok_or("a root module's job did not decode")?;
            m.root.insert(kb, (ix, Shared::new(job), at));
        }
        for (at, (ix, rec)) in m.plan.root_registered.iter().enumerate() {
            if affected.get(*ix as usize).copied().unwrap_or(true) {
                continue;
            }
            let job = decode_job(rec, &nodes, false).ok_or("a root module's job did not decode")?;
            m.reg_recs.insert(job.addr(), at);
            m.root_regs.entry(*ix).or_default().push(Shared::new(job));
        }
        if !m.root.is_empty() {
            for rec in &m.plan.root_other {
                let job =
                    decode_job(rec, &nodes, false).ok_or("a root package job did not decode")?;
                m.root_other.push(Shared::new(job));
            }
        }
        let n = affected.iter().filter(|a| **a).count();
        m.affected = affected;
        Ok(n)
    })();
    match why {
        Ok(affected) => {
            ACTIVE.store(true, Ordering::Release);
            super::record::log(&format!(
                "reusing jobs ({} changed sources, {} boundary jobs, {} registered jobs, {} root module keys of {} root modules, {} to run; {} ms)",
                m.changed.len(),
                m.boundary.len(),
                m.registered.len(),
                m.root.len(),
                m.plan.modules.len(),
                affected,
                t0.elapsed().as_millis()
            ));
        }
        Err(why) => {
            super::record::log(&format!("not reusing jobs: {why}"));
            *guard = None;
        }
    }
}

/// spec 031 FR112, root keys: which of a plan's root modules (`modules`, whose sources are
/// `headers`' paths) a reusing build runs: those whose sources `changed`, those the recorded run
/// built, and every module importing one of them, directly or not.
fn to_run(modules: &[ModRec], headers: &[(Vec<u8>, Vec<u8>)], changed: &[Vec<u8>]) -> Vec<bool> {
    let n = modules.len();
    let mut run = vec![false; n];
    let mut todo: Vec<usize> = Vec::new();
    for (i, m) in modules.iter().enumerate() {
        if m.built
            || headers
                .get(i)
                .is_none_or(|(path, _)| changed.contains(path))
        {
            run[i] = true;
            todo.push(i);
        }
    }
    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, m) in modules.iter().enumerate() {
        for &j in &m.imports {
            if let Some(v) = importers.get_mut(j as usize) {
                v.push(i);
            }
        }
    }
    while let Some(j) = todo.pop() {
        for &i in &importers[j] {
            if !run[i] {
                run[i] = true;
                todo.push(i);
            }
        }
    }
    run
}

/// The job a reused plan answered the boundary key of canonical bytes `kb` with.
fn memo_of(kb: &[u8]) -> Option<Obj> {
    memo_guard()
        .as_ref()?
        .boundary
        .get(kb)
        .map(|j| j.get().clone())
}

/// spec 031 FR112: the reused plan's job for the key `key`, when this build reuses one: a boundary
/// key's, or (root keys) a root module's the build need not run. The first of a module's keys
/// answered registers the jobs its keys registered, finished, on the build context `ctx`'s queue,
/// where stock registers them as it fetches them.
pub fn memo(key: &Obj, ctx: &Obj) -> Option<Obj> {
    if !active() {
        return None;
    }
    let kb = canonical(key).ok()?;
    let mut guard = memo_guard();
    let m = guard.as_mut()?;
    if let Some(j) = m.boundary.get(&kb) {
        return Some(j.get().clone());
    }
    let (ix, job) = m.root.get(&kb).map(|(i, j, _)| (*i, j.get().clone()))?;
    if m.root_done.contains(&ix) {
        return Some(job);
    }
    // Stock's build of the key would have fetched the module's imports, theirs and so on (none
    // of which a change reaches either), registering their jobs before the module's: theirs are
    // registered too, in that order (each module once).
    let mut order = Vec::new();
    let mut stack: Vec<(u32, usize)> = vec![(ix, 0)];
    m.root_done.insert(ix);
    while let Some((i, next)) = stack.last().copied() {
        match m.plan.modules[i as usize].imports.get(next).copied() {
            Some(j) => {
                stack.last_mut().expect("a module").1 += 1;
                if !m.affected.get(j as usize).copied().unwrap_or(true) && m.root_done.insert(j) {
                    stack.push((j, 0));
                }
            }
            None => {
                order.push(i);
                stack.pop();
            }
        }
    }
    let jobs: Vec<Obj> = order
        .iter()
        .flat_map(|i| m.root_regs.get(i).into_iter().flatten())
        .map(|j| j.get().clone())
        .collect();
    // A key of the module that runs anyway registers its jobs uncounted (`drained`).
    for j in &jobs {
        m.registered_addrs.insert(j.addr());
        let caption = LString::cast_ref(field(j, 2)).as_str().to_string();
        *m.pending.entry(caption).or_default() += 1;
    }
    drop(guard);
    if jobs.is_empty() {
        return Some(job);
    }
    // The plan this build records keeps them as the module's.
    if RECORDING.load(Ordering::Acquire)
        && let Some(r) = rec().as_mut()
        && let Some(name) = module_of(key)
    {
        for j in &jobs {
            r.hooked.insert(j.addr(), true);
            r.modules.insert(j.addr(), Shared::new(name.clone()));
            r.regs.push(Shared::new(j.clone()));
        }
    }
    ANSWERED_REGS.fetch_add(jobs.len(), Ordering::Relaxed);
    let queue = field(ctx, crate::build::register::REGISTERED_JOBS);
    let mut arr = LArray::<Obj>::from_obj(st_ref_take_j(queue));
    for j in jobs {
        arr = arr.push(j);
    }
    let _ = st_ref_put_j(queue, arr.into_obj());
    Some(job)
}

/// How many jobs [`memo`] registered for the root modules whose keys it answered.
static ANSWERED_REGS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// spec 031 FR112: the jobs the monitor takes from the queue, but those a job outside the root
/// package registered again when it ran anyway (a boundary key the reused plan lacks: its
/// registration was registered as the build started): one per caption registered then.
pub fn drained(new: LArray<Obj>) -> LArray<Obj> {
    if !active() {
        return new;
    }
    let mut guard = memo_guard();
    let Some(m) = guard.as_mut() else {
        return new;
    };
    let mut kept = LArray::<Obj>::new();
    for j in new.iter() {
        if !m.root_other.is_empty() {
            m.seen
                .insert(LString::cast_ref(field(j, 2)).as_str().to_string());
        }
        if !m.registered_addrs.contains(&j.addr()) {
            let caption = LString::cast_ref(field(j, 2)).as_str();
            if let Some(n) = m.pending.get_mut(caption)
                && *n > 0
            {
                *n -= 1;
                continue;
            }
        }
        kept = kept.push(j.clone());
    }
    kept
}

/// spec 031 FR112, root keys: once every job of the build is done and none is queued, the
/// recorded build's jobs of the root package (its package's, its libraries') that no key of this
/// build registered, registered finished on `queue` (the build context's registered jobs): stock
/// registers them when a module's key fetches them, and every module's key this build answered
/// fetched nothing. Whether it registered any (the monitor then takes them).
pub fn ending(queue: &Obj) -> bool {
    if !active() {
        return false;
    }
    let jobs: Vec<Obj> = {
        let mut guard = memo_guard();
        let Some(m) = guard.as_mut() else {
            return false;
        };
        if m.ended || m.root_other.is_empty() {
            return false;
        }
        m.ended = true;
        let jobs: Vec<Obj> = m
            .root_other
            .iter()
            .map(|j| j.get().clone())
            .filter(|j| !m.seen.contains(LString::cast_ref(field(j, 2)).as_str()))
            .collect();
        for j in &jobs {
            m.registered_addrs.insert(j.addr());
        }
        jobs
    };
    if jobs.is_empty() {
        return false;
    }
    if RECORDING.load(Ordering::Acquire)
        && let Some(r) = rec().as_mut()
    {
        for j in &jobs {
            r.hooked.insert(j.addr(), true);
            r.regs.push(Shared::new(j.clone()));
        }
    }
    let mut arr = LArray::<Obj>::from_obj(st_ref_take_j(queue));
    for j in jobs {
        arr = arr.push(j);
    }
    let _ = st_ref_put_j(queue, arr.into_obj());
    true
}

/// spec 031 FR112: as the build starts, the jobs the recorded build registered outside the root
/// package registered again, finished, in their order (the monitor counts and reports them).
pub fn preregister(bctx: &Obj) {
    if !active() {
        return;
    }
    let jobs: Vec<Obj> = match memo_guard().as_ref() {
        Some(m) => m.registered.iter().map(|j| j.get().clone()).collect(),
        None => return,
    };
    // The plan this build records keeps them as its own registrations outside the root package.
    if RECORDING.load(Ordering::Acquire)
        && let Some(r) = rec().as_mut()
    {
        for j in &jobs {
            r.hooked.insert(j.addr(), false);
            r.regs.push(Shared::new(j.clone()));
        }
    }
    let queue = field(bctx, crate::build::register::REGISTERED_JOBS);
    let mut arr = LArray::<Obj>::from_obj(st_ref_take_j(queue));
    for j in jobs {
        arr = arr.push(j);
    }
    let _ = st_ref_put_j(queue, arr.into_obj());
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR112, root keys: a reusing build runs the root modules a changed source's module
    /// reaches through the recorded imports, and those the recorded run built; it answers the
    /// rest (A ← B ← C, D alone, E importing C and D: B changed runs B, C, E; D built runs D, E).
    #[test]
    fn the_root_modules_a_change_reaches_run() {
        let m = |imports: &[u32], built: bool| ModRec {
            name: Vec::new(),
            imports: imports.to_vec(),
            built,
        };
        let headers: Vec<(Vec<u8>, Vec<u8>)> = ["A", "B", "C", "D", "E"]
            .iter()
            .map(|p| (p.as_bytes().to_vec(), Vec::new()))
            .collect();
        let modules = [
            m(&[], false),
            m(&[0], false),
            m(&[1], false),
            m(&[], false),
            m(&[2, 3], false),
        ];
        assert_eq!(
            to_run(&modules, &headers, &[b"B".to_vec()]),
            [false, true, true, false, true]
        );
        assert_eq!(to_run(&modules, &headers, &[]), [false; 5]);
        let mut built = modules.clone();
        built[3].built = true;
        assert_eq!(
            to_run(&built, &headers, &[]),
            [false, false, false, true, true]
        );
        // A module without its header (a plan cut short) runs.
        assert_eq!(
            to_run(&modules, &headers[..4], &[]),
            [false, false, false, false, true]
        );
    }

    /// spec 031 FR112, root keys: a table that continues a plan's (its objects decoded) numbers
    /// its new objects after the plan's, which it writes as they were: the plan's records stay
    /// valid, and every node kind is read back.
    #[test]
    fn a_table_continuing_a_plans_adds_only_new_objects_after_its() {
        let refs = WsRefs {
            by_addr: Default::default(),
            cdn: None,
        };
        let shared = LString::new("/work/Mathlib/Order/Basic.lean").into_obj();
        let objs = LArray::from_vec(vec![
            shared.clone(),
            Obj::new_ctor(1, [shared.clone(), Obj::boxed(7)], 0).finish(),
            lean_obj::LByteArray::from_slice(&[1, 2, 3]).into_obj(),
        ])
        .into_obj();
        let mut t = Table::new(&refs);
        let mut w = Vec::new();
        t.put(&objs, &mut w).unwrap();
        let bytes = t.finish();
        let nodes = decode_table(&bytes, &Obj::boxed(0), None).expect("decodes");
        let bytes = std::sync::Arc::new(bytes);
        let pre = || {
            Pre::spawn(&nodes, bytes.clone())
                .join()
                .unwrap()
                .expect("made")
        };
        let mut c = Table::continuing(&refs, bytes.clone(), pre()).expect("continues");
        assert!(c.continues());
        let before = c.len();
        assert_eq!(before as usize, nodes.len());
        // The decoded objects are its nodes: written again, nothing is added.
        let mut w2 = Vec::new();
        c.put(nodes.last().unwrap(), &mut w2).unwrap();
        assert_eq!((c.len(), &w2), (before, &w));
        // New objects are numbered after the plan's, each once.
        let fresh = LString::new("new").into_obj();
        let mut w3 = Vec::new();
        c.put(&fresh, &mut w3).unwrap();
        c.put(&LString::new("new").into_obj(), &mut Vec::new())
            .unwrap();
        assert_eq!(c.len(), before + 1);
        let all = c.finish();
        let back = decode_table(&all, &Obj::boxed(0), None).expect("decodes");
        assert_eq!(back.len() as u32, before + 1);
        // The plan's record reads the same objects back from the continued table (written alone,
        // they make the same table), and the new one its new object.
        let alone = |o: &Obj| {
            let mut t = Table::new(&refs);
            t.put(o, &mut Vec::new()).unwrap();
            t.finish()
        };
        let mut r: &[u8] = &w;
        let old = get_ref(&mut r, &back).expect("the plan's record decodes");
        assert_eq!(alone(&old), alone(&objs));
        let mut r: &[u8] = &w3;
        let new = get_ref(&mut r, &back).expect("the new record decodes");
        assert_eq!(alone(&new), alone(&fresh));
        // Once the plan's nodes a record reaches are indexed, an equal object built anew is
        // found by its bytes.
        let mut c = Table::continuing(&refs, bytes.clone(), pre()).expect("continues");
        let mut rec = vec![0, 0];
        rec.extend_from_slice(&w);
        rec.extend_from_slice(&w);
        rec.extend_from_slice(&w);
        rec.extend_from_slice(&w);
        c.index([(rec.as_slice(), true)].into_iter());
        c.put(
            &LString::new("/work/Mathlib/Order/Basic.lean").into_obj(),
            &mut Vec::new(),
        )
        .unwrap();
        assert_eq!(c.len(), before);
        // A table of another length than its objects is not continued.
        let short = Pre::of(&vec![0; nodes.len() - 1], &bytes);
        assert!(short.is_none_or(|p| Table::continuing(&refs, bytes.clone(), p).is_none()));
    }

    /// spec 031 FR112, root keys: a root key's canonical bytes, made again from its module's and
    /// facet's names ([`root_kb`]), are the key's own, in both of a module key's forms.
    #[test]
    fn a_root_keys_bytes_are_made_again_from_its_names() {
        use lean_types::init::prelude::{Name, NameApi};
        let name = |parts: &[&str]| {
            parts
                .iter()
                .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
                .into_obj()
        };
        let module = name(&["Mathlib", "Order", "Basic"]);
        let pkg = name(&["mathlib"]);
        let facet = name(&["module", "olean"]);
        let plain = Obj::new_ctor(0, [module.clone()], 0).finish();
        let of_pkg = Obj::new_ctor(2, [pkg.clone(), module.clone()], 0).finish();
        for (form, target) in [(0u8, plain), (2, of_pkg)] {
            let key = Obj::new_ctor(4, [target, facet.clone()], 0).finish();
            assert_eq!(
                root_kb(
                    form,
                    &canonical(&pkg).unwrap(),
                    &canonical(&module).unwrap(),
                    &canonical(&facet).unwrap()
                ),
                canonical(&key).unwrap()
            );
        }
    }

    fn strings(table: &[u8], root: Option<&str>) -> Vec<String> {
        let nodes = decode_table(table, &Obj::boxed(0), root).expect("the table decodes");
        nodes
            .iter()
            .filter_map(|n| match node(n) {
                Node::String(b) => Some(String::from_utf8_lossy(&b[..b.len() - 1]).into_owned()),
                _ => None,
            })
            .collect()
    }

    /// spec 031 FR123: a table another workspace takes holds the recording workspace's root only
    /// at the start of a string, which the taking workspace's root replaces when it decodes the
    /// table; a string holding the root anywhere else fails the recording, and so does an object
    /// only the root package reaches. A workspace's own table (FR112) keeps every string as it is.
    #[test]
    fn a_table_recorded_in_one_root_decodes_in_another() {
        let root = "/work/one";
        let values = [
            "/work/one/.lake/packages/mathlib/Mathlib/Logic/Basic.lean",
            "/work/one",
            "Mathlib.Logic.Basic",
            "/elsewhere/file.lean",
        ];
        let obj = |vals: &[&str]| {
            LArray::from_vec(vals.iter().map(|v| LString::new(v).into_obj()).collect()).into_obj()
        };
        let cdn = WsRefs {
            by_addr: Default::default(),
            cdn: Some(Cdn {
                names: Vec::new(),
                root: root.to_string(),
            }),
        };
        let mut t = Table::new(&cdn);
        let mut w = Vec::new();
        t.put(&obj(&values), &mut w).unwrap();
        let table = t.finish();
        assert_eq!(
            strings(&table, Some("/home/u/two")),
            [
                "/home/u/two/.lake/packages/mathlib/Mathlib/Logic/Basic.lean",
                "/home/u/two",
                "Mathlib.Logic.Basic",
                "/elsewhere/file.lean",
            ]
        );
        // Not at a path boundary, or not at the start: the recording fails.
        for bad in [
            "/work/oneself/x.lean",
            "see /work/one/x.lean",
            "/work/one/a/work/one",
        ] {
            let mut t = Table::new(&cdn);
            assert!(t.put(&obj(&[bad]), &mut Vec::new()).is_err(), "{bad}");
        }
        // An object only the root package reaches: the recording fails.
        let mine = LString::new("the root package's").into_obj();
        let mut by_addr = rustc_hash::FxHashMap::default();
        by_addr.insert(mine.addr(), (ROOT_PACKAGE, Vec::new()));
        let rooted = WsRefs {
            by_addr,
            cdn: Some(Cdn {
                names: Vec::new(),
                root: root.to_string(),
            }),
        };
        let held = LArray::from_vec(vec![mine.clone()]).into_obj();
        assert!(Table::new(&rooted).put(&held, &mut Vec::new()).is_err());
        // A workspace's own table keeps its strings.
        let own = WsRefs {
            by_addr: Default::default(),
            cdn: None,
        };
        let mut t = Table::new(&own);
        t.put(&obj(&values), &mut Vec::new()).unwrap();
        assert_eq!(strings(&t.finish(), None), values);
    }
}
