//! spec 031 FR146: the modules that a build needs, each made once those that it imports are there, on all threads.
//!
//! Lake goes from a module to its imports, one after the other, and makes their jobs as it comes back: one thread, for each module of a
//! large library that's built already. Here the same functions make the same jobs, from the modules that import nothing upwards. Lake's own
//! walk goes on behind this, finds them in the build's store, and makes those that are left to it. A job is a function of those below it,
//! and no module is below itself, so what they say doesn't depend on the order (proofs/JobsInAnyOrder.lean). The monitor is told of each
//! as Lake's walk comes to it.
//!
//! Which modules there are is what the sources say, and a target can write one. So this ends before the first target on the way of Lake's walk,
//! one that a library needs or a module's own jobs ask for. Lake's walk does that one, and this begins again behind it.

#![forbid(unsafe_code)]

use crate::build::in_memory::Cx;
use crate::build::infos;
use crate::build::job_m::Store;
use crate::build::job_monad::{Ctx, is_done, wait};
use crate::build::lake_workers::schedule;
use crate::build::package::may_fetch_build_cache;
use crate::build::{fetch, key, module_imports, native_slean, nobodys, register};
use crate::config::config_target::{Finds, NameKey};
use crate::config::{lean_lib, module as md, package as config_package};
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::prelude::Name;
use slean_base::desks::{self, Kind};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::shares::Shares;
use slean_base::sync::{Arc, LazyLock, Mutex, MutexGuard};
use std::cell::RefCell;
use std::collections::VecDeque;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn no_log() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// Where in Lake's walk something is made: behind so many modules, and a module's own jobs behind what's made before its imports.
type Place = (usize, bool);

/// The jobs that were registered at a place, in this order.
type Registered = (Place, Vec<Shared<Obj>>);

/// A job's key in the build's store, with the job.
type Made = (Shared<Obj>, Shared<Obj>);

/// What this thread does ahead of Lake's walk.
struct At {
    pass: Arc<Pass>,
    /// What it has registered,
    registered: Vec<Shared<Obj>>,
    /// and the jobs that it has made.
    made: Vec<Made>,
}

thread_local! {
    static AT: RefCell<Option<At>> = const { RefCell::new(None) };
}

/// Whether this thread makes a module's jobs ahead of Lake's walk.
pub(crate) fn is_at_it() -> bool {
    AT.with_borrow(|at| at.is_some())
}

/// Whether modules may be made ahead of the walk that begins here: that's Lake's own.
pub(crate) fn may_begin() -> bool {
    !is_at_it()
}

/// Whether what waits for the job `job` runs right here, as it's done: ahead of Lake's walk a module's jobs go on in no task of their own. (Behind one that's
/// still at work, a module's build, each has a task as in Lake: else those above it would run one inside the other, on the stack of whoever ended that build.)
pub(crate) fn goes_on_here(job: &Obj) -> bool {
    is_at_it() && is_done(job)
}

/// Keeps the job `job` for the monitor, if this thread makes it ahead of Lake's walk.
pub(crate) fn keeps(job: &Obj) -> bool {
    let its = |at: &mut At| at.registered.push(Shared::new(job.clone()));
    AT.with_borrow_mut(|at| at.as_mut().map(its)).is_some()
}

/// What the build's store has while its modules are made ahead: what was there before, which nobody changes any more, and the jobs in shares that were put there since,
/// by whomever. So a thread that makes some comes to nothing that all the others do. (The cell of the store is one, and so is its map's count: with these, 176 threads
/// took 45 seconds of processor time for 5.)
struct Pass {
    /// The store, by its address.
    store: usize,
    before: Shared<Obj>,
    known: Known,
}

impl Pass {
    /// `known`: of the build whose store that is. (Who puts a job into the store from here on finds it there, and puts the job here, too.)
    fn new(store: &Store, known: Known) -> Pass {
        // (each thread asks for these, so they're there before)
        let _ = native_slean::names_of(store);
        Pass {
            store: store.as_obj().addr(),
            before: Shared::new(fetch::map_of(store)),
            known,
        }
    }

    fn job(&self, key: &Obj) -> Option<Obj> {
        fetch::job_of(self.before.get(), key).or_else(|| self.known.job(key))
    }
}

/// The job of `key` that this thread finds in `store`, if it makes some there ahead of Lake's walk.
pub(crate) fn job_in(store: &Store, key: &Obj) -> Option<Option<Obj>> {
    let is_its = |at: &&At| at.pass.store == store.as_obj().addr();
    let job = |at: &At| at.pass.job(key);
    AT.with_borrow(|at| at.as_ref().filter(is_its).map(job))
}

/// Puts `job` into `store` as the one of `key`, if this thread makes some there ahead of Lake's walk.
pub(crate) fn puts(store: &Store, key: &Obj, job: &Obj) -> bool {
    let its = |at: &mut At| {
        let made = [key, job].map(|o| Shared::new(o.clone()));
        at.pass.known.put(&made);
        at.made.push(made.into());
    };
    let is_its = |at: &&mut At| at.pass.store == store.as_obj().addr();
    AT.with_borrow_mut(|at| at.as_mut().filter(is_its).map(its))
        .is_some()
}

/// `f`, ahead of Lake's walk, with what it registered and the jobs that it made.
fn at_it<R>(pass: &Arc<Pass>, f: impl FnOnce() -> R) -> (R, Vec<Shared<Obj>>, Vec<Made>) {
    struct Before(Option<At>);
    impl Drop for Before {
        fn drop(&mut self) {
            let before = self.0.take();
            AT.replace(before);
        }
    }
    let at = At {
        pass: pass.clone(),
        registered: Vec::new(),
        made: Vec::new(),
    };
    let _before = Before(AT.replace(Some(at)));
    let r = f();
    let at = AT.take().expect("this thread's");
    (r, at.registered, at.made)
}

/// A package's module, or its library, by the names of both: its own, and the package's.
pub(crate) type Key = [NameKey; 2];

/// The module or the library `of` its package.
fn key_of(of: &Obj, package: &Obj) -> Key {
    [field(of, 1), field(package, 2)].map(|name| NameKey::of(Name::cast_ref(name)))
}

/// The module `m`, as the build's store knows it.
pub(crate) fn module_key(m: &Obj) -> Key {
    key_of(m, field(field(m, 0), 0))
}

/// What a module is asked for: by one that imports it, or by its library. (Either way the same jobs of its own are registered. Not so where a library is asked for its modules'
/// `elabArts` alone: which of those above one asks for its `irArts` first is Lake's order.)
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Asked {
    Import,
    Ir,
}

impl Asked {
    pub(crate) fn info(self, m: Obj) -> Obj {
        match self {
            Asked::Import => infos::module_meta_export_info(m),
            Asked::Ir => infos::module_ir_arts(m),
        }
    }
}

struct Module {
    module: Shared<Obj>,
    asked: Asked,
    /// Its library's number.
    library: usize,
    /// What was read of its source, whether or not the walk comes to it.
    read: Option<Header>,
    /// Whether this walk ends at it: Lake's own asks there for what can write a source ([`has_targets`]).
    is_the_last: bool,
    seen: Seen,
    /// Where Lake's walk comes to it, and where it comes back from it, if this one does: how many modules it has come back from by then.
    down: usize,
    place: Option<usize>,
}

#[derive(Clone, Copy, PartialEq)]
enum Seen {
    Not,
    Open,
    Done,
}

/// What a library needs before its modules (`extraDep`: a package's downloads, `needs`). Lake asks for it as it comes to the first of them, and waits: no source of the library's
/// is read before that, which may write one, of any library, and where it fails nobody comes to what the library's modules import.
#[derive(Clone, Copy, PartialEq)]
enum Needs {
    /// Nothing that does anything: this walk asks, as Lake's does.
    Nothing,
    There,
    /// It names something, and nobody has asked for it: Lake's walk does.
    Unasked,
    /// It has failed, or somebody is at it.
    Lakes,
}

/// What the library `lib` needs, as it is now.
fn needs_of(lib: &Obj, cx: &Cx<'_>) -> Needs {
    let package = field(lib, 0);
    let is_named = !lean_lib::needs(lib).is_empty()
        || !lean_lib::extra_dep_targets(lib).is_empty()
        || !config_package::extra_dep_targets(package).is_empty();
    if !is_named && !may_fetch_build_cache(package, cx.ctx) {
        return Needs::Nothing;
    }
    match fetch::job_for(cx.store, &infos::lean_lib_extra_dep(lib.clone())) {
        None => Needs::Unasked,
        Some(job) if is_done(&job) && is_well(job.clone()) => Needs::There,
        Some(_) => Needs::Lakes,
    }
}

fn is_well(job: Obj) -> bool {
    wait(job).ctor().expect("a JobResult").tag() == 0
}

/// The key of a job in the build's store.
struct JobKey(Shared<Obj>);

impl PartialEq for JobKey {
    fn eq(&self, o: &JobKey) -> bool {
        key::quick_cmp_ord(self.0.get(), o.0.get()).is_eq()
    }
}
impl Eq for JobKey {}
impl std::hash::Hash for JobKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(key::hash_port(self.0.get()));
    }
}

/// What a build knows of what was made ahead, kept in its store ([`fetch::kept_in`]).
#[derive(Default)]
pub(crate) struct Its {
    all: Mutex<All>,
    /// The jobs that were put into the store since somebody began to make some ahead.
    jobs: Shares<JobKey, Shared<Obj>>,
}

/// The object that has [`Its`].
#[derive(Clone)]
pub(crate) struct Known(Shared<Obj>);

impl std::ops::Deref for Known {
    type Target = Its;

    fn deref(&self) -> &Its {
        Its::class().get(self.0.get()).expect("a build's")
    }
}

impl Known {
    /// The one that lies in the store whose map is `map`, if somebody has begun to make jobs ahead there.
    pub(crate) fn in_map(map: &Obj) -> Option<Known> {
        static KEY: LazyLock<Shared<Obj>> = LazyLock::new(|| Shared::new(fetch::kept_as(NAME)));
        let job = fetch::entry_of(map, KEY.get())?;
        Some(Known(Shared::new(fetch::kept_by(job).clone())))
    }

    pub(crate) fn job(&self, key: &Obj) -> Option<Obj> {
        let key = JobKey(Shared::new(key.clone()));
        self.jobs.look(&key, |job| job.map(|job| job.get().clone()))
    }

    pub(crate) fn put(&self, [key, job]: &[Shared<Obj>; 2]) {
        self.jobs.insert(JobKey(key.clone()), job.clone());
    }
}

const NAME: &str = "ahead";

#[derive(Default)]
struct All {
    /// By the module: the [`make`]s that have come to it, one behind the other, and up to which place the monitor is told of each one's as Lake's walk comes to the module. That's its own
    /// where it was made, or else the one where the walk goes down from it: what's below it is told as Lake comes to that.
    places: FxHashMap<Key, Vec<(usize, Place)>>,
    /// By the number of a [`make`]: what the monitor isn't told of yet, in the order of Lake's walk, and whether it's through.
    makes: Vec<(VecDeque<Registered>, bool)>,
    /// The modules on the way down to where the last one has ended, and whether that was at a library that needs something: what comes before them is made, and Lake's walk goes there next.
    way: (FxHashSet<Key>, bool),
}

impl ExternalValue for Its {}

impl Its {
    fn class() -> ExternalClass<Its> {
        static CLASS: LazyLock<ExternalClass<Its>> = LazyLock::new(ExternalClass::of);
        *CLASS
    }
}

fn known_of(store: &Store) -> Known {
    let new = || Its::class().wrap(Its::default());
    Known(Shared::new(fetch::kept_in(store, NAME, new)))
}

impl All {
    /// Tells the monitor of what the `make`'th [`make`] has made at the place `to` and before it.
    fn tells(&mut self, make: usize, to: Place, ctx: &Obj) {
        let left = &mut self.makes[make].0;
        let n = left.partition_point(|(place, _)| *place <= to);
        let jobs = left.drain(..n).flat_map(|(_, jobs)| jobs);
        register::tell(ctx, jobs.map(|job| job.get().clone()));
    }
}

/// What was made ahead for a part of Lake's walk, which goes on behind it.
pub(crate) struct Ahead<'c, 'x> {
    cx: &'c Cx<'x>,
    /// What the build knows; none where nothing is made ahead, or where this is a part of that itself.
    known: Option<Known>,
    /// The number of the [`make`] that made something here.
    number: Option<usize>,
    /// What comes behind the one below which it has ended, if that was at a library that needs something. (There's one such end for each such library. Of the others there can be one for
    /// each module, and nobody looks through all the rest that often.)
    rest: Vec<(Obj, Asked)>,
}

impl Ahead<'_, '_> {
    /// Lake's walk comes to the module `m`. If it has done by now what this ended at, the rest is made ahead of it.
    pub(crate) fn comes_to(&mut self, m: &Obj) {
        let of = module_key(m);
        if self.rest.first().is_some_and(|(m, _)| module_key(m) == of) {
            *self = make(&std::mem::take(&mut self.rest), self.cx);
        }
        if let Some(known) = &self.known {
            let mut all = lock(&known.all);
            for (make, place) in all.places.get(&of).cloned().unwrap_or_default() {
                all.tells(make, place, self.cx.ctx);
            }
        }
    }
}

impl Drop for Ahead<'_, '_> {
    fn drop(&mut self) {
        if let (Some(known), Some(make)) = (&self.known, self.number) {
            lock(&known.all).tells(make, (usize::MAX, true), self.cx.ctx);
        }
    }
}

/// What a module's header says.
#[derive(Default)]
struct Header {
    /// The job that has read it, if the store hasn't got it: it gets it as the walk comes to the module.
    input: Option<Shared<Obj>>,
    /// The modules that it imports and somebody builds, in the order in which Lake comes to them; and by their numbers, but for those that the store has.
    imports: Vec<Shared<Obj>>,
    numbers: Vec<usize>,
    /// The names of the others.
    nobodys: Vec<Shared<Obj>>,
    /// Whether it loads a library of modules that the store has ([`is_loaded`]).
    loads: bool,
}

/// `cx`, for all threads.
fn shared(cx: &Cx<'_>) -> Ctx {
    Ctx::new(cx.fetch.clone(), cx.pkg, cx.stack, cx.store, cx.ctx)
}

/// Whether the jobs of the module `m` may ask for a target of the lakefile's, or for a library that it loads: Lake's walk does that as it comes back from the module, and such a target
/// can write what's read after it.
pub(crate) fn has_targets(m: &Obj) -> bool {
    !md::module_dynlibs(m.clone()).is_empty()
        || !md::module_plugins(m.clone()).is_empty()
        || md::module_should_precompile_imports(m)
        || lean_lib::should_precompile(field(m, 0))
}

/// Whether who imports the module `m`, which the store has, loads its library or another one below it, and so asks for that as [`has_targets`] says.
pub(crate) fn is_loaded(m: &Obj, cx: &Cx<'_>) -> bool {
    let below = || {
        let job = fetch::job_for(cx.store, &infos::precompile_imports(m.clone()));
        let done = job.filter(is_done).map(wait);
        // (nobody has asked where its library's needs have failed: who imports it asks for its source, then)
        done.is_none_or(|done| {
            let done = done.ctor().expect("a JobResult");
            done.tag() == 0 && !LArray::<Obj>::cast_ref(done.field(0)).is_empty()
        })
    };
    lean_lib::should_precompile(field(m, 0)) || below()
}

fn header_of(m: &Obj, cx: &Cx<'_>) -> Header {
    let mut header = Header::default();
    let there = fetch::job_for(cx.store, &infos::input(m.clone()));
    let job = there.unwrap_or_else(|| {
        let job = module_imports::input_job(m, cx);
        header.input = Some(Shared::new(job.clone()));
        job
    });
    let done = wait(job);
    let done = done.ctor().expect("a JobResult");
    // (one that can't be read has none, and its own jobs say so)
    if done.tag() != 0 {
        return header;
    }
    let (finds, own) = (Finds::of(field(cx.ctx, 1)), field(field(field(m, 0), 0), 2));
    for import in LArray::<Obj>::cast_ref(field(done.field(0), 3)).iter() {
        let name = Name::cast_ref(field(field(import, 0), 0));
        if LOption::<Obj>::cast_ref(field(import, 1)).get().is_some() {
            let found = finds.imported(name, Some(Name::cast_ref(own)));
            let found = found.iter().map(|m| Shared::new(m.clone()));
            header.imports.extend(found);
        } else {
            header.nobodys.push(Shared::new(name.as_obj().clone()));
        }
    }
    header
}

/// A module that somebody imports.
#[derive(Clone, Copy)]
enum Met {
    /// It's this one's to make, by its number.
    New(usize),
    /// The store has it.
    There { is_loaded: bool },
}

/// Lake's walk, over the modules that aren't in the build's store yet, by a number each, up to the first thing on its way that can write a source.
struct Walk<'c, 'x> {
    pass: Arc<Pass>,
    cx: &'c Cx<'x>,
    /// The number of this [`make`].
    number: usize,
    modules: Vec<Module>,
    met: FxHashMap<Key, Met>,
    /// Those on Lake's call stack where this began: one that's below itself.
    above: FxHashSet<Key>,
    /// The libraries of these, with what each needs, by a number each.
    libraries: Vec<(Shared<Obj>, Needs)>,
    library_numbers: FxHashMap<Key, usize>,
    /// Whether a module is met at which this ends if it comes there: then nothing is read before the walk comes to it. (Mostly it would be read twice.)
    is_to_end: bool,
    /// The modules that the walk has come to, in this order; and in the order in which it comes back from them.
    come_to: Vec<usize>,
    order: Vec<usize>,
    /// Each module on the way down, with how many of its imports were looked at.
    way: Vec<(usize, usize)>,
    /// What was registered, and nobody knows of yet.
    registered: Vec<Registered>,
}

impl Walk<'_, '_> {
    /// The module `m` is met, which is asked for `asked`.
    fn meets(&mut self, m: &Obj, asked: Asked) -> Met {
        let key = module_key(m);
        if let Some(met) = self.met.get(&key) {
            return *met;
        }
        let is_there = fetch::has(self.cx.store, &asked.info(m.clone()));
        let met = match is_there {
            true => Met::There {
                is_loaded: is_loaded(m, self.cx),
            },
            false => Met::New(self.modules.len()),
        };
        if !is_there {
            let (lib, new) = (field(m, 0), self.libraries.len());
            let its = self.library_numbers.entry(key_of(lib, field(lib, 0)));
            let library = *its.or_insert(new);
            if library == new {
                let needs = needs_of(lib, self.cx);
                self.is_to_end |= matches!(needs, Needs::Unasked | Needs::Lakes);
                self.libraries.push((Shared::new(lib.clone()), needs));
            }
            let is_the_last = has_targets(m);
            self.is_to_end |= is_the_last;
            self.modules.push(Module {
                module: Shared::new(m.clone()),
                asked,
                library,
                read: None,
                is_the_last,
                seen: Seen::Not,
                down: 0,
                place: None,
            });
        }
        self.met.insert(key, met);
        met
    }

    /// The walk comes to the module `m`, which isn't there: whether it's this one's to make. One that has ended has left it. Where another is still at it, this one ends: it can't say what
    /// Lake's walk waits for there.
    fn claims(&mut self, m: usize) -> bool {
        let mut known = lock(&self.pass.known.all);
        let known = &mut *known;
        let key = module_key(self.modules[m].module.get());
        let its = known.places.entry(key).or_default();
        let is_free = its.last().is_none_or(|(make, _)| known.makes[*make].1);
        if is_free {
            // (what's told as Lake's walk comes to it is said once its place is known)
            its.push((self.number, (0, false)));
        }
        is_free
    }

    /// Reads the source of the module `m`, to which the walk has come, with those of all that are known and what these import: ahead of the walk, all at once. Nothing on its way so far can
    /// write one, so each is as Lake reads it, if the walk comes to it.
    fn reads(&mut self, m: usize) {
        let all = shared(self.cx);
        let known = if self.is_to_end {
            0
        } else {
            self.modules.len()
        };
        let is_open = |walk: &Self, m: usize| {
            let module = &walk.modules[m];
            module.read.is_none() && module.seen == Seen::Not
        };
        let mut new: Vec<usize> = (0..known).filter(|m| is_open(self, *m)).collect();
        new.push(m);
        while !new.is_empty() {
            let headers = desks::each(new.len(), |i| {
                let module = self.modules[new[i]].module.get();
                all.with_cx(|cx| at_it(&self.pass, || header_of(module, cx)).0)
            });
            let mut below = Vec::new();
            for (m, mut header) in new.into_iter().zip(headers) {
                for import in &header.imports {
                    match self.meets(import.get(), Asked::Import) {
                        Met::New(n) => header.numbers.push(n),
                        Met::There { is_loaded } => header.loads |= is_loaded,
                    }
                }
                below.extend(&header.numbers);
                self.modules[m].read = Some(header);
            }
            if self.is_to_end {
                return;
            }
            below.retain(|m| is_open(self, *m));
            below.sort_unstable();
            below.dedup();
            new = below;
        }
    }

    /// The walk comes to the module `m`: what its source says counts from here on.
    fn takes(&mut self, m: usize) {
        if self.modules[m].read.is_none() {
            self.reads(m);
        }
        let names = native_slean::names_of(self.cx.store);
        let of = (field(self.cx.ctx, 1), &*names);
        let is_leans = |name: &Shared<Obj>| nobodys::is_leans(Name::cast_ref(name.get()), of);
        let module = &mut self.modules[m];
        let read = module.read.as_ref().expect("just read");
        // (Lake's walk asks what another one brings, goes on to that, and says what's wrong with it)
        module.is_the_last |= read.loads || !read.nobodys.iter().all(is_leans);
        self.come_to.push(m);
    }

    /// What the library of that number needs, to which the walk has come.
    fn asks(&mut self, library: usize) -> Needs {
        let (lib, needs) = &mut self.libraries[library];
        if *needs == Needs::Nothing {
            let info = infos::lean_lib_extra_dep(lib.get().clone());
            let (job, registered, made) = at_it(&self.pass, || self.cx.job(info, no_log()));
            into_the_store(made, self.cx);
            self.registered
                .push(((self.order.len(), false), registered));
            let is_silent = |log: &Obj| LArray::<Obj>::cast_ref(log).is_empty();
            *needs = match job {
                Ok((job, log)) if is_silent(&log) && is_done(&job) && is_well(job.clone()) => {
                    Needs::There
                }
                // not a Lean exception: an error of Lake's in its log, which Lake's walk comes to and says
                Ok(_) | Err(_) => Needs::Lakes,
            };
        }
        *needs
    }

    /// Lake's walk from the modules `top`, as far as it reads sources and nothing else: up to a module that's below itself (Lake says which, by its call stack), one whose jobs ask for
    /// targets, or one whose library needs something. If it's that, and nobody has asked for it, which of `top` it has ended below.
    fn goes(&mut self, top: &[Met]) -> Option<usize> {
        let mut root = 0;
        loop {
            let next = match self.way.last_mut() {
                None => {
                    root += 1;
                    match top.get(root - 1)? {
                        Met::New(m) => *m,
                        Met::There { .. } => continue,
                    }
                }
                Some((m, at)) => {
                    let module = &mut self.modules[*m];
                    let read = module.read.as_ref().expect("taken");
                    let Some(&import) = read.numbers.get(*at) else {
                        (module.seen, module.place) = (Seen::Done, Some(self.order.len()));
                        self.order.push(*m);
                        self.way.pop();
                        continue;
                    };
                    *at += 1;
                    import
                }
            };
            let module = &mut self.modules[next];
            match module.seen {
                Seen::Done => continue,
                Seen::Open => return None,
                Seen::Not => (module.seen, module.down) = (Seen::Open, self.order.len()),
            }
            let library = module.library;
            let is_above = self.above.contains(&module_key(module.module.get()));
            self.way.push((next, 0));
            if is_above || !self.claims(next) || self.modules[next].is_the_last {
                return None;
            }
            match self.asks(library) {
                Needs::There => self.takes(next),
                Needs::Unasked => return Some(root - 1),
                Needs::Nothing | Needs::Lakes => return None,
            }
            if self.modules[next].is_the_last {
                return None;
            }
        }
    }

    /// Puts what was read of the modules that the walk has come to into the store.
    fn hands_in(&self) {
        let all = shared(self.cx);
        let (pass, modules, come_to) = (&self.pass, &self.modules, &self.come_to);
        let made = desks::each(come_to.len(), |i| {
            let module = &modules[come_to[i]];
            let input = module.read.as_ref().and_then(|read| read.input.as_ref());
            let puts = |cx: &Cx<'_>| {
                let info = infos::input(module.module.get().clone());
                input.map(|job| fetch::gives(cx.store, &info, job.get()))
            };
            all.with_cx(|cx| at_it(pass, || puts(cx)).2)
        });
        into_the_store(made.into_iter().flatten().collect(), self.cx);
    }

    /// Makes the jobs of the modules that the walk has come back from, each once those that it imports are made.
    fn makes(&mut self) {
        self.says_who_waits();
        let imports = |m: usize| self.modules[m].read.iter().flat_map(|read| &read.numbers);
        let needs = |i: usize| {
            let of = |m: &usize| self.modules[*m].place;
            imports(self.order[i])
                .filter_map(of)
                .collect::<Vec<usize>>()
        };
        let all = shared(self.cx);
        let new: Vec<Mutex<(Vec<Shared<Obj>>, Vec<Made>)>> =
            self.order.iter().map(|_| Mutex::default()).collect();
        desks::steps(
            Kind::default(),
            self.order.len(),
            needs,
            || (),
            |(), i| {
                let module = &self.modules[self.order[i]];
                let info = || module.asked.info(module.module.get().clone());
                // (one that can't be made is made again by who asks for it, and says why)
                let make = |cx: &Cx<'_>| drop(cx.job(info(), no_log()));
                let ((), registered, made) = at_it(&self.pass, || all.with_cx(make));
                *lock(&new[i]) = (registered, made);
            },
        );
        let mut made = Vec::new();
        for (place, new) in new.into_iter().enumerate() {
            let (jobs, its) = new.into_inner().unwrap_or_else(|e| e.into_inner());
            self.registered.push(((place, true), jobs));
            made.extend(its);
        }
        into_the_store(made, self.cx);
        // order: what one place registered lies in one of these, or in the order in which the walk asked for it
        self.registered.sort_by_key(|(place, _)| *place);
    }

    /// Says which modules wait for which (`schedule.rs`), before any of them asks for its turn: Lake comes to a module from above, and this makes them from below.
    fn says_who_waits(&self) {
        use lean_types::names::kept;
        let name = |m: usize| kept(Name::cast_ref(field(self.modules[m].module.get(), 1)));
        for &m in &self.order {
            let imports = self.modules[m].read.iter().flat_map(|read| &read.numbers);
            schedule::note_imports(&name(m), imports.map(|i| name(*i)));
        }
    }

    /// Has ended: what the monitor is told, and up to where as Lake's walk comes to each module. `is_at_needs`: at a library that needs something.
    fn ends(&mut self, is_at_needs: bool) {
        let mut known = lock(&self.pass.known.all);
        let way = self.way.iter();
        let way = way.map(|(m, _)| module_key(self.modules[*m].module.get()));
        known.way = (way.collect(), is_at_needs);
        for module in &self.modules {
            let its = known.places.get_mut(&module_key(module.module.get()));
            let last = its.and_then(|its| its.last_mut());
            // (another one's stays that one's)
            if let Some(its) = last.filter(|its| its.0 == self.number) {
                its.1 = match module.place {
                    Some(place) => (place, true),
                    None => (module.down, false),
                };
            }
        }
        known.makes[self.number] = (self.registered.drain(..).collect(), true);
    }
}

/// Whether all facets that a module's jobs go through are Lake's own. (A lakefile's facet can take one's name, and do what it likes.)
pub(crate) fn are_lakes(ctx: &Obj) -> bool {
    let all = [
        &infos::MODULE_INPUT,
        &infos::MODULE_HEADER,
        &infos::MODULE_IMPORTS,
        &infos::MODULE_PRECOMPILE_IMPORTS,
        &infos::MODULE_PRESETUP,
        &infos::MODULE_IMPORT_INFO,
        &infos::MODULE_ELAB_ARTS,
        &infos::MODULE_IR_ARTS,
        &infos::MODULE_EXPORT_INFO,
        &infos::MODULE_META_EXPORT_INFO,
        &infos::LEAN_LIB_EXTRA_DEP,
        &infos::PACKAGE_EXTRA_DEP,
    ];
    all.iter().all(|facet| fetch::is_lakes(facet.get(), ctx))
}

/// The modules on the call stack `stack`.
fn modules_on(stack: &Obj) -> FxHashSet<Key> {
    let facets = fetch::keys_of(stack).iter();
    let facets = facets.filter_map(|key| key.ctor().filter(|key| key.tag() == 4));
    let of = |facet: lean_obj::Ctor<'_>| {
        let module = facet.field(0).ctor().filter(|of| of.tag() == 2)?;
        let [package, name] = [0, 1].map(|i| NameKey::of(Name::cast_ref(module.field(i))));
        Some([name, package])
    };
    facets.filter_map(of).collect()
}

/// What comes behind the `at`'th of `roots`, but for those that were there before: so Lake's walk is through with that one as it comes to the first of these. (A file may import a module
/// twice.)
fn behind(roots: &[(Obj, Asked)], at: usize) -> Vec<(Obj, Asked)> {
    let (before, rest) = roots.split_at(at + 1);
    let before: FxHashSet<Key> = before.iter().map(|(m, _)| module_key(m)).collect();
    let is_new = |(m, _): &&(Obj, Asked)| !before.contains(&module_key(m));
    rest.iter().filter(is_new).cloned().collect()
}

/// Makes the jobs that Lake's walk from the modules `roots` would, each asked for that, as far as it can; what's left is that walk's, which goes on behind this.
pub(crate) fn make<'c, 'x>(roots: &[(Obj, Asked)], cx: &'c Cx<'x>) -> Ahead<'c, 'x> {
    let mut ahead = Ahead {
        cx,
        known: None,
        number: None,
        rest: Vec::new(),
    };
    if !may_begin() || roots.is_empty() || !are_lakes(cx.ctx) {
        return ahead;
    }
    let known = known_of(cx.store);
    ahead.known = Some(known.clone());
    let is_there = |(m, asked): &(Obj, Asked)| fetch::has(cx.store, &asked.info(m.clone()));
    let Some(first) = roots.iter().position(|root| !is_there(root)) else {
        return ahead;
    };
    let number = {
        let mut all = lock(&known.all);
        let (way, is_at_needs) = &all.way;
        if way.contains(&module_key(&roots[first].0)) {
            if *is_at_needs {
                ahead.rest = behind(roots, first);
            }
            return ahead;
        }
        all.makes.push((VecDeque::new(), false));
        all.makes.len() - 1
    };
    let mut walk = Walk {
        pass: Arc::new(Pass::new(cx.store, known)),
        cx,
        number,
        modules: Vec::new(),
        met: FxHashMap::default(),
        above: modules_on(cx.stack),
        libraries: Vec::new(),
        library_numbers: FxHashMap::default(),
        is_to_end: false,
        come_to: Vec::new(),
        order: Vec::new(),
        way: Vec::new(),
        registered: Vec::new(),
    };
    let top = roots[first..]
        .iter()
        .map(|(m, asked)| walk.meets(m, *asked));
    let top: Vec<Met> = top.collect();
    let ended_below = walk.goes(&top);
    walk.hands_in();
    walk.makes();
    walk.ends(ended_below.is_some());
    let (made, all) = (walk.order.len(), walk.modules.len());
    slean_base::logln!(
        "lake-ahead",
        "{made} modules, {} left to Lake's walk",
        all - made
    );
    ahead.number = Some(number);
    ahead.rest = ended_below.map_or(Vec::new(), |at| behind(roots, first + at));
    ahead
}

/// The sources of a library's modules, read before Lake's walk that looks which modules the library has (`recCollectLocalModules`): it reads one after the other, and waits for each.
///
/// That walk waits for nothing else, so nothing that it waits for can write a source, and each is as it would read it. (Not so where a lakefile's facet stands for what a module imports:
/// that one can do anything.) And the walk alone says which modules there are: the store gets what was read of one as it comes to that, and not before.
pub(crate) struct Sources<'c, 'x> {
    cx: &'c Cx<'x>,
    /// By the module: the job that has read it, if the store hadn't got it.
    read: FxHashMap<Key, Shared<Obj>>,
}

impl<'c, 'x> Sources<'c, 'x> {
    /// Those of the modules `mods`, and of those of the library that's called `lib` which these import.
    pub(crate) fn of(mods: &LArray<Obj>, lib: &Name, cx: &'c Cx<'x>) -> Sources<'c, 'x> {
        let mut read = FxHashMap::default();
        let facets = [&infos::MODULE_INPUT, &infos::MODULE_IMPORTS];
        if !may_begin() || !facets.iter().all(|f| fetch::is_lakes(f.get(), cx.ctx)) {
            return Sources { cx, read };
        }
        let (pass, all) = (
            Arc::new(Pass::new(cx.store, known_of(cx.store))),
            shared(cx),
        );
        let is_its = |m: &Shared<Obj>| {
            lean_types::externs::init::prelude::name_beq(
                Name::cast_ref(field(field(m.get(), 0), 1)),
                lib,
            )
        };
        let mut met: FxHashSet<Key> = FxHashSet::default();
        let mut new: Vec<_> = mods.iter().map(|m| Shared::new(m.clone())).collect();
        while !new.is_empty() {
            new.retain(|m| met.insert(module_key(m.get())));
            let headers = desks::each(new.len(), |i| {
                all.with_cx(|cx| at_it(&pass, || header_of(new[i].get(), cx)).0)
            });
            let mut below = Vec::new();
            for (m, header) in new.into_iter().zip(headers) {
                read.extend(header.input.map(|job| (module_key(m.get()), job)));
                below.extend(header.imports.into_iter().filter(is_its));
            }
            new = below;
        }
        slean_base::logln!("lake-ahead", "{} sources read ahead", read.len());
        Sources { cx, read }
    }

    /// Lake's walk comes to the module `m`.
    pub(crate) fn comes_to(&self, m: &Obj) {
        if let Some(job) = self.read.get(&module_key(m)) {
            fetch::gives(self.cx.store, &infos::input(m.clone()), job.get());
        }
    }
}

/// The jobs `made` are in the store's map from here on, all at once. (Who looked for one of them meanwhile found it beside: [`Known::job`].)
fn into_the_store(made: Vec<Made>, cx: &Cx<'_>) {
    let jobs = made.into_iter();
    let jobs = jobs.map(|(key, job)| (key.into_inner(), job.into_inner()));
    fetch::put_all(cx.store, jobs, true);
}
