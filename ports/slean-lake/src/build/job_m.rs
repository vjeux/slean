//! Lake's `JobM` (`Lake.Build.Job.Monad`) for ports of its functions. `JobM` is
//! `FetchT (EStateT Log.Pos JobState BaseIO)`: compiled, a function takes, after its own
//! arguments, the index build function, the current package, the call stack, the build store and
//! the build context, then the job state, and returns `EResult Log.Pos JobState α` (constructor
//! 0 `ok a s`, 1 `error pos s`). A `JobState` holds its log, trace and build time (fields 0–2)
//! and the `action`, `wantsRebuild` and `canceled` bytes; a `BuildContext` its `BuildConfig`
//! (0: `oldMode`, `trustHash`, `noBuild` the first scalar bytes after 5 objects), its
//! `Context` (1: the workspace, whose field 2 is the Lake cache) and `leanTrace` (2).

#![forbid(unsafe_code)]

use crate::util::elog::{Failed, Log};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;

/// The build store `JobM` functions take: a `BuildStoreRef`, the store's `Std.Mutex` (v4.37,
/// `Lake.Build.Store`).
pub(crate) type Store = lean_types::lean_std::sync::mutex::Mutex<
    lean_types::lean_std::data::d_tree_map::basic::DTreeMap<Obj, Obj>,
>;

/// `JobAction`: 0 `unknown`, 1 `reuse`, 2 `replay`, 3 `unpack`, 4 `fetch`, 5 `build`.
pub(crate) const REUSE: u8 = 1;
pub(crate) const REPLAY: u8 = 2;
pub(crate) const BUILD: u8 = 5;
pub(crate) const FETCH: u8 = 4;

/// A running `JobM` port: its context arguments and job state.
pub(crate) struct JobM<'a> {
    fetch: &'a Obj,
    pkg: &'a LOption<Obj>,
    stack: &'a Obj,
    store: &'a Store,
    pub(crate) ctx: &'a Obj,
    pub(crate) log: Log,
    trace: Obj,
    build_time: Obj,
    action: u8,
    wants_rebuild: u8,
    canceled: u8,
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

impl<'a> JobM<'a> {
    pub(crate) fn of(
        fetch: &'a Obj,
        pkg: &'a LOption<Obj>,
        stack: &'a Obj,
        store: &'a Store,
        ctx: &'a Obj,
        state: Obj,
    ) -> Self {
        let c = state.ctor().expect("a JobState");
        JobM {
            fetch,
            pkg,
            stack,
            store,
            ctx,
            log: Log::of(c.field(0).clone()),
            trace: c.field(1).clone(),
            build_time: c.field(2).clone(),
            action: c.u8(0),
            wants_rebuild: c.u8(1),
            canceled: c.u8(2),
        }
    }

    /// The build's store.
    pub(crate) fn store(&self) -> &'a Store {
        self.store
    }

    pub(crate) fn take_state(&mut self) -> Obj {
        let log = self.log.take();
        let fields = [log, self.trace.clone(), self.build_time.clone()];
        Obj::new_ctor(0, fields, 3)
            .u8(0, self.action)
            .u8(1, self.wants_rebuild)
            .u8(2, self.canceled)
            .finish()
    }

    fn put_state(&mut self, s: &Obj) {
        let c = s.ctor().expect("a JobState");
        self.log = Log::of(c.field(0).clone());
        self.trace = c.field(1).clone();
        self.build_time = c.field(2).clone();
        (self.action, self.wants_rebuild, self.canceled) = (c.u8(0), c.u8(1), c.u8(2));
    }

    /// The compiled result.
    pub(crate) fn finish(mut self, r: Result<Obj, Failed>) -> Obj {
        let s = self.take_state();
        match r {
            Ok(a) => Obj::new_ctor(0, [a, s], 0).finish(),
            Err(Failed(pos)) => {
                Obj::new_ctor(1, [Nat::from_u64(pos as u64).into_obj(), s], 0).finish()
            }
        }
    }

    /// Run a `JobM` action value (a closure of the context arguments, state and world).
    #[allow(dead_code)]
    pub(crate) fn run(&mut self, act: &Obj) -> Result<Obj, Failed> {
        let s = self.take_state();
        let args = vec![
            self.fetch.clone(),
            self.pkg.as_obj().clone(),
            self.stack.clone(),
            self.store.as_obj().clone(),
            self.ctx.clone(),
            s,
            Obj::boxed(0),
        ];
        let r = Closure::cast_ref(act).apply(args);
        let c = r.ctor().expect("an EResult");
        self.put_state(c.field(1));
        if c.tag() == 0 {
            Ok(c.field(0).clone())
        } else {
            Err(Failed(
                Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize
            ))
        }
    }

    fn config(&self) -> lean_obj::Ctor<'_> {
        field(self.ctx, 0).ctor().expect("a BuildConfig")
    }

    #[allow(dead_code)]
    pub(crate) fn old_mode(&self) -> bool {
        self.config().u8(0) != 0
    }

    pub(crate) fn trust_hash(&self) -> bool {
        self.config().u8(1) != 0
    }

    #[allow(dead_code)]
    pub(crate) fn no_build(&self) -> bool {
        self.config().u8(2) != 0
    }

    /// `getLeanTrace`.
    pub(crate) fn lean_trace(&self) -> Obj {
        field(self.ctx, 2).clone()
    }

    /// `getLakeCache`: the workspace's Lake cache.
    #[allow(dead_code)]
    pub(crate) fn lake_cache(&self) -> Obj {
        field(field(self.ctx, 1), 2).clone()
    }

    /// `updateAction a`: the larger of the two actions.
    pub(crate) fn update_action(&mut self, a: u8) {
        self.action = self.action.max(a);
    }

    /// `addTrace t`: mixed into the job's trace.
    pub(crate) fn add_trace(&mut self, t: Obj) {
        let cur = std::mem::replace(&mut self.trace, Obj::boxed(0));
        self.trace = crate::build::trace::build_trace_mix(cur, t);
    }

    pub(crate) fn set_trace(&mut self, t: Obj) {
        self.trace = t;
    }

    /// The current package (`getCurrPackage?`).
    pub(crate) fn pkg_q(&self) -> LOption<Obj> {
        self.pkg.clone()
    }

    /// The job's trace.
    pub(crate) fn trace(&self) -> &Obj {
        &self.trace
    }

    /// `modify ({· with wantsRebuild := true})`.
    pub(crate) fn set_wants_rebuild(&mut self) {
        self.wants_rebuild = 1;
    }

    /// `modify fun s => {s with buildTime := s.buildTime + ms}`.
    pub(crate) fn add_build_time(&mut self, ms: u64) {
        let t = Nat::cast_ref(&self.build_time).clone();
        self.build_time = t.add(&Nat::from_u64(ms)).into_obj();
    }

    /// `modify fun s => {s with canceled := true}`.
    pub(crate) fn set_canceled(&mut self) {
        self.canceled = 1;
    }
}

impl JobM<'_> {
    /// `fetch info` lifted into the job (`JobM.runFetchM`): the fetch over the job's log.
    pub(crate) fn fetch_info(&mut self, info: Obj) -> Result<Obj, Failed> {
        let r = crate::build::fetch::build_info_fetch(
            info,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            self.log.take(),
        );
        self.log.adopt(r)
    }

    /// What `act`, a `FetchM` action, gives, run in the job (`JobM.runFetchM`) over its log.
    pub(crate) fn run_fetch(
        &mut self,
        act: impl FnOnce(&crate::build::in_memory::Cx<'_>, Obj) -> Result<(Obj, Obj), Obj>,
    ) -> Result<Obj, Failed> {
        let cx = crate::build::in_memory::Cx {
            fetch: self.fetch.clone(),
            pkg: self.pkg,
            stack: self.stack,
            store: self.store,
            ctx: self.ctx,
        };
        let done = |(a, log)| Obj::new_ctor(0, [a, log], 0).finish();
        let r = act(&cx, self.log.take()).map_or_else(|r| r, done);
        self.log.adopt(r)
    }

    /// `job.await` lifted into the job: its log replayed, its value or its failure.
    pub(crate) fn await_job(&mut self, job: Obj) -> Result<Obj, Failed> {
        let r = crate::build::job_monad::job_await(job, self.log.take());
        self.log.adopt(r)
    }

    /// The value of `job`, which a job that this one follows has awaited, where stock Lake's job doesn't ask for it: what it
    /// said was said by then, and isn't said again under this one's name.
    pub(crate) fn known(&mut self, job: Obj) -> Result<Obj, Failed> {
        let before = self.log.snapshot();
        let value = self.await_job(job)?;
        self.log = crate::util::elog::Log::of(before);
        Ok(value)
    }
}

impl JobM<'_> {
    /// The job's index build function, call stack and store (for `FetchM` calls).
    pub(crate) fn fetch_ctx(&self) -> (Obj, Obj, Obj) {
        (
            self.fetch.clone(),
            self.stack.clone(),
            self.store.as_obj().clone(),
        )
    }
}
