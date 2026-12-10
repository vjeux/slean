//! The constants of `Lake/Build/Job/Monad.lean` (spec 002 FR16): `JobM`'s lifts, its
//! `MonadStateOf Log`, `MonadLog` and `MonadError` instances. A `JobM` action is a function of
//! the fetch function, the current package, the call stack, the store, the build context, the
//! job state and the world, returning `EResult` (`ok a s`, tag 0; `error e s`, tag 1) directly
//! (`BaseIO`).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Obj, Value};

lean_obj::import! {
    /// `JobM.runFetchM`.
    pap fn job_m_run_fetch_m_pap() -> Closure = "l_Lake_JobM_runFetchM___boxed" / 9;
    /// `FetchM.runJobM`.
    pap fn fetch_m_run_job_m_pap() -> Closure = "l_Lake_FetchM_runJobM___boxed" / 9;
    /// `JobM.runSpawnM`.
    pap fn job_m_run_spawn_m_pap() -> Closure = "l_Lake_JobM_runSpawnM___boxed" / 9;
    /// `pushLogEntry` over a `MonadStateOf Log` instance.
    pap fn push_log_entry_pap(erased: Obj, inst: Obj) -> Closure = "l_Lake_pushLogEntry" / 3;
}

/// The job state with its log replaced.
fn with_log(state: &Obj, log: Obj) -> Obj {
    let mut s = state.clone();
    s.make_mut().expect("a JobState").set(0, log);
    s
}

fn log_of(state: &Obj) -> Obj {
    state.ctor().expect("a JobState").field(0).clone()
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

/// `Lake.instMonadLiftFetchMJobM`: `⟨JobM.runFetchM⟩`.
pub fn inst_monad_lift_fetch_m_job_m() -> Obj {
    job_m_run_fetch_m_pap().into_obj()
}

/// `Lake.instMonadLiftJobMFetchM`: `⟨FetchM.runJobM⟩`.
pub fn inst_monad_lift_job_m_fetch_m() -> Obj {
    fetch_m_run_job_m_pap().into_obj()
}

/// `Lake.instMonadLiftSpawnMJobM`: `⟨JobM.runSpawnM⟩`.
pub fn inst_monad_lift_spawn_m_job_m() -> Obj {
    job_m_run_spawn_m_pap().into_obj()
}

/// `Lake.instMonadLiftLogIOJobM` (`⟨ELogT.takeAndRun⟩`): the `LogIO` action run on the job's log,
/// its result and log put back into the job state.
pub fn inst_monad_lift_log_io_job_m() -> Obj {
    lift_log_io_lam_0_pap().into_obj()
}

static STATE_OF_LOG: LeanLazy<Obj> = LeanLazy::new(|| {
    let (get, set) = (
        state_of_log_get_lam_0_pap().into_obj(),
        state_of_log_set_lam_1_pap().into_obj(),
    );
    Obj::new_ctor(
        0,
        [get, set, state_of_log_modify_get_lam_2_pap().into_obj()],
        0,
    )
    .finish()
});

/// `Lake.instMonadStateOfLogJobM`: the job state's log.
pub fn inst_monad_state_of_log_job_m() -> Obj {
    STATE_OF_LOG.get().clone()
}

/// `Lake.instMonadLogJobM` (`.ofMonadState`): `pushLogEntry` over the log state.
pub fn inst_monad_log_job_m() -> Obj {
    push_log_entry_pap(Obj::boxed(0), STATE_OF_LOG.get().clone()).into_obj()
}

/// `Lake.instMonadErrorJobM` (`ELog.monadError`): `throw msg` logs `msg` as an error and fails
/// at the entry's position in the log.
pub fn inst_monad_error_job_m() -> Obj {
    error_lam_0_pap().into_obj()
}

// ----- The instances' lambdas, ported and exported (see `trace`'s note).

/// `Lake.instMonadLiftLogIOJobM._lam_0` (`ELogT.takeAndRun`): the `LogIO` action run on the
/// job's log, its result and log put back into the job state.
#[allow(clippy::too_many_arguments)]
pub fn lift_log_io_lam_0(
    x: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let r = Closure::cast_ref(&x).apply2(log_of(&state), Obj::boxed(0));
    let c = r.ctor().expect("an EResult");
    eresult(
        c.tag(),
        c.field(0).clone(),
        with_log(&state, c.field(1).clone()),
    )
}

/// `Lake.instMonadStateOfLogJobM._lam_0`: `get := (·.log) <$> get`.
pub fn state_of_log_get_lam_0(
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    eresult(0, log_of(&state), state)
}

/// `Lake.instMonadStateOfLogJobM._lam_1`: `set log := modify fun s => {s with log}`.
#[allow(clippy::too_many_arguments)]
pub fn state_of_log_set_lam_1(
    log: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    eresult(0, Obj::boxed(0), with_log(&state, log))
}

/// `Lake.instMonadStateOfLogJobM._lam_2`: `modifyGet f := modifyGet fun s => let (a, log) := f
/// s.log; (a, {s with log})`.
#[allow(clippy::too_many_arguments)]
pub fn state_of_log_modify_get_lam_2(
    f: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let p = Closure::cast_ref(&f).apply1(log_of(&state));
    let p = p.ctor().expect("a pair");
    eresult(0, p.field(0).clone(), with_log(&state, p.field(1).clone()))
}

/// `Lake.instMonadErrorJobM._lam_0` (`ELog.monadError`): `throw msg` logs `msg` as an error and
/// fails at the entry's position in the log.
#[allow(clippy::too_many_arguments)]
pub fn error_lam_0(
    msg: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let log = LArray::<Obj>::cast_ref(&log_of(&state)).clone();
    let pos = lean_obj::Nat::from_u64(log.len() as u64).into_obj();
    let entry = Obj::new_ctor(0, [msg], 1).u8(0, 3).finish();
    let log = log.push(entry);
    eresult(1, pos, with_log(&state, log.into_obj()))
}

lean_obj::import! {
    pap fn lift_log_io_lam_0_pap() -> Closure = "l_Lake_instMonadLiftLogIOJobM___lam__0___boxed" / 9;
    pap fn state_of_log_get_lam_0_pap() -> Closure = "l_Lake_instMonadStateOfLogJobM___lam__0___boxed" / 7;
    pap fn state_of_log_set_lam_1_pap() -> Closure = "l_Lake_instMonadStateOfLogJobM___lam__1___boxed" / 8;
    pap fn state_of_log_modify_get_lam_2_pap() -> Closure = "l_Lake_instMonadStateOfLogJobM___lam__2___boxed" / 9;
    pap fn error_lam_0_pap() -> Closure = "l_Lake_instMonadErrorJobM___lam__0___boxed" / 9;
}
