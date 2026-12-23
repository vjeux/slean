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
#[lean_obj::lean_export("Lake.instMonadLiftFetchMJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_lift_fetch_m_job_m() -> Obj {
    job_m_run_fetch_m_pap().into_obj()
}

/// `Lake.instMonadLiftJobMFetchM`: `⟨FetchM.runJobM⟩`.
#[lean_obj::lean_export("Lake.instMonadLiftJobMFetchM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_lift_job_m_fetch_m() -> Obj {
    fetch_m_run_job_m_pap().into_obj()
}

/// `Lake.instMonadLiftSpawnMJobM`: `⟨JobM.runSpawnM⟩`.
#[lean_obj::lean_export("Lake.instMonadLiftSpawnMJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_lift_spawn_m_job_m() -> Obj {
    job_m_run_spawn_m_pap().into_obj()
}

/// `Lake.instMonadLiftLogIOJobM` (`⟨ELogT.takeAndRun⟩`): the `LogIO` action run on the job's log,
/// its result and log put back into the job state.
#[lean_obj::lean_export("Lake.instMonadLiftLogIOJobM", module = "Lake.Build.Job.Monad")]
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
#[lean_obj::lean_export("Lake.instMonadStateOfLogJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_state_of_log_job_m() -> Obj {
    STATE_OF_LOG.get().clone()
}

/// `Lake.instMonadLogJobM` (`.ofMonadState`): `pushLogEntry` over the log state.
#[lean_obj::lean_export("Lake.instMonadLogJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_log_job_m() -> Obj {
    push_log_entry_pap(Obj::boxed(0), STATE_OF_LOG.get().clone()).into_obj()
}

/// `Lake.instMonadErrorJobM` (`ELog.monadError`): `throw msg` logs `msg` as an error and fails
/// at the entry's position in the log.
#[lean_obj::lean_export("Lake.instMonadErrorJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_error_job_m() -> Obj {
    error_lam_0_pap().into_obj()
}

// ----- The instances' lambdas, ported and exported (see `trace`'s note).

/// `Lake.instMonadLiftLogIOJobM._lam_0` (`ELogT.takeAndRun`): the `LogIO` action run on the
/// job's log, its result and log put back into the job state.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.instMonadLiftLogIOJobM._lam_0", erased = [0], world, boxed)]
pub fn lift_log_io_lam_0(
    x: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let r = Closure::from_obj(x).into_apply2(log_of(&state), Obj::boxed(0));
    let c = r.ctor().expect("an EResult");
    eresult(
        c.tag(),
        c.field(0).clone(),
        with_log(&state, c.field(1).clone()),
    )
}

/// `Lake.instMonadStateOfLogJobM._lam_0`: `get := (·.log) <$> get`.
#[lean_obj::lean_export("Lake.instMonadStateOfLogJobM._lam_0", world, boxed)]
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
#[lean_obj::lean_export("Lake.instMonadStateOfLogJobM._lam_1", world, boxed)]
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
#[lean_obj::lean_export("Lake.instMonadStateOfLogJobM._lam_2", erased = [0], world, boxed)]
pub fn state_of_log_modify_get_lam_2(
    f: Obj,
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let p = Closure::from_obj(f).into_apply1(log_of(&state));
    let p = p.ctor().expect("a pair");
    eresult(0, p.field(0).clone(), with_log(&state, p.field(1).clone()))
}

/// `Lake.instMonadErrorJobM._lam_0` (`ELog.monadError`): `throw msg` logs `msg` as an error and
/// fails at the entry's position in the log.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.instMonadErrorJobM._lam_0", erased = [0], world, boxed)]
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

// ----- `Alternative JobM` (`ELog.alternative`) and `MonadStateOf JobState JobM`, built from the
// transformers' instance functions over JobM's stack: `EquipT (ReaderT CurrPackage (ReaderT
// CallStack (StateRefT' BuildStore (ReaderT BuildContext (EStateT Log.Pos JobState BaseIO)))))`.

lean_obj::global! {
    /// `instMonadBaseIO`.
    pub static INST_MONAD_BASE_IO: Obj = "l_instMonadBaseIO";
}

lean_obj::import! {
    fn estate_t_inst_monad(m: Obj) -> Obj = "l_Lake_EStateT_instMonad___redArg";
    fn reader_t_inst_monad(m: Obj) -> Obj = "l_ReaderT_instMonad___redArg";
    fn state_ref_t_inst_monad(m: Obj) -> Obj = "l_StateRefT_x27_instMonad___redArg";
    fn equip_t_inst_monad(m: Obj) -> Obj = "l_Lake_EquipT_instMonad___redArg";
    fn estate_t_monad_state_of_pure(pure: Obj) -> Obj = "l_Lake_EStateT_instMonadStateOfOfPure___redArg";
    fn monad_state_of_lift(lift: Obj, inst: Obj) -> Obj = "l_instMonadStateOfOfMonadLift___redArg";
    /// `BaseIO`'s `pure`.
    pap fn base_io_pure_pap() -> Closure = "l_instMonadBaseIO___aux__5___boxed" / 3;
    /// `ReaderT`'s `MonadLift`.
    pap fn reader_t_lift_pap() -> Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    /// `StateRefT'.lift` (over the erased types).
    pap fn state_ref_t_lift_pap(a: Obj, b: Obj, c: Obj) -> Closure = "l_StateRefT_x27_lift___boxed" / 6;
    /// `EquipT.lift` (over the erased types).
    pap fn equip_t_lift_pap(a: Obj, b: Obj) -> Closure = "l_Lake_EquipT_lift___boxed" / 5;
    pap fn alternative_failure_lam_0_pap() -> Closure = "l_Lake_instAlternativeJobM___lam__0___boxed" / 8;
    pap fn alternative_or_else_lam_1_pap() -> Closure = "l_Lake_instAlternativeJobM___lam__1___boxed" / 10;
}

/// `Lake.instAlternativeJobM._lam_0` (`ELog.failure`): fail at the end of the job's log.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.instAlternativeJobM._lam_0", erased = [0], world, boxed)]
pub fn alternative_failure_lam_0(
    _fetch: &Obj,
    _pkg: &Obj,
    _stack: &Obj,
    _store: &Obj,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let pos =
        lean_obj::Nat::from_u64(LArray::<Obj>::cast_ref(&log_of(&state)).len() as u64).into_obj();
    eresult(1, pos, state)
}

/// `Lake.instAlternativeJobM._lam_1` (`ELog.orElse x y`): `x`, or on failure its log dropped from
/// the failure's position and `y ()`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.instAlternativeJobM._lam_1", erased = [0], world, boxed)]
pub fn alternative_or_else_lam_1(
    x: Obj,
    y: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let readers = || {
        vec![
            fetch.clone(),
            pkg.clone(),
            stack.clone(),
            store.clone(),
            ctx.clone(),
        ]
    };
    let mut args = readers();
    args.extend([state, Obj::boxed(0)]);
    let r = Closure::from_obj(x).into_apply(args);
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        return r;
    }
    let (pos, s) = (c.field(0).clone(), c.field(1).clone());
    let n = lean_obj::Nat::cast_ref(&pos).to_u64().unwrap_or(u64::MAX) as usize;
    let log: Vec<Obj> = LArray::<Obj>::cast_ref(&log_of(&s))
        .iter()
        .take(n)
        .cloned()
        .collect();
    let s = with_log(&s, LArray::from_vec(log).into_obj());
    let mut args = vec![Obj::boxed(0)];
    args.extend(readers());
    args.extend([s, Obj::boxed(0)]);
    Closure::from_obj(y).into_apply(args)
}

/// JobM's `Monad`: `EStateT`'s over `BaseIO`, then `ReaderT`, `StateRefT'`, `ReaderT`, `ReaderT`
/// and `EquipT`.
fn job_m_monad() -> Obj {
    let m = estate_t_inst_monad(INST_MONAD_BASE_IO.get().clone());
    equip_t_inst_monad(reader_t_inst_monad(reader_t_inst_monad(
        state_ref_t_inst_monad(reader_t_inst_monad(m)),
    )))
}

/// `Lake.instAlternativeJobM` (`ELog.alternative`): JobM's applicative, `ELog.failure` and
/// `ELog.orElse`.
#[lean_obj::lean_export("Lake.instAlternativeJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_alternative_job_m() -> Obj {
    let app = job_m_monad().ctor().expect("a Monad").field(0).clone();
    let (failure, or_else) = (
        alternative_failure_lam_0_pap().into_obj(),
        alternative_or_else_lam_1_pap().into_obj(),
    );
    Obj::new_ctor(0, [app, failure, or_else], 0).finish()
}

/// `Lake.instMonadStateOfJobStateJobM`: `EStateT`'s state lifted through each layer.
#[lean_obj::lean_export("Lake.instMonadStateOfJobStateJobM", module = "Lake.Build.Job.Monad")]
pub fn inst_monad_state_of_job_state_job_m() -> Obj {
    let b = || Obj::boxed(0);
    let reader = || reader_t_lift_pap().into_obj();
    let s = estate_t_monad_state_of_pure(base_io_pure_pap().into_obj());
    let s = monad_state_of_lift(reader(), s);
    let s = monad_state_of_lift(state_ref_t_lift_pap(b(), b(), b()).into_obj(), s);
    let s = monad_state_of_lift(reader(), s);
    let s = monad_state_of_lift(reader(), s);
    monad_state_of_lift(equip_t_lift_pap(b(), b()).into_obj(), s)
}

// ----- `MonadWorkspace JobM` (`inferInstance`): the Lake context read at the bottom of the stack
// (`ReaderT Context Id`'s `read`, lifted into `LakeM`'s `BuildT`), then converted between
// `MonadWorkspace` and `MonadLake` (`Context.workspace` / `Workspace`'s context) and lifted through
// each layer of `FetchM`, then into `JobM` with `JobM.runFetchM`.

lean_obj::global! {
    /// `Id.instMonad`.
    pub static ID_INST_MONAD: Obj = "l_Id_instMonad";
}

lean_obj::import! {
    fn reader_t_inst_functor_of_monad(m: Obj) -> Obj = "l_ReaderT_instFunctorOfMonad___redArg";
    fn alternative_elog_t_of_monad(m: Obj) -> Obj = "l_Lake_instAlternativeELogTOfMonad___redArg";
    fn reader_t_inst_alternative_of_monad(alt: Obj, m: Obj) -> Obj = "l_ReaderT_instAlternativeOfMonad___redArg";
    fn state_ref_t_inst_alternative_of_monad(alt: Obj, m: Obj) -> Obj = "l_StateRefT_x27_instAlternativeOfMonad___redArg";
    fn equip_t_inst_functor(f: Obj) -> Obj = "l_Lake_EquipT_instFunctor___redArg";
    fn workspace_of_lake(lake: Obj, functor: Obj) -> Obj = "l_Lake_instMonadWorkspaceOfMonadLakeOfFunctor___redArg";
    fn lake_of_workspace(ws: Obj, functor: Obj) -> Obj = "l_Lake_instMonadLakeOfMonadWorkspaceOfFunctor___redArg";
    /// `ReaderT.read` (over the erased types and a monad).
    pap fn reader_t_read_pap(a: Obj, b: Obj, m: Obj) -> Closure = "l_ReaderT_read___boxed" / 4;
    /// `EStateT`'s `pure` over a `pure`.
    pap fn estate_t_pure_pap(pure: Obj) -> Closure = "l_Lake_EStateT_instPure___redArg___lam__0" / 4;
    /// `MonadLift LakeM (BuildT m)`'s lambda over a `pure`.
    pap fn lift_lake_m_build_t_pap(pure: Obj, a: Obj, x: Obj) -> Closure = "l_Lake_instMonadLiftLakeMBuildTOfPure___redArg___lam__0" / 4;
    /// `ReaderT`'s `MonadLift` applied to an action.
    pap fn reader_t_lift_of_pap(a: Obj, x: Obj) -> Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    /// `StateRefT'.lift x` (over the erased types).
    pap fn state_ref_t_lift_of_pap(a: Obj, b: Obj, c: Obj, d: Obj, x: Obj) -> Closure = "l_StateRefT_x27_lift___boxed" / 6;
    /// `EquipT.lift x` (over the erased types).
    pap fn equip_t_lift_of_pap(a: Obj, b: Obj, c: Obj, x: Obj) -> Closure = "l_Lake_EquipT_lift___boxed" / 5;
    /// `JobM.runFetchM x`.
    pap fn job_m_run_fetch_m_of_pap(a: Obj, x: Obj) -> Closure = "l_Lake_JobM_runFetchM___boxed" / 9;
}

/// `Lake.instMonadWorkspaceJobM`.
#[lean_obj::lean_export("Lake.instMonadWorkspaceJobM", module = "Lake.Build.Common")]
pub fn inst_monad_workspace_job_m() -> Obj {
    let b = || Obj::boxed(0);
    let base = INST_MONAD_BASE_IO.get().clone();
    // `ELogT BaseIO` and the `ReaderT BuildContext` / `StateRefT'` layers above it.
    let m_elog = estate_t_inst_monad(base.clone());
    let f_ctx = reader_t_inst_functor_of_monad(m_elog.clone());
    let alt_ctx =
        reader_t_inst_alternative_of_monad(alternative_elog_t_of_monad(base), m_elog.clone());
    let m_ctx = reader_t_inst_monad(m_elog);
    let alt_store = state_ref_t_inst_alternative_of_monad(alt_ctx, m_ctx.clone());
    let f_store = alt_store
        .ctor()
        .expect("an Alternative")
        .field(0)
        .ctor()
        .expect("an Applicative")
        .field(0)
        .clone();
    // `LakeM`'s context (`ReaderT Context Id`), lifted into `BuildT` over `ELogT BaseIO`'s `pure`.
    let id = ID_INST_MONAD.get().clone();
    let f_id = reader_t_inst_functor_of_monad(id.clone());
    let lake_m = lake_of_workspace(
        workspace_of_lake(reader_t_read_pap(b(), b(), id).into_obj(), f_id.clone()),
        f_id,
    );
    let pure = estate_t_pure_pap(base_io_pure_pap().into_obj()).into_obj();
    let lake = lift_lake_m_build_t_pap(pure, b(), lake_m).into_obj();
    // Through `StateRefT' BuildStore`.
    let lake = lake_of_workspace(workspace_of_lake(lake, f_ctx.clone()), f_ctx);
    let m_store = state_ref_t_inst_monad(m_ctx);
    let lake = state_ref_t_lift_of_pap(b(), b(), b(), b(), lake).into_obj();
    // Through `ReaderT CallStack`.
    let lake = lake_of_workspace(workspace_of_lake(lake, f_store.clone()), f_store);
    let f_stack = reader_t_inst_functor_of_monad(m_store.clone());
    let m_stack = reader_t_inst_monad(m_store);
    let lake = reader_t_lift_of_pap(b(), lake).into_obj();
    // Through `ReaderT CurrPackage`.
    let lake = lake_of_workspace(workspace_of_lake(lake, f_stack.clone()), f_stack);
    let lake = reader_t_lift_of_pap(b(), lake).into_obj();
    let f_pkg = reader_t_inst_functor_of_monad(m_stack.clone());
    // Through `EquipT`.
    let f_equip = equip_t_inst_functor(f_pkg.clone());
    let lake = lake_of_workspace(workspace_of_lake(lake, f_pkg.clone()), f_pkg);
    let lake = equip_t_lift_of_pap(b(), b(), b(), lake).into_obj();
    let lake = lake_of_workspace(workspace_of_lake(lake, f_equip.clone()), f_equip);
    // Into `JobM`.
    let job = job_m_run_fetch_m_of_pap(b(), lake).into_obj();
    workspace_of_lake(
        job,
        equip_t_inst_functor(reader_t_inst_functor_of_monad(m_stack)),
    )
}
