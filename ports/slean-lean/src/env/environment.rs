//! Lean/Environment.lean on the safe API, with slean's recording for incremental elaboration
//! (spec 031): extension state reads and writes, constant lookups and
//! additions, and every path of theirs, Lean's panics included, in Rust (the all-Rust binary has no
//! compiled original to fall back on).

use crate::env::journal::{self, By};
use lean_obj::closure::Closure;
use lean_obj::monad::Keeper;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::compat::{CompatWriteLog, env_ext_name};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::const_map::ConstMapApi;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantVal, DefinitionSafety,
};
use lean_types::lean::environment::{
    AsyncBranch, AsyncConst, AsyncConstApi, AsyncConstantInfo, AsyncConsts, AsyncConstsApi,
    AsyncContextApi, AsyncMode, AsyncModeView, ConstantKind, Diagnostics, DiagnosticsApi,
    EnvExtension, EnvironmentHeader, KernelEnvironment, LeanEnvironment, OLeanEntries, OLeanLevel,
    PersistentEnvExtension, PersistentEnvExtensionState, RealizationContext, RealizationContextApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::setup::Import;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{List, Task};
use slean_base::names::NameLit;
use slean_base::number::Cut;
use slean_base::regions;
use slean_rt::containers::asked;
use slean_rt::containers::const_map::ConstMapExt;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{HashMapExt, PersistentHashMapExt, TreeMapExt};

type ConstMap = lean_types::compat::KernelConstants;
use lean_types::lean_std::data::d_tree_map::internal::def::ImplApi;
use lean_types::prelude::*;
use slean_record::{ConstPart, Fp, Read, keyed};
use std::cell::Cell;

type LOption<T> = lean_types::Option<T>;

/// The recording key of an extension: the fingerprint of its name, and of one whose name another has that was registered before it, its
/// number among these with it. (A program can give its own the name of one of Lean's, or register two in one function; and it can make
/// itself an extension of any name with another one's index, whose state is the one that it reads then.) Kept per thread by the
/// extension's index, whose name is fixed at registration: every state access of a recorded run asks for it.
pub fn ext_key<T: Value>(ext: &EnvExtension<T>) -> Fp {
    use lean_types::lean::environment::EnvExtensionApi as _;
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static KEYS: std::cell::RefCell<Vec<Option<Fp>>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let Some(idx) = ext.idx().to_small().filter(|&i| i < 1 << 16) else {
        return keyed::ext_fp(&env_ext_name(ext));
    };
    let known = KEYS.with_fresh(|keys| keys.borrow().get(idx).copied().flatten());
    if let Some(fp) = known {
        return fp;
    }
    let all = env_extensions();
    let Some(name) = all.get(idx).map(env_ext_name) else {
        return keyed::ext_fp(&env_ext_name(ext));
    };
    let before = all.iter().take(idx).filter(|e| env_ext_name(*e) == name);
    let fp = keyed::ext_fp(&name).wrapping_add(before.count() as Fp);
    KEYS.with_fresh(|keys| {
        let mut keys = keys.borrow_mut();
        if keys.len() <= idx {
            keys.resize(idx + 1, None);
        }
        keys[idx] = Some(fp);
    });
    fp
}

/// Whether what adds an entry to `ext` is the function that it was registered with. A program can give another one, in a copy of the
/// extension, that makes anything of the state.
fn adds_as_registered(ext: &PersistentEnvExtension<Obj, Obj, Obj>) -> bool {
    let idx = ext.to_env_extension().idx();
    let all = persistent_env_extensions_ref().get();
    let of = |e: &&PersistentEnvExtension<Obj, Obj, Obj>| e.to_env_extension().idx() == idx;
    let same = |a: &Obj, b: &Obj| a.ptr_eq(b);
    all.iter()
        .find(of)
        .is_some_and(|e| same(e.add_entry_fn().as_obj(), ext.add_entry_fn().as_obj()))
}

/// [`crate::reuse::kept::look`] at what a command gives to `ext`.
fn look<T: Value>(ext: &EnvExtension<T>, given: &Obj, before: impl FnOnce() -> Option<Obj>) {
    if slean_record::active() {
        crate::reuse::kept::look(Some(ext_key(ext)), given, before);
    }
}

/// The command being elaborated adds the entry `b` to `ext`: whether that's all it leaves there, since the function that adds it is the
/// one that the extension was registered with. Another one is looked through too. (`asked`: see
/// [`crate::reuse::kept::look_at_range`].)
pub(crate) fn look_at_added(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    b: &Obj,
    asked: bool,
) -> bool {
    let of = ext.to_env_extension();
    look(of, b, || None);
    let registered = adds_as_registered(ext);
    if !registered {
        look(of, ext.add_entry_fn().as_obj(), || None);
        crate::reuse::kept::changed_by_a_function(ext_key(of));
    }
    crate::reuse::kept::look_at_range(ext_key(of), b, asked);
    registered
}

/// `env.base.get env`: the private kernel environment, or the public one while exporting.
fn base_get(env: &LeanEnvironment) -> &KernelEnvironment {
    let base = env.base();
    if env.is_exporting() {
        base.public()
    } else {
        base.private()
    }
}

/// Whether `n` is an imported constant of the current scope (`map₁` of its constant map): an
/// imported constant cannot change while a file elaborates, so its reads are not recorded.
pub fn imported(env: &LeanEnvironment, n: &Name) -> bool {
    base_get(env)
        .constants_unrecorded()
        .imported_get(n)
        .is_some()
}

/// Records a read of the constant `n`'s `part` when the file may have added it. Whoever finds it on his own branch doesn't depend on what others made on theirs:
/// what was worked out for another constant is there for each who asked for it. Nor does whoever doesn't find it there, unless he asks for what was worked out on
/// other branches, too (`skip_realize` false): a proof's lemmas are found by its theorem's name alone.
fn record_local(env: &LeanEnvironment, n: &Name, part: ConstPart, skip_realize: bool) {
    super::asked::constant(env, n);
    if slean_record::active() && !imported(env, n) {
        let own = |s: &Stage| Some(matches!(s, Stage::Local(_)));
        match skip_realize || stage_read(env, n, own) == Some(true) {
            true => slean_record::record_own(keyed::name_fp(n), part),
            false => slean_record::record_local(keyed::name_fp(n), part),
        }
    }
}

/// Records a read of the constant `n`'s `part` in the kernel environment `kenv` (as
/// [`record_local`]).
fn record_kernel(kenv: &KernelEnvironment, n: &Name, part: ConstPart) {
    slean_base::step::spoils("a constant of the kernel's");
    if slean_record::active() {
        let constants = kenv.constants_unrecorded();
        if constants.local().contains(n) || constants.imported_get(n).is_none() {
            slean_record::record_local(keyed::name_fp(n), part);
        }
    }
}

/// A read of `ext`'s state in the mode `mode`, for the declaration `decl`, recorded in the current frame: of all of it (spec 031 FR88), or of what
/// it says of `decl` alone (`keyed`, spec 031 FR99).
pub(crate) fn record_state_read(
    ext: &impl Value,
    env: &LeanEnvironment,
    (mode, decl): (&AsyncMode, &Name),
    keyed: bool,
) {
    if slean_record::active() {
        let ext = ext_key(EnvExtension::<Obj>::cast_ref(ext.as_obj()));
        match (keyed, is_own(env, mode, decl)) {
            (false, true) => slean_record::record_own_ext(ext),
            (false, false) => slean_record::record_ext(ext),
            (true, true) => keyed::read_own(ext, decl),
            (true, false) => keyed::read(ext, decl),
        }
    }
}

/// Whether the state of that mode for `decl` is one that `env`'s own branch has ([`state_in`]): its own, or the one that was left with a constant there. (Not
/// what a proof left on its branch with a constant that nobody else has, nor the kernel's.)
fn is_own(env: &LeanEnvironment, mode: &AsyncMode, decl: &Name) -> bool {
    match mode.view() {
        AsyncModeView::Sync => false,
        AsyncModeView::Async { .. } => {
            decl.as_obj().is_scalar()
                || async_consts_find(async_consts(env), decl).is_some()
                || base_get(env).constants_unrecorded().contains(decl)
        }
        _ => true,
    }
}

// ----- Extension states -----

/// Where an extension keeps its state in an environment, as the index slean-record gets back in
/// [`state_at`]: `env.base.private.extensions` for the `local` mode and `mainOnly` outside
/// asynchronous contexts, `env.checked.get.extensions` (flagged [`CHECKED`]) for `sync` and
/// `async`, which write through `modifyCheckedAsync`.
const CHECKED: usize = 1 << 40;

/// An extension's state in an environment (see [`CHECKED`]); `None` out of range, or for a `sync` or
/// `async` extension while the checked environment is still being computed: its state is not
/// waited for, which would wait for every declaration still being checked (lean4#13705: a write
/// recorded after a theorem whose check waits on the command hung the language server). The
/// write is then recorded without its state before (spec 031 FR90's net no-op check keeps it).
fn state_at(env: &Obj, idx: usize) -> Option<Obj> {
    let env = LeanEnvironment::cast_ref(env);
    let exts = if idx & CHECKED != 0 {
        env.checked().try_get()?.extensions()
    } else {
        env.base().private().extensions()
    };
    let i = idx & !CHECKED;
    exts.get(i).cloned()
}

/// The index (see [`CHECKED`]) and current state of the extension `ext` in `env`.
fn local_state(ext: &EnvExtension<Obj>, env: &LeanEnvironment) -> Option<(usize, Obj)> {
    let (local, checked) = match ext.async_mode().view() {
        AsyncModeView::Local => (true, false),
        AsyncModeView::MainOnly => (env.async_ctx_q().get().is_none(), false),
        AsyncModeView::Sync | AsyncModeView::Async { .. } => (false, true),
    };
    if !(local || checked) {
        return None;
    }
    let idx = usize::try_from(ext.idx().to_u64()?).ok()? | if checked { CHECKED } else { 0 };
    state_at(env.as_obj(), idx).map(|s| (idx, s))
}

/// The state of the extension `ext` in `env`, where it's there already.
fn state_now(ext: &EnvExtension<Obj>, env: &LeanEnvironment) -> Option<Obj> {
    let of_checked = matches!(
        ext.async_mode().view(),
        AsyncModeView::Sync | AsyncModeView::Async { .. }
    );
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    state_at(env.as_obj(), idx | if of_checked { CHECKED } else { 0 })
}

thread_local! {
    /// The extension whose `addEntry` recorded its entry, and whether the entry has a digest: the state write its
    /// original makes next (through `modifyStateCore`) is that entry, so it is not recorded again, nor looked through
    /// ([`crate::reuse::kept`]). Any next write on the thread clears it.
    static ENTRY_WRITE: Cell<Option<(Fp, bool)>> = const { Cell::new(None) };
}

static STATE_FN: crate::sync::Once = crate::sync::Once::new();

/// Records a write of `ext`'s state by the function `f`: with the state before the write when the environment keeps
/// it, so that a command's net no-op writes (a scope pushed and popped) are told at its end.
fn record_write(ext: &EnvExtension<Obj>, env: &LeanEnvironment, f: &Obj) {
    if !slean_record::recording_enabled() {
        return;
    }
    let fp = ext_key(ext);
    match ENTRY_WRITE.take() {
        Some((of, digested)) if of == fp => {
            if digested {
                return;
            }
        }
        _ => {
            look(ext, f, || state_now(ext, env));
            crate::reuse::kept::changed_by_a_function(fp);
        }
    }
    record_state_write(fp, ext, env);
}

fn record_state_write(fp: Fp, ext: &EnvExtension<Obj>, env: &LeanEnvironment) {
    match local_state(ext, env) {
        Some((idx, before)) => {
            STATE_FN.call_once(|| keyed::set_state_fn(state_at));
            keyed::write_state(fp, idx, before);
        }
        None => slean_record::write_ext(fp),
    }
}

/// The caller gives `ext` the entry `b` by a function of slean's own, which it makes next: what a command leaves behind with it is in the
/// entry, and in the extension's description, where that's one of the program's `own`. (The one that it was registered with has a
/// reference in it.)
pub(crate) fn look_at_entry(ext: &EnvExtension<Obj>, own: Option<&Obj>, b: &Obj) {
    if !slean_record::recording_enabled() {
        return;
    }
    look(ext, b, || None);
    if let Some(descr) = own {
        look(ext, descr, || None);
    }
    ENTRY_WRITE.set(Some((ext_key(ext), false)));
}

/// Records a write of `ext`'s state by an operation whose effect depends only on the state before
/// it and on `op` (a scope pushed or popped, a namespace's scoped entries activated): versioned
/// as the entry `op`, like an added entry, instead of by the state's difference (a push shifts
/// the scope stack, so a positional diff walks every scope's state). It's made by [`modify_local`], which records nothing.
pub(crate) fn record_op_write(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    own: Option<&Obj>,
    op: impl FnOnce() -> Obj,
) {
    if !slean_record::recording_enabled() {
        return;
    }
    ENTRY_WRITE.set(None);
    let (fp, op) = (ext_key(ext), op());
    look(ext, &op, || None);
    match own {
        None => keyed::write_entry(fp, &op),
        Some(descr) => {
            look(ext, descr, || None);
            record_state_write(fp, ext, env);
        }
    }
}

/// `EnvExtension.getState` (`getStateUnsafe`, its `@[implemented_by]`): records the read.
pub fn get_state_unsafe(
    inst: &Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> Obj {
    record_state_read(ext, &env, (async_mode, &async_decl), false);
    get_state_port(ext, &env, async_mode, &async_decl, gen_recorded)
        .unwrap_or_else(|| state_panic(inst, ext, &env, gen_recorded))
}

/// `getStateUnsafe`'s panics, `inst`'s default after the message: a read that
/// `Environment.isRecordingDeps` forbids (`panicUnrecordedRead`), else an index past the extension
/// states (`getStateImpl`'s `invalidExtMsg`).
pub(crate) fn state_panic(
    inst: &Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    gen_recorded: bool,
) -> Obj {
    if unrecorded_read(ext, env, gen_recorded) {
        return panic_unrecorded_read(inst, ext);
    }
    get_state_impl_panic(inst)
}

/// `getStateImpl`'s panic on an index past the extension states (`invalidExtMsg`), `inst`'s
/// default after it.
fn get_state_impl_panic(inst: &Inhabited<Obj>) -> Obj {
    lean_types::externs::init::prelude::panic_core(
        inst,
        lean_obj::LString::new(
            "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.getStateImpl \
             Lean.Environment:1634:4: invalid environment extension has been accessed",
        ),
    )
}

/// `arr[i]!` past the end (`lean_array_get_panic`): its message, then `#[]` (the default of the
/// arrays it is used on here).
fn array_get_panic() -> LArray<Obj> {
    lean_types::externs::init::prelude::panic_core(
        &Inhabited::mk(LArray::<Obj>::from_vec(Vec::new())),
        lean_obj::LString::new("Error: index out of bounds"),
    )
}

/// `instInhabitedPersistentEnvExtensionState`: no imported entries, the default state.
fn default_persistent_state(inst: &Inhabited<Obj>) -> Inhabited<Obj> {
    Inhabited::mk(
        PersistentEnvExtensionState::<Obj, Obj>::mk(
            LArray::from_vec(Vec::new()),
            inst.default().clone(),
        )
        .into_obj(),
    )
}

/// `env.isRecordingDeps && (if ext.isGenTracked then !genRecorded else !ext.logWrites)`.
fn unrecorded_read(ext: &EnvExtension<Obj>, env: &LeanEnvironment, gen_recorded: bool) -> bool {
    let _ = (ext, env, gen_recorded);

    {
        let tracked = ext.gen_idx_q().get().is_some();
        env.is_recording_deps()
            && (if tracked {
                !gen_recorded
            } else {
                !ext.log_writes()
            })
    }
}

/// `EnvExtension.getState` on a borrowed environment, the default built only on the original's
/// panic paths.
pub(crate) fn env_state_ref(
    default: impl FnOnce() -> Obj,
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> Obj {
    record_state_read(ext, env, (async_mode, async_decl), false);
    get_state_port(ext, env, async_mode, async_decl, gen_recorded)
        .unwrap_or_else(|| state_panic(&Inhabited::mk(default()), ext, env, gen_recorded))
}
/// `getStateUnsafe`'s state, `None` where it panics.
pub(crate) fn get_state_port(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> Option<Obj> {
    if unrecorded_read(ext, env, gen_recorded) {
        slean_base::step::spoils("a state that isn't to be read");
        return None;
    }
    let state = state_in(ext, env, async_mode, async_decl);
    super::asked::state(env, ext, async_mode, async_decl, state.as_ref());
    state
}

/// Whether a state of that mode is the environment's own, whichever declaration it's asked for.
pub(crate) fn is_local(mode: &AsyncMode) -> bool {
    matches!(mode.view(), AsyncModeView::Local | AsyncModeView::MainOnly)
}

/// [`get_state_port`], which tells a step of it.
fn state_in(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
) -> Option<Obj> {
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    let local = env.base().private().extensions();
    // (spec 011 FR30: an extension without a state is Lean's panic, whoever registered it when: an environment that slean
    // goes on with has the states of all, [`states_since`])
    let at = |exts: &LArray<Obj>| exts.get(idx).cloned();
    let branch = match async_mode.view() {
        AsyncModeView::Sync => return at(env.checked().get().extensions()),
        AsyncModeView::Async { branch } => branch,
        _ => return at(local),
    };
    // `asyncDecl` anonymous: Lean's `panic!` there is discarded by its compiler (its `Unit` result
    // is unused), so the lookups below run on the anonymous name
    if base_get(env).constants_unrecorded().contains(async_decl) {
        return at(local);
    }
    // The states that `c` left on the branch that it was made on; `own`: a constant that `env`'s own branch has.
    fn left<'c>(ext: &EnvExtension<Obj>, c: &'c AsyncConst, own: bool) -> Option<&'c LArray<Obj>> {
        let exts = c.exts_q().get()?;
        let ext_and_of = || (ext_key(ext), keyed::name_fp(c.const_info().name()));
        slean_record::record_branch(own, ext_and_of);
        Some(exts.get())
    }
    let ac = async_consts(env);
    if let Some(c) = async_consts_find(ac, async_decl) {
        match branch {
            AsyncBranch::AsyncEnv => return at(left(ext, c, true).unwrap_or(local)),
            AsyncBranch::MainEnv => {
                if !c.is_realized() {
                    return at(local);
                }
                if let Some(exts) = left(ext, c, true) {
                    return at(exts);
                }
            }
        }
    }
    match find_rec_and_parent(ac, async_decl) {
        Some((c, parent)) => {
            // `parentExts?`: the parent's, or the local state at the top.
            let parent_exts = || match &parent {
                Some(pc) => left(ext, pc, false),
                None => Some(local),
            };
            let exts = match branch {
                AsyncBranch::AsyncEnv => left(ext, &c, false).or_else(parent_exts),
                AsyncBranch::MainEnv => match c.is_realized() {
                    true => left(ext, &c, false),
                    false => parent_exts(),
                },
            };
            if let Some(exts) = exts {
                return at(exts);
            }
        }
        None => {
            let all = NameMapOf::<AsyncConst>::cast_ref(env.all_realizations().get());
            if let Some(exts) = all
                .get(quick_cmp, async_decl)
                .and_then(|c| left(ext, c, false))
            {
                return at(exts);
            }
        }
    }
    at(local)
}

/// `modifyStateCore` (Lean/Environment.lean:1652), behind every write of an extension's state: records the write, bumps the generation, and then goes by the mode. `local`, and `mainOnly` outside of
/// asynchronous contexts, change the environment's own state ([`modify_local`]); `sync` and `async` go through `modifyCheckedAsync`'s task. A mode that panics gives the environment back as it was.
pub fn modify_state_core(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    record_write(&ext, &env, &f);
    let Some(before) = journal::Before::of(&env) else {
        return write_state(ext, env, f, async_mode, async_decl, bump_gen);
    };
    let write = journal::Write::of(&ext, &f, async_mode, &async_decl, bump_gen);
    let now = write_state(ext, env, f, async_mode, async_decl, bump_gen);
    before.wrote(now, write)
}

fn write_state(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    if let Some((line, col, msg)) = mode_panic(&ext, &env, async_mode, &async_decl) {
        // (an index past the generations has its message before)
        let _ = bumped(&ext, env.clone(), bump_gen);
        return write_panic(&env, line, col, &msg);
    }
    if is_local(async_mode) {
        let f = Closure::from_obj(f);
        return modify_local(&ext, env, bump_gen, |s| f.into_apply1(s));
    }
    let env = bumped(&ext, env, bump_gen);
    modify_checked_async(env, msc_lam_0_pap(ext.into_obj(), f).into_obj())
}

/// `{ env with base.private.extensions := ext.modifyStateImpl .. f }`, after the generation bump: each field is updated in place (spec 016), so that `f` updates a state nothing else holds in place.
pub(crate) fn modify_local(
    ext: &EnvExtension<Obj>,
    env: LeanEnvironment,
    bump_gen: bool,
    f: impl FnOnce(Obj) -> Obj,
) -> LeanEnvironment {
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    bumped(ext, env, bump_gen).update_base(|base| {
        base.update_private(|k| k.update_extensions(|exts| modify_state_impl_port(ext, exts, f)))
    })
}

/// `env` with the generation of `ext` bumped, if it has one and `bump_gen` says so. An index past the generations panics, and the write goes on.
fn bumped(ext: &EnvExtension<Obj>, env: LeanEnvironment, bump_gen: bool) -> LeanEnvironment {
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    let Some(g) = ext.gen_idx_q().get().filter(|_| bump_gen) else {
        return env;
    };
    let g = g.to_small().unwrap_or(usize::MAX);
    if g >= env.base().private().ext_gens().len() {
        return write_panic(&env, 1687, 8, INVALID_EXT_MSG);
    }
    env.update_base(|base| {
        base.update_private(|k| {
            k.update_ext_gens(|mut gens| {
                {
                    let mut gm = gens.make_mut();
                    let v = gm.take(g);
                    gm.set(g, v.add(&Nat::small(1)));
                }
                gens
            })
            .update_tracked_gen(|t| t.add(&Nat::small(1)))
        })
    })
}

/// A panic of `modifyStateCore`'s, which gives `env` back.
fn write_panic(env: &LeanEnvironment, line: u64, col: u64, msg: &str) -> LeanEnvironment {
    let decl = "_private.Lean.Environment.0.Lean.EnvExtension.modifyStateCore";
    crate::data::panic::panic_with_pos(env.clone(), "Lean.Environment", decl, line, col, msg)
}

/// The panic of `modifyStateCore`'s mode, if any (its line, column and message): `mainOnly` in an
/// asynchronous context; `async` without its declaration or outside the asynchronous context;
/// `sync` and `async` in a realization context, for an extension without `replay?`.
fn mode_panic(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
) -> Option<(u64, u64, String)> {
    use lean_types::lean::environment::AsyncContextApi as _;
    match async_mode.view() {
        AsyncModeView::MainOnly => env.async_ctx_q().get().map(|ctx| {
            let descr = async_context_descr(ctx.clone());
            let msg = format!(
                "environment extension is marked as `mainOnly` but used in {}",
                descr.as_str()
            );
            (1693, 13, msg)
        }),
        AsyncModeView::Local => None,
        view => {
            if matches!(view, AsyncModeView::Async { .. }) {
                if matches!(
                    async_decl.view(),
                    lean_types::init::prelude::NameView::Anonymous
                ) {
                    let msg = "called on `async` extension, must set `asyncDecl` in that case";
                    return Some((1700, 15, msg.to_string()));
                }
                if let Some(ctx) = env.async_ctx_q().get() {
                    if !env_ext_async_may_modify(ext, env.clone(), async_decl.clone(), async_mode) {
                        let msg = format!(
                            "`asyncDecl` `{}` is outside current context {}",
                            async_decl,
                            ctx.decl_prefix()
                        );
                        return Some((1704, 17, msg));
                    }
                }
            }
            if ext.replay_q().get().is_none() {
                if let Some(ctx) = env.async_ctx_q().get() {
                    if let Some(n) = ctx.realizing_stack().iter().next() {
                        let msg = format!(
                            "environment extension must set `replay?` field to be used in \
                             realization context '{}'",
                            n
                        );
                        return Some((1708, 15, msg));
                    }
                }
            }
            None
        }
    }
}

/// `modifyStateCore`'s update of a kernel environment (`_lam_0`, given the extension and `f`):
/// `{ env with extensions := ext.modifyStateImpl env.extensions f }`, through
/// `modifyCheckedAsync`'s task map and over the private base.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.EnvExtension.modifyStateCore._redArg._lam_0",
    boxed
)]
pub fn msc_lam_0(ext: &Obj, f: Obj, kenv: Obj) -> Obj {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    let ext = EnvExtension::<Obj>::cast_ref(ext);
    KernelEnvironment::from_obj(kenv)
        .update_extensions(|exts| {
            modify_state_impl_port(ext, exts, |s| Closure::from_obj(f).into_apply1(s))
        })
        .into_obj()
}

fn msc_lam_0_pap(ext: Obj, f: Obj) -> Closure {
    {
        lean_obj::import! {
            pap fn p(ext: Obj, f: Obj) -> Closure =
                "l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg___lam__0___boxed" / 3;
        }
        p(ext, f)
    }
}

/// `PersistentEnvExtension.addEntry`: records the entry, by content, as the extension's write.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.addEntry", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6 borrowed, x7, x8), red_arg_boxed)]
pub fn add_entry(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    b: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    log: CompatWriteLog,
) -> LeanEnvironment {
    if slean_record::recording_enabled() {
        let fp = ext_key(ext.to_env_extension());
        // Closures by contents: an attribute's entry holds its handler (`macro_rules`, `syntax`).
        let as_registered = look_at_added(&ext, &b, false);
        let efp = as_registered.then(|| keyed::entry_digest(&b)).flatten();
        slean_record::write_ext_entry(fp, efp);
        ENTRY_WRITE.set(Some((fp, efp.is_some())));
    }
    if is_a_program_s(&ext) {
        given_state(&ext);
    }
    // `ext.toEnvExtension.modifyState env fun s => { s with state := ext.addEntryFn s.state b }`
    let add = ext.add_entry_fn().clone();
    let f = By::AddEntry.holding([add, b]);
    let e = EnvExtension::<Obj>::from_obj(ext.to_env_extension().clone().into_obj());
    env_ext_modify_state(e, env, f, async_mode, async_decl, true, log)
}

// ----- Persistent extensions (OLeanEntries, PersistentEnvExtension) -----

/// `OLeanEntries.uniform a`: the same entries at every level.
pub fn olean_entries_uniform(a: Obj) -> OLeanEntries<Obj> {
    OLeanEntries::mk(a.clone(), a.clone(), a)
}
fn imported_entries(state: &Obj, m: &Nat) -> Option<LArray<Obj>> {
    let s = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(state);
    s.imported_entries()
        .get(usize::try_from(m.to_u64()?).ok()?)
        .cloned()
}
/// `PersistentEnvExtension.getModuleEntries ext env m level`: module `m`'s exported entries (or
/// the server's); an invalid extension or module panics as Lean does.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.getModuleEntries", erased = [0, 1, 2], boxed, red_arg(x3, x4 borrowed, x5 borrowed, x6 borrowed, x7), red_arg_boxed, repr(x7 = u8))]
pub fn get_module_entries(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
    level: OLeanLevel,
) -> LArray<Obj> {
    // spec 017 FR59: a pack-held module's entries of an extension read only through here, built
    // when first read.
    crate::env::pack_read::built(asked_module_entries(inst, ext, env, m, level))
}
/// spec 017 FR59: [`get_module_entries`] as imported, for who looks for one entry of them (`pack_read::named_entry`, `first_entry`): those that wait do so still.
pub fn asked_module_entries(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
    level: OLeanLevel,
) -> LArray<Obj> {
    asked_for_table(ext, env, m);
    imported_module_entries(inst, ext, env, m, level)
}
/// spec 017 FR59: [`asked_module_entries`] for a lookup of a name that the module `m` has (`pack_read::module_entry`, `has_name`). Which name it has an answer for or not, no new one changes that: so
/// nothing is noted of the table.
pub fn imported_module_entries(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
    level: OLeanLevel,
) -> LArray<Obj> {
    let state = state_as_imported(inst, ext, env, level);
    asked_for_a_program_s(ext, env, m);
    imported_entries(&state, m).unwrap_or_else(array_get_panic)
}
/// `ext.toEnvExtension.getStateImpl exts`, where `exts` are the extensions of `env` that `level` sees: with the entries of each module.
fn state_as_imported(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    level: OLeanLevel,
) -> Obj {
    let exts = match level {
        OLeanLevel::Exported => env.base().private().extensions(),
        _ => env.server_base_exts(),
    };
    match ext.to_env_extension().idx().cut().of(exts.as_slice()) {
        Some(s) => s.clone(),
        None => get_state_impl_panic(&default_persistent_state(&inst)),
    }
}
/// `(ext.getModuleEntries env i)[0]?` for each `i` below `n`, as [`get_module_entries`] gives them: what the import of an extension with summaries asks of every module, for each of the extensions that a library registers.
pub(crate) fn first_entry_of_each(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    n: usize,
) -> impl Iterator<Item = Option<Obj>> {
    asked_for_tables(ext, env, (0..n).map(|i| Cut::new(Some(i))));
    let state = state_as_imported(inst, ext, env, OLeanLevel::Exported);
    (0..n).map(move |i| {
        let its = imported_entries(&state, &Nat::small(i)).unwrap_or_else(array_get_panic);
        crate::env::pack_read::built(its).get(0).cloned()
    })
}
/// `PersistentEnvExtension.getModuleIREntries ext env m`: the interpreter's, `#[]` past the end.
pub fn get_module_ir_entries(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
) -> LArray<Obj> {
    asked_for_table(ext, env, m);
    let entries = imported_module_ir_entries(inst, ext, env, m);
    // spec 017 FR59: a pack-held module's IR declarations, built when first read.
    crate::env::pack_read::built(entries)
}

/// spec 017 FR59: [`get_module_ir_entries`]'s entries as imported: a pack-held module's deferred
/// marker left as it is, for a lookup of one name (`pack_read::module_entry`).
pub fn imported_module_ir_entries(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
) -> LArray<Obj> {
    let exts = env.base().private().ir_base_exts();
    let idx = ext
        .to_env_extension()
        .idx()
        .to_u64()
        .and_then(|i| usize::try_from(i).ok());
    let state = match idx.and_then(|i| exts.get(i)) {
        Some(s) => s.clone(),
        None => get_state_impl_panic(&default_persistent_state(&inst)),
    };
    asked_for_a_program_s(ext, env, m);
    imported_entries(&state, m).unwrap_or_else(|| LArray::from_vec(Vec::new()))
}
/// spec 015 FR73: every imported module's IR entries of `ext`, by its index, as imported (a
/// pack-held module's a deferred marker). Not recorded as a read: they are looked at only to tell
/// one version of a module from another.
pub fn imported_ir_entries(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
) -> LArray<LArray<Obj>> {
    every_imported_entries(ext, env.base().private().ir_base_exts())
}

/// spec 015 FR101: every imported module's `.olean` entries of `ext`, as [`imported_ir_entries`].
pub fn imported_olean_entries(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
) -> LArray<LArray<Obj>> {
    every_imported_entries(ext, env.base().private().extensions())
}

/// Every imported module's entries of `ext`, whose state is one of `exts`.
fn every_imported_entries(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    exts: &LArray<Obj>,
) -> LArray<LArray<Obj>> {
    let idx = ext.to_env_extension().idx().to_u64();
    let state = idx.and_then(|i| exts.get(usize::try_from(i).ok()?).cloned());
    state.map_or_else(
        || LArray::from_vec(Vec::new()),
        |s| {
            PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s)
                .imported_entries()
                .clone()
        },
    )
}

/// `PersistentEnvExtension.getState ext env asyncMode asyncDecl genRecorded`: the state part of
/// `EnvExtension.getState` (recorded there).
#[lean_obj::lean_export("Lean.PersistentEnvExtension.getState", erased = [0, 1, 2], boxed, red_arg(x3, x4 borrowed, x5, x6 borrowed, x7, x8), red_arg_boxed)]
pub fn persistent_get_state(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> Obj {
    given_state(ext);
    let whole = persistent_whole_state(
        || inst.default().clone(),
        ext,
        &env,
        async_mode,
        &async_decl,
        gen_recorded,
    );
    crate::env::pack_read::build_in_state(whole.as_obj(), false);
    whole.state().clone()
}
/// `PersistentEnvExtension.getState` on a borrowed environment, the `Inhabited` default built only
/// where the original needs it (its panic paths): no allocation and no reference-count traffic
/// on the shared environment on the way to the state.
pub(crate) fn persistent_state_ref(
    default: impl FnOnce() -> Obj,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> Obj {
    persistent_whole_state(default, ext, env, async_mode, async_decl, gen_recorded)
        .state()
        .clone()
}

/// The state that `EnvExtension.getState` gives of the persistent extension `ext`, its imported entries and what it has made of them: what
/// waits there does so still ([`build_in_state`](crate::env::pack_read::build_in_state)).
pub(crate) fn persistent_whole_state(
    default: impl FnOnce() -> Obj,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> PersistentEnvExtensionState<Obj, Obj> {
    let e = EnvExtension::<Obj>::cast_ref(ext.to_env_extension().as_obj());
    record_state_read(e, env, (async_mode, async_decl), false);
    let s = match get_state_port(e, env, async_mode, async_decl, gen_recorded) {
        Some(s) => s,
        None => {
            // The `Inhabited (PersistentEnvExtensionState α σ)` instance `getState` is called with.
            let pinst = Inhabited::mk(
                PersistentEnvExtensionState::<Obj, Obj>::mk(
                    LArray::from_vec(Vec::new()),
                    default(),
                )
                .into_obj(),
            );
            state_panic(&pinst, e, env, gen_recorded)
        }
    };
    PersistentEnvExtensionState::from_obj(s)
}

// ----- Constants -----

/// `Environment.registerConstAdded env n`, called by Lean code: a step by itself (spec 043 FR41).
#[lean_obj::lean_export("Lean.Environment.registerConstAdded")]
pub fn register_const_added_by_itself(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    journal::by_itself(env, "registerConstAdded", |env| {
        register_const_added(env, n)
    })
}

/// `Environment.registerConstAdded env n`: the constant `n` is added now on this branch, unless it
/// already was (`slean_record::const_added` records it).
pub fn register_const_added(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    if slean_record::recording_enabled() {
        slean_record::const_added(keyed::name_fp(&n));
    }
    let _ = &n;

    {
        let gens = NameNatMap::cast_ref(env.const_added_gens());
        if gens.contains(&n) {
            return env;
        }
        let g = env.const_gen().add(&Nat::small(1));
        let gens = gens.clone().insert(n, g.clone());
        env.with_const_added_gens(gens.into_obj()).with_const_gen(g)
    }
}

/// `Environment.find? env n skipRealize`: a read of a local constant's body.
#[lean_obj::lean_export("Lean.Environment.find?", boxed)]
pub fn find_q(env: LeanEnvironment, n: Name, skip_realize: bool) -> LOption<ConstantInfo> {
    record_local(&env, &n, ConstPart::Body, skip_realize);
    LOption::from_option(find_info(&env, &n, skip_realize))
}
/// `env.find? n skipRealize` for Rust callers (slean-meta's constant lookups): the arguments
/// borrowed and no `Option` object, the same read recorded as [`find_q`]'s.
pub fn find(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    record_local(env, n, ConstPart::Body, skip_realize);
    find_info(env, n, skip_realize)
}
/// Which of the constants `names` the type of `env`'s constant `n` is, `Some(None)` where it's none of these; `None`, there's no such constant. As [`find_q`] finds it. (An import asks it of each
/// macro and elaborator that a module declares, before it evaluates that.)
pub(crate) fn type_among(
    env: &LeanEnvironment,
    n: &Name,
    names: &[&Name],
) -> Option<Option<usize>> {
    let info = find(env, n, false)?;
    let is = |name: &&Name| crate::data::vocab::declaration::type_is(&info, name);
    Some(names.iter().position(is))
}
/// Looks for what [`type_among`] looks for, where the files of `env`'s import have `n`: it comes to that sooner then. (Whoever asks for it notes it.)
pub fn looks_for_type_ahead(env: &LeanEnvironment, n: &Name) {
    let imported = base_get(env).constants_unrecorded().imported_obj();
    let _ = slean_rt::containers::const_trie::find_val(imported, n);
}
fn find_info(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    if let Some(c) = map1_find_memo(env, n) {
        return Some(c);
    }
    if let Some(c) = env_async_find_read(env, n, |c| {
        c.const_info().const_info_unrecorded().get().clone()
    }) {
        return Some(c);
    }
    find_found_rest(env, n, skip_realize).map(|f| f.constant_info())
}

/// Whether `env` holds the constant `n` as the object `c`, as far as that can be told at once. A task
/// may have yet to add it: a theorem on a thread of its own, or what its proof declares. [`find`]
/// waits for that, and where the answer only decides what is kept, that would hold up the caller until
/// the proof is done. Here it counts as not there. The read isn't recorded: the caller's records of `c` are.
pub fn holds_now(env: &LeanEnvironment, n: &Name, c: &Obj) -> bool {
    use lean_types::lean::environment::AsyncConstApi as _;
    if let Some(found) = map1_find_memo(env, n) {
        return found.as_obj().ptr_eq(c);
    }
    let same = |a: &AsyncConst| {
        let info = a.const_info().const_info_unrecorded();
        info.try_get().is_some_and(|i| i.as_obj().ptr_eq(c))
    };
    if let Some(same) = env_async_find_read(env, n, same) {
        return same;
    }
    // [`async_consts_find_rec`]
    let mut nested: Option<AsyncConsts> = None;
    while let Some(a) = async_consts_find_prefix(nested.as_ref().unwrap_or(async_consts(env)), n) {
        if a.const_info().name() == n {
            return same(&a);
        }
        if crate::data::data::name_trie::user_names_eq(a.const_info().name(), n) {
            break;
        }
        match a.aconsts_impl().try_get() {
            Some(consts) => nested = Some(async_consts_of_dynamic(consts)),
            None => return false,
        }
    }
    let map2 = base_get(env).constants_unrecorded().local();
    map2.find(n).is_some_and(|i| i.as_obj().ptr_eq(c))
}

/// `Environment.findAsync? env n skipRealize`: a read of a local constant. Its signature and its
/// whole `ConstantInfo` are one `Task.get` away (`toConstantVal`, `toConstantInfo`: whnf's
/// `getUnfoldableConst?` unfolds a definition that way), so it records what callers can read
/// without another recorded call (spec 031 FR88): a theorem's interface (its proof is read through
/// `find?`, which records it), any other constant's body, an absent constant's absence.
#[lean_obj::lean_export("Lean.Environment.findAsync?", boxed)]
pub fn find_async_q(
    env: LeanEnvironment,
    n: Name,
    skip_realize: bool,
) -> LOption<AsyncConstantInfo> {
    let found = find_async(&env, &n, skip_realize);
    record_local(&env, &n, async_read_part(found.as_ref()), skip_realize);
    LOption::from_option(found)
}
/// The part of a constant a `findAsync?` reads (see [`find_async_q`]).
fn async_read_part(found: Option<&AsyncConstantInfo>) -> ConstPart {
    kind_read_part(found.map(|c| c.kind()))
}
/// [`async_read_part`] by the found constant's kind (`None`: nothing found).
fn kind_read_part(kind: Option<ConstantKind>) -> ConstPart {
    match kind {
        None => ConstPart::Kind,
        Some(ConstantKind::Thm) => ConstPart::Interface,
        Some(_) => ConstPart::Body,
    }
}
/// `env.findAsync? n skipRealize` for Rust callers (slean-meta's `getUnfoldableConst?`): the
/// arguments borrowed and no `Option` object, the same read recorded as [`find_async_q`]'s.
pub fn find_async_info(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<AsyncConstantInfo> {
    let found = find_async(env, n, skip_realize);
    record_local(env, n, async_read_part(found.as_ref()), skip_realize);
    found
}
fn find_async(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<AsyncConstantInfo> {
    if let Some(c) = map1_find_memo(env, n) {
        return Some(aci_of(c));
    }
    find_async_core(env, n, skip_realize)
}

/// `Environment.findConstVal? env n skipRealize`: a read of a local constant's interface.
#[lean_obj::lean_export("Lean.Environment.findConstVal?", boxed)]
pub fn find_const_val_q(env: LeanEnvironment, n: Name, skip_realize: bool) -> LOption<ConstantVal> {
    record_local(&env, &n, ConstPart::Interface, skip_realize);
    LOption::from_option(find_const_val(&env, &n, skip_realize))
}
/// `env.findConstVal? n skipRealize` for Rust callers (slean-meta's `getConstVal`, behind
/// `inferType` of every constant): borrowed, no `Option` object, the same read recorded as
/// [`find_const_val_q`]'s.
pub fn find_const_val_info(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<ConstantVal> {
    record_local(env, n, ConstPart::Interface, skip_realize);
    find_const_val(env, n, skip_realize)
}
/// `env.contains n skipRealize` (`(env.findAsync? n skipRealize).isSome`) for Rust callers:
/// borrowed, the same read recorded as [`contains`]'s, and nothing cloned.
pub fn contains_name(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> bool {
    find_async_with(env, n, skip_realize, |c| c.is_some())
}
/// The `ConstantVal` of `env.find? n skipRealize`, for a caller of Lean's `getConstInfo` that reads the level parameters or the type
/// alone: waits for a theorem's proof, as Lean does, since one that ended without a theorem leaves other ones than it stated.
pub fn find_info_val(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantVal> {
    record_local(env, n, ConstPart::Interface, skip_realize);
    let info = find_info(env, n, skip_realize)?;
    Some(crate::data::vocab::declaration::to_constant_val(&info))
}
fn find_const_val(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantVal> {
    if let Some(c) = map1_find_memo(env, n) {
        return Some(crate::data::vocab::declaration::to_constant_val(&c));
    }
    if let Some(c) = env_async_find_read(env, n, |c| c.const_info().sig().get().clone()) {
        return Some(c);
    }
    find_found_rest(env, n, skip_realize).map(|f| f.constant_val())
}

// ----- Lending lookups -----
//
// `find?`, `findAsync?` and `findConstVal?` for Rust callers that read a kind or a field of the
// constant (slean-meta's whnf, `inferType` and unfolding): `f` sees the constant borrowed where
// the lookup found it, so a hit on a memoized constant clones nothing, where the cloning forms
// clone it, the caller reads it, then drops it. Each records the read its cloning form records.
// `f` runs while a per-thread memo is borrowed: a lookup it makes itself through that memo
// bypasses the memo (correct, only slower), so `f` should read, not look up.

/// `ConstantInfo.toConstantVal`, borrowed: every `…Val` begins with its `ConstantVal`.
pub(crate) fn constant_val_ref(c: &ConstantInfo) -> &ConstantVal {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val(),
    }
}

/// `f` as a `Fn` that calls it once (the lookups above take a reader each stage may call; one
/// stage finds the constant, or none does).
struct Once<F>(std::cell::Cell<Option<F>>);
impl<F> Once<F> {
    fn new(f: F) -> Self {
        Once(std::cell::Cell::new(Some(f)))
    }
    fn call<A, R>(&self, a: A) -> R
    where
        F: FnOnce(A) -> R,
    {
        (self
            .0
            .take()
            .expect("a lending lookup calls its reader once"))(a)
    }
}

/// What the first two stages of a constant lookup find: the imported constants' map
/// (`env.constants.map₁`), then the environment's current `AsyncConsts` (the file's constants).
/// `Neither` leaves the answer to the remaining stages, which depend on `skipRealize`.
enum Stage {
    Imported(ConstantInfo),
    Local(AsyncConst),
    Neither,
}

/// `read` of what the first two stages find for `n` (`None` when `read` gives none), memoized by
/// the environment and the name in one probe (spec 017 FR29): the file's own constants took two,
/// the imported map's (which answered nothing) then the file's, and 97% of lean-bench core/simp's
/// lookups are of the file's constants. On a miss, the imported map is still asked through its
/// map-keyed memo (the same object for a whole file, where an environment lasts one declaration),
/// then the file's constants through theirs.
fn stage_read<R>(env: &LeanEnvironment, n: &Name, read: impl Fn(&Stage) -> Option<R>) -> Option<R> {
    id_memoized_read(
        &ENV_STAGE_MEMO,
        env.as_obj(),
        n.obj(),
        || {
            let consts = base_get(env).constants_unrecorded();
            let imported = id_memoized(&MAP1_FIND_MEMO, consts.imported_obj(), n.obj(), || {
                consts.imported_get(n)
            });
            match imported {
                Some(c) => Stage::Imported(c),
                None => match async_consts_find_memo(async_consts(env), n) {
                    Some(c) => Stage::Local(c),
                    None => Stage::Neither,
                },
            }
        },
        read,
    )
}

/// `env.findAsync? n skipRealize` lending the constant (see "Lending lookups"); records the read
/// [`find_async_info`] records, by what it finds. An imported constant is lent as the
/// `AsyncConstantInfo.ofConstantInfo` the cloning form builds.
pub fn find_async_with<R>(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
    f: impl FnOnce(Option<&AsyncConstantInfo>) -> R,
) -> R {
    let f = Once::new(f);
    let call = |c: Option<&AsyncConstantInfo>| {
        record_local(env, n, async_read_part(c), skip_realize);
        f.call(c)
    };
    if let Some(r) = stage_read(env, n, |s| match s {
        Stage::Imported(c) => Some(call(Some(&aci_of(c.clone())))),
        Stage::Local(c) => Some(call(Some(c.const_info()))),
        Stage::Neither => None,
    }) {
        return r;
    }
    match find_found_rest(env, n, skip_realize) {
        Some(Found::Async(c)) => call(Some(c.const_info())),
        Some(Found::AsyncOwned(c)) => call(Some(c.const_info())),
        Some(Found::Kernel(c)) => call(Some(&aci_of(c.clone()))),
        None => call(None),
    }
}

/// A constant [`find_async_either_with`] finds: an imported or kernel constant's
/// `ConstantInfo`, or an asynchronous constant's `AsyncConstantInfo`.
pub enum AsyncOrInfo<'a> {
    Info(&'a ConstantInfo),
    Async(&'a AsyncConstantInfo),
}
impl AsyncOrInfo<'_> {
    /// `AsyncConstantInfo.kind` of the constant (`.ofConstantInfo`'s for an `Info`).
    pub fn kind(&self) -> ConstantKind {
        match self {
            AsyncOrInfo::Info(c) => constant_kind_of(c),
            AsyncOrInfo::Async(c) => c.kind(),
        }
    }
}

/// [`find_async_with`] without the `AsyncConstantInfo.ofConstantInfo` wrapper it builds for an
/// imported or kernel constant (a constant value handle and two finished tasks per lookup): those
/// are lent as their `ConstantInfo`, the others as their `AsyncConstantInfo`. For callers that
/// read the kind and, for a definition, the `ConstantInfo` (slean-meta's `getUnfoldableConst?`,
/// at every delta step). The same lookups and the same recorded read (the part depends only on
/// the kind).
pub fn find_async_either_with<R>(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
    f: impl FnOnce(Option<AsyncOrInfo<'_>>) -> R,
) -> R {
    let f = Once::new(f);
    let call = |c: Option<AsyncOrInfo<'_>>| {
        let part = kind_read_part(c.as_ref().map(AsyncOrInfo::kind));
        record_local(env, n, part, skip_realize);
        f.call(c)
    };
    if let Some(r) = stage_read(env, n, |s| match s {
        Stage::Imported(c) => Some(call(Some(AsyncOrInfo::Info(c)))),
        Stage::Local(c) => Some(call(Some(AsyncOrInfo::Async(c.const_info())))),
        Stage::Neither => None,
    }) {
        return r;
    }
    match find_found_rest(env, n, skip_realize) {
        Some(Found::Async(c)) => call(Some(AsyncOrInfo::Async(c.const_info()))),
        Some(Found::AsyncOwned(c)) => call(Some(AsyncOrInfo::Async(c.const_info()))),
        Some(Found::Kernel(c)) => call(Some(AsyncOrInfo::Info(c))),
        None => call(None),
    }
}
/// Like [`find_info_with`], except that an in-flight local theorem (`AsyncConstantInfo` with
/// `kind == ConstantKind::Thm`) is never forced via `constInfo.get()`: `f` receives `None` for
/// theorems (and `record_local` records `ConstPart::Interface`, matching `findAsync?`). Use this
/// wherever a caller only inspects non-theorem constants (`Ctor`, `Defn`, `Induct`, `Rec`, `Quot`,
/// `Axiom`), so elaborating a later declaration never blocks on an earlier theorem's async proof
/// task (spec 023).
pub fn find_non_thm_with<R>(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
    f: impl FnOnce(Option<&ConstantInfo>) -> R,
) -> R {
    find_async_either_with(env, n, skip_realize, |found| match found {
        None => f(None),
        Some(AsyncOrInfo::Info(ci)) => match ci.view() {
            ConstantInfoView::ThmInfo { .. } => f(None),
            _ => f(Some(ci)),
        },
        Some(AsyncOrInfo::Async(a)) => match a.kind() {
            ConstantKind::Thm => f(None),
            _ => f(Some(a.const_info_unrecorded().get())),
        },
    })
}

/// Like [`find`], returning `None` for theorems without blocking on an in-flight async proof task.
pub fn find_non_thm(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    find_non_thm_with(env, n, skip_realize, |ci| ci.cloned())
}

/// Like [`find`], except that for a local `AsyncConstantInfo` theorem (`ConstantKind::Thm`),
/// returns a `ThmInfo` carrying its already-committed signature (`sig.get()`) and a placeholder
/// value instead of blocking on `constInfo.get()` (its proof body). Safe for every Meta/tactic
/// caller that never unfolds theorem proofs (spec 023).
pub fn find_meta(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    use lean_types::lean::declaration::{ConstantInfoApi as _, TheoremVal, TheoremValApi as _};
    use lean_types::lean::expr::{Expr, ExprApi as _};
    find_async_either_with(env, n, skip_realize, |found| match found {
        None => None,
        Some(AsyncOrInfo::Info(ci)) => Some(ci.clone()),
        Some(AsyncOrInfo::Async(a)) => match a.kind() {
            ConstantKind::Thm => {
                let sig = a.sig().get().clone();
                let all = List::cons(n.clone(), List::nil());
                Some(ConstantInfo::thm_info(TheoremVal::mk(
                    sig,
                    Expr::bvar(Nat::small(0)),
                    all,
                )))
            }
            _ => Some(a.const_info_unrecorded().get().clone()),
        },
    })
}

/// `env.findConstVal? n skipRealize` lending the signature (see "Lending lookups"); records the
/// read [`find_const_val_info`] records.
pub fn find_const_val_with<R>(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
    f: impl FnOnce(Option<&ConstantVal>) -> R,
) -> R {
    record_local(env, n, ConstPart::Interface, skip_realize);
    let f = Once::new(f);
    if let Some(r) = stage_read(env, n, |s| match s {
        Stage::Imported(c) => Some(f.call(Some(constant_val_ref(c)))),
        Stage::Local(c) => Some(f.call(Some(c.const_info().sig().get()))),
        Stage::Neither => None,
    }) {
        return r;
    }
    match find_found_rest(env, n, skip_realize) {
        Some(Found::Async(c)) => f.call(Some(c.const_info().sig().get())),
        Some(Found::AsyncOwned(c)) => f.call(Some(c.const_info().sig().get())),
        Some(Found::Kernel(c)) => f.call(Some(constant_val_ref(c))),
        None => f.call(None),
    }
}

// ----- Kernel.Environment (Lean/Environment.lean, `namespace Kernel`) -----

type NameNatMap = PersistentHashMap<Name, Nat>;

/// `Kernel.Environment.find? env n` (`lean_environment_find`): v4.37's `constants.find?`, which gives the module's own
/// constant where an import has one of that name too (up to v4.36 `constants.find?'`, which gives the import's).
/// Records a read of the constant's body: `collectAxioms` reads the proofs it walks here, and not
/// through `Environment.find?` (spec 043 FR5). The kernel's own lookups are slean-kernel-lean's,
/// which record what each check uses.
#[lean_obj::lean_export("Lean.Kernel.Environment.find?", symbol = "lean_environment_find")]
pub fn kernel_find_q(env: KernelEnvironment, n: Name) -> LOption<ConstantInfo> {
    LOption::from_option(kernel_find(&env, &n, ConstPart::Body))
}
/// `env.find? n` for Rust callers: a read of the constant's `part`, which the caller looks at
/// no further than.
pub fn kernel_find(env: &KernelEnvironment, n: &Name, part: ConstPart) -> Option<ConstantInfo> {
    record_kernel(env, n, part);
    env.constants_unrecorded().find(n)
}
/// `env.constants.find?' n` for Rust callers, as [`kernel_find`]: the import's constant where the module has one of that
/// name too.
pub fn kernel_find_prime(
    env: &KernelEnvironment,
    n: &Name,
    part: ConstPart,
) -> Option<ConstantInfo> {
    record_kernel(env, n, part);
    env.constants_unrecorded().find_prime(n)
}
/// `Kernel.Environment.markQuotInit env` (`lean_environment_mark_quot_init`).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Kernel.Environment.markQuotInit",
    symbol = "lean_environment_mark_quot_init"
)]
pub fn kernel_mark_quot_init(env: KernelEnvironment) -> KernelEnvironment {
    env.with_quot_init(true)
}
/// `Kernel.Environment.isQuotInit env` (`lean_environment_quot_init`).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Kernel.Environment.isQuotInit",
    symbol = "lean_environment_quot_init",
    boxed
)]
pub fn kernel_is_quot_init(env: KernelEnvironment) -> bool {
    env.quot_init()
}
/// `Kernel.Environment.add env cinfo` (`lean_environment_add`).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Kernel.Environment.add",
    symbol = "lean_environment_add"
)]
pub fn kernel_add(env: KernelEnvironment, cinfo: ConstantInfo) -> KernelEnvironment {
    slean_kernel_lean::environment::add_constant(env, cinfo, None)
}
/// [`kernel_add`] of the constant `n` that `from` has: it gets in as it did there (spec 014 FR98).
fn kernel_add_from(
    env: KernelEnvironment,
    from: &KernelEnvironment,
    n: &Name,
    cinfo: ConstantInfo,
) -> KernelEnvironment {
    slean_kernel_lean::environment::add_constant(env, cinfo, Some((from, n)))
}
/// `Kernel.Diagnostics.isEnabled d` (`lean_kernel_diag_is_enabled`).
#[lean_obj::lean_export(
    "Lean.Kernel.Environment.Diagnostics.isEnabled",
    symbol = "lean_kernel_diag_is_enabled",
    boxed
)]
pub fn diag_is_enabled(d: Diagnostics) -> bool {
    d.enabled()
}
/// `Kernel.Environment.enableDiag env flag`.
pub fn enable_diag(env: KernelEnvironment, flag: bool) -> KernelEnvironment {
    let d = env.diagnostics().clone().with_enabled(flag);
    env.with_diagnostics(d)
}
/// `Kernel.Environment.resetDiag env`: the unfold counters emptied.
#[lean_obj::lean_export("Lean.Kernel.Environment.resetDiag")]
pub fn reset_diag(env: KernelEnvironment) -> KernelEnvironment {
    let d = env
        .diagnostics()
        .clone()
        .with_unfold_counter(NameNatMap::empty().into_obj());
    env.with_diagnostics(d)
}
/// `Kernel.Diagnostics.recordUnfold d declName` (`lean_kernel_record_unfold`).
#[lean_obj::lean_export(
    "Lean.Kernel.Environment.Diagnostics.recordUnfold",
    symbol = "lean_kernel_record_unfold"
)]
pub fn record_unfold(d: Diagnostics, n: Name) -> Diagnostics {
    if !d.enabled() {
        return d;
    }
    let m = NameNatMap::cast_ref(d.unfold_counter());
    let c = match m.find(&n) {
        Some(c) => c.add(&Nat::small(1)),
        None => Nat::small(1),
    };
    let m = m.clone().insert(n, c);
    d.with_unfold_counter(m.into_obj())
}
/// `Kernel.Environment.getDiagnostics env` (`lean_kernel_get_diag`).
#[lean_obj::lean_export(
    "Lean.Kernel.Environment.getDiagnostics",
    symbol = "lean_kernel_get_diag"
)]
pub fn get_diagnostics(env: KernelEnvironment) -> Diagnostics {
    env.diagnostics().clone()
}
/// `Kernel.Environment.setDiagnostics env diag` (`lean_kernel_set_diag`).
#[lean_obj::lean_export(
    "Lean.Kernel.Environment.setDiagnostics",
    symbol = "lean_kernel_set_diag"
)]
pub fn set_diagnostics(env: KernelEnvironment, diag: Diagnostics) -> KernelEnvironment {
    env.with_diagnostics(diag)
}

// ----- Asynchronous constants -----

/// `ConstantKind.ofConstantInfo c`.
pub fn constant_kind_of(c: &ConstantInfo) -> ConstantKind {
    match c.view() {
        ConstantInfoView::DefnInfo { .. } => ConstantKind::Defn,
        ConstantInfoView::ThmInfo { .. } => ConstantKind::Thm,
        ConstantInfoView::AxiomInfo { .. } => ConstantKind::Axiom,
        ConstantInfoView::OpaqueInfo { .. } => ConstantKind::Opaque,
        ConstantInfoView::QuotInfo { .. } => ConstantKind::Quot,
        ConstantInfoView::InductInfo { .. } => ConstantKind::Induct,
        ConstantInfoView::CtorInfo { .. } => ConstantKind::Ctor,
        ConstantInfoView::RecInfo { .. } => ConstantKind::Recursor,
        _ => unreachable!(),
    }
}
/// `AsyncConstantInfo.toConstantVal c`: its signature (blocks until it is there).
#[lean_obj::lean_export("Lean.AsyncConstantInfo.toConstantVal")]
pub fn aci_to_constant_val(c: AsyncConstantInfo) -> ConstantVal {
    c.sig().get().clone()
}
/// `AsyncConstantInfo.toConstantInfo c`: its info (blocks until it is there), all of which its
/// caller has ([`record_info`]).
#[lean_obj::lean_export("Lean.AsyncConstantInfo.toConstantInfo")]
pub fn aci_to_constant_info(c: AsyncConstantInfo) -> ConstantInfo {
    record_info(c.name());
    c.const_info_unrecorded().get().clone()
}
/// spec 043 FR5: records a read of all of the constant `n`, a theorem's proof included, by code that
/// takes its info from its `AsyncConstantInfo`: what gave that may have recorded less of it
/// ([`kind_read_part`], [`get_local_constant_infos`]). No environment is at hand to tell whether it is
/// an import's: it is recorded in the frame whichever it is (no edit of the file changes an
/// imported one).
pub(crate) fn record_info(n: &Name) {
    slean_base::step::spoils("a constant's info out of a task");
    if slean_record::active() {
        slean_record::record_local(keyed::name_fp(n), ConstPart::Body);
    }
}
/// spec 031 FR88, spec 043 FR5: records what compiled code can read of the environment through the
/// value `v` it takes out of a task: every constant through the kernel's environment
/// (`env.checked.get`), all of one through its info (`c.constInfo.get`). The runtime tells of every
/// task's value, whichever code projected the task from its structure: a value of another shape is
/// neither.
fn record_task_value(v: &Obj) {
    if !slean_record::active() {
        return;
    }
    if is_kernel_env(v) {
        slean_record::record_consts(ConstPart::Body);
    } else if let Some(n) = info_name(v) {
        record_info(n);
    }
}
/// Whether the object `v` is a `Kernel.Environment`: it's made as one, and its first field as two maps. (A name has their two fields and
/// their byte, too, and another number. Were any number enough, each object of an environment's shape that begins with a name would be
/// one, and whoever reads its fourth field would have all built that the imports left: 3 s and 1 GB for Lean's `delayed_lift.lean`.)
pub fn is_kernel_env(v: &Obj) -> bool {
    use lean_types::lean::const_map::kinds::ConstMap;
    use lean_types::lean::environment::kinds::KernelEnvironment;
    v.downcast::<KernelEnvironment>().is_some_and(|k| {
        let constants = k.constants_unrecorded().as_obj();
        constants.downcast::<ConstMap>().is_some()
    })
}
/// Whether the object `v` is an `Environment`: its first field has two kernel environments. (Its shape says little: up to
/// v4.35.0 it's that of `RecursorInfo`, too.)
pub fn is_env(v: &Obj) -> bool {
    use lean_types::lean::environment::kinds::LeanEnvironment;
    let base = v.downcast::<LeanEnvironment>().map(|e| e.base().as_obj());
    let base = base.and_then(|base| base.ctor()).map(|c| c.fields());
    base.is_some_and(|base| base.len() == 2 && base.iter().all(is_kernel_env))
}
/// The name of the constant whose `ConstantInfo` the object `v` is, `None` for any other object.
fn info_name(v: &Obj) -> Option<&Name> {
    use lean_types::lean::declaration::{ConstantValApi as _, kinds};
    // Its field, the kind's value, which begins with its `ConstantVal`.
    let info = v.downcast::<kinds::ConstantInfo>()?.as_obj().ctor()?;
    let val = info.fields().first()?;
    let sig = val.ctor()?.fields().first()?;
    let name = sig.downcast::<kinds::ConstantVal>()?.name();
    is_name(name.as_obj()).then_some(name)
}
/// Whether the object `o` is a `Name`: every one of its components is one's.
pub(crate) fn is_name(mut o: &Obj) -> bool {
    use lean_types::init::prelude::kinds::Name;
    while o.unbox() != Some(0) {
        let Some(c) = o.downcast::<Name>().and_then(|n| n.as_obj().ctor()) else {
            return false;
        };
        let [pre, part, ..] = c.fields() else {
            return false;
        };
        // `str`, or `num` (a `Nat`: a scalar or a big number)
        let is_part = if c.tag() == 1 {
            part.is_string()
        } else {
            part.is_scalar() || part.tag() == Some(slean_rt::lean::LeanMPZ as u8)
        };
        if !is_part {
            return false;
        }
        o = pre;
    }
    true
}
/// Has the runtime tell [`record_task_value`] what compiled code takes out of tasks: before a
/// process records its first read.
pub fn record_task_reads() {
    lean_obj::containers::on_compiled_task_read(record_task_value);
}
fn aci_of(c: ConstantInfo) -> AsyncConstantInfo {
    let kind = constant_kind_of(&c);
    AsyncConstantInfo::mk(
        crate::data::vocab::declaration::ci_name(&c),
        kind,
        Task::pure(crate::data::vocab::declaration::to_constant_val(&c)),
        Task::pure(c),
    )
}
/// `AsyncConstantInfo.ofConstantInfo c`: finished tasks.
pub fn aci_of_constant_info(c: ConstantInfo) -> AsyncConstantInfo {
    aci_of(c)
}
/// `AsyncConstantInfo.isUnsafe c`: theorems never are (without waiting for their proofs).
#[lean_obj::lean_export("Lean.AsyncConstantInfo.isUnsafe", boxed)]
pub fn aci_is_unsafe(c: AsyncConstantInfo) -> bool {
    match c.kind() {
        ConstantKind::Thm => false,
        _ => crate::data::vocab::declaration::is_unsafe(c.const_info_unrecorded().get()),
    }
}
type NameMapOf<V> = TreeMap<Name, V>;
pub(crate) fn private_to_user_name(n: &Name) -> Name {
    crate::core::private_name::private_to_user_name(n.clone())
}
/// `AsyncConsts.find? aconsts declName`, borrowed from the map (the environment's objects are
/// shared between threads, so every reference count change is an atomic operation).
pub fn async_consts_find<'a>(ac: &'a AsyncConsts, n: &Name) -> Option<&'a AsyncConst> {
    // `aconsts.map.find? declName`, through lean-containers' Name-keyed lookup (the key's hash
    // read once): the hottest NameMap lookup of an elaboration (every `find?` of a constant of
    // the current file).
    slean_rt::containers::tree_map::get_entry_name(ac.map(), n)
        .map(|(_, v)| AsyncConst::cast_ref(v))
}

pub(crate) use slean_rt::containers::id_memo::{IdMemo, id_memoized, id_memoized_read};

thread_local! {
    static ASYNC_FIND_MEMO: std::cell::RefCell<IdMemo<Option<AsyncConst>>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
    static MAP1_FIND_MEMO: std::cell::RefCell<IdMemo<Option<ConstantInfo>>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
    // The same two lookups keyed by the environment object.
    static ENV_ASYNC_FIND_MEMO: std::cell::RefCell<IdMemo<Option<AsyncConst>>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
    static ENV_MAP1_FIND_MEMO: std::cell::RefCell<IdMemo<Option<ConstantInfo>>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
    // `find_smart_unfolding_with`: keyed by the environment and the unfolded constant's name.
    static SUNFOLD_FIND_MEMO: std::cell::RefCell<IdMemo<Option<ConstantInfo>>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
    // `stage_read`: the first two stages of the lending lookups, keyed by the environment.
    static ENV_STAGE_MEMO: std::cell::RefCell<IdMemo<Stage>> =
        const { std::cell::RefCell::new(IdMemo::new()) };
}

/// `AsyncConsts.find? aconsts declName` through the per-thread [`IdMemo`]. An elaboration looks
/// up the same few constants of the file over and over (lean-bench core/simp spent about 15% of
/// its instructions walking this tree), each lookup O(log n) name comparisons where a hit is two
/// pointer comparisons. A new map version (a constant added) starts its way over.
fn async_consts_find_memo(ac: &AsyncConsts, n: &Name) -> Option<AsyncConst> {
    id_memoized(&ASYNC_FIND_MEMO, ac.map(), n.obj(), || {
        async_consts_find(ac, n).cloned()
    })
}

/// [`async_consts_find_memo`] on the environment's current `AsyncConsts` (private or public by
/// `isExporting`), first through a memo keyed by the environment object itself: a hit skips the
/// accessor chain to the map (about half of a map-keyed hit's instructions). Both levels memoize
/// lookups that allocate nothing, so a hit changes no allocation (and no heartbeat count).
fn env_async_consts_find_memo(env: &LeanEnvironment, n: &Name) -> Option<AsyncConst> {
    id_memoized(&ENV_ASYNC_FIND_MEMO, env.as_obj(), n.obj(), || {
        async_consts_find_memo(async_consts(env), n)
    })
}

/// `read` of the constant the direct `AsyncConsts.find? n` finds on the environment's current
/// map (`None` when it finds none), read where [`env_async_consts_find_memo`]'s memo holds it:
/// a hit clones only what `read` returns, where reading a returned `AsyncConst` cloned it, then
/// the value read, then dropped it (find?, findConstVal? and findAsync? of the file's own
/// constants: 6.7% of lean-bench core/simp's instructions, Dec 12).
fn env_async_find_read<R>(
    env: &LeanEnvironment,
    n: &Name,
    read: impl Fn(&AsyncConst) -> R,
) -> Option<R> {
    id_memoized_read(
        &ENV_ASYNC_FIND_MEMO,
        env.as_obj(),
        n.obj(),
        || async_consts_find_memo(async_consts(env), n),
        |c| c.as_ref().map(&read),
    )
}

/// `env.constants.map₁.get? n` (the imported constants' hash map, which every lookup tries
/// first) through the per-thread [`IdMemo`]s: keyed by the environment object (a hit skips the
/// accessor chain `env.base.private.constants.map₁`), then by the map, the same object for a whole
/// file. Neither lookup allocates.
fn map1_find_memo(env: &LeanEnvironment, n: &Name) -> Option<ConstantInfo> {
    id_memoized(&ENV_MAP1_FIND_MEMO, env.as_obj(), n.obj(), || {
        let consts = base_get(env).constants_unrecorded();
        id_memoized(&MAP1_FIND_MEMO, consts.imported_obj(), n.obj(), || {
            consts.imported_get(n)
        })
    })
}
/// `AsyncConsts.findPrefix? aconsts declName`: the constant whose user name is the longest
/// prefix of `declName`'s.
fn async_consts_find_prefix(ac: &AsyncConsts, n: &Name) -> Option<AsyncConst> {
    crate::data::data::name_trie::find_longest_prefix_user_q(ac.normalized_trie(), n)
        .get()
        .map(|o| AsyncConst::cast_ref(o).clone())
}
/// `AsyncConsts.findRec? aconsts declName`: through the nested constants of the longest prefix.
fn async_consts_find_rec(ac: &AsyncConsts, n: &Name) -> Option<AsyncConst> {
    let c = async_consts_find_prefix(ac, n)?;
    if c.const_info().name() == n {
        return Some(c);
    }
    if crate::data::data::name_trie::user_names_eq(c.const_info().name(), n) {
        return None;
    }
    let nested = aconsts_get(&c);
    async_consts_find_rec(&nested, n)
}
/// `env.asyncConstsMap.get env`.
fn async_consts(env: &LeanEnvironment) -> &AsyncConsts {
    let m = env.async_consts_map();
    if env.is_exporting() {
        m.public()
    } else {
        m.private()
    }
}
/// A constant `findAsyncCore?` finds: borrowed from the environment's maps where it can be, owned
/// off the nested-branch path.
enum Found<'a> {
    Async(&'a AsyncConst),
    AsyncOwned(AsyncConst),
    Kernel(&'a ConstantInfo),
}
impl Found<'_> {
    fn info(&self) -> AsyncConstantInfo {
        match self {
            Found::Async(c) => c.const_info().clone(),
            Found::AsyncOwned(c) => c.const_info().clone(),
            Found::Kernel(c) => aci_of((*c).clone()),
        }
    }
    fn constant_info(&self) -> ConstantInfo {
        match self {
            Found::Async(c) => c.const_info().const_info_unrecorded().get().clone(),
            Found::AsyncOwned(c) => c.const_info().const_info_unrecorded().get().clone(),
            Found::Kernel(c) => (*c).clone(),
        }
    }
    fn constant_val(&self) -> ConstantVal {
        match self {
            Found::Async(c) => c.const_info().sig().get().clone(),
            Found::AsyncOwned(c) => c.const_info().sig().get().clone(),
            Found::Kernel(c) => crate::data::vocab::declaration::to_constant_val(c),
        }
    }
}
/// `Environment.findAsyncConst? env n skipRealize`.
fn find_async_const<'a>(
    env: &'a LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<Found<'a>> {
    if let Some(c) = env_async_consts_find_memo(env, n) {
        return Some(Found::AsyncOwned(c));
    }
    find_async_const_rest(env, n, skip_realize)
}
/// [`find_async_const`] after the direct `AsyncConsts.find?`: the nested constants, then the
/// realizations.
fn find_async_const_rest<'a>(
    env: &'a LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<Found<'a>> {
    let ac = async_consts(env);
    if let Some(c) = async_consts_find_rec(ac, n) {
        return Some(Found::AsyncOwned(c));
    }
    if !skip_realize && crate::env::resolve_name::is_reserved_name(env, n) {
        let all = NameMapOf::<AsyncConst>::cast_ref(env.all_realizations().get());
        if let Some(c) = all.get(quick_cmp, n) {
            return Some(Found::Async(c));
        }
    }
    None
}
/// `Environment.findAsyncCore? env n skipRealize`: after the imported constants.
fn find_found<'a>(env: &'a LeanEnvironment, n: &Name, skip_realize: bool) -> Option<Found<'a>> {
    if let Some(c) = find_async_const(env, n, skip_realize) {
        return Some(c);
    }
    find_kernel_map2(env, n)
}
/// [`find_found`] after the direct `AsyncConsts.find?` (which the callers read through
/// [`env_async_find_read`]).
fn find_found_rest<'a>(
    env: &'a LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<Found<'a>> {
    if let Some(c) = find_async_const_rest(env, n, skip_realize) {
        return Some(c);
    }
    find_kernel_map2(env, n)
}
fn find_kernel_map2<'a>(env: &'a LeanEnvironment, n: &Name) -> Option<Found<'a>> {
    let map2 = base_get(env).constants_unrecorded().local();
    map2.find(n).map(Found::Kernel)
}
fn find_async_core(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
) -> Option<AsyncConstantInfo> {
    if let Some(c) = env_async_find_read(env, n, |c| c.const_info().clone()) {
        return Some(c);
    }
    find_found_rest(env, n, skip_realize).map(|f| f.info())
}

// ----- The declaration change log (>= v4.36) -----

use lean_types::lean::environment::{DeclChangeLog, DeclChangeLogApi};

/// `DeclChangeLog.push log declName`.
pub fn decl_change_log_push(log: DeclChangeLog, n: Name) -> DeclChangeLog {
    let size = log.size().add(&Nat::small(1));
    DeclChangeLog::mk(size, List::cons(n, log.entries().clone()))
}
fn all_since(log: &DeclChangeLog, from_pos: &Nat, p: impl Fn(&Name) -> bool) -> bool {
    let k = log.size().sub(from_pos).to_u64().unwrap_or(u64::MAX);
    log.entries().iter().take(k as usize).all(p)
}

// ----- Environment accessors -----

pub fn header_ref(env: &LeanEnvironment) -> &EnvironmentHeader {
    env.base().private().header()
}
/// `Environment.trackedGen env`.
pub fn tracked_gen(env: &LeanEnvironment) -> Nat {
    let _ = env;

    env.base().private().tracked_gen().clone()
}
/// `Environment.header env`.
#[lean_obj::lean_export("Lean.Environment.header", boxed)]
pub fn header(env: &LeanEnvironment) -> EnvironmentHeader {
    header_ref(env).clone()
}
/// `Environment.imports env`.
pub fn imports(env: &LeanEnvironment) -> LArray<Import> {
    header_ref(env).imports().clone()
}
/// `Environment.allImportedModuleNames env`.
#[lean_obj::lean_export("Lean.Environment.allImportedModuleNames", boxed)]
pub fn all_imported_module_names(env: &LeanEnvironment) -> LArray<Name> {
    module_names(env).clone()
}

/// [`all_imported_module_names`], borrowed: all files with one header have the same array, and counting who holds it is what their threads would wait for.
pub fn module_names(env: &LeanEnvironment) -> &LArray<Name> {
    header_ref(env).module_names()
}

/// `Environment.toKernelEnv env` (`lean_elab_environment_to_kernel_env`): `checked.get`, for
/// compiled code: a read of every constant, whole, since the code's own lookups in it are not
/// recorded (spec 043 FR5). A Rust caller reads `env.checked().get()` and records what it looks at
/// ([`kernel_find`], [`constants_up_to`]).
#[lean_obj::lean_export(
    "Lean.Environment.toKernelEnv",
    symbol = "lean_elab_environment_to_kernel_env"
)]
pub fn to_kernel_env(env: LeanEnvironment) -> KernelEnvironment {
    slean_record::record_consts(ConstPart::Body);
    crate::env::raw_fields::given_a_tree(env.checked().get().constants_unrecorded().imported_obj());
    env.checked().get().clone()
}
/// `Environment.setExporting env isExporting`: ignored outside the module system.
#[lean_obj::lean_export("Lean.Environment.setExporting", boxed)]
pub fn set_exporting(env: LeanEnvironment, is_exporting: bool) -> LeanEnvironment {
    if !header_ref(&env).is_module() || env.is_exporting() == is_exporting {
        env
    } else {
        env.with_is_exporting(is_exporting)
    }
}
/// `Environment.constAddedGen env n`: 0 for constants not added on this branch.
#[lean_obj::lean_export("Lean.Environment.constAddedGen", boxed, reads = unseen)]
pub fn const_added_gen(env: &LeanEnvironment, n: &Name) -> Nat {
    let _ = (env, n);

    NameNatMap::cast_ref(env.const_added_gens())
        .find(n)
        .cloned()
        .unwrap_or_else(|| Nat::small(0))
}
/// `Environment.logDeclChange env declName`.
#[lean_obj::lean_export("Lean.Environment.logDeclChange")]
pub fn log_decl_change(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    // (which of the answers that are kept it spoils goes by when the constant came, if there's one: spec 043 FR6)
    if slean_record::active() && !imported(&env, &n) {
        slean_record::record_own(keyed::name_fp(&n), ConstPart::Exists);
    }
    match journal::Before::of(&env) {
        Some(before) => before.logged(decl_changed(env, n.clone()), n),
        None => decl_changed(env, n),
    }
}

fn decl_changed(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    let _ = &n;

    {
        if const_added_gen(&env, &n) <= *env.recording_const_gen() {
            let log = decl_change_log_push(env.decl_change_log().clone(), n);
            env.with_decl_change_log(log)
        } else {
            env
        }
    }
}
/// `Environment.checkDeclChangeLog env fromPos baseConstGen`.
pub fn check_decl_change_log(env: LeanEnvironment, from_pos: &Nat, base_const_gen: Nat) -> bool {
    let _ = (&env, from_pos, &base_const_gen);

    {
        let log = env.decl_change_log();
        from_pos <= log.size()
            && all_since(log, from_pos, |d| const_added_gen(&env, d) > base_const_gen)
    }
}
/// `Environment.markRecordingStart env`.
#[lean_obj::lean_export("Lean.Environment.markRecordingStart")]
pub fn mark_recording_start(env: LeanEnvironment) -> LeanEnvironment {
    let since = env.const_gen().clone();
    asked_since(env, since)
}
/// `env` with the last recording computation begun at `since` (`recordingConstGen`), unless one began later. (Whether one did goes by the commands before: a journal has the
/// question in either case.)
fn asked_since(env: LeanEnvironment, since: Nat) -> LeanEnvironment {
    let before = journal::Before::of(&env);
    let now = match since <= *env.recording_const_gen() {
        true => env,
        false => env.with_recording_const_gen(since.clone()),
    };
    match before {
        Some(before) => before.asked(now, &since),
        None => now,
    }
}
/// `Environment.raiseRecordingConstGen env gen`.
#[lean_obj::lean_export("Lean.Environment.raiseRecordingConstGen")]
pub fn raise_recording_const_gen(env: LeanEnvironment, r#gen: Nat) -> LeanEnvironment {
    asked_since(env, r#gen)
}
/// `Environment.setRecordingDeps env recording`.
#[lean_obj::lean_export("Lean.Environment.setRecordingDeps", boxed)]
pub fn set_recording_deps(env: LeanEnvironment, recording: bool) -> LeanEnvironment {
    let _ = recording;

    {
        if env.is_recording_deps() == recording {
            env
        } else {
            env.with_is_recording_deps(recording)
        }
    }
}
/// `Environment.asyncPrefix? env`.
pub fn async_prefix_q(env: LeanEnvironment) -> LOption<Name> {
    LOption::from_option(env.async_ctx_q().get().map(|c| c.decl_prefix().clone()))
}
/// `Environment.isRealizing env`: inside `realizeConst`'s `realize`.
#[lean_obj::lean_export("Lean.Environment.isRealizing", boxed)]
pub fn is_realizing(env: &LeanEnvironment) -> bool {
    env.async_ctx_q()
        .get()
        .is_some_and(|c| c.realizing_stack().iter().next().is_some())
}
/// `Environment.importEnv? env`: the environment just after importing.
#[lean_obj::lean_export("Lean.Environment.importEnv?")]
pub fn import_env_q(env: LeanEnvironment) -> LOption<LeanEnvironment> {
    LOption::from_option(
        env.import_realization_ctx_q()
            .get()
            .map(|c| LeanEnvironment::from_obj(c.env().as_obj().clone())),
    )
}
/// `Environment.unlockAsync env`: `env` without the restrictions of its asynchronous context. For
/// `withoutModifyingEnv` alone, as in Lean: [`crate::env::monad_env::without_modifying_env`], which
/// every port of one calls.
#[lean_obj::lean_export("Lean.Environment.unlockAsync")]
pub fn unlock_async(env: LeanEnvironment) -> LeanEnvironment {
    let before = journal::Before::of(&env).filter(|_| env.async_ctx_q().get().is_some());
    let now = env.with_async_ctx_q(LOption::from_option(None));
    match before {
        Some(before) => before.unlocked(now),
        None => now,
    }
}
/// `Environment.constants env`: the kernel's (blocks on `checked`), for compiled code: a read of
/// every constant, whole (as [`to_kernel_env`]).
#[lean_obj::lean_export("Lean.Environment.constants")]
pub fn all_constants(env: LeanEnvironment) -> ConstMap {
    let all = constants_up_to(&env, ConstPart::Body);
    crate::env::raw_fields::given_a_tree(all.imported_obj());
    all.clone()
}
/// `env.constants` for Rust callers, lent: a read of every constant of the file, each up to its `part`, which
/// the caller looks at no further than. (Who goes through the imports' says so: [`asked::everything`].)
pub fn constants_up_to(env: &LeanEnvironment, part: ConstPart) -> &ConstMap {
    slean_record::record_consts(part);
    env.checked().get().constants_unrecorded()
}

/// spec 015 FR73: the names of `env`'s imported modules that [`module_idx_for`] gives to another of
/// them.
pub fn names_taken(
    env: &LeanEnvironment,
) -> slean_base::sync::Arc<[crate::env::const_trie::Taken]> {
    crate::env::module_data::names_taken_in(made_by_import(env)).unwrap_or_default()
}

/// Notes `taken` as the names that [`names_taken`] gives for `env`, which no import of this process made.
pub fn note_names_taken(env: &LeanEnvironment, taken: Vec<crate::env::const_trie::Taken>) {
    crate::env::module_data::note_taken(made_by_import(env), taken);
}

/// Where the import that made `env` has its `importedExtraConsts`, by which its [`names_taken`] are noted.
fn made_by_import(env: &LeanEnvironment) -> usize {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    env.base().private().imported_extra_consts().as_obj().addr()
}

/// `Environment.hasExposedBody env n`: a body visible in the public scope.
#[lean_obj::lean_export("Lean.Environment.hasExposedBody", boxed)]
pub fn has_exposed_body(env: LeanEnvironment, n: Name) -> bool {
    let env = set_exporting(env, true);
    find_q(env, n, false)
        .get()
        .is_some_and(|c| crate::data::vocab::declaration::has_value(c, false))
}

/// `Environment.getModuleIdxFor?` as an `Option` (`getModuleIdxFor?`'s order: a name that looks like the compiler's
/// among the extra names first).
pub(crate) fn module_idx_for(env: &LeanEnvironment, n: &Name) -> Option<Nat> {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    asked::name(n);
    let k = base_get(env);
    let within = |tree: &Obj| {
        let i = slean_rt::containers::const_trie::find_mod_idx(tree, n);
        (i != 0).then(|| Nat::from_u64(i as u64 - 1))
    };
    let declared = || within(k.constants_unrecorded().imported_obj());
    let made = || within(k.imported_extra_consts().as_obj());
    match slean_rt::containers::const_map::looks_like_codegen_name(n) {
        true => made().or_else(declared),
        false => declared().or_else(made),
    }
}
/// What the answers of [`module_idx_for`] and the names of the imports' modules go by, as long as somebody has `env`: two environments with the
/// same say the same.
pub(crate) fn modules_id(env: &LeanEnvironment) -> [usize; 3] {
    let k = base_get(env);
    let (own, extra) = (k.constants_unrecorded(), k.imported_extra_consts());
    let header = header_ref(env).as_obj();
    [own.imported_obj(), extra.as_obj(), header].map(|o| o.addr())
}
/// `Environment.getModuleIdxFor? env declName`.
#[lean_obj::lean_export("Lean.Environment.getModuleIdxFor?", boxed)]
pub fn get_module_idx_for_q(env: &LeanEnvironment, n: &Name) -> LOption<Nat> {
    LOption::from_option(module_idx_for(env, n))
}
/// `Environment.isImportedConst env declName`.
#[lean_obj::lean_export("Lean.Environment.isImportedConst", boxed)]
pub fn is_imported_const(env: &LeanEnvironment, n: &Name) -> bool {
    module_idx_for(env, n).is_some()
}
pub fn local_realization_ctxs(env: &LeanEnvironment) -> &NameMapOf<RealizationContext> {
    NameMapOf::<RealizationContext>::cast_ref(env.local_realization_ctx_map())
}
/// `Environment.areRealizationsEnabledForConst env c`.
pub fn are_realizations_enabled_for_const(env: &LeanEnvironment, c: &Name) -> bool {
    is_imported_const(env, c) || local_realization_ctx(env, c).is_some()
}
/// The realization context that `env` keeps with its file's constant `c`, if it has one: records the read (spec 043 FR31).
fn local_realization_ctx<'a>(env: &'a LeanEnvironment, c: &Name) -> Option<&'a RealizationContext> {
    if slean_record::active() {
        let for_const = keyed::name_fp(c);
        slean_record::record_with(Read::Realized { for_const }, || {
            slean_record::local(for_const).unwrap_or(0)
        });
    }
    let ctx = local_realization_ctxs(env).get(quick_cmp, c);
    super::asked::realizations(env, c, ctx.map(|ctx| ctx.as_obj()));
    ctx
}
/// `forConst`'s realization context: the imports' for an imported constant, else the one
/// `enableRealizationsForConst` gave it. An environment made of a kernel's (a kernel exception's,
/// `Environment.ofKernelEnv`) has none for its imported constants, where `realizeValue` throws
/// ([`no_import_realizations`]).
pub(crate) fn realization_ctx(env: &LeanEnvironment, c: &Name) -> Option<RealizationContext> {
    if is_imported_const(env, c) {
        env.import_realization_ctx_q().get().cloned()
    } else {
        local_realization_ctx(env, c).cloned()
    }
}
/// What `Environment.realizeValue` throws for an imported constant in an environment without the
/// imports' realization context.
pub(crate) fn no_import_realizations() -> ExtIoError {
    ext_io_user_error("Environment.realizeConst: `realizedImportedConsts` is empty")
}
/// The environment `realizeValue` works in for a constant of context `ctx`: the one it was
/// declared in (its extensions' states then), or the imports', nothing exported
/// (`withoutExporting`).
pub(crate) fn realization_env(env: &LeanEnvironment, ctx: &RealizationContext) -> LeanEnvironment {
    // `RealizationContext` is private: its saved environment is one
    let renv = LeanEnvironment::from_obj(ctx.env().clone().into_obj());
    let renv = with_states_since(renv, env)
        .with_import_realization_ctx_q(env.import_realization_ctx_q().clone());
    set_exporting(renv, false)
}
/// `Environment.contains env n skipRealize`: whether `findAsync?` finds `n` (the read
/// `findAsync?` records, nothing cloned).
#[lean_obj::lean_export("Lean.Environment.contains", boxed)]
pub fn contains(env: LeanEnvironment, n: Name, skip_realize: bool) -> bool {
    find_async_with(&env, &n, skip_realize, |c| c.is_some())
}
/// `Environment.containsOnBranch env n`: known without blocking.
/// Records the existence read: name resolution (`containsDeclOrReserved`) asks it first.
#[lean_obj::lean_export("Lean.Environment.containsOnBranch", boxed)]
pub fn contains_on_branch(env: &LeanEnvironment, n: &Name) -> bool {
    super::asked::constant(env, n);
    if slean_record::active() && !imported(env, n) {
        slean_record::record_own(keyed::name_fp(n), ConstPart::Kind);
    }
    contains_on_branch_unrecorded(env, n)
}
/// The same for whoever asks for himself, and not for the command.
pub fn contains_on_branch_unrecorded(env: &LeanEnvironment, n: &Name) -> bool {
    async_consts_find(async_consts(env), n).is_some()
        || base_get(env).constants_unrecorded().contains(n)
}
/// `env.contains n (skipRealize := true)` where `containsOnBranch env n` answered `false` (the
/// last test of name resolution's `containsDeclOrReserved`): that answer already covers the
/// imported constants (`map₁`) and the current branch's own constants, so of `findAsync?`'s lookups
/// only the nested constants of the longest prefix and `map₂` remain. (In its second stage the map
/// was asked for `map₂`, too; in the first one it leaves it out, and `findAsync?` doesn't.) The same
/// answer and the same recorded read as [`contains`], without its per-name memos: name resolution
/// asks mostly for names that do not exist, and each such miss inserted an entry, evicting (and
/// atomically releasing) one that a later lookup would hit.
pub(crate) fn contains_off_branch(env: &LeanEnvironment, n: &Name) -> bool {
    let nested = async_consts_find_rec(async_consts(env), n);
    let found = match &nested {
        Some(c) => Some(c.const_info().kind()),
        None => match find_kernel_map2(env, n) {
            Some(Found::Kernel(c)) => Some(constant_kind_of(c)),
            _ => None,
        },
    };
    record_local(env, n, kind_read_part(found), true);
    found.is_some()
}
/// `Environment.realizationEnvContains env forConst c`.
#[lean_obj::lean_export("Lean.Environment.realizationEnvContains", boxed)]
pub fn realization_env_contains(env: LeanEnvironment, for_const: &Name, c: Name) -> bool {
    let env = set_exporting(env, false);
    if is_imported_const(&env, for_const) {
        return is_imported_const(&env, &c);
    }
    match local_realization_ctx(&env, for_const) {
        Some(ctx) => {
            let realize_env = LeanEnvironment::from_obj(ctx.env().as_obj().clone());
            contains(set_exporting(realize_env, false), c, true)
        }
        None => false,
    }
}
/// `Environment.mainModule env`.
#[lean_obj::lean_export("Lean.Environment.mainModule", boxed)]
pub fn main_module(env: &LeanEnvironment) -> Name {
    header_ref(env).main_module().clone()
}
/// `Environment.isConstructor env declName`.
#[lean_obj::lean_export("Lean.Environment.isConstructor", boxed)]
pub fn is_constructor(env: LeanEnvironment, n: Name) -> bool {
    find_async_q(env, n, false)
        .get()
        .is_some_and(|c| c.kind() == ConstantKind::Ctor)
}
/// `Environment.isSafeDefinition env declName`.
pub fn is_safe_definition(env: LeanEnvironment, n: Name) -> bool {
    match find_async_q(env, n, false).get() {
        Some(c) if c.kind() == ConstantKind::Defn => match c.const_info_unrecorded().get().view() {
            ConstantInfoView::DefnInfo { val } => val.safety() == DefinitionSafety::Safe,
            _ => false,
        },
        _ => false,
    }
}
/// `Environment.getModuleIdx? env moduleName`.
pub fn get_module_idx_q(env: &LeanEnvironment, m: &Name) -> LOption<Nat> {
    LOption::from_option(header_ref(env).module_name2_idx().get(m).cloned())
}
/// `ConstantVal.instantiateTypeLevelParams c ls`.
pub(crate) fn instantiate_val_type(c: &ConstantVal, ls: &List<Level>) -> Expr {
    crate::meta::level_params::instantiate_borrowed(c.r#type(), c.level_params(), ls)
}
/// `ConstantInfo.instantiateTypeLevelParams c ls`.
#[lean_obj::lean_export(
    "Lean.ConstantInfo.instantiateTypeLevelParams",
    boxed,
    types(x1 = "&lean_types::List<lean_types::lean::level::Level>")
)]
pub fn instantiate_type_level_params(
    c: &ConstantInfo,
    ls: impl std::borrow::Borrow<List<Level>>,
) -> Expr {
    instantiate_val_type(
        &crate::data::vocab::declaration::to_constant_val(c),
        ls.borrow(),
    )
}
/// `ConstantInfo.instantiateValueLevelParams! c ls allowOpaque`: no value panics in `value!`.
#[lean_obj::lean_export(
    "Lean.ConstantInfo.instantiateValueLevelParams!",
    boxed,
    types(x1 = "&lean_types::List<lean_types::lean::level::Level>")
)]
pub fn instantiate_value_level_params_bang(
    c: &ConstantInfo,
    ls: impl std::borrow::Borrow<List<Level>>,
    allow_opaque: bool,
) -> Expr {
    let v = crate::data::vocab::declaration::value_bang(c, allow_opaque);
    let cv = crate::data::vocab::declaration::to_constant_val(c);
    crate::meta::level_params::instantiate_borrowed(&v, cv.level_params(), ls.borrow())
}

// ----- Definition heights -----

/// `defHeightOverrideExt`'s `Inhabited` state (`{}`), built once (spec 002 FR16).
static HEIGHT_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| TreeMap::<Name, Obj>::empty().into_obj());
/// The regular height of a definition, as `getMaxHeight` reads it (`info.get.hints`).
fn defn_height(c: &ConstantInfo) -> Option<u32> {
    match c.view() {
        ConstantInfoView::DefnInfo { val } => match val.hints().view() {
            lean_types::lean::declaration::ReducibilityHintsView::Regular { a0 } => Some(a0),
            _ => None,
        },
        _ => None,
    }
}
/// `env.findAsync? n` read for its kind and, for a definition, its height (recorded as
/// `findAsync?` records).
fn async_defn_height(env: &LeanEnvironment, n: &Name) -> Option<u32> {
    // The height comes from the definition's value (spec 031 FR88).
    record_local(env, n, ConstPart::Body, false);
    if let Some(c) = map1_find_memo(env, n) {
        return defn_height(&c);
    }
    let aci_height = |aci: &AsyncConstantInfo| match aci.kind() {
        ConstantKind::Defn => defn_height(aci.const_info_unrecorded().get()),
        _ => None,
    };
    match find_found(env, n, false)? {
        Found::Async(c) => aci_height(c.const_info()),
        Found::AsyncOwned(c) => aci_height(c.const_info()),
        Found::Kernel(c) => defn_height(c),
    }
}
/// `getMaxHeight env e`: the largest height among the definitions `e` mentions, an override
/// first, through `foldConsts` (each subterm and each constant visited once; the maximum does not
/// depend on the order).
#[lean_obj::lean_export("Lean.getMaxHeight", lends = [0, 1], boxed)]
pub fn max_height(env: &LeanEnvironment, e: &Expr) -> u32 {
    use lean_types::lean::expr::ExprView;
    let ext = crate::lean_globals::lean::environment::DEF_HEIGHT_OVERRIDE_EXT.get();
    let mode = ext.async_mode().clone();
    let overrides = env_state_ref(
        || HEIGHT_DEFAULT.get().clone(),
        ext,
        env,
        &mode,
        &Name::anonymous(),
        false,
    );
    let overrides = TreeMap::<Name, Obj>::cast_ref(&overrides);
    let mut visited: slean_base::hash::table::FxHashSet<usize> = Default::default();
    let mut seen: slean_base::hash::table::FxHashMap<u64, Vec<Name>> = Default::default();
    let mut max = 0u32;
    let mut visit_const = |c: &Name, max: &mut u32| {
        let bucket = seen.entry(c.hash()).or_default();
        if bucket.iter().any(|x| x == c) {
            return;
        }
        bucket.push(c.clone());
        let h = match overrides.get(quick_cmp, c) {
            Some(h) => Some(h.unbox().map_or(0, |v| v as u32)),
            None => async_defn_height(env, c),
        };
        if let Some(h) = h
            && h > *max
        {
            *max = h;
        }
    };
    let mut stack: Vec<&Expr> = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.obj().addr()) {
            continue;
        }
        // Children pushed in reverse so that they are visited in `fold.visit`'s order.
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprView::Mdata { expr, .. } => stack.push(expr),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(r#type);
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg);
                stack.push(r#fn);
            }
            ExprView::Proj {
                type_name,
                r#struct,
                ..
            } => {
                visit_const(type_name, &mut max);
                stack.push(r#struct);
            }
            ExprView::Const { decl_name, .. } => visit_const(decl_name, &mut max),
            _ => {}
        }
    }
    max
}

// ----- AsyncContext and AsyncConsts (the asynchronous constants of an environment branch) -----

/// `AsyncContext.mayContain ctx n`: the declaration prefix is a prefix of the user name of `n`
/// without macro scopes.
pub fn async_context_may_contain(
    ctx: &lean_types::lean::environment::AsyncContext,
    n: &Name,
) -> bool {
    use lean_types::lean::environment::AsyncContextApi;
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(n);
    crate::data::data::name::is_prefix_of(ctx.decl_prefix(), &private_to_user_name(&erased))
}
/// `AsyncContext.descr ctx`.
pub fn async_context_descr(ctx: lean_types::lean::environment::AsyncContext) -> lean_obj::LString {
    let ctx = &ctx;
    use lean_types::lean::environment::AsyncContextApi;
    let s = match ctx.realizing_stack().iter().next() {
        Some(n) => format!("realization context '{}'", n),
        None => format!("async context '{}'", ctx.decl_prefix()),
    };
    lean_obj::LString::new(&s)
}
/// Whether `env`'s branch has a constant called `name`, or one that a user would call so.
pub fn has_one_called(env: &LeanEnvironment, name: &Name) -> bool {
    let trie = async_consts(env).normalized_trie().clone();
    crate::data::data::name_trie::find_q(trie, &private_to_user_name(name))
        .get()
        .is_some()
}

/// `AsyncConsts.add aconsts aconst`: indexed by name and by user name (a duplicate user name is
/// Lean's panic, then `aconsts`).
pub fn async_consts_add(aconsts: AsyncConsts, aconst: AsyncConst) -> AsyncConsts {
    let name = aconst.const_info().name().clone();
    let normalized = private_to_user_name(&name);
    let trie = aconsts.normalized_trie().clone();
    if let Some(prev) = crate::data::data::name_trie::find_q(trie.clone(), &normalized).get() {
        let prev = AsyncConst::cast_ref(prev);
        let msg = format!(
            "PANIC at _private.Lean.Environment.0.Lean.AsyncConsts.add Lean.Environment:503:4: \
             duplicate normalized declaration name {} vs. {}",
            name,
            prev.const_info().name()
        );
        return lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(aconsts),
            lean_obj::LString::new(&msg),
        );
    }
    let size = aconsts.size().add(&Nat::small(1));
    let rev = List::cons(aconst.clone(), aconsts.rev_list().clone());
    let map = NameMapOf::<AsyncConst>::cast_ref(aconsts.map())
        .clone()
        .insert(quick_cmp, name, aconst.clone());
    let trie = crate::data::data::name_trie::insert(trie, &normalized, aconst.into_obj());
    drop(aconsts);
    AsyncConsts::mk(size, rev, map.into_obj(), trie)
}
/// `AsyncConsts.find? aconsts declName`.
pub fn async_consts_find_q(aconsts: &AsyncConsts, n: &Name) -> LOption<AsyncConst> {
    LOption::from_option(async_consts_find(aconsts, n).cloned())
}
/// `findRecAndParent?` as Rust values (no `Option`/pair objects on the way).
fn find_rec_and_parent(
    aconsts: &AsyncConsts,
    n: &Name,
) -> Option<(AsyncConst, Option<AsyncConst>)> {
    let mut parent: Option<AsyncConst> = None;
    let mut cur = aconsts.clone();
    loop {
        let c = async_consts_find_prefix(&cur, n)?;
        if c.const_info().name() == n {
            return Some((c, parent));
        }
        // privacy the only difference: `n` does not exist (the `add` invariant)
        if crate::data::data::name_trie::user_names_eq(c.const_info().name(), n) {
            return None;
        }
        let nested = aconsts_get(&c);
        parent = Some(c);
        cur = nested;
    }
}

/// `Environment.getLocalConstantInfos env skipTheoremSubDecls`: the branch's constants in the order
/// they were added, each nested set after its constant (unless a theorem's under
/// `skipTheoremSubDecls`), each name once. A read of every constant's interface: an unfinished one's
/// value is behind its task, whose readers record it ([`aci_to_constant_info`], and compiled code's
/// `Task.get`, [`record_task_value`]).
#[lean_obj::lean_export("Lean.Environment.getLocalConstantInfos", world, boxed)]
pub fn get_local_constant_infos(
    env: &LeanEnvironment,
    skip_theorem_sub_decls: bool,
) -> LArray<AsyncConstantInfo> {
    fn go(
        aconsts: &AsyncConsts,
        acc: &mut Vec<AsyncConstantInfo>,
        seen: &mut std::collections::HashSet<Name>,
        skip: bool,
    ) {
        let cs: Vec<AsyncConst> = aconsts.rev_list().iter().cloned().collect();
        for c in cs.iter().rev() {
            let n = c.const_info().name().clone();
            if !seen.insert(n) {
                continue;
            }
            acc.push(c.const_info().clone());
            if !(skip && c.const_info().kind() == ConstantKind::Thm) {
                let nested = aconsts_get(c);
                go(&nested, acc, seen, skip);
            }
        }
    }
    slean_record::record_consts(ConstPart::Interface);
    let mut acc = Vec::new();
    let mut seen = std::collections::HashSet::new();
    go(
        async_consts(env),
        &mut acc,
        &mut seen,
        skip_theorem_sub_decls,
    );
    LArray::from_vec(acc)
}
/// `Environment.hasUnsafe env e`: some constant of `e` is unsafe (in the private scope, so that
/// theorems are not seen as axioms).
#[lean_obj::lean_export("Lean.Environment.hasUnsafe", boxed)]
pub fn has_unsafe(env: LeanEnvironment, e: &Expr) -> bool {
    use lean_types::lean::expr::ExprView;
    let env = set_exporting(env, false);
    // The walk borrows the term (a clone on its stack would make each node look shared) and
    // records by address only the shared subterms it visits: a node with one reference has one
    // parent in the term (`is_likely_unshared`), so the walk reaches it once. FxHash (SipHash's
    // `RandomState` was 0.4% of lean-bench core/grind in its rehashing alone).
    let mut seen: slean_base::hash::table::FxHashSet<usize> = Default::default();
    // Each constant's answer by its name object: a constant occurs at many positions, its name
    // shared, and each lookup goes through the environment's maps.
    let mut safe_names: slean_base::hash::table::FxHashSet<usize> = Default::default();
    let mut todo: Vec<&Expr> = vec![e];
    while let Some(x) = todo.pop() {
        if !x.as_obj().is_likely_unshared() && !seen.insert(x.as_obj().addr()) {
            continue;
        }
        match x.view() {
            ExprView::Const { decl_name, .. } => {
                if safe_names.contains(&decl_name.as_obj().addr()) {
                    continue;
                }
                if let Some(ci) = find_async_info(&env, decl_name, false) {
                    if aci_is_unsafe(ci) {
                        return true;
                    }
                }
                safe_names.insert(decl_name.as_obj().addr());
            }
            ExprView::App { r#fn, arg } => {
                todo.push(arg);
                todo.push(r#fn);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body);
                todo.push(binder_type);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body);
                todo.push(value);
                todo.push(r#type);
            }
            ExprView::Mdata { expr, .. } => todo.push(expr),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct),
            _ => {}
        }
    }
    false
}

// ----- EnvExtension's entry points around `modifyStateCore` -----

/// `EnvExtension.modifyState ext env f asyncMode asyncDecl bumpGen log`: the write logged as the
/// extension requires, then `modifyStateCore`.
pub fn env_ext_modify_state(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let _ = &log;
    let env = {
        use lean_types::lean::environment::WriteLogView;
        match log.view() {
            WriteLogView::Decl { decl_name } => {
                if ext.log_writes() {
                    log_decl_change(env, decl_name.clone())
                } else {
                    env
                }
            }
            WriteLogView::Unlogged => env,
            _ => {
                if ext.log_writes() {
                    crate::env::environment::panic_unlogged_write(ext.clone(), &env)
                } else {
                    env
                }
            }
        }
    };
    modify_state_core(ext, env, f, async_mode, async_decl, bump_gen)
}
/// `EnvExtension.setState ext env s asyncMode log`.
#[lean_obj::lean_export("Lean.EnvExtension.setState", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn env_ext_set_state(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    s: Obj,
    async_mode: &AsyncMode,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let f = By::SetAll.holding([s]);
    env_ext_modify_state(ext, env, f, async_mode, Name::anonymous(), true, log)
}
/// `EnvExtension.getGenAt env genIdx`: `env.base.private.extGens[genIdx]!`.
pub fn env_ext_get_gen_at(env: &LeanEnvironment, gen_idx: &Nat) -> Nat {
    let gens = env.base().private().ext_gens();
    crate::data::panic::elem(gens.as_slice(), gen_idx.cut(), || Nat::small(0))
}
/// `EnvExtension.asyncMayModify ext env asyncDecl asyncMode`.
#[lean_obj::lean_export("Lean.EnvExtension.asyncMayModify", erased = [0], boxed, red_arg(x2, x3, x4 borrowed), red_arg_boxed)]
pub fn env_ext_async_may_modify(
    _ext: &EnvExtension<Obj>,
    env: LeanEnvironment,
    async_decl: Name,
    async_mode: &AsyncMode,
) -> bool {
    let (env, async_decl) = (&env, &async_decl);
    use lean_types::lean::environment::{AsyncBranch, AsyncContextApi};
    let Some(ctx) = env.async_ctx_q().get() else {
        return true;
    };
    match async_mode.view() {
        AsyncModeView::Async { branch } => match branch {
            AsyncBranch::MainEnv => {
                async_context_may_contain(ctx, async_decl) && ctx.decl_prefix() != async_decl
            }
            AsyncBranch::AsyncEnv => {
                ctx.decl_prefix() == async_decl
                    || (async_context_may_contain(ctx, async_decl)
                        && find_async_const(env, async_decl, false).is_some_and(|c| match c {
                            Found::Async(c) => c.exts_q().get().is_none(),
                            Found::AsyncOwned(c) => c.exts_q().get().is_none(),
                            Found::Kernel(_) => false,
                        }))
            }
        },
        _ => true,
    }
}
/// `Environment.findAsyncConst? env n skipRealize`.
pub fn find_async_const_q(
    env: LeanEnvironment,
    n: Name,
    skip_realize: bool,
) -> LOption<AsyncConst> {
    LOption::from_option(
        find_async_const(&env, &n, skip_realize).and_then(|c| match c {
            Found::Async(c) => Some(c.clone()),
            Found::AsyncOwned(c) => Some(c),
            Found::Kernel(_) => None,
        }),
    )
}

// ----- Persistent extension state writes, entry lists, height overrides -----

/// `PersistentEnvExtension.modifyState ext env f asyncMode asyncDecl bumpGen log`: `f` on the
/// `state` field of the extension's `PersistentEnvExtensionState`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.modifyState", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6 borrowed, x7, x8, x9), red_arg_boxed)]
pub fn persistent_modify_state(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    given_state(&ext);
    let g = By::ModifyState.holding([f]);
    let e = EnvExtension::<Obj>::cast_ref(ext.to_env_extension().as_obj()).clone();
    env_ext_modify_state(e, env, g, async_mode, async_decl, bump_gen, log)
}
/// `PersistentEnvExtension.setState ext env s log`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.setState", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn persistent_set_state(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    s: Obj,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let g = By::SetState.holding([s]);
    let mode = ext.to_env_extension().async_mode().clone();
    let e = EnvExtension::<Obj>::cast_ref(ext.to_env_extension().as_obj()).clone();
    env_ext_modify_state(e, env, g, &mode, Name::anonymous(), true, log)
}
/// `takeNewEntriesRev newEntries oldEntries` (its `implemented_by`): the entries in front of the
/// physical suffix `oldEntries`, oldest first; without that suffix, the leading
/// `length` difference.
pub fn take_new_entries_rev(new_entries: &List<Obj>, old_entries: &List<Obj>) -> List<Obj> {
    let mut acc: List<Obj> = List::nil();
    let mut l = new_entries.clone();
    loop {
        if l.as_obj().addr() == old_entries.as_obj().addr() {
            return acc;
        }
        let next = match l.view() {
            lean_types::containers::ListView::Nil => {
                let n = new_entries
                    .iter()
                    .count()
                    .saturating_sub(old_entries.iter().count());
                let mut v: Vec<Obj> = new_entries.iter().take(n).cloned().collect();
                v.reverse();
                return List::from_vec(v);
            }
            lean_types::containers::ListView::Cons { head, tail } => {
                acc = List::cons(head.clone(), acc);
                tail.clone()
            }
        };
        l = next;
    }
}
/// `takeNewEntries newEntries oldEntries`: as `takeNewEntriesRev`, in `newEntries`' order.
pub fn take_new_entries(new_entries: List<Obj>, old_entries: &List<Obj>) -> List<Obj> {
    let rev = take_new_entries_rev(&new_entries, old_entries);
    let mut v: Vec<Obj> = rev.iter().cloned().collect();
    v.reverse();
    List::from_vec(v)
}

// ----- Environment branches (`asyncCtx?`) -----

/// `Environment.realizingStack env`: the ongoing realizations, innermost first.
pub fn realizing_stack(env: &LeanEnvironment) -> List<Name> {
    use lean_types::lean::environment::AsyncContextApi;
    match env.async_ctx_q().get() {
        Some(ctx) => ctx.realizing_stack().clone(),
        None => List::nil(),
    }
}
fn with_async_ctx(
    env: LeanEnvironment,
    ctx: Option<lean_types::lean::environment::AsyncContext>,
) -> LeanEnvironment {
    env.with_async_ctx_q(LOption::from_option(ctx))
}
/// `Environment.enterAsync declName env`: an asynchronous branch for `declName`'s user name.
pub fn enter_async(decl_name: &Name, env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{AsyncContext, AsyncContextApi};
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(decl_name);
    let ctx = AsyncContext::mk(private_to_user_name(&erased), realizing_stack(&env));
    with_async_ctx(env, Some(ctx))
}
/// `Environment.enterAsyncRealizing declName env`: a branch realizing `declName`.
pub fn enter_async_realizing(decl_name: Name, env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{AsyncContext, AsyncContextApi};
    let ctx = AsyncContext::mk(
        Name::anonymous(),
        List::cons(decl_name, realizing_stack(&env)),
    );
    with_async_ctx(env, Some(ctx))
}
/// The two (private in Lean) called by a program: a step by itself each (spec 043 FR41).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.enterAsync", boxed)]
pub fn enter_async_by_itself(decl_name: &Name, env: LeanEnvironment) -> LeanEnvironment {
    journal::by_itself(env, "enterAsync", |env| enter_async(decl_name, env))
}
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.enterAsyncRealizing")]
pub fn enter_async_realizing_by_itself(decl_name: Name, env: LeanEnvironment) -> LeanEnvironment {
    journal::by_itself(env, "enterAsyncRealizing", |env| {
        enter_async_realizing(decl_name, env)
    })
}
/// `Environment.mkFallbackConstInfo constName kind`: a `sorry`-typed stand-in (Lean's panic for
/// another kind).
pub fn mk_fallback_const_info(const_name: Name, kind: ConstantKind) -> ConstantInfo {
    use lean_types::lean::declaration::{
        AxiomVal, AxiomValApi, ConstantInfoApi, ConstantVal, ConstantValApi, DefinitionSafety,
        DefinitionVal, DefinitionValApi, ReducibilityHints, ReducibilityHintsApi, TheoremVal,
        TheoremValApi,
    };
    let c = |n: NameLit, lvls: Vec<lean_types::lean::level::Level>| {
        crate::data::vocab::expr::mk_const(crate::data::names::of(n), List::from_vec(lvls))
    };
    let lvl = |n: u64| crate::data::vocab::level::of_nat(&Nat::from_u64(n));
    let app2 = |f: Expr, a: Expr, b: Expr| crate::data::vocab::expr::mk_app2(f, a, b);
    let sort0 = crate::data::vocab::expr::mk_sort(lvl(0));
    let ty = app2(
        c(name!("sorryAx"), vec![lvl(1)]),
        sort0,
        c(name!("Bool.true"), vec![]),
    );
    let val = ConstantVal::mk(const_name.clone(), List::nil(), ty.clone());
    let value = || {
        app2(
            c(name!("sorryAx"), vec![lvl(0)]),
            ty.clone(),
            c(name!("Bool.true"), vec![]),
        )
    };
    match kind {
        ConstantKind::Defn => ConstantInfo::defn_info(DefinitionVal::mk(
            val,
            value(),
            ReducibilityHints::abbrev(),
            DefinitionSafety::Safe,
            List::cons(const_name, List::nil()),
        )),
        ConstantKind::Thm => ConstantInfo::thm_info(TheoremVal::mk(
            val,
            value(),
            List::cons(const_name, List::nil()),
        )),
        ConstantKind::Axiom => ConstantInfo::axiom_info(AxiomVal::mk(val, false)),
        // `panic! s!"unsupported constant kind {repr k}"` (the derived `Repr`: the constructor's full
        // name), then `instInhabitedConstantInfo`'s default
        k => {
            let ctor = match k {
                ConstantKind::Opaque => "opaque",
                ConstantKind::Quot => "quot",
                ConstantKind::Induct => "induct",
                ConstantKind::Ctor => "ctor",
                _ => "recursor",
            };
            let msg = format!(
                "PANIC at _private.Lean.Environment.0.Lean.Environment.mkFallbackConstInfo \
                 Lean.Environment:1176:11: unsupported constant kind Lean.ConstantKind.{ctor}"
            );
            lean_types::externs::init::prelude::panic_core(
                &Inhabited::mk(ConstantInfo::from_obj(
                    crate::lean_globals::lean::declaration::INST_INHABITED_CONSTANT_INFO
                        .get()
                        .clone()
                        .into_obj(),
                )),
                lean_obj::LString::new(&msg),
            )
        }
    }
}

/// Whether `env`'s own branch has `n`, not one that a proof was made on.
pub(crate) fn has_itself(env: &LeanEnvironment, n: &Name) -> bool {
    async_consts_find(async_consts(env), n).is_some()
}

/// [`has_itself`], for a check that's made for `env`'s branch ([`slean_record::for_a_branch`]).
fn constants_of_its_own(env: &LeanEnvironment) -> slean_record::Branch {
    let env = lean_obj::Shared::new(env.clone());
    std::sync::Arc::new(move |n| {
        let n = n.downcast_ref::<Name>();
        n.is_some_and(|n| has_itself(env.get(), n))
    })
}

/// `Environment.addDeclCore env maxHeartbeats maxRecDepth decl cancelTk? doCheck`: the kernel's
/// check (or none), then each new constant registered and added to both constant tables.
#[lean_obj::lean_export("Lean.Environment.addDeclCore", boxed)]
pub fn add_decl_core(
    env: LeanEnvironment,
    max_heartbeats: usize,
    max_rec_depth: usize,
    decl: &lean_types::lean::declaration::Declaration,
    cancel_tk_q: &LOption<lean_types::init::system::cancel_token::CancelToken>,
    do_check: bool,
) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, LeanEnvironment> {
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
    use lean_types::lean::environment::{AsyncContextApi, Exception, ExceptionApi};
    let before = journal::Before::of(&env);
    if let Some(ctx) = env.async_ctx_q().get() {
        let names = crate::data::vocab::declaration::get_top_level_names(decl.clone());
        if let Some(n) = names.iter().find(|n| !async_context_may_contain(ctx, n)) {
            let msg = format!(
                "cannot add declaration {} to environment as it is restricted to the prefix {}",
                n,
                ctx.decl_prefix()
            );
            return Except::error(Exception::other(lean_obj::LString::new(&msg)));
        }
    }
    let r = if do_check {
        let branch = slean_record::active().then(|| constants_of_its_own(&env));
        slean_record::for_a_branch(branch, || {
            lean_types::externs::lean::environment::add_decl_check(
                env,
                max_heartbeats,
                max_rec_depth,
                decl,
                cancel_tk_q,
            )
        })
    } else {
        lean_types::externs::lean::environment::environment_add_decl_without_checking(env, decl)
    };
    let mut env = match r.view() {
        ExceptView::Ok { a0 } => a0.clone(),
        _ => return r,
    };
    crate::reuse::kept::look_at_declaration(decl);
    for n in crate::data::vocab::declaration::get_names(decl.clone()).iter() {
        env = register_const_added(env, n.clone());
        let kenv = env.checked().get();
        let Some(info) = kenv.constants_unrecorded().find(n) else {
            // `unreachable!`, whose default is `pure ()`: the loop goes on
            let (module, decl) = ("Lean.Environment", "Lean.Environment.addDeclCore");
            crate::data::panic::unreachable_at(Obj::boxed(0), module, decl, 885, 47);
            continue;
        };
        env = add_sync_async_const(env, info);
    }
    crate::env::claims::note(&env, decl);
    Except::ok(match before {
        Some(before) => before.declared(env, decl, [max_heartbeats, max_rec_depth], do_check),
        None => env,
    })
}

/// `env.asyncConstsMap.map (·.add { constInfo := .ofConstantInfo info, exts? := none, aconstsImpl
/// := .pure <| .mk (α := AsyncConsts) default })`: a synchronously added constant, at both
/// visibility levels, each map updated in place (spec 016).
fn add_sync_async_const(env: LeanEnvironment, info: ConstantInfo) -> LeanEnvironment {
    use lean_types::lean::environment::{AsyncConstApi as _, VisibilityMapApi as _};
    let dyn_ = lean_types::Prod::<Name, Obj>::new(
        Name::cast_ref(
            crate::lean_globals::lean::environment::INST_TYPE_NAME_ASYNC_CONSTS
                .get()
                .as_obj(),
        )
        .clone(),
        crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS_DEFAULT
            .get()
            .clone()
            .into_obj(),
    )
    .into_obj();
    let aconst = AsyncConst::mk(
        aci_of_constant_info(info),
        LOption::none(),
        Task::pure(dyn_),
        false,
    );
    env.update_async_consts_map(|m| {
        m.update_private(|p| async_consts_add(p, aconst.clone()))
            .update_public(|p| async_consts_add(p, aconst))
    })
}

/// `lakeAdd env cinfo` (private, `@[export lake_environment_add]`; only for the lakefile.lean
/// cache): the constant added to the checked environment, synchronously, and to the async
/// constants.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Environment.lakeAdd",
    symbol = "lake_environment_add"
)]
pub fn lake_add(env: LeanEnvironment, cinfo: ConstantInfo) -> LeanEnvironment {
    journal::by_itself(env, "lakeAdd", |env| {
        let kenv = kernel_add(env.checked().get().clone(), cinfo.clone());
        add_sync_async_const(set_checked_sync(env, kenv), cinfo)
    })
}

/// [`lake_add`] of a constant that the kernel checked in another process, before a pickle was made of it (spec 034): it's as good here
/// (spec 014 FR103).
pub fn add_checked_before(env: LeanEnvironment, cinfo: ConstantInfo) -> LeanEnvironment {
    let kenv = env.checked().get().clone();
    let kenv = slean_kernel_lean::environment::add_checked_before(kenv, cinfo.clone());
    add_sync_async_const(set_checked_sync(env, kenv), cinfo)
}

// ---- Environment extension registration (`registerEnvExtension`, the initial states). ----

type ExtIoError = lean_types::init::system::io_error::Error;

fn env_extensions_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("envExtensionsRef: an IO.Ref")
}

/// The extensions registered by now, by their indices.
pub fn env_extensions() -> LArray<EnvExtension<Obj>> {
    LArray::from_obj(env_extensions_ref().get())
}

fn num_tracked_exts_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::environment::NUM_TRACKED_EXTS_REF
            .get()
            .clone(),
    )
    .expect("numTrackedExtsRef: an IO.Ref")
}

/// The number of generation-tracked extensions registered.
fn num_tracked_exts() -> usize {
    Nat::from_obj(num_tracked_exts_ref().get())
        .to_small()
        .unwrap_or(usize::MAX)
}

fn ext_io_user_error(msg: &str) -> ExtIoError {
    use lean_types::init::system::io_error::ErrorApi;
    ExtIoError::user_error(lean_obj::LString::new(msg))
}

/// Runs an `IO σ` closure (`ext.mkInitial`).
pub(crate) fn run_io_closure(x: &Obj) -> Result<Obj, ExtIoError> {
    lean_obj::closure::decode_est_out(Closure::cast_ref(x).apply1(Obj::boxed(0)))
        .map_err(ExtIoError::from_obj)
}

/// The number of environment extensions registered (the bound session's, spec 044 FR3).
pub fn env_extension_count() -> usize {
    LArray::<Obj>::from_obj(env_extensions_ref().get()).len()
}

/// The environment extensions registered (the bound session's, spec 044 FR3), by index.
pub(crate) fn registered_extensions() -> Vec<EnvExtension<Obj>> {
    LArray::<EnvExtension<Obj>>::from_obj(env_extensions_ref().get())
        .iter()
        .cloned()
        .collect()
}

/// The initial state of the extension `ext` (its `mkInitial`), which every import asks for anew.
fn made_initial_state(ext: &EnvExtension<Obj>) -> Result<Obj, ExtIoError> {
    crate::env::session_base::acting(|| run_io_closure(ext.mk_initial())).0
}

/// `EnvExtension.ensureExtensionsArraySize exts`: the initial states of the extensions registered
/// since `exts` was made, appended.
pub fn env_ext_ensure_extensions_array_size(exts: LArray<Obj>) -> Result<LArray<Obj>, ExtIoError> {
    // `loop exts.size exts`
    let mut i = exts.len();
    let mut exts = exts;
    loop {
        let env_extensions = registered_extensions();
        match env_extensions.get(i) {
            Some(ext) => {
                let s = made_initial_state(ext)?;
                exts = exts.push(s);
                i += 1;
            }
            None => return Ok(exts),
        }
    }
}

/// `EnvExtension.mkInitialExtStates`: every registered extension's initial state.
pub fn env_ext_mk_initial_ext_states() -> Result<LArray<Obj>, ExtIoError> {
    let mut out = Vec::new();
    for ext in registered_extensions() {
        out.push(made_initial_state(&ext)?);
    }
    Ok(LArray::from_vec(out))
}

/// `registerEnvExtension mkInitial replay? asyncMode name trackGen logWrites`: a new extension,
/// only during initialization.
#[lean_obj::lean_export("Lean.registerEnvExtension", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5, x6, void), red_arg_boxed)]
pub fn register_env_extension(
    mk_initial: Obj,
    replay_q: lean_types::Option<Obj>,
    async_mode: lean_types::lean::environment::AsyncMode,
    name: Name,
    track_gen: bool,
    log_writes: bool,
) -> Result<EnvExtension<Obj>, ExtIoError> {
    use lean_types::lean::environment::AsyncModeView;
    if !crate::data::util::importing_flag::initializing() {
        return Err(ext_io_user_error(
            "failed to register environment, extensions can only be registered during initialization",
        ));
    }
    if track_gen
        && !matches!(
            async_mode.view(),
            AsyncModeView::Local | AsyncModeView::MainOnly
        )
    {
        return Err(ext_io_user_error(
            "generation-tracked environment extensions must use `AsyncMode.local` or `.mainOnly`; generations are branch-local (see `PersistentEnvExtensionDescrCore.trackGen`)",
        ));
    }
    // (plain extensions' names are not unique: `decl_name%` of a helper that registers several, such as the
    // compiler's cache extensions)
    let idx = env_extension_count();
    let gen_idx_q = if track_gen {
        // `numTrackedExtsRef.modifyGet fun n => (n, n + 1)`
        let r = num_tracked_exts_ref();
        let n = Nat::from_obj(r.get());
        r.set(Nat::add(&n, &Nat::small(1)).into_obj());
        lean_types::Option::some(n)
    } else {
        lean_types::Option::none()
    };
    let ext = lean_types::compat::env_ext_mk(
        Nat::small(idx),
        mk_initial,
        async_mode,
        replay_q,
        name,
        gen_idx_q,
        log_writes,
    );
    // safety: `EnvExtensionState` is opaque, so we can upcast to it
    // `envExtensionsRef.modify`: taken out of the reference, the array grows in place even when
    // multi-threaded (spec 010 FR53: a session's registry)
    env_extensions_ref().modify(|exts| {
        let exts = LArray::<Obj>::from_obj(exts);
        exts.push(ext.clone().into_obj()).into_obj()
    });
    note_registrant(idx);
    Ok(ext)
}

// ---- spec 011 FR30, FR32: who registered each environment extension ----

/// What a thread runs of a module's `[init]` declarations ([`running_inits_of`]).
#[derive(Clone)]
struct Initializing {
    /// The module, by its name's number ([`name_number`]).
    module: u64,
    /// The environment of the import they run for.
    env: LeanEnvironment,
    /// Whether this is the initializer of a constant whose one before it, in another build of the module, ran already
    /// ([`running_an_init_again`]).
    again: bool,
}

thread_local! {
    /// What this thread runs of a module's `[init]` declarations.
    static INITIALIZING: std::cell::RefCell<Option<Initializing>> =
        const { std::cell::RefCell::new(None) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { entry_write: cell(ENTRY_WRITE) }
}

/// Who registered an environment extension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Registrant {
    /// The binary as it started, in this module's `lean_module_init!` body if in one's, or a program outside any
    /// module's initializers: it is part of every import.
    Builtin(Option<&'static str>),
    /// The initializers of a module, by its name's number ([`name_number`]).
    Module(u64),
    /// Those of a module that was built again since, with another initializer, which registered one of the same name
    /// (spec 015 FR101): no import from then on has this one.
    Before,
}

/// Who registered each environment extension, by its index (`EnvExtension.idx`). It's the extension's own wherever a
/// program moves it in `persistentEnvExtensionsRef`, a reference that any initializer may write into.
static REGISTRANTS: crate::sync::Mutex<Vec<Registrant>> = crate::sync::Mutex::new(Vec::new());

/// Notes who registers the extension with the index `idx`.
fn note_registrant(idx: usize) {
    // spec 044 FR3: a session's registry is its own; what is noted by its indices would be another
    // session's
    if lean_obj::session::bound() {
        return;
    }
    let mut by = REGISTRANTS.lock().unwrap_or_else(|e| e.into_inner());
    by.resize(idx, Registrant::Builtin(None));
    by.push(match initializing_module() {
        Some(module) => Registrant::Module(module),
        None => Registrant::Builtin(slean_leanobj::port::current_init_module()),
    });
}

/// spec 011 FR30, spec 044 FR3: who registered an environment extension, as the registries' scope sees it: in process
/// scope every one is every import's. (A session's registry, a global cell, holds its own imports' extensions,
/// registered in its own order, every one of them its own. A module noted at an index while no session was bound is
/// another closure's: it hid the session's own extension with that index, left at its initial state by
/// [`defined_outside`], its entries left out of the module's `.olean` by [`persistent_extensions_visible`].)
fn registrants() -> impl Fn(&PersistentEnvExtension<Obj, Obj, Obj>) -> Registrant + use<> {
    let by = if lean_obj::session::bound() {
        Vec::new()
    } else {
        let by = REGISTRANTS.lock().unwrap_or_else(|e| e.into_inner());
        by.clone()
    };
    let every = process_scope();
    move |ext| match extension_index(ext).and_then(|i| by.get(i)) {
        Some(Registrant::Before) => Registrant::Before,
        Some(by) if !every => *by,
        _ => Registrant::Builtin(None),
    }
}

/// Whether the extension with the index `idx` is one that Lean registers itself, as it starts: no program's, and no module's.
pub(crate) fn is_leans_own(idx: usize) -> bool {
    if lean_obj::session::bound() {
        return !crate::env::parallel_import::session_index(idx);
    }
    let by = REGISTRANTS.lock().unwrap_or_else(|e| e.into_inner());
    matches!(by.get(idx), Some(Registrant::Builtin(Some(_))))
}

/// spec 015 FR101: in an initializer that runs again ([`running_an_init_again`]), what the module registered under `name`
/// before it was built again gives its name to the next one.
fn give_name(exts: &LArray<PersistentEnvExtension<Obj, Obj, Obj>>, name: &Name) {
    // (a session's extensions aren't those whose indices are noted: [`note_registrant`])
    if lean_obj::session::bound() {
        return;
    }
    let Some(module) = initializing_again() else {
        return;
    };
    let mut by = REGISTRANTS.lock().unwrap_or_else(|e| e.into_inner());
    let same = |ext: &&PersistentEnvExtension<Obj, Obj, Obj>| {
        lean_types::externs::init::prelude::name_beq(ext.name(), name)
    };
    for i in exts.iter().filter(same).filter_map(extension_index) {
        if let Some(by) = by
            .get_mut(i)
            .filter(|by| **by == Registrant::Module(module))
        {
            *by = Registrant::Before;
        }
    }
}

/// `ext.idx`.
pub(crate) fn extension_index(ext: &PersistentEnvExtension<Obj, Obj, Obj>) -> Option<usize> {
    use lean_types::lean::environment::EnvExtensionApi as _;
    ext.to_env_extension().idx().to_small()
}

/// spec 011 FR32: the number by which the process's registries know the name `n`: the same for equal names, and
/// no other name's. (Not its hash: a package chooses its modules' names, and two can have one `Name.hash`.)
pub fn name_number(n: &Name) -> u64 {
    type Numbered = slean_base::hash::table::FxHashMap<slean_base::names::Name, u64>;
    static NUMBERED: crate::sync::RwLock<Option<Numbered>> = crate::sync::RwLock::new(None);
    let name = slean_base::mem::for_the_process(|| lean_types::names::kept(n));
    let find = |numbered: &Option<Numbered>| numbered.as_ref()?.get(&name).copied();
    if let Some(k) = find(&NUMBERED.read().unwrap_or_else(|e| e.into_inner())) {
        return k;
    }
    let mut numbered = NUMBERED.write().unwrap_or_else(|e| e.into_inner());
    let numbered = slean_base::mem::with_room(numbered.get_or_insert_default());
    let next = numbered.len() as u64 + 1;
    *numbered.entry(name).or_insert(next)
}

/// spec 011 FR30: `f`, run as the `[init]` declarations of `env`'s module `module`: the persistent
/// extensions they register are that module's ([`defined_outside`]), and so is what they add to
/// another registry ([`initializing_module`]).
pub fn running_inits_of<R>(module: &Name, env: &LeanEnvironment, f: impl FnOnce() -> R) -> R {
    let now = Initializing {
        module: name_number(module),
        env: env.clone(),
        again: false,
    };
    let _back = slean_base::scoped::replace(&INITIALIZING, Some(now));
    f()
}

/// spec 015 FR101: `f`, run as the initializer that the module of [`running_inits_of`] has for a constant, where another
/// one ran that it had before it was built again: what it registers takes the place of what that one did.
pub fn running_an_init_again<R>(f: impl FnOnce() -> R) -> R {
    let now = INITIALIZING.with_borrow(Clone::clone);
    let again = now.map(|i| Initializing { again: true, ..i });
    let _back = slean_base::scoped::replace(&INITIALIZING, again);
    f()
}

/// The module of [`running_an_init_again`], by its name's number.
fn initializing_again() -> Option<u64> {
    INITIALIZING.with_borrow(|i| i.as_ref().filter(|i| i.again).map(|i| i.module))
}

/// spec 011 FR32: the module whose `[init]` declarations this thread runs, by its name's number
/// ([`name_number`]), or `None` outside them (the binary's builtin initialization, part of every
/// import closure). A process-wide registry that `initialize` declarations fill tags each entry
/// with it, so that each environment sees the entries of its own imports ([`closure_rank`]), as a
/// fresh process importing them would have registered them.
pub fn initializing_module() -> Option<u64> {
    INITIALIZING.with_borrow(|i| i.as_ref().map(|i| i.module))
}

/// spec 011 FR32: the rank of a registry entry tagged with [`initializing_module`] in the view of
/// `env`'s imports: 0 for an untagged entry (builtin), 1 + the module's index for one of `env`'s
/// modules, and `None` for an entry of another import closure (left out). Sorting the entries
/// kept by their rank, stably, orders them as a fresh process importing `env`'s modules registers
/// them: the builtin entries, then each module's in `env`'s order, each module's in its order.
pub fn closure_rank(env: &LeanEnvironment) -> impl Fn(Option<u64>) -> Option<usize> + use<> {
    // In process scope every entry is seen, in registration order (the builtin entries, which the
    // binary's initialization registers before any import, then every module's).
    let ranks = (!process_scope()).then(|| module_ranks(env));
    move |tag| match (tag, &ranks) {
        (None, _) => Some(0),
        (Some(_), None) => Some(1),
        (Some(h), Some(ranks)) => ranks.get(&h).map(|i| i + 1),
    }
}

/// spec 011 FR32: whether the registries' scope is the process rather than each environment's
/// imports ([`set_process_scope`]).
static PROCESS_SCOPE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 011 FR32: the registries initializers fill are seen whole by every environment of this
/// process, in registration order, as Lean's process-global ones are: a REPL session, which the
/// reference REPL runs in one process, sees what its earlier commands' imports registered in its
/// later environments (its later headers' environments included).
pub fn set_process_scope() {
    PROCESS_SCOPE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Whether [`set_process_scope`] was called, or a session runs on this thread: a session's
/// registries (global cells, spec 044 FR3) hold its own imports' registrations only, in their
/// order, as a fresh process's do.
fn process_scope() -> bool {
    PROCESS_SCOPE.load(std::sync::atomic::Ordering::Relaxed) || lean_obj::session::bound()
}

/// `env`'s modules by their names' numbers ([`name_number`]), with their indices, kept for the latest
/// environments' module lists (each held, so that its address names it while kept).
fn module_ranks(
    env: &LeanEnvironment,
) -> std::sync::Arc<slean_base::hash::table::FxHashMap<u64, usize>> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    type Ranks = (
        lean_obj::Shared<LArray<Name>>,
        std::sync::Arc<slean_base::hash::table::FxHashMap<u64, usize>>,
    );
    static KEPT: crate::sync::Mutex<Vec<regions::Kept<Ranks>>> =
        crate::sync::Mutex::new(Vec::new());
    let names = header(env).module_names().clone();
    let addr = names.as_obj().addr();
    if let Some((_, r)) = KEPT
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .filter_map(regions::Kept::held)
        .find(|(n, _)| n.get().as_obj().addr() == addr)
    {
        return r.clone();
    }
    let ranks: slean_base::hash::table::FxHashMap<u64, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (name_number(n), i))
        .collect();
    let ranks = std::sync::Arc::new(ranks);
    let mut kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
    if kept.len() >= 8 {
        kept.remove(0);
    }
    kept.push(regions::Kept::new((
        lean_obj::Shared::new(names),
        ranks.clone(),
    )));
    ranks
}

/// The indices of the visible entries of a registry of `len` entries tagged `tags` (an entry past
/// the tags is builtin), sorted stably by `rank`; `None` when that is every entry in index order
/// (a process that imported one closure).
pub fn visible_order(
    tags: &[Option<u64>],
    len: usize,
    rank: impl Fn(Option<u64>) -> Option<usize>,
) -> Option<Vec<usize>> {
    let ranked: Vec<(usize, Option<usize>)> = (0..len)
        .map(|i| (i, rank(tags.get(i).copied().flatten())))
        .collect();
    let in_order =
        ranked.iter().all(|(_, r)| r.is_some()) && ranked.windows(2).all(|w| w[0].1 <= w[1].1);
    if in_order {
        return None;
    }
    let mut kept: Vec<(usize, usize)> = ranked
        .into_iter()
        .filter_map(|(i, r)| r.map(|r| (r, i)))
        .collect();
    // order: the pairs themselves
    kept.sort_by_key(|&(r, i)| (r, i));
    Some(kept.into_iter().map(|(_, i)| i).collect())
}

/// spec 011 FR32: a registry whose entries are a list or an array in registration order: the
/// tag of each entry ([`initializing_module`]).
pub struct ListTags {
    tags: crate::sync::Mutex<Vec<Option<u64>>>,
}

impl Default for ListTags {
    fn default() -> Self {
        Self::new()
    }
}

impl ListTags {
    pub const fn new() -> Self {
        ListTags {
            tags: crate::sync::Mutex::new(Vec::new()),
        }
    }

    fn lock(&self) -> slean_base::sync::MutexGuard<'_, Vec<Option<u64>>> {
        self.tags.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Notes the registration of the registry's entry number `idx` (its tag, the module whose
    /// initializers this thread runs; the entries before it without a tag are builtin).
    pub fn note(&self, idx: usize) {
        // spec 044 FR3: a session's registry is its own; its tags would be another session's
        if lean_obj::session::bound() {
            return;
        }
        let mut tags = self.lock();
        tags.resize(idx, None);
        tags.push(initializing_module());
    }

    /// The indices of the entries of a registry of `len` entries that `env` sees, in the order a
    /// fresh process importing its modules registers them ([`visible_order`]); `None` for all of
    /// them in order.
    pub fn visible(&self, env: &LeanEnvironment, len: usize) -> Option<Vec<usize>> {
        if process_scope() {
            return None;
        }
        let tags = self.lock();
        if tags.iter().all(Option::is_none) {
            return None;
        }
        visible_order(&tags, len, closure_rank(env))
    }
}

/// spec 011 FR32: a registry keyed by names: for each key, whether the binary's builtin
/// initialization registered it and the modules whose initializers did (a key may be registered
/// several times: a builtin derivable class a module registers a handler for again), by the
/// names' numbers ([`name_number`]).
pub struct KeyedTags {
    any: std::sync::atomic::AtomicBool,
    keys: crate::sync::RwLock<Option<slean_base::hash::table::FxHashMap<u64, KeyRegistrations>>>,
}

/// Who registered a key of a [`KeyedTags`] registry.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct KeyRegistrations {
    builtin: bool,
    modules: Vec<u64>,
    /// Whether one of them did it again ([`KeyedTags::registers_again`]).
    again: bool,
}

impl Default for KeyedTags {
    fn default() -> Self {
        Self::new()
    }
}

impl KeyedTags {
    pub const fn new() -> Self {
        KeyedTags {
            any: std::sync::atomic::AtomicBool::new(false),
            keys: crate::sync::RwLock::new(None),
        }
    }

    /// Notes a registration of `key`: the builtin initialization's, or a module's while its
    /// initializers run ([`initializing_module`]).
    pub fn note(&self, key: &Name) {
        // spec 044 FR3: a session's registry is its own; its tags would be another session's
        if lean_obj::session::bound() {
            return;
        }
        let mut keys = self.keys.write().unwrap_or_else(|e| e.into_inner());
        let r = keys
            .get_or_insert_with(Default::default)
            .entry(name_number(key))
            .or_default();
        match initializing_module() {
            None => r.builtin = true,
            Some(m) => {
                if !r.modules.contains(&m) {
                    r.modules.push(m);
                }
                r.again |= initializing_again() == Some(m);
                self.any.store(true, std::sync::atomic::Ordering::Release);
            }
        }
    }

    /// spec 015 FR101: whether `key`, which is registered, is registered again by the module that did it, alone, before it
    /// was built again ([`running_an_init_again`]).
    pub fn registers_again(&self, key: &Name) -> bool {
        let Some(module) = initializing_again() else {
            return false;
        };
        let keys = self.keys.read().unwrap_or_else(|e| e.into_inner());
        let by = keys.as_ref().and_then(|k| k.get(&name_number(key)));
        by.is_some_and(|by| !by.builtin && by.modules == [module])
    }

    /// Whether `key` was registered again so: what an earlier import had of it is another build's.
    pub fn registered_again(&self, key: &Name) -> bool {
        let keys = self.keys.read().unwrap_or_else(|e| e.into_inner());
        let by = keys.as_ref().and_then(|k| k.get(&name_number(key)));
        by.is_some_and(|by| by.again)
    }

    /// Whether `env` sees `key`: one the builtin initialization registered (or a key never noted),
    /// or one a module of `env`'s imports registered (any key in process scope). One lookup for a builtin key, and none while
    /// no module registered a key; nothing allocated.
    pub fn visible(&self, env: &LeanEnvironment, key: &Name) -> bool {
        if !self.any.load(std::sync::atomic::Ordering::Acquire) || process_scope() {
            return true;
        }
        let keys = self.keys.read().unwrap_or_else(|e| e.into_inner());
        let Some(r) = keys.as_ref().and_then(|k| k.get(&name_number(key))) else {
            return true;
        };
        if r.builtin || r.modules.is_empty() {
            return true;
        }
        let ranks = module_ranks(env);
        r.modules.iter().any(|m| ranks.contains_key(m))
    }
}

/// spec 011 FR30: a function telling the persistent extensions that an initializer of a module outside
/// `modules` (an import closure's) registered: another closure's, which this closure's import leaves at
/// their initial state.
pub fn defined_outside(
    modules: &LArray<lean_types::lean::environment::EffectiveImport>,
) -> impl Fn(&PersistentEnvExtension<Obj, Obj, Obj>) -> bool + use<> {
    use lean_types::lean::environment::EffectiveImportApi as _;
    use lean_types::lean::setup::ImportApi as _;
    let by = registrants();
    let modules = modules.clone();
    // (made when the first one is asked for that a module registered: most imports have none)
    let closure = std::cell::OnceCell::new();
    move |ext| match by(ext) {
        Registrant::Builtin(_) => false,
        Registrant::Before => true,
        Registrant::Module(module) => {
            let numbers = || modules.iter().map(|m| name_number(m.to_import().module()));
            let closure: &std::collections::HashSet<u64> =
                closure.get_or_init(|| numbers().collect());
            !closure.contains(&module)
        }
    }
}

/// spec 011 FR32: a builtin module's rank in `initialize_Lean`'s canonical DFS init order.
pub fn builtin_init_rank(module: &str) -> Option<usize> {
    crate::module_init::builtin_init_rank(module)
}

/// The positions of the persistent extensions that an environment sees, in the order in which a fresh process has
/// them once it made the same import; `exts` has the index of each and who registered it. The builtin ones come first,
/// by their module's `builtin_rank` (one without a rank last). Those of the imported modules follow by `imported_rank`,
/// which knows no module of another import; where they were registered in that order they stay where they are in the
/// list, as in a process that made this import alone, since an initializer may have moved one. `None` when that is
/// every one in the list's order.
pub fn visible_persistent_order(
    exts: &[(usize, Registrant)],
    builtin_rank: impl Fn(&str) -> Option<usize>,
    imported_rank: impl Fn(u64) -> Option<usize>,
) -> Option<Vec<usize>> {
    use Registrant::{Before, Builtin, Module};
    let mut registered: Vec<(usize, usize)> = Vec::new();
    let mut builtins: Vec<usize> = Vec::new();
    let mut seen: Vec<(usize, (bool, usize))> = Vec::with_capacity(exts.len());
    for (at, (idx, by)) in exts.iter().enumerate() {
        match by {
            Builtin(module) => {
                let rank = module.and_then(&builtin_rank).unwrap_or(usize::MAX);
                builtins.push(rank);
                seen.push((at, (false, rank)));
            }
            Module(module) => {
                let Some(rank) = imported_rank(*module) else {
                    continue;
                };
                registered.push((*idx, rank));
                seen.push((at, (true, rank)));
            }
            Before => {}
        }
    }
    registered.sort_unstable();
    let as_registered = builtins.is_sorted() && registered.is_sorted_by_key(|(_, rank)| *rank);
    if !as_registered {
        // order: the pairs themselves, the second part first
        seen.sort_by_key(|&(at, rank)| (rank, at));
    } else if seen.len() == exts.len() {
        return None;
    }
    Some(seen.into_iter().map(|(at, _)| at).collect())
}

/// spec 044 FR45: puts Lean's own persistent extensions in the order `lean` registers them, in a program
/// that initialized some of its modules late (`lake`, spec 031 FR85) and before any session
/// copies the registry: a module finds them there as in a process of its own.
pub fn put_extensions_in_lean_s_order() {
    let registry = persistent_env_extensions_ref();
    let all = registry.get();
    let by = registrants();
    let exts: Vec<_> = all.iter().map(|e| (0, by(e))).collect();
    if let Some(order) = visible_persistent_order(&exts, builtin_init_rank, |_| None) {
        let ordered: Vec<_> = order.iter().filter_map(|&i| all.get(i).cloned()).collect();
        registry.set(LArray::from_vec(ordered));
    }
}

/// spec 011 FR30, FR32: the positions of the persistent extensions `env` sees, of `exts`, in the order a fresh
/// process running full `lean_initialize()` and importing `env`'s modules registers them: the builtin ones in
/// `initialize_Lean` DFS order, then each imported module's in `env`'s order, each module's in its order; another
/// closure's are left out. `None` when that is every one in the list's order, which it is in process scope.
pub fn persistent_extensions_visible(
    env: &LeanEnvironment,
    exts: &LArray<PersistentEnvExtension<Obj, Obj, Obj>>,
) -> Option<Vec<usize>> {
    let by = registrants();
    if process_scope() {
        // (every one, but those whose module registered another in their place)
        let seen = |(i, e)| (by(e) != Registrant::Before).then_some(i);
        let seen: Vec<usize> = exts.iter().enumerate().filter_map(seen).collect();
        return (seen.len() < exts.len()).then_some(seen);
    }
    // Builtin extensions are put in `initialize_Lean`'s DFS order only in a process that deferred
    // initializers (`begin_deferral`, spec 031 FR85), whose registrations that order restores.
    // Elsewhere their registration order is the program's own, which is the order stock writes:
    // a program that initializes from another root writes its extensions in its own order (v4.37's
    // `leanir` step lists `LCNF.baseExt` before `deprecatedModuleExt` in its `.ir.sig`, which
    // `Lean`'s DFS ranks the other way round: lean-tests' tests/lake/tests/moduleCodegen on
    // lean-4.37.0).
    let deferred = slean_leanobj::port::deferred_count() > 0;
    let builtin_rank = |module: &str| match deferred {
        true => builtin_init_rank(module),
        false => None,
    };
    let exts: Vec<_> = exts
        .iter()
        .map(|e| (extension_index(e).unwrap_or(usize::MAX), by(e)))
        .collect();
    // (the ranks of a large import's modules, only where a module registered one)
    let any = |(_, by): &(usize, Registrant)| matches!(by, Registrant::Module(_));
    let ranks = exts.iter().any(any).then(|| module_ranks(env));
    let imported_rank = |module| ranks.as_ref().and_then(|r| r.get(&module).copied());
    visible_persistent_order(&exts, builtin_rank, imported_rank)
}

/// `persistentEnvExtensionsRef`.
pub(crate) fn persistent_env_extensions_ref()
-> lean_obj::monad::LeanRef<LArray<PersistentEnvExtension<Obj, Obj, Obj>>> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("persistentEnvExtensionsRef: an IO.Ref")
}

/// `invalid environment extension, '…' has already been used`.
fn name_already_used(name: &Name) -> ExtIoError {
    ext_io_user_error(&format!(
        "invalid environment extension, '{name}' has already been used"
    ))
}

/// spec 011 FR30: whether a module that isn't in the import whose initializers this thread runs registered `ext`:
/// a process that makes this import alone has no such extension. (Outside a module's initializers, and in process
/// scope, every extension is one the caller sees.)
fn of_another_import(ext: &PersistentEnvExtension<Obj, Obj, Obj>) -> bool {
    let module = match registrants()(ext) {
        Registrant::Builtin(_) => return false,
        Registrant::Before => return true,
        Registrant::Module(module) => module,
    };
    INITIALIZING.with_borrow(|i| match i {
        Some(i) => !module_ranks(&i.env).contains_key(&module),
        None => false,
    })
}

/// spec 011 FR30: an import whose modules registered two extensions of one name, in earlier imports that each had one
/// of the two, fails as it does in a process of its own, where the later module's registration is refused.
pub fn refuse_names_used_twice(env: &LeanEnvironment) -> Result<(), ExtIoError> {
    let exts = persistent_env_extensions_ref().get();
    let by = registrants();
    let of_modules =
        |e: &&PersistentEnvExtension<Obj, Obj, Obj>| matches!(by(e), Registrant::Module(_));
    let mut ours: Vec<_> = exts.iter().filter(of_modules).collect();
    if ours.len() < 2 {
        return Ok(());
    }
    let outside = defined_outside(header(env).modules());
    ours.retain(|e| !outside(e));
    // (one that an initializer put into the list a second time, by hand, has its index twice)
    let twice = ours.iter().enumerate().find(|(i, e)| {
        ours[..*i]
            .iter()
            .any(|o| o.name() == e.name() && extension_index(o) != extension_index(e))
    });
    match twice {
        Some((_, e)) => Err(name_already_used(e.name())),
        None => Ok(()),
    }
}

/// `registerPersistentEnvExtensionUnsafe descr`: a persistent extension over a new environment
/// extension whose state pairs the imported entries with the descriptor's state.
#[lean_obj::lean_export("Lean.registerPersistentEnvExtensionUnsafe", erased = [0, 1, 2], io, boxed, red_arg(x4, void), red_arg_boxed)]
pub fn register_persistent_env_extension_unsafe(
    _inst: &Inhabited<Obj>,
    descr: lean_types::lean::environment::PersistentEnvExtensionDescr<Obj, Obj, Obj>,
) -> Result<lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>, ExtIoError> {
    use lean_types::OptionApi;
    use lean_types::lean::environment::{
        PersistentEnvExtension, PersistentEnvExtensionApi, PersistentEnvExtensionDescrApi,
        PersistentEnvExtensionDescrCoreApi,
    };
    let core = descr.to_persistent_env_extension_descr_core().clone();
    // `if pExts.any (fun ext => ext.name == descr.name) then throw …`, of the extensions this import sees (spec 011
    // FR30)
    let p_exts = persistent_env_extensions_ref();
    give_name(&p_exts.get(), core.name());
    let same = |ext: &PersistentEnvExtension<Obj, Obj, Obj>| ext.name() == core.name();
    if p_exts
        .get()
        .iter()
        .any(|ext| same(ext) && !of_another_import(ext))
    {
        return Err(name_already_used(core.name()));
    }
    // `descr.replay?.map fun replay => fun oldState newState newConsts s =>
    //   { s with state := replay oldState.state newState.state newConsts s.state }`
    let replay_q = match core.replay_q().get() {
        None => lean_types::Option::none(),
        Some(replay) => lean_types::Option::some(rpeu_replay_lam_pap(replay.clone()).into_obj()),
    };
    // `do let initial ← descr.mkInitial; pure { importedEntries := #[], state := initial }`:
    // `bind descr.mkInitial _lam_0`, as compiled.
    let mk_initial = eio_bind_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        core.mk_initial().clone(),
        rpeu_mk_initial_lam_pap().into_obj(),
    );
    let ext = register_env_extension(
        mk_initial.into_obj(),
        replay_q,
        core.async_mode().clone(),
        core.name().clone(),
        core.track_gen(),
        core.log_writes(),
    )?;
    let p_ext = PersistentEnvExtension::<Obj, Obj, Obj>::mk(
        EnvExtension::from_obj(ext.into_obj()),
        core.name().clone(),
        core.add_imported_fn().clone(),
        core.add_entry_fn().clone(),
        core.export_entries_fn_ex().clone(),
        core.stats_fn().clone(),
    );
    // `persistentEnvExtensionsRef.modify`: taken out of the reference, the array grows in place
    // even when multi-threaded (spec 010 FR53: a session's registry was copied whole, then marked
    // element by element, at each of its modules' registrations)
    p_exts.modify(|p_exts| p_exts.push(p_ext.clone()));
    crate::env::pack_read::registered(&p_ext);
    Ok(p_ext)
}

// ---- Asynchronous kernel checking (`promiseChecked`, `commitChecked`). ----

/// `Environment.promiseChecked env`: a main branch whose kernel environment waits on the
/// returned promise, and an asynchronous branch that may not add constants.
#[lean_obj::lean_export("Lean.Environment.promiseChecked", world, boxed)]
pub fn promise_checked(
    env: LeanEnvironment,
) -> lean_types::lean::environment::PromiseCheckedResult {
    use lean_types::lean::environment::{PromiseCheckedResult, PromiseCheckedResultApi};
    let promise: lean_types::init::system::promise::Promise<KernelEnvironment> =
        lean_types::externs::init::system::promise::new();
    let result = lean_types::externs::init::system::promise::result_q(&promise);
    // `Task.bind (sync := true)` of `fun | some kenv => .pure kenv | none => env.checked`: a pap
    // of the exported lambda, so the environment it holds is marked for the thread resolving the
    // promise, as a Lean closure's fixed arguments are (a Rust closure's captures are not).
    let main_checked = Task::from_obj(task_bind_core_e(
        result.into_obj(),
        pc_lam_0_pap(env.clone().into_obj()).into_obj(),
        0,
        1,
        0,
    ));
    let before = journal::Before::of(&env);
    let main_env = env.clone().with_checked(main_checked);
    let reserved = Name::str(
        Name::anonymous(),
        lean_obj::LString::new("__reserved__Environment_promiseChecked"),
    );
    let async_env = enter_async(&reserved, env);
    let [main_env, async_env] = match before {
        Some(before) => before.split_checked([main_env, async_env]),
        None => [main_env, async_env],
    };
    PromiseCheckedResult::mk(main_env, async_env, promise)
}

/// `PromiseCheckedResult.commitChecked res env`: `env`'s kernel environment resolves the
/// promise (outside an asynchronous branch, Lean's `assert!` panic).
pub fn promise_checked_result_commit_checked(
    res: &lean_types::lean::environment::PromiseCheckedResult,
    env: LeanEnvironment,
) -> Obj {
    use lean_types::lean::environment::PromiseCheckedResultApi;
    if env.async_ctx_q().get().is_none() {
        // `assert! env.asyncCtx?.isSome`: Lean's panic, then nothing resolved
        lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(Obj::boxed(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Environment.PromiseCheckedResult.commitChecked \
                 Lean.Environment:1120:2: assertion violation: env.asyncCtx?.isSome\n  ",
            ),
        );
        return Obj::boxed(0);
    }
    journal::checked(res.async_env(), &env);
    lean_types::externs::init::system::promise::resolve(
        env.checked().get().clone(),
        res.checked_env_promise(),
    );
    Obj::boxed(0)
}

/// `Kernel.isDiagnosticsEnabled env`: `env.base.private`'s diagnostics switch.
#[lean_obj::lean_export("Lean.Kernel.isDiagnosticsEnabled", boxed)]
pub fn kernel_is_diagnostics_enabled(env: &LeanEnvironment) -> bool {
    use lean_types::lean::environment::{DiagnosticsApi, KernelEnvironmentApi};
    env.base().private().diagnostics().enabled()
}

/// The `#[]` of a fresh persistent extension state's imported entries (one shared object, as
/// Lean's closed term is).
static NO_IMPORTED_ENTRIES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());

/// `registerPersistentEnvExtensionUnsafe`'s initial-state continuation (`_lam_0`, an `EIO`
/// continuation returning its `EST.Out` cell): `fun initial => pure { importedEntries := #[],
/// state := initial }`.
#[lean_obj::lean_export(
    "Lean.registerPersistentEnvExtensionUnsafe._redArg._lam_0",
    world,
    boxed
)]
pub fn rpeu_mk_initial_lam(initial: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    let s = PersistentEnvExtensionState::<Obj, Obj>::mk(
        LArray::from_obj(NO_IMPORTED_ENTRIES.get().clone()),
        initial,
    );
    lean_obj::closure::est_out(Ok(s.into_obj()))
}

/// `registerPersistentEnvExtensionUnsafe`'s replay wrapper (`_lam_2`, given the descriptor's
/// `replay`): `fun oldState newState newConsts s => { s with state := replay oldState.state
/// newState.state newConsts s.state }`.
#[lean_obj::lean_export("Lean.registerPersistentEnvExtensionUnsafe._redArg._lam_2")]
pub fn rpeu_replay_lam(replay: Obj, old: Obj, new: Obj, consts: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    type St = PersistentEnvExtensionState<Obj, Obj>;
    for given in [&old, &new, &s] {
        crate::env::pack_read::build_what_it_made_for(&replay, given);
    }
    let [old, new] = [&old, &new].map(|s| St::cast_ref(s).state().clone());
    St::from_obj(s)
        .update_state(|s| Closure::from_obj(replay).into_apply4(old, new, consts, s))
        .into_obj()
}

lean_obj::import! {
    /// `bind x f` in `EIO` (`instMonadEIO`'s bind, `_aux_13`), as the compiled code builds it.
    pap fn eio_bind_pap(a: Obj, b: Obj, c: Obj, x: Obj, f: Obj) -> Closure =
        "l_instMonadEIO___aux__13___boxed" / 6;
    pap fn rpeu_mk_initial_lam_pap() -> Closure =
        "l_Lean_registerPersistentEnvExtensionUnsafe___redArg___lam__0___boxed" / 2;
    pap fn rpeu_replay_lam_pap(replay: Obj) -> Closure =
        "l_Lean_registerPersistentEnvExtensionUnsafe___redArg___lam__2" / 5;
}

// ---- `modifyCheckedAsync` and its callers (`Kernel.resetDiag`, `setMainModule`) ----

lean_obj::import! {
    /// `Task.map f t prio sync` (lean.h's `lean_task_map`: not kept alive).
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    pap fn set_main_module_lam_0_pap(m: Obj) -> Closure = "l_Lean_Environment_setMainModule___lam__0" / 2;
}

/// `Task.map` of a port's own closure over one of the environment's tasks: no read of its value by
/// compiled code ([`record_task_value`]).
fn task_map_core_e(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj {
    slean_rt::task_reads::by_ports(|| task_map_core(f, t, prio, sync, keep_alive))
}

/// `modifyCheckedAsync env f` (private): `f` over the checked environment (a synchronous task
/// map) and over the private base.
pub fn modify_checked_async(env: LeanEnvironment, f: Obj) -> LeanEnvironment {
    // The base and its private kernel environment updated in place (spec 016), as the
    // compiled structure update does, so `f` updates the private base instead of copying it.
    // The checked task is taken out of the environment for its map, as the compiled update's
    // `reset` releases the old fields first: a finished task held once gives its value up
    // (`lean_task_get_own`), so `f` updates the checked kernel environment in place too. Mapped
    // while the environment still held it, the task kept the value, and every write of a `.sync`
    // extension copied the kernel environment and its extension array (`Decl.saveImpure` was 7%
    // of a 10,000-entry table's compilation, stock's 0.02%).
    use lean_types::lean::environment::VisibilityMapApi as _;
    let g = f.clone();
    env.update_checked(|t| lean_types::Task::from_obj(task_map_core_e(g, t.into_obj(), 0, 1, 0)))
        .update_base(|base| {
            base.update_private(|private| {
                KernelEnvironment::from_obj(Closure::from_obj(f).into_apply1(private.into_obj()))
            })
        })
}

/// [`modify_checked_async`], where that's all that is done.
pub fn change_kernel(env: LeanEnvironment, f: Obj) -> LeanEnvironment {
    match journal::Before::of(&env) {
        Some(before) => before.changed_kernel(modify_checked_async(env, f.clone()), f),
        None => modify_checked_async(env, f),
    }
}

/// `Kernel.resetDiag env`: the unfold counters cleared, in both kernel environments.
pub fn kernel_reset_diag_env(env: LeanEnvironment) -> LeanEnvironment {
    change_kernel(env, By::ResetDiag.holding([]))
}

/// [`reset_diag`] of the kernel's environment `k`.
pub(crate) fn kernel_reset_diag_of(k: Obj) -> Obj {
    reset_diag(KernelEnvironment::from_obj(k)).into_obj()
}

/// `setMainModule`'s header update (`_lam_0`, given the module): `{ k with header.mainModule := m }`.
#[lean_obj::lean_export("Lean.Environment.setMainModule._lam_0")]
pub fn set_main_module_lam_0(m: Obj, k: Obj) -> Obj {
    let k = KernelEnvironment::from_obj(k);
    let h = k.header().clone().with_main_module(Name::from_obj(m));
    k.with_header(h).into_obj()
}

/// `Environment.setMainModule env m`: the main module of both kernel environments, and the
/// import realization context's environment the updated one.
#[lean_obj::lean_export("Lean.Environment.setMainModule")]
pub fn set_main_module(env: LeanEnvironment, m: Name) -> LeanEnvironment {
    journal::by_itself(env, "setMainModule", |env| main_module_is(env, m))
}

fn main_module_is(env: LeanEnvironment, m: Name) -> LeanEnvironment {
    use lean_types::lean::environment::RealizationContextApi;
    let env = modify_checked_async(env, set_main_module_lam_0_pap(m.into_obj()).into_obj());
    let ctx =
        match env.import_realization_ctx_q().get() {
            None => LOption::none(),
            // `unsafe unsafeCast env`: the context stores it as `NonScalar`.
            Some(c) => LOption::some(c.clone().with_env(
                lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
            )),
        };
    env.with_import_realization_ctx_q(ctx)
}

// ---- Realizations: `realizingStack`, `enableRealizationsForConst` ----

/// `Environment.enableRealizationsForConst env opts c`: a realization context for `c` (an unknown
/// constant, or one outside the async context, is Lean's panic, then `env`).
pub fn enable_realizations_for_const(
    env: LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    c: Name,
) -> LeanEnvironment {
    use lean_types::lean::environment::{RealizationContext, RealizationContextApi};
    // Lean's panics (a `BaseIO Unit` default), then `return env`
    let panic = |line: u32, col: u32, msg: String| {
        let m = format!(
            "PANIC at Lean.Environment.enableRealizationsForConst Lean.Environment:{line}:{col}: {msg}"
        );
        lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(Obj::boxed(0)),
            lean_obj::LString::new(&m),
        );
    };
    if !contains(set_exporting(env.clone(), false), c.clone(), false) {
        panic(
            1041,
            4,
            format!("declaration {} not found in environment", c),
        );
        return env;
    }
    if let Some(ctx) = env.async_ctx_q().get() {
        if !async_context_may_contain(ctx, &c) {
            panic(
                1045,
                6,
                format!("{} is outside current context {}", c, ctx.decl_prefix()),
            );
            return env;
        }
    }
    if local_realization_ctx(&env, &c).is_some() {
        return env;
    }
    crate::reuse::kept::look_at_options(&opts);
    if slean_record::recording_enabled() {
        slean_record::const_added(keyed::name_fp(&c));
    }
    let rc = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
        opts.clone(),
        realize_map_ref(),
    );
    let m = local_realization_ctxs(&env)
        .clone()
        .insert(quick_cmp, c.clone(), rc);
    let before = journal::Before::of(&env);
    let env = env.with_local_realization_ctx_map(m.into_obj());
    match before {
        Some(before) => before.enabled(env, opts, c),
        None => env,
    }
}

// ---- `evalConst`, `evalConstCheck` ----

type StrExcept = lean_types::init::prelude::Except<lean_obj::LString, Obj>;

/// `Environment.evalConst α env opts constName checkMeta`: the constant's value, after checking
/// (by default) that the imported constants it uses are `meta`.
#[lean_obj::lean_export("Lean.Environment.evalConst", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4), red_arg_boxed)]
pub fn eval_const(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    const_name: &Name,
    check_meta: bool,
) -> StrExcept {
    eval_const_as(env, opts, const_name, None, check_meta)
}

/// [`eval_const`] for a caller who takes the value for one of type `ty`, where it says so: a constant whose code builds such a one from literals is read off that (spec 015 FR129).
pub fn eval_const_as(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    const_name: &Name,
    ty: Option<&Expr>,
    check_meta: bool,
) -> StrExcept {
    lean_obj::import! {
        fn slean_literal_const(env: &LeanEnvironment, opts: &lean_types::lean::data::options::Options, c: &Name, ty: &Expr) -> LOption<Obj> = "slean_literal_const";
    }
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    let eval = || {
        if check_meta {
            let r = crate::compiler_ir::compiler::ir::meta::eval_check_meta(
                env.clone(),
                const_name.clone(),
            );
            if let ExceptView::Error { a0 } = r.view() {
                return StrExcept::error(a0.clone());
            }
        }
        let literal = ty.map(|ty| slean_literal_const(env, opts, const_name, ty));
        match literal.as_ref().and_then(LOption::get) {
            Some(value) => StrExcept::ok(value.clone()),
            None => lean_types::externs::lean::environment::eval_const_core(env, opts, const_name),
        }
    };
    // spec 044 FR18
    match crate::env::made_of::evaluates(const_name) {
        true => slean_base::step::beside(eval),
        false => eval(),
    }
}

/// `throwUnexpectedType typeName constName` (private): ``"unexpected type at 'c', `T` expected"``.
pub fn throw_unexpected_type(type_name: Name, const_name: Name) -> Obj {
    use lean_types::init::prelude::ExceptApi;
    let msg = format!(
        "unexpected type at '{}', `{}` expected",
        const_name, type_name
    );
    StrExcept::error(lean_obj::LString::new(&msg)).into_obj()
}

/// `Environment.evalConstCheck α env opts typeName constName`: `evalConst`, once the constant's
/// type is the constant `typeName`.
#[lean_obj::lean_export("Lean.Environment.evalConstCheck", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4), red_arg_boxed)]
pub fn eval_const_check(
    env: LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    type_name: Name,
    const_name: Name,
) -> Obj {
    use lean_types::init::prelude::ExceptApi;
    match type_among(&env, &const_name, &[&type_name]) {
        Some(Some(_)) => eval_const(&env, opts, &const_name, true).into_obj(),
        Some(None) => throw_unexpected_type(type_name, const_name),
        None => {
            let msg = format!("Unknown constant `{}`", const_name);
            StrExcept::error(lean_obj::LString::new(&msg)).into_obj()
        }
    }
}

/// `updateBaseAfterKernelAdd env kenv` (private, `lean_elab_environment_update_base_after_kernel_add`):
/// `{ env with checked := .pure kenv }`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd",
    symbol = "lean_elab_environment_update_base_after_kernel_add"
)]
pub fn update_base_after_kernel_add(
    env: LeanEnvironment,
    kenv: KernelEnvironment,
) -> LeanEnvironment {
    let t = lean_obj::LTask::pure(kenv);
    journal::by_itself(env, "updateBaseAfterKernelAdd", |env| {
        env.with_checked(Task::from_obj(t.into_obj()))
    })
}

// ---- `Kernel.enableDiag`, `Kernel.setDiagnostics`, `Kernel.getDiagnostics` ----

/// `Kernel.enableDiag`'s update (`_lam_0`, given the flag): `(·.enableDiag flag)`.
#[lean_obj::lean_export("Lean.Kernel.enableDiag._lam_0", boxed)]
pub fn kernel_enable_diag_lam_0(flag: u8, k: Obj) -> Obj {
    enable_diag(KernelEnvironment::from_obj(k), flag != 0).into_obj()
}

/// `Kernel.enableDiag env flag`: diagnostics on or off, in both kernel environments.
#[lean_obj::lean_export("Lean.Kernel.enableDiag", boxed)]
pub fn kernel_enable_diag(env: LeanEnvironment, flag: bool) -> LeanEnvironment {
    change_kernel(env, By::EnableDiag.holding([Obj::boxed(flag.into())]))
}

/// `Kernel.setDiagnostics`'s update (`_lam_0`, given the diagnostics): `(·.setDiagnostics diag)`.
#[lean_obj::lean_export("Lean.Kernel.setDiagnostics._lam_0")]
pub fn kernel_set_diagnostics_lam_0(diag: Obj, k: Obj) -> Obj {
    set_diagnostics(KernelEnvironment::from_obj(k), Diagnostics::from_obj(diag)).into_obj()
}

/// `Kernel.setDiagnostics env diag`: the diagnostics of both kernel environments.
#[lean_obj::lean_export("Lean.Kernel.setDiagnostics")]
pub fn kernel_set_diagnostics(env: LeanEnvironment, diag: Diagnostics) -> LeanEnvironment {
    change_kernel(env, By::SetDiagnostics.holding([diag.into_obj()]))
}

/// `Kernel.getDiagnostics env`: the checked environment's diagnostics.
pub fn kernel_get_diagnostics(env: LeanEnvironment) -> Diagnostics {
    env.checked().get().diagnostics().clone()
}

// ---- `setDefHeightOverride` ----

/// `setDefHeightOverride`'s write-once update (`_lam_0`, given the declaration and the height):
/// the height recorded; a different one already recorded is Lean's panic, then the map.
#[lean_obj::lean_export("Lean.setDefHeightOverride._lam_0", boxed)]
pub fn sdho_lam_0(decl_name: Obj, height: u32, m: Obj) -> Obj {
    let dm = NameMapOf::<Obj>::from_obj(m);
    let n = Name::from_obj(decl_name);
    {
        match dm.get(quick_cmp, &n) {
            None => dm
                .insert(quick_cmp, n, Obj::boxed(height as usize))
                .into_obj(),
            Some(prev) if prev.unbox() == Some(height as usize) => dm.into_obj(),
            Some(_) => {
                let msg = format!("definition height override for `{n}` is already set");
                let (module, decl) = ("Lean.Environment", "Lean.setDefHeightOverride");
                crate::data::panic::unless_compared(dm, module, decl, 3419, 8, &msg).into_obj()
            }
        }
    }
}

/// `setDefHeightOverride env declName height`: the definition's height override, written once.
#[lean_obj::lean_export("Lean.setDefHeightOverride", boxed)]
pub fn set_def_height_override(
    env: LeanEnvironment,
    decl_name: Name,
    height: u32,
) -> LeanEnvironment {
    let ext = crate::lean_globals::lean::environment::DEF_HEIGHT_OVERRIDE_EXT
        .get()
        .clone();
    let mode = ext.async_mode().clone();
    let f = By::DefHeight.holding([decl_name.clone().into_obj(), Obj::boxed(height as usize)]);
    env_ext_modify_state(
        ext,
        env,
        f,
        &mode,
        Name::anonymous(),
        true,
        lean_types::compat::write_log_decl(decl_name),
    )
}

// ---- The state updates handed to `modifyStateCore` (`journal::By`) ----
//
// An asynchronous extension's update runs in `modifyCheckedAsync`'s task, possibly on the thread
// that finishes the kernel check: as a Lean closure its fixed arguments are marked multi-threaded
// with it, which a Rust closure's captures are not (their reference counts would race).

lean_obj::import! {
    /// `Task.bind x f prio sync` (lean.h's `lean_task_bind`: not kept alive).
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
    pap fn pc_lam_0_pap(env: Obj) -> Closure = "l_Lean_Environment_promiseChecked___lam__0___boxed" / 2;
}

/// `promiseChecked`'s `checked` (`_lam_0`, given the environment): the committed kernel
/// environment, or the environment's own.
#[lean_obj::lean_export("Lean.Environment.promiseChecked._lam_0", boxed)]
pub fn pc_lam_0(env: &Obj, kenv: Obj) -> Obj {
    match LOption::<KernelEnvironment>::from_obj(kenv).get() {
        Some(k) => lean_obj::LTask::pure(k.clone()).into_obj(),
        None => LeanEnvironment::cast_ref(env).checked().clone().into_obj(),
    }
}

/// `PersistentEnvExtension.addEntry`'s update (`_lam_0`, given `addEntryFn` and the entry):
/// `{ s with state := addEntryFn s.state b }`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.addEntry._redArg._lam_0")]
pub fn pea_lam_0(add: Obj, b: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    crate::env::pack_read::build_what_it_made_for(&add, &s);
    PersistentEnvExtensionState::<Obj, Obj>::from_obj(s)
        .update_state(|st| Closure::from_obj(add).into_apply2(st, b))
        .into_obj()
}

/// `PersistentEnvExtension.modifyState`'s update (`_lam_0`, given `f`): `{ s with state := f s.state }`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.modifyState._redArg._lam_0")]
pub fn pems_lam_0(f: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    crate::env::pack_read::build_what_it_made_for(&f, &s);
    PersistentEnvExtensionState::<Obj, Obj>::from_obj(s)
        .update_state(|st| Closure::from_obj(f).into_apply1(st))
        .into_obj()
}

/// `PersistentEnvExtension.setState`'s update (`_lam_0`, given the state): `{ s with state }`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.setState._redArg._lam_0")]
pub fn pess_lam_0(st: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    PersistentEnvExtensionState::<Obj, Obj>::from_obj(s)
        .with_state(st)
        .into_obj()
}

/// `EnvExtension.setState`'s update (`_lam_0`, given the state): `fun _ => s`.
#[lean_obj::lean_export("Lean.EnvExtension.setState._redArg._lam_0", boxed)]
pub fn ees_lam_0(st: &Obj, _s: &Obj) -> Obj {
    st.clone()
}

// ---- `addConstAsync` (its task maps over paps of its exported lambdas) ----

lean_obj::import! {
    pap fn aca_lam_0_pap(checked: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__0___boxed" / 2;
    pap fn aca_lam_1_pap(all: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__1___boxed" / 2;
    pap fn aca_lam_2_pap(env: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__2___boxed" / 2;
    pap fn aca_lam_3_pap(n: Obj, kind: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__3___boxed" / 3;
    pap fn aca_lam_4_pap(n: Obj, kind: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__4___boxed" / 3;
    pap fn aca_lam_5_pap(inst: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__5" / 2;
    pap fn aca_lam_6_pap(inst: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__6" / 2;
    pap fn aca_lam_7_pap(n: Obj, kind: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__7___boxed" / 3;
    pap fn aca_lam_8_pap(n: Obj, kind: Obj, is_unsafe: Obj) -> Closure = "l_Lean_Environment_addConstAsync___lam__8___boxed" / 4;
}

lean_obj::global! {
    /// `TypeName AsyncConsts` (the `deriving TypeName` instance), packed with `.mk` into `Dynamic`.
    pub static ASYNC_CONSTS_TYPE_NAME: Obj =
        "l___private_Lean_Environment_0__Lean_instTypeNameAsyncConsts";
}

/// [`task_map_core_e`] for `Task.bind`.
fn task_bind_core_e(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj {
    slean_rt::task_reads::by_ports(|| task_bind_core(x, f, prio, sync, keep_alive))
}

fn task_map_sync(f: Obj, t: Obj) -> Obj {
    task_map_core_e(f, t, 0, 1, 0)
}

fn kind_of_u8(k: u8) -> ConstantKind {
    match k {
        0 => ConstantKind::Defn,
        1 => ConstantKind::Thm,
        2 => ConstantKind::Axiom,
        3 => ConstantKind::Opaque,
        4 => ConstantKind::Quot,
        5 => ConstantKind::Induct,
        6 => ConstantKind::Ctor,
        _ => ConstantKind::Recursor,
    }
}

/// `addConstAsync`'s `checked` (`_lam_0`, given the environment's): the committed kernel
/// environment, or the previous one when none is committed.
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_0", boxed)]
pub fn aca_lam_0(checked: &Obj, kenv: Obj) -> Obj {
    match LOption::<KernelEnvironment>::from_obj(kenv).get() {
        Some(k) => lean_obj::LTask::pure(k.clone()).into_obj(),
        None => checked.clone(),
    }
}

/// `addConstAsync`'s `allRealizations` (`_lam_1`, given the environment's).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_1", boxed)]
pub fn aca_lam_1(all: &Obj, r: Obj) -> Obj {
    match LOption::<Obj>::from_obj(r).get() {
        Some(r) => lean_obj::LTask::pure(r.clone()).into_obj(),
        None => all.clone(),
    }
}

/// `addConstAsync`'s `exts?` (`_lam_2`, given the environment): the committed extension states,
/// or the environment's own.
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_2", boxed)]
pub fn aca_lam_2(env: &Obj, v: &Obj) -> Obj {
    use lean_types::lean::environment::ConstPromiseValApi;
    match LOption::<lean_types::lean::environment::ConstPromiseVal>::cast_ref(v).get() {
        Some(v) => v.exts().clone().into_obj(),
        None => LeanEnvironment::cast_ref(env)
            .base()
            .private()
            .extensions()
            .clone()
            .into_obj(),
    }
}

/// `addConstAsync`'s private `constInfo` (`_lam_3`, given the name and kind).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_3", boxed)]
pub fn aca_lam_3(n: Obj, kind: u8, v: &Obj) -> Obj {
    use lean_types::lean::environment::ConstPromiseValApi;
    match LOption::<lean_types::lean::environment::ConstPromiseVal>::cast_ref(v).get() {
        Some(v) => v.private_const_info().clone().into_obj(),
        None => mk_fallback_const_info(Name::from_obj(n), kind_of_u8(kind)).into_obj(),
    }
}

/// `addConstAsync`'s `sig` (`_lam_4`, given the name and kind).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_4", boxed)]
pub fn aca_lam_4(n: Obj, kind: u8, v: &Obj) -> Obj {
    match LOption::<Obj>::cast_ref(v).get() {
        Some(sig) => sig.clone(),
        None => crate::data::vocab::declaration::to_constant_val(&mk_fallback_const_info(
            Name::from_obj(n),
            kind_of_u8(kind),
        ))
        .into_obj(),
    }
}

/// `addConstAsync`'s public nested constants (`_lam_5`, given the `TypeName` instance).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_5")]
pub fn aca_lam_5(inst: Obj, v: Obj) -> Obj {
    use lean_types::lean::environment::{ConstPromiseValApi, VisibilityMapApi};
    let c = match LOption::<lean_types::lean::environment::ConstPromiseVal>::from_obj(v).get() {
        Some(v) => v.nested_consts().public().clone().into_obj(),
        None => crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS_DEFAULT
            .get()
            .clone()
            .into_obj(),
    };
    lean_types::Prod::<Obj, Obj>::new(inst, c).into_obj()
}

/// `addConstAsync`'s private nested constants (`_lam_6`, given the `TypeName` instance).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_6")]
pub fn aca_lam_6(inst: Obj, v: Obj) -> Obj {
    use lean_types::lean::environment::{ConstPromiseValApi, VisibilityMapApi};
    let c = match LOption::<lean_types::lean::environment::ConstPromiseVal>::from_obj(v).get() {
        Some(v) => v.nested_consts().private().clone().into_obj(),
        None => crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS_DEFAULT
            .get()
            .clone()
            .into_obj(),
    };
    lean_types::Prod::<Obj, Obj>::new(inst, c).into_obj()
}

/// `addConstAsync`'s exported `constInfo` (`_lam_7`, given the name and exported kind).
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_7", boxed)]
pub fn aca_lam_7(n: Obj, kind: u8, v: &Obj) -> Obj {
    use lean_types::lean::environment::ConstPromiseValApi;
    match LOption::<lean_types::lean::environment::ConstPromiseVal>::cast_ref(v).get() {
        Some(v) => v.exported_const_info().clone().into_obj(),
        None => mk_fallback_const_info(Name::from_obj(n), kind_of_u8(kind)).into_obj(),
    }
}

/// `addConstAsync`'s exported `constInfo` of a theorem exported as an axiom (`_lam_8`, given the
/// name, kind and `isUnsafe := false`): determined by the signature alone.
#[lean_obj::lean_export("Lean.Environment.addConstAsync._lam_8", boxed)]
pub fn aca_lam_8(n: Obj, kind: u8, is_unsafe: u8, v: Obj) -> Obj {
    use lean_types::lean::declaration::{AxiomVal, AxiomValApi, ConstantInfoApi};
    match LOption::<lean_types::lean::declaration::ConstantVal>::from_obj(v).get() {
        Some(sig) => ConstantInfo::axiom_info(AxiomVal::mk(sig.clone(), is_unsafe != 0)).into_obj(),
        None => mk_fallback_const_info(Name::from_obj(n), kind_of_u8(kind)).into_obj(),
    }
}

static M_CANNOT_ADD_DECL: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("cannot add declaration "));

/// `Environment.addConstAsync env constName kind exportedKind? reportExts checkMayContain`: the
/// constant's signature, info and nested constants as tasks of promises the returned result commits,
/// the main environment knowing them, and the async environment for elaborating it.
#[lean_obj::lean_export("Lean.Environment.addConstAsync", io, boxed, repr(x2 = u8))]
pub fn add_const_async(
    env: LeanEnvironment,
    const_name: Name,
    kind: ConstantKind,
    exported_kind_q: LOption<lean_types::Boxed<ConstantKind>>,
    report_exts: bool,
    check_may_contain: bool,
) -> Result<
    lean_types::lean::environment::AddConstAsyncResult,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::environment::{
        AddConstAsyncResult, AddConstAsyncResultApi, AsyncConst, AsyncConstApi, AsyncConstantInfo,
        AsyncConstantInfoApi, AsyncContextApi, VisibilityMap, VisibilityMapApi,
    };
    if check_may_contain {
        if let Some(ctx) = env.async_ctx_q().get() {
            if !async_context_may_contain(ctx, &const_name) {
                let msg = format!(
                    "{}{} to environment as it is restricted to the prefix {}",
                    M_CANNOT_ADD_DECL.get().as_str(),
                    const_name,
                    ctx.decl_prefix(),
                );
                return Err(slean_init::system::init::system::io_error::user_error(
                    lean_obj::LString::new(&msg),
                ));
            }
        }
    }
    let before = journal::Before::of(&env).map(|before| {
        let exported = &exported_kind_q;
        let given = (report_exts, check_may_contain);
        let constant = journal::Constant::of(&const_name, kind, exported, given.0, given.1);
        (before, constant)
    });
    let kind_u8 = kind.clone() as u8;
    let sig_promise: lean_types::init::system::promise::Promise<Obj> =
        lean_types::externs::init::system::promise::new();
    let const_promise: lean_types::init::system::promise::Promise<Obj> =
        lean_types::externs::init::system::promise::new();
    let all_promise: lean_types::init::system::promise::Promise<Obj> =
        lean_types::externs::init::system::promise::new();
    let checked_promise: lean_types::init::system::promise::Promise<Obj> =
        lean_types::externs::init::system::promise::new();
    let sig_res = lean_types::externs::init::system::promise::result_q(&sig_promise).into_obj();
    let const_res = lean_types::externs::init::system::promise::result_q(&const_promise).into_obj();
    let n = || const_name.clone().into_obj();
    let sig = task_map_sync(
        aca_lam_4_pap(n(), Obj::boxed(kind_u8 as usize)).into_obj(),
        sig_res.clone(),
    );
    let info = task_map_sync(
        aca_lam_3_pap(n(), Obj::boxed(kind_u8 as usize)).into_obj(),
        const_res.clone(),
    );
    let priv_info = AsyncConstantInfo::mk(
        const_name.clone(),
        kind.clone(),
        lean_types::Task::from_obj(sig.clone()),
        lean_types::Task::from_obj(info),
    );
    let exts_q: LOption<lean_types::Task<LArray<Obj>>> = if report_exts {
        LOption::some(lean_types::Task::from_obj(task_map_sync(
            aca_lam_2_pap(env.clone().into_obj()).into_obj(),
            const_res.clone(),
        )))
    } else {
        LOption::none()
    };
    let inst = || ASYNC_CONSTS_TYPE_NAME.get().clone();
    let priv_aconsts = task_map_sync(aca_lam_6_pap(inst()).into_obj(), const_res.clone());
    let private_const = AsyncConst::mk(
        priv_info,
        exts_q.clone(),
        lean_types::Task::from_obj(priv_aconsts),
        false,
    );
    let exported_const = match exported_kind_q.get() {
        None => None,
        Some(ek) => {
            let ek_u8 = lean_obj::Value::as_obj(ek).unbox().unwrap_or(0) as u8;
            let info = if kind_u8 == ConstantKind::Thm as u8 && ek_u8 == ConstantKind::Axiom as u8 {
                task_map_sync(
                    aca_lam_8_pap(n(), Obj::boxed(ek_u8 as usize), Obj::boxed(0)).into_obj(),
                    sig_res.clone(),
                )
            } else {
                task_map_sync(
                    aca_lam_7_pap(n(), Obj::boxed(ek_u8 as usize)).into_obj(),
                    const_res.clone(),
                )
            };
            let pub_info = AsyncConstantInfo::mk(
                const_name.clone(),
                kind_of_u8(ek_u8),
                lean_types::Task::from_obj(sig.clone()),
                lean_types::Task::from_obj(info),
            );
            let pub_aconsts = task_map_sync(aca_lam_5_pap(inst()).into_obj(), const_res.clone());
            Some(AsyncConst::mk(
                pub_info,
                exts_q,
                lean_types::Task::from_obj(pub_aconsts),
                false,
            ))
        }
    };
    let env = register_const_added(env, const_name.clone());
    let map = env.async_consts_map().clone();
    let private = async_consts_add(map.private().clone(), private_const);
    let public = match exported_const {
        Some(c) => async_consts_add(map.public().clone(), c),
        None => map.public().clone(),
    };
    let checked = task_bind_core_e(
        lean_types::externs::init::system::promise::result_q(&checked_promise).into_obj(),
        aca_lam_0_pap(env.checked().clone().into_obj()).into_obj(),
        0,
        1,
        0,
    );
    let all = task_bind_core_e(
        lean_types::externs::init::system::promise::result_q(&all_promise).into_obj(),
        aca_lam_1_pap(env.all_realizations().clone().into_obj()).into_obj(),
        0,
        1,
        0,
    );
    let main_env = env
        .clone()
        .with_async_consts_map(VisibilityMap::mk(private, public))
        .with_checked(lean_types::Task::from_obj(checked))
        .with_all_realizations(lean_types::Task::from_obj(all));
    let async_env = enter_async(&const_name, env);
    let [main_env, async_env] = match before {
        Some((before, constant)) => before.split([main_env, async_env], constant),
        None => [main_env, async_env],
    };
    Ok(AddConstAsyncResult::mk(
        main_env,
        async_env,
        const_name,
        kind,
        exported_kind_q,
        lean_types::init::system::promise::Promise::from_obj(sig_promise.into_obj()),
        lean_types::init::system::promise::Promise::from_obj(const_promise.into_obj()),
        lean_types::init::system::promise::Promise::from_obj(checked_promise.into_obj()),
        all_promise,
    ))
}

// ----- AddConstAsyncResult commits (Lean source: src/Lean/Environment.lean) -----

fn commit_error(msg: String) -> lean_types::init::system::io_error::Error {
    slean_init::system::init::system::io_error::user_error(lean_obj::LString::new(&msg))
}
/// `toString` of a level-parameter list (`List.toString`): `[u, v]`.
fn names_str(l: &List<Name>) -> String {
    let parts: Vec<String> = l.iter().map(Name::to_string).collect();
    format!("[{}]", parts.join(", "))
}
/// `repr k` of a constant kind, pretty-printed at the default width.
fn kind_repr(k: ConstantKind) -> String {
    let f = ::lean_types::lean::environment::lean_inst_repr_constant_kind_repr::<
        crate::data::derive_rt::Rt,
    >(
        lean_types::lean::environment::ConstantKind::from_repr(k as u8),
        &Nat::small(0),
    );
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        Nat::small(0),
        Nat::small(0),
    )
    .as_str()
    .to_string()
}
/// `ConstantVal`'s derived `BEq`: name, level parameters and type (`Expr.eqv`).
fn constant_val_beq(a: &ConstantVal, b: &ConstantVal) -> bool {
    a.name() == b.name()
        && a.level_params().len() == b.level_params().len()
        && a.level_params()
            .iter()
            .zip(b.level_params().iter())
            .all(|(x, y)| x == y)
        && slean_leanobj::expr_eq::expr_eqv(a.r#type(), b.r#type())
}

/// `AddConstAsyncResult.commitSignature res sig`: resolves the signature promise, after checking
/// that `sig` names the constant.
pub fn commit_signature(
    res: lean_types::lean::environment::AddConstAsyncResult,
    sig: ConstantVal,
) -> Result<(), lean_types::init::system::io_error::Error> {
    journal::signed(&res, &sig);
    sign(res, sig)
}

fn sign(
    res: lean_types::lean::environment::AddConstAsyncResult,
    sig: ConstantVal,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::AddConstAsyncResultApi;
    if sig.name() != res.const_name() {
        return Err(commit_error(format!(
            "AddConstAsyncResult.commitSignature: constant has name {} but expected {}",
            sig.name(),
            res.const_name()
        )));
    }
    lean_types::externs::init::system::promise::resolve(sig, res.sig_promise());
    Ok(())
}

/// `AddConstAsyncResult.commitConst res env info? exportedInfo?`: resolves the constant promise
/// with the constant (found in `env` when not given) after checking it against the reserved
/// name, kind and signature.
pub fn commit_const(
    res: lean_types::lean::environment::AddConstAsyncResult,
    env: LeanEnvironment,
    info_q: LOption<ConstantInfo>,
    exported_info_q: LOption<ConstantInfo>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    journal::committed(&res, &env, [&info_q, &exported_info_q]);
    commit(res, env, info_q, exported_info_q)
}

fn commit(
    res: lean_types::lean::environment::AddConstAsyncResult,
    env: LeanEnvironment,
    info_q: LOption<ConstantInfo>,
    exported_info_q: LOption<ConstantInfo>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{
        AddConstAsyncResultApi, ConstPromiseVal, ConstPromiseValApi,
    };
    let info = match info_q.get() {
        Some(i) => i.clone(),
        None => match find_q(
            set_exporting(env.clone(), false),
            res.const_name().clone(),
            false,
        )
        .get()
        {
            Some(i) => i.clone(),
            None => {
                return Err(commit_error(format!(
                    "AddConstAsyncResult.commitConst: constant {} not found in async context",
                    res.const_name()
                )));
            }
        },
    };
    let val = crate::data::vocab::declaration::to_constant_val(&info);
    sign(res.clone(), val.clone())?;
    // As the compiled code does, the fields used below are taken and `res` released before the
    // checks: its main environment, whose tasks map the promises, is then freed before an
    // unresolved promise is (a dropped promise resolves to `none`, and live dependents would build
    // the fallback constant, which panics for an inductive).
    let (const_name, res_kind, exported_kind_q, sig_promise, const_promise) = (
        res.const_name().clone(),
        res.kind(),
        res.exported_kind_q().clone(),
        res.sig_promise().clone(),
        res.const_promise().clone(),
    );
    drop(res);
    let kind = constant_kind_of(&info);
    if res_kind != kind {
        return Err(commit_error(format!(
            "AddConstAsyncResult.commitConst: constant has kind {} but expected {}",
            kind_repr(kind),
            kind_repr(res_kind)
        )));
    }
    let sig: ConstantVal = ::lean_obj::retype(
        slean_init::system::init::system::promise::result_bang(::lean_obj::retype_ref(
            &sig_promise,
        ))
        .get()
        .clone(),
    );
    let lps = val.level_params();
    if !(lps.len() == sig.level_params().len()
        && lps
            .iter()
            .zip(sig.level_params().iter())
            .all(|(x, y)| x == y))
    {
        return Err(commit_error(format!(
            "AddConstAsyncResult.commitConst: constant has level params {} but expected {}",
            names_str(lps),
            names_str(sig.level_params())
        )));
    }
    if !slean_leanobj::expr_eq::expr_eqv(sig.r#type(), val.r#type()) {
        return Err(commit_error(format!(
            "AddConstAsyncResult.commitConst: constant has type {} but expected {}",
            slean_leanobj::print::dbg_to_string(val.r#type()).as_str(),
            slean_leanobj::print::dbg_to_string(sig.r#type()).as_str()
        )));
    }
    let exported = match exported_info_q.get() {
        Some(e) => {
            if !constant_val_beq(&crate::data::vocab::declaration::to_constant_val(e), &val) {
                return Err(commit_error(
                    "AddConstAsyncResult.commitConst: exported constant has different signature"
                        .to_string(),
                ));
            }
            e.clone()
        }
        None => {
            if exported_kind_q.get().is_none() {
                info.clone()
            } else {
                match find_q(set_exporting(env.clone(), true), const_name.clone(), false).get() {
                    Some(e) => e.clone(),
                    None => info.clone(),
                }
            }
        }
    };
    let exts = env.base().private().extensions().clone();
    let nested = env.async_consts_map().clone();
    let v = ConstPromiseVal::mk(info, exported, exts, nested);
    lean_types::externs::init::system::promise::resolve(v, &const_promise);
    Ok(())
}

lean_obj::import! {
    pap fn cce_lam_0_pap(promise: Obj) -> Closure =
        "l_Lean_Environment_AddConstAsyncResult_commitCheckEnv___lam__0___boxed" / 3;
    pap fn cce_lam_1_pap(promise: Obj, env: Obj, then: Obj) -> Closure =
        "l_Lean_Environment_AddConstAsyncResult_commitCheckEnv___lam__1___boxed" / 5;
}

/// `commitCheckEnv`'s `_lam_0` (given `allRealizationsPromise`): resolves it with the
/// environment's realizations.
#[lean_obj::lean_export(
    "Lean.Environment.AddConstAsyncResult.commitCheckEnv._lam_0",
    world,
    boxed
)]
pub fn cce_lam_0(promise: &Obj, v: Obj) -> Obj {
    let p = lean_types::init::system::promise::Promise::<Obj>::cast_ref(promise);
    lean_types::externs::init::system::promise::resolve(v, p);
    Obj::boxed(0)
}

/// `commitCheckEnv`'s `_lam_1` (given `checkedEnvPromise`, the environment and `_lam_0`): resolves
/// the promise with the checked kernel environment, then chains the environment's realizations to
/// `_lam_0`.
#[lean_obj::lean_export(
    "Lean.Environment.AddConstAsyncResult.commitCheckEnv._lam_1",
    world,
    boxed
)]
pub fn cce_lam_1(promise: &Obj, env: Obj, then: Obj, kenv: Obj) -> Obj {
    let p = lean_types::init::system::promise::Promise::<Obj>::cast_ref(promise);
    lean_types::externs::init::system::promise::resolve(kenv, p);
    let env = LeanEnvironment::from_obj(env);
    slean_init::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(env.all_realizations().clone()),
        then,
        Nat::small(0),
        true,
    );
    Obj::boxed(0)
}

/// `AddConstAsyncResult.commitCheckEnv res env`: commits the constant from `env` unless it was,
/// then resolves the checked-environment and realization promises once `env`'s kernel check and
/// realizations finish.
#[lean_obj::lean_export("Lean.Environment.AddConstAsyncResult.commitCheckEnv", io, boxed)]
pub fn commit_check_env(
    res: lean_types::lean::environment::AddConstAsyncResult,
    env: LeanEnvironment,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::AddConstAsyncResultApi;
    journal::checked(res.async_env(), &env);
    let then = cce_lam_0_pap(res.all_realizations_promise().clone().into_obj());
    let chain = cce_lam_1_pap(
        res.checked_env_promise().clone().into_obj(),
        env.clone().into_obj(),
        then.into_obj(),
    );
    if !slean_init::system::init::system::promise::is_resolved(::lean_obj::retype_ref(
        res.const_promise(),
    )) {
        commit(res.clone(), env.clone(), LOption::none(), LOption::none())?;
    }
    slean_rt::task_reads::by_ports(|| {
        slean_init::system::init::system::io::base_io_chain_task(
            ::lean_obj::retype(env.checked().clone()),
            chain.into_obj(),
            Nat::small(0),
            true,
        )
    });
    Ok(())
}

// ----- `Environment.ofKernelEnv`, `OLeanLevel`'s `Ord` (Lean source: src/Lean/Environment.lean) -----

/// `Environment.ofKernelEnv env`: `{ base.private := env, base.public := env,
/// importRealizationCtx? := none }`, every other field its default.
pub fn of_kernel_env(env: KernelEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{VisibilityMap, VisibilityMapApi};
    let consts = crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS_DEFAULT
        .get()
        .clone();
    let exts = env.extensions().clone();
    let checked = lean_obj::LTask::pure(env.clone());
    let decl_change_log =
        crate::lean_globals::lean::environment::INST_INHABITED_DECL_CHANGE_LOG_DEFAULT
            .get()
            .clone()
            .into_obj();
    lean_types::compat::lean_env_mk(
        VisibilityMap::mk(env.clone(), env),
        exts,
        Task::from_obj(checked.into_obj()),
        VisibilityMap::mk(consts.clone(), consts),
        LOption::none(),
        LOption::none(),
        // an empty `NameMap` (`Std.DTreeMap.Internal.Impl.leaf`)
        Obj::boxed(1),
        Task::from_obj(lean_obj::LTask::pure(Obj::boxed(1)).into_obj()),
        false,
        false,
        LOption::none(),
        decl_change_log,
        Nat::small(0),
        PersistentHashMap::<Name, Nat>::empty().into_obj(),
        Nat::small(0),
    )
}

/// The `Kernel.Environment` of no module, with the constants `constants` and the extension states `exts`.
pub(super) fn kernel_env_of(
    constants: lean_types::lean::const_map::ConstMap,
    quot_init: bool,
    exts: LArray<Obj>,
    trust_level: u32,
) -> KernelEnvironment {
    use lean_types::lean::environment::{Diagnostics, DiagnosticsApi};
    use slean_rt::containers::HashMapExt;
    let header = lean_types::compat::env_header_mk(
        trust_level,
        Name::anonymous(),
        false,
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        HashMap::<Name, Nat>::empty(),
        LArray::new(),
        LArray::new(),
    );
    let ext_gens = crate::env::environment::ensure_gens_array_size_port(LArray::new());
    lean_types::compat::kernel_env_mk(
        constants,
        quot_init,
        Diagnostics::mk(PersistentHashMap::<Name, Nat>::empty().into_obj(), false),
        slean_rt::containers::const_map::empty_const_mod_idx(),
        exts.clone(),
        exts,
        ext_gens,
        Nat::small(0),
        header,
    )
}

/// `mkEmptyEnvironment trustLevel`: an environment with only the initial extension states, its
/// constant map switched to stage 2 (as `finalizeImport` leaves it), fails while initializing.
#[lean_obj::lean_export("Lean.mkEmptyEnvironment", io, boxed)]
pub fn mk_empty_environment(trust_level: u32) -> Result<LeanEnvironment, ExtIoError> {
    if lean_types::externs::init::system::io::initializing() {
        return Err(ext_io_user_error(
            "environment objects cannot be created during initialization",
        ));
    }
    let exts = env_ext_mk_initial_ext_states()?;
    // `SMap.empty.switch` up to v4.36, v4.37's `{}` (`ConstMap`).
    let constants = slean_rt::containers::const_map::empty();
    let kenv = kernel_env_of(constants, false, exts, trust_level);
    // `{ base := .const kenv, importRealizationCtx? := none }`
    Ok(of_kernel_env(kenv))
}

// ----- `Environment.realizeValue` (Lean source: src/Lean/Environment.lean) -----

/// The values realized in the imported constants' realization context, in place of Lean's
/// `NameMap (PHashMap α (Task Dynamic))` in its `realizeMapRef`, which only `realizeValue`
/// reads ("there are no other accesses to `private realizeMapRef` outside this function",
/// Environment.lean): 64 parts by the key's hash, each locked on its own. Lean's map is one
/// value behind one reference, taken for every key realized; with 40 threads building
/// `exact?`'s tree, each realizing `getFunInfo` for the heads it meets (56% of 80,000
/// `realizeValue` calls on `import Mathlib` were keys seen for the first time), the threads
/// spent 43% of all cycles yielding on that reference.
///
/// The reference holds the parts as an external object (`lean_obj::external`, spec 003 FR15),
/// which a compactor (`--incr-save`'s snapshots, import images) writes as Lean's map of the same
/// keys and tasks ([`RealizedValues::lean_map`]). A thread finds the parts of a reference through
/// its own [`REALIZE_PARTS`] entry (the reference is read once), so a lookup touches neither the
/// reference nor any object other threads count. Lean code that reads the reference itself finds
/// Lean's map in it, which replaces the parts for good ([`put_realized_as_lean_map`]).
struct RealizeParts {
    parts: Box<[crate::sync::Mutex<RealizePart>]>,
    /// In a table one command or tactic has of its own ([`own_realizations`]), the maps it keeps in
    /// place of the ones its environment's own constants have ([`own_local_map`]): by the address of
    /// the shared reference, which the entry holds.
    locals: Option<crate::sync::Mutex<std::collections::HashMap<usize, OwnMap>>>,
}

/// A shared reference to a map of derived facts, and the command's own in its place.
struct OwnMap {
    _shared: lean_obj::Shared<Obj>,
    own: lean_obj::Shared<Obj>,
}

/// One part: the keys (with their type's name) and their tasks, by hash, and the `BEq` and
/// `Hashable` instances of the key types it holds, with which Lean's map is rebuilt.
#[derive(Default)]
struct RealizePart {
    entries: slean_base::hash::table::FxHashMap<u64, Vec<RealizeEntry>>,
    insts: Vec<RealizeInsts>,
    /// Lean's map holds them instead now, in the reference: no more are added here.
    moved: bool,
}

struct RealizeEntry {
    type_name: lean_obj::Shared<Name>,
    key: lean_obj::Shared<Obj>,
    task: lean_obj::Shared<Obj>,
}

struct RealizeInsts {
    type_name: lean_obj::Shared<Name>,
    beq: lean_obj::Shared<Obj>,
    hashable: lean_obj::Shared<Obj>,
}

const REALIZE_PARTS_COUNT: usize = 64;

impl lean_obj::external::ExternalValue for RealizeParts {
    fn compact_as(&self) -> Option<Obj> {
        Some(self.values().lean_map())
    }
}

impl RealizeParts {
    fn new() -> Self {
        RealizeParts {
            parts: (0..REALIZE_PARTS_COUNT)
                .map(|_| crate::sync::Mutex::new(RealizePart::default()))
                .collect(),
            locals: None,
        }
    }

    /// A table that keeps its own maps for the constants its environment declares too.
    fn own() -> Self {
        RealizeParts {
            locals: Some(Default::default()),
            ..RealizeParts::new()
        }
    }

    /// Every part, locked: no key is added meanwhile.
    fn locked(&self) -> Vec<crate::sync::MutexGuard<'_, RealizePart>> {
        self.parts
            .iter()
            .map(|p| p.lock().unwrap_or_else(|e| e.into_inner()))
            .collect()
    }

    /// What the parts hold now, for Lean's map ([`RealizedValues::lean_map`]).
    fn values(&self) -> RealizedValues {
        // (one locking for the types, the entries and the count: a value of a new type realized
        // between two of them was counted with no type to go under, and Lean's map went in
        // without it, its count check passing on the later snapshot)
        let locked = self.locked();
        let mut values = RealizedValues::default();
        for part in &locked {
            for i in &part.insts {
                if !values
                    .types
                    .iter()
                    .any(|t| &t.type_name == i.type_name.get())
                {
                    values.types.push(RealizedValuesOf {
                        type_name: i.type_name.get().clone(),
                        beq: i.beq.get().clone(),
                        hashable: i.hashable.get().clone(),
                        entries: Vec::new(),
                    });
                }
            }
        }
        for part in &locked {
            // (by their hashes: a node of Lean's map keeps those that share one in the order in which they came)
            for e in slean_base::hash::table::by_key(&part.entries)
                .into_iter()
                .flat_map(|(_, es)| es)
            {
                values.count += 1;
                let mut types = values.types.iter_mut();
                if let Some(t) = types.find(|t| &t.type_name == e.type_name.get()) {
                    let (key, task) = (e.key.get().clone(), e.task.get().clone());
                    t.entries.push((key, task));
                }
            }
        }
        values
    }

    /// The values of a key whose hash is `h`, of the type `type_name`, from the `compared`th entry of that
    /// hash on; or, when there is no more of them, a new promise's task inserted for it. `None` once
    /// Lean's map holds them.
    fn next(&self, h: u64, compared: usize, asked: &Asked<'_>) -> Option<Next> {
        let part = &self.parts[(h % REALIZE_PARTS_COUNT as u64) as usize];
        let mut part = part
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let part = &mut *part;
        if part.moved {
            return None;
        }
        let entries = part.entries.entry(h).or_default();
        if entries.len() > compared {
            let of_its_type = |e: &&RealizeEntry| e.type_name.get() == asked.type_name;
            let more = entries[compared..].iter().filter(of_its_type);
            let more = more.map(|e| (e.key.get().clone(), e.task.get().clone()));
            return Some(Next::Compare(more.collect(), entries.len()));
        }
        let prom: lean_types::init::system::promise::Promise<Obj> =
            lean_types::externs::init::system::promise::new();
        let t = slean_init::system::init::system::promise::result_bang(&prom);
        entries.push(RealizeEntry {
            type_name: lean_obj::Shared::new(asked.type_name.clone()),
            key: lean_obj::Shared::new(asked.key.clone()),
            task: lean_obj::Shared::new(t.into_obj()),
        });
        let known = |i: &RealizeInsts| i.type_name.get() == asked.type_name;
        if !part.insts.iter().any(known) {
            part.insts.push(RealizeInsts {
                type_name: lean_obj::Shared::new(asked.type_name.clone()),
                beq: lean_obj::Shared::new(asked.beq.clone().into_obj()),
                hashable: lean_obj::Shared::new(asked.hashable.clone().into_obj()),
            });
        }
        Some(Next::Inserted(prom))
    }
}

/// A key whose value is asked for, with its type's name and instances.
pub struct Asked<'a> {
    pub type_name: &'a Name,
    pub key: &'a Obj,
    pub beq: &'a lean_types::init::prelude::BEq<Obj>,
    pub hashable: &'a lean_types::init::prelude::Hashable<Obj>,
}

impl Asked<'_> {
    /// The key's task, or a new promise's task inserted for it: exactly one promise per key, as Lean's map
    /// gives; `None` once Lean's map holds the values. `next` is [`RealizeParts::next`] of its table's
    /// parts. The key's own `hash` and `==`, a user's perhaps, run while nothing is borrowed or
    /// locked: an error in them leaves such things as they are (spec 015 FR90).
    fn slot(
        &self,
        mut next: impl FnMut(u64, usize, &Asked<'_>) -> Option<Next>,
    ) -> Option<RealizeSlot> {
        use lean_types::init::prelude::{BEqApi, HashableApi};
        // `hash key`: a `UInt64`, boxed
        let h = Closure::cast_ref(self.hashable.hash()).apply1(self.key.clone());
        let h = h.ctor().map_or(0, |c| c.u64(0));
        let mut compared = 0;
        loop {
            match next(h, compared, self)? {
                Next::Inserted(prom) => return Some(RealizeSlot::Inserted(prom)),
                Next::Compare(entries, seen) => {
                    compared = seen;
                    for (known, task) in entries {
                        let beq = Closure::cast_ref(self.beq.beq());
                        if beq.apply2(self.key.clone(), known).unbox() == Some(1) {
                            return Some(RealizeSlot::Found(task));
                        }
                    }
                }
            }
        }
    }
}

/// What [`RealizeParts::next`] answers.
enum Next {
    /// Keys to compare the one asked for with, each with its task; so many entries were seen.
    Compare(Vec<(Obj, Obj)>, usize),
    Inserted(lean_types::init::system::promise::Promise<Obj>),
}

/// What [`RealizeParts`] held at one moment.
#[derive(Default)]
struct RealizedValues {
    types: Vec<RealizedValuesOf>,
    count: usize,
}

/// The keys of one type, with their tasks.
struct RealizedValuesOf {
    type_name: Name,
    beq: Obj,
    hashable: Obj,
    entries: Vec<(Obj, Obj)>,
}

impl RealizedValues {
    /// Lean's map of them, `NameMap (PHashMap α (Task Dynamic))`: what Lean's `realizeValue` would have
    /// put in the reference. The keys' own `hash` and `==` run here, a user's perhaps, which must not
    /// find a lock held: an error leaves them as they are (spec 015 FR90).
    fn lean_map(self) -> Obj {
        use lean_types::init::prelude::{BEq, Hashable};
        let mut m = NameMapOf::<Obj>::empty();
        for t in self.types {
            let (beq, hashable) = (
                BEq::<Obj>::from_obj(t.beq),
                Hashable::<Obj>::from_obj(t.hashable),
            );
            let mut m2 = PersistentHashMap::<Obj, Obj>::from_obj(
                PersistentHashMap::<Name, Obj>::empty().into_obj(),
            );
            for (key, task) in t.entries {
                m2 = crate::data::data::persistent_hash_map::insert(
                    beq.clone(),
                    hashable.clone(),
                    m2,
                    key,
                    task,
                );
            }
            m = m.insert(quick_cmp, t.type_name, m2.into_obj());
        }
        m.into_obj()
    }
}

/// spec 017 FR72: held while the values realized for an environment move into parts, and out of them for
/// good: Lean code that comes to their reference finds Lean's map in it.
static MOVING: crate::sync::Mutex<()> = crate::sync::Mutex::new(());

/// `{}` in a new reference, for a `RealizationContext`'s `realizeMapRef`: until Lean code reads or writes the
/// reference itself, [`realize_value`] may keep the values in parts ([`RealizeParts`]).
pub fn realize_map_ref() -> Obj {
    unsettled_table(NameMapOf::<Obj>::empty().into_obj())
}

/// A new reference that holds `v` until Lean code comes to it, then Lean's map.
fn unsettled_table(v: Obj) -> Obj {
    let table = lean_obj::monad::LeanRef::alloc(v);
    table.unsettled(Keeper::RealizedValues, put_realized_as_lean_map);
    table.as_obj().clone()
}

/// The commands' own tables ([`own_realizations`]) that Lean code came to, by address: each with its parts,
/// which keep the command's maps for its environment's constants. Nothing tells when a table goes,
/// so these stay: only a command that reads its table itself has one here.
static READ_BY_LEAN: crate::sync::Mutex<
    std::collections::BTreeMap<usize, [lean_obj::Shared<Obj>; 2]>,
> = crate::sync::Mutex::new(std::collections::BTreeMap::new());

/// spec 017 FR72: Lean code is about to read or write the reference `r` itself: when it holds the values
/// realized in parts, Lean's map of them takes their place, for good.
fn put_realized_as_lean_map(r: &Obj) {
    let table = lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("a marked ST.Ref");
    loop {
        let carrier = table.get();
        let values = realize_class().get(&carrier).map(RealizeParts::values);
        // (made without a lock: again if another value was realized meanwhile)
        let made = values.map(|v| (v.count, v.lean_map()));
        let _moving = MOVING.lock().unwrap_or_else(|e| e.into_inner());
        if !table.is_unsettled(Keeper::RealizedValues) {
            return;
        }
        if !table.get().ptr_eq(&carrier) {
            continue;
        }
        if let Some((parts, (count, map))) = realize_class().get(&carrier).zip(made) {
            let locals = parts.locals.is_some();
            let mut parts = parts.locked();
            let entries = |p: &crate::sync::MutexGuard<'_, RealizePart>| {
                p.entries.values().map(Vec::len).sum::<usize>()
            };
            if parts.iter().map(entries).sum::<usize>() != count {
                continue;
            }
            if locals {
                // (first: a thread that finds Lean's map looks here)
                let kept = [r, &carrier].map(|o| lean_obj::Shared::new(o.clone()));
                let mut read = READ_BY_LEAN.lock().unwrap_or_else(|e| e.into_inner());
                read.insert(r.addr(), kept);
            }
            table.set(map);
            parts.iter_mut().for_each(|p| p.moved = true);
        }
        table.settled(Keeper::RealizedValues);
        return;
    }
}

/// The class of the parts' external objects.
fn realize_class() -> lean_obj::external::ExternalClass<RealizeParts> {
    static CLASS: crate::sync::LazyLock<lean_obj::external::ExternalClass<RealizeParts>> =
        crate::sync::LazyLock::new(lean_obj::external::ExternalClass::of);
    *CLASS
}

use slean_base::session_cache::Fresh as _;
slean_base::session_cache! {
    /// This thread's last realization context with parts: its reference and the parts' object
    /// (held, so that neither address is reused while the entry lives). A `Kept` (spec 003 FR17:
    /// forgotten, not released, once regions were unmapped since), released when the cache resets
    /// for another session's work and when the worker goes idle; its thread's end leaves it alone,
    /// as the Lean runtime may be finalized by then (`ManuallyDrop`, spec 003 FR22).
    static REALIZE_PARTS: std::mem::ManuallyDrop<
        std::cell::RefCell<slean_rt::containers::regions::Kept<(Obj, Obj)>>,
    > = std::mem::ManuallyDrop::new(std::cell::RefCell::new(
        slean_rt::containers::regions::Kept::empty(),
    ));
}

/// spec 010 FR24: releases this thread's realization entry (the last realization context it used,
/// which keeps that context's realized constants alive), as a task manager worker goes idle.
fn release_thread_realize_parts() {
    let _ = REALIZE_PARTS.try_with(slean_base::session_cache::SessionCache::clear);
}

/// The realization reference `r`, read and written as it is: what is in it is the port's own, which
/// records what a realization reads by its name ([`Read::Realized`](slean_record::Read)): no read of a
/// cell another command may write (spec 043 FR19).
fn table_of(r: &lean_types::init::system::st::Ref<Obj, Obj>) -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(r.as_obj().clone()).expect("realizeMapRef: an IO.Ref")
}

/// spec 011 FR30: `save`, with nothing worked out for the constants that `env` imports, as right after its import. (All of
/// its environments have one table of that, and a snapshot can hold several of them.)
pub fn with_nothing_realized<R>(env: Option<&LeanEnvironment>, save: impl FnOnce() -> R) -> R {
    use lean_types::lean::environment::RealizationContextApi as _;
    let Some(ctx) = env.and_then(|env| env.import_realization_ctx_q().get()) else {
        return save();
    };
    let table = table_of(lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(
        ctx.realize_map_ref().as_obj(),
    ));
    let (own, realized) = (table.is_unsettled(Keeper::RealizedValues), table.get());
    table.set(NameMapOf::<Obj>::empty().into_obj());
    let saved = save();
    // (Lean code that came to the reference meanwhile has put a map of Lean's in it, for good)
    let _moving = MOVING.lock().unwrap_or_else(|e| e.into_inner());
    if table.is_unsettled(Keeper::RealizedValues) == own {
        table.set(realized);
    }
    saved
}

/// The realization reference's value, replaced by `f`'s ([`table_of`]).
fn table_modify(table: &lean_obj::monad::LeanRef<Obj>, f: impl FnOnce(Obj) -> Obj) {
    slean_rt::task_reads::by_ports(|| table.modify(f));
}

/// Installs parts in the realization reference `r` if it holds Lean's empty map, and makes them
/// this thread's entry; `None` when it holds a map Lean's code filled (`realizeValue` then works
/// on that map).
pub fn realize_parts_of(r: &lean_types::init::system::st::Ref<Obj, Obj>) -> Option<()> {
    let class = realize_class();
    let table = table_of(r);
    let v = table.get();
    let carrier = if class.get(&v).is_some() {
        v
    } else if v.unbox() == Some(1) {
        // Lean's empty `NameMap` (`Std.DTreeMap.Internal.Impl.leaf`): parts are put in its place,
        // unless another thread put something there meanwhile, or Lean code came to the reference (or
        // made it itself: it is not one of [`realize_map_ref`]'s)
        drop(v);
        let _moving = MOVING.lock().unwrap_or_else(|e| e.into_inner());
        if !table.is_unsettled(Keeper::RealizedValues) {
            return None;
        }
        table_modify(&table, |v| match v.unbox() {
            Some(1) => class.wrap(RealizeParts::new()),
            _ => v,
        });
        let v = table.get();
        class.get(&v)?;
        v
    } else {
        return None;
    };
    static IDLE: crate::sync::Once = crate::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release_thread_realize_parts));
    let old = REALIZE_PARTS.with_fresh(|c| {
        let mut c = c.try_borrow_mut().ok()?;
        Some(c.replace((r.as_obj().clone(), carrier)))
    });
    // released (or forgotten) outside the borrow
    drop(old);
    Some(())
}

/// What a key's part gives: the task realized or being realized for it, and whether this call
/// inserted it (the promise it then resolves).
pub enum RealizeSlot {
    Found(Obj),
    Inserted(lean_types::init::system::promise::Promise<Obj>),
}

/// [`Asked::slot`] in the parts of `r` (this thread's [`REALIZE_PARTS`] entry); `None` when this thread has
/// no parts for `r` too.
pub fn realize_slot(
    r: &lean_types::init::system::st::Ref<Obj, Obj>,
    asked: &Asked<'_>,
) -> Option<RealizeSlot> {
    asked.slot(|h, compared, asked| {
        let next = REALIZE_PARTS.try_with_fresh(|c| {
            // borrowed while looking up only (a `Task.get` may run other code on this thread)
            let c = c.try_borrow().ok()?;
            let (r0, carrier) = c.current()?;
            if !r0.ptr_eq(r.as_obj()) {
                return None;
            }
            realize_class().get(carrier)?.next(h, compared, asked)
        });
        next.ok().flatten()
    })
}

/// spec 034 FR15: `env` with a table of derived facts of its own, empty, for one command
/// or tactic: it sees none that another on the same environment derived, about an imported constant
/// or about one the environment declares ([`own_local_map`]), and leaves none. (Those the
/// environment holds as constants stay.)
pub fn own_realizations(env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{RealizationContext, RealizationContextApi as _};
    let Some(ctx) = env.import_realization_ctx_q().get().cloned() else {
        return env;
    };
    let ctx = RealizationContext::mk(
        ctx.env().clone(),
        ctx.opts().clone(),
        unsettled_table(realize_class().wrap(RealizeParts::own())),
    );
    env.with_import_realization_ctx_q(LOption::some(ctx))
}

/// spec 011 FR30: `env`, which slean goes on with, with a state for every extension registered by now, and so with the environment
/// that values are realized in for its imported constants: the same states each time, whoever asks. What a `mkInitial` threw is
/// the caller's to say: `env` can't be handed on.
pub fn states_since(env: LeanEnvironment) -> Result<LeanEnvironment, ExtIoError> {
    use lean_types::lean::environment::{RealizationContext, RealizationContextApi as _};
    if has_every_extension(&env) {
        return Ok(env);
    }
    let more = StatesSince::up_to_now(&env)?;
    more.forget_others(env.async_consts_map().private().rev_list());
    let ctx = env.import_realization_ctx_q().get().map(|ctx| {
        // (`RealizationContext` is private: its saved environment is one)
        let saved = LeanEnvironment::cast_ref(ctx.env().as_obj()).clone();
        RealizationContext::mk(
            lean_types::init::core::NonScalar::from_obj(more.in_environment(saved).into_obj()),
            ctx.opts().clone(),
            ctx.realize_map_ref().clone(),
        )
    });
    Ok((more.in_environment(env)).with_import_realization_ctx_q(LOption::from_option(ctx)))
}

/// spec 011 FR30: `env`, that of a file's next command, as [`states_since`] gives it. Where a state can't be made it stays as it
/// is, and whoever asks for that state is told as in stock Lean, by a panic: that isn't tried again at every command, but once
/// something else was registered.
pub(crate) fn states_for_next_command(env: LeanEnvironment) -> LeanEnvironment {
    let threw = |s: std::sync::Arc<StatesSince>| {
        s.first + s.states.len() < s.registered && s.registered == env_extension_count()
    };
    if StatesSince::known(&env).is_some_and(threw) {
        return env;
    }
    states_since(env.clone()).unwrap_or(env)
}

/// A map of constants by their names: its nodes.
type ConstNodes = lean_types::lean_std::data::d_tree_map::internal::def::Impl<Name, AsyncConst>;

/// The states that a session's environments get of the extensions registered since their import, by another import's modules: the
/// initial ones, with no entries. They're made once for each import, as an import makes its own once (`mkInitial` can make a
/// reference cell, or throw), and known by the address of its list of module data, which all its environments share.
struct StatesSince {
    /// The list, held: nothing else gets its address meanwhile.
    _module_data: regions::Kept<lean_obj::Shared<Obj>>,
    /// The number of extensions the import has states of.
    first: usize,
    /// The states of the next ones.
    states: Vec<lean_obj::Shared<Obj>>,
    /// How many were registered as these were made: more than have states where a `mkInitial` threw.
    registered: usize,
    /// What has these states so far, by the address of what it's made of, which is kept with it: nothing else gets that address.
    /// These are constants, lists of them and nodes of maps of them. They're shared: an environment's list goes on as the one that
    /// was there before it, and so does that of the constants below a constant. Each is made once.
    made: crate::sync::Mutex<regions::Kept<Made>>,
}

/// [`StatesSince::made`].
type Made = std::collections::HashMap<usize, [lean_obj::Shared<Obj>; 2]>;

impl StatesSince {
    /// What the session's imports have.
    fn all<R>(
        f: impl FnOnce(&mut std::collections::HashMap<usize, std::sync::Arc<Self>>) -> R,
    ) -> R {
        static ALL: lean_obj::session::SessionLocal<
            crate::sync::Mutex<std::collections::HashMap<usize, std::sync::Arc<StatesSince>>>,
        > = lean_obj::session::SessionLocal::new();
        ALL.with(|all| f(&mut all.lock().unwrap_or_else(|e| e.into_inner())))
    }

    /// What `env`'s import has so far.
    fn known(env: &LeanEnvironment) -> Option<std::sync::Arc<Self>> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        let at = header(env).module_data().as_obj().addr();
        // (two imports of no module can have the same list, and one of them fewer states)
        let has = extension_states(env).len();
        Self::all(|all| all.get(&at).filter(|s| s.first <= has).cloned())
    }

    /// What `env`'s import has, with a state for each extension registered by now. No lock is held while they're made: a
    /// `mkInitial` may come back here, by loading a Lake configuration, say. What was made before one threw is kept, so that
    /// each runs once, and nobody hears what one prints.
    fn up_to_now(env: &LeanEnvironment) -> Result<std::sync::Arc<Self>, ExtIoError> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        let header = header(env);
        let (first, mut states) = match Self::known(env) {
            Some(known) => (known.first, known.states.clone()),
            None => (extension_states(env).len(), Vec::new()),
        };
        // (in this order: another thread may register one meanwhile, which is in the first list before it's in the second)
        let registered = registered_extensions();
        let persistent: std::collections::HashSet<usize> = persistent_env_extensions_ref()
            .get()
            .iter()
            .filter_map(extension_index)
            .collect();
        let mut threw = None;
        for (i, ext) in (registered.iter().enumerate()).skip(first + states.len()) {
            let made = || made_initial_state(ext);
            let state = match crate::env::isolated_streams::unheard(made) {
                Ok(state) => state,
                Err(e) => {
                    threw = Some(e);
                    break;
                }
            };
            // (`setImportedEntries`: an array for each module)
            let none = || LArray::replicate(header.modules().len(), LArray::<Obj>::new());
            let state = match persistent.contains(&i) {
                true => PersistentEnvExtensionState::<Obj, Obj>::from_obj(state)
                    .with_imported_entries(none())
                    .into_obj(),
                false => state,
            };
            states.push(lean_obj::Shared::new(state));
        }
        let module_data = header.module_data().as_obj();
        let its = Self::all(|all| {
            let now = all.get(&module_data.addr()).filter(|s| s.first == first);
            if let Some(now) = now
                && now.states.len() >= states.len()
                && now.registered >= registered.len()
            {
                return now.clone();
            }
            // (what another thread put in meanwhile stays)
            let mut together = now.map_or_else(Vec::new, |now| now.states.clone());
            together.extend(states.into_iter().skip(together.len()));
            let its = std::sync::Arc::new(StatesSince {
                _module_data: regions::Kept::new(lean_obj::Shared::new(module_data.clone())),
                first,
                states: together,
                registered: registered.len(),
                made: Default::default(),
            });
            all.insert(module_data.addr(), its.clone());
            its
        });
        threw.map_or(Ok(its), Err)
    }

    /// `exts` with those that it lacks. (A state's place is its extension's index: an import that registered extensions
    /// itself has none of them in the modules' data, as in Lean, and so none of these either.)
    fn after(&self, exts: LArray<Obj>) -> LArray<Obj> {
        let Some(has) = exts.len().checked_sub(self.first) else {
            return exts;
        };
        let lacks = self.states.iter().skip(has);
        lacks.fold(exts, |exts, s| exts.push(s.get().clone()))
    }

    /// `env`, one of the import's, with them: in both kernel environments, with a generation for each extension that
    /// has them, in its modules' server and IR data, and in what its constants were made with.
    fn in_environment(self: &std::sync::Arc<Self>, env: LeanEnvironment) -> LeanEnvironment {
        use lean_types::lean::environment::KernelEnvironmentApi as _;
        let server = self.after(env.server_base_exts().clone());
        let add = self.function(|more, k| {
            let k = KernelEnvironment::from_obj(k);
            let ir = more.after(k.ir_base_exts().clone());
            let gens = ensure_gens_array_size_port(k.ext_gens().clone());
            k.update_extensions(|exts| more.after(exts))
                .with_ir_base_exts(ir)
                .with_ext_gens(gens)
                .into_obj()
        });
        let env = modify_checked_async(env, add).with_server_base_exts(server);
        let consts = env.async_consts_map().clone();
        let realized =
            self.function(|more, all| more.in_map(&ConstNodes::from_obj(all)).into_obj());
        let realized =
            task_map_core_e(realized, env.all_realizations().clone().into_obj(), 0, 1, 0);
        env.with_async_consts_map(lean_types::lean::environment::VisibilityMap::mk(
            self.in_constants(consts.private()),
            self.in_constants(consts.public()),
        ))
        .with_all_realizations(Task::from_obj(realized))
    }

    /// Lets go of what was made, unless some of it is of `consts`, the constants of the environment that's gone on with now: in an
    /// editor, each edit above makes others.
    fn forget_others(&self, consts: &List<AsyncConst>) {
        let at = consts.as_obj().addr();
        let made = || self.made.lock().unwrap_or_else(|e| e.into_inner());
        let has = || made().get().is_some_and(|made| made.contains_key(&at));
        if !consts.as_obj().is_scalar() && !has() {
            let _others = std::mem::take(&mut *made());
        }
    }

    /// What was made of `from`.
    fn made_of<T: Value>(&self, from: &impl Value) -> Option<T> {
        let mut made = self.made.lock().unwrap_or_else(|e| e.into_inner());
        let [_, now] = made.get()?.get(&from.as_obj().addr())?;
        Some(T::from_obj(now.get().clone()))
    }

    /// Keeps `now`, made of `from`. (No lock is held while it's made: that needs what's made of its parts.)
    fn keep<T: Value>(&self, from: &impl Value, now: T) -> T {
        let its = [from.as_obj(), now.as_obj()].map(|o| lean_obj::Shared::new(o.clone()));
        // (another thread may have made one, too, which goes: a free of a region waits for that, spec 003 FR17)
        regions::reading(|| {
            let mut made = self.made.lock().unwrap_or_else(|e| e.into_inner());
            made.get_or_insert_with(Made::default)
                .insert(from.as_obj().addr(), its);
        });
        now
    }

    /// `c` with them in the states that it was made with, and in those of the constants below it.
    fn in_constant(self: &std::sync::Arc<Self>, c: &AsyncConst) -> AsyncConst {
        if let Some(now) = self.made_of(c) {
            return now;
        }
        let exts = c.exts_q().get().map(|exts| {
            let after = self.function(|more, exts| more.after(LArray::from_obj(exts)).into_obj());
            Task::from_obj(task_map_core_e(after, exts.clone().into_obj(), 0, 1, 0))
        });
        let below = self.function(|more, below| {
            let consts = async_consts_of_dynamic(&below);
            if consts.size().is_zero() {
                return below;
            }
            let type_name = lean_types::Prod::<Name, Obj>::cast_ref(&below)
                .fst()
                .clone();
            lean_types::Prod::new(type_name, more.in_constants(&consts).into_obj()).into_obj()
        });
        let below = task_map_core_e(below, c.aconsts_impl().clone().into_obj(), 0, 1, 0);
        let now = c.clone().with_exts_q(LOption::from_option(exts));
        self.keep(c, now.with_aconsts_impl(Task::from_obj(below)))
    }

    /// `consts` with them in each constant.
    fn in_constants(self: &std::sync::Arc<Self>, consts: &AsyncConsts) -> AsyncConsts {
        let (mut own, mut left) = (Vec::new(), consts.rev_list().clone());
        let mut now = loop {
            if let Some(now) = self.made_of(&left) {
                break now;
            }
            let lean_types::containers::ListView::Cons { head, tail } = left.view() else {
                let none =
                    crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS.get();
                break lean_types::init::prelude::InhabitedApi::default(none).clone();
            };
            let (head, tail) = (head.clone(), tail.clone());
            own.push((std::mem::replace(&mut left, tail), head));
        };
        for (list, c) in own.into_iter().rev() {
            now = self.keep(&list, async_consts_add(now, self.in_constant(&c)));
        }
        now
    }

    /// The map `all` with them in each constant.
    fn in_map(self: &std::sync::Arc<Self>, all: &ConstNodes) -> ConstNodes {
        use lean_types::lean_std::data::d_tree_map::internal::def::ImplView;
        let ImplView::Inner { size, k, v, l, r } = all.view() else {
            return all.clone();
        };
        if let Some(now) = self.made_of(all) {
            return now;
        }
        let (l, r) = (self.in_map(l), self.in_map(r));
        self.keep(
            all,
            ConstNodes::inner(size.clone(), k.clone(), self.in_constant(v), l, r),
        )
    }

    /// `f` of these states and of its argument.
    fn function(self: &std::sync::Arc<Self>, f: fn(&std::sync::Arc<Self>, Obj) -> Obj) -> Obj {
        let more = self.clone();
        Closure::from_fn(1, move |mut args| f(&more, args.remove(0))).into_obj()
    }
}

/// The states of the extensions in `env`, by their indices.
fn extension_states(env: &LeanEnvironment) -> &LArray<Obj> {
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    env.base().private().extensions()
}

/// Whether `env` has a state for `ext`.
pub(crate) fn has_state<S: Value>(env: &LeanEnvironment, ext: &EnvExtension<S>) -> bool {
    ext_index(ext, extension_states(env)).is_some()
}

/// spec 011 FR30: whether `env` has a state for every extension registered by now.
pub fn has_every_extension(env: &LeanEnvironment) -> bool {
    extension_states(env).len() >= env_extension_count()
}

/// spec 011 FR30: `renv`, the environment in which `env` realizes values for a constant declared before another import's
/// modules registered extensions, with the states that `env` got of these ([`states_since`]).
fn with_states_since(renv: LeanEnvironment, env: &LeanEnvironment) -> LeanEnvironment {
    if extension_states(&renv).len() >= extension_states(env).len() {
        return renv;
    }
    match StatesSince::known(&renv) {
        Some(more) => more.in_environment(renv),
        None => renv,
    }
}

/// spec 011 FR30: `consts`, realized for a constant of `env`, where that was before extensions were registered that `env` got
/// the states of: with these states.
fn realized_with_states_since(consts: List<AsyncConst>, env: &LeanEnvironment) -> List<AsyncConst> {
    let now = extension_states(env).len();
    let lacks = |c: &AsyncConst| {
        let exts = c.exts_q().get();
        exts.is_some_and(|exts| exts.try_get().is_none_or(|exts| exts.len() < now))
    };
    if !consts.iter().any(lacks) {
        return consts;
    }
    match StatesSince::known(env) {
        Some(more) => List::from_vec(consts.iter().map(|c| more.in_constant(c)).collect()),
        None => consts,
    }
}

/// Where `env`'s table of derived facts is a command's own ([`own_realizations`]), that command's own map
/// in place of the one `ctx`, the context of a constant the environment declares, shares with every
/// command on it. `None` elsewhere.
fn own_local_map(
    env: &LeanEnvironment,
    ctx: &lean_types::lean::environment::RealizationContext,
) -> Option<Obj> {
    use lean_types::lean::environment::RealizationContextApi as _;
    let imports = env.import_realization_ctx_q().get()?;
    let r =
        lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(imports.realize_map_ref().as_obj());
    let mut carrier = table_of(r).get();
    if realize_class().get(&carrier).is_none() {
        let read = READ_BY_LEAN.lock().unwrap_or_else(|e| e.into_inner());
        carrier = read.get(&r.as_obj().addr())?[1].get().clone();
    }
    let locals = realize_class().get(&carrier)?.locals.as_ref()?;
    let shared = ctx.realize_map_ref().as_obj();
    let mut locals = locals
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let own = locals.entry(shared.addr()).or_insert_with(|| OwnMap {
        _shared: lean_obj::Shared::new(shared.clone()),
        own: lean_obj::Shared::new(realize_map_ref()),
    });
    Some(own.own.get().clone())
}

/// `realize realizeEnv ctx.opts` for `forConst`, its result resolving `prom`.
fn run_realization(
    env: &LeanEnvironment,
    for_const: Name,
    ctx: &lean_types::lean::environment::RealizationContext,
    realize: &Obj,
    prom: &lean_types::init::system::promise::Promise<Obj>,
) -> Obj {
    use lean_types::lean::environment::RealizationContextApi;
    let imported = is_imported_const(env, &for_const);
    // `RealizationContext` is private: its saved environment is one
    let renv = LeanEnvironment::from_obj(ctx.env().clone().into_obj());
    let renv = with_states_since(renv, env);
    // realizations may recursively realize other constants for `forConst`
    let local = local_realization_ctxs(&renv)
        .clone()
        .insert(quick_cmp, for_const, ctx.clone());
    let renv = renv
        .with_local_realization_ctx_map(local.into_obj())
        .with_import_realization_ctx_q(env.import_realization_ctx_q().clone());
    // (what's made there has a journal of its own, also what's made on the way to a value that's none itself: another command can ask for it)
    let renv = match journal::is_kept(env) {
        true => journal::aside(renv),
        false => renv,
    };
    let (renv, opts) = (renv.into_obj(), ctx.opts().clone().into_obj());
    let run = || Closure::cast_ref(realize).apply3(renv, opts, Obj::boxed(0));
    let res = match imported {
        true => run(),
        false => {
            let (res, of) = slean_record::noting(run);
            if let Some(of) = of {
                note_made_of(&res, of);
            }
            res
        }
    };
    lean_types::externs::init::system::promise::resolve(res.clone(), prom);
    res
}

/// spec 043 FR27: what the values realized for a file's own constants were made of, by their addresses, each with the value:
/// nothing else is at that address meanwhile.
type MadeOf =
    std::collections::HashMap<usize, (lean_obj::Shared<Obj>, std::sync::Arc<slean_record::Noted>)>;
static MADE_OF: lean_obj::session::SessionLocal<
    crate::sync::Mutex<slean_rt::containers::regions::Kept<MadeOf>>,
> = lean_obj::session::SessionLocal::new();

/// `v`, a value just realized for a constant of the file, was made of `of`.
pub fn note_made_of(v: &Obj, of: std::sync::Arc<slean_record::Noted>) {
    // (what goes, and what's asked whether anybody else has it, may lie in a region that another thread frees: that waits, spec 003 FR17)
    regions::reading(|| {
        let mut gone = Vec::new();
        MADE_OF.with(|all| {
            let mut all = all.lock().unwrap_or_else(|e| e.into_inner());
            let all = all.get_or_insert_with(MadeOf::new);
            if all.len().is_power_of_two() {
                // (those that nothing else has any more)
                gone.extend(
                    all.extract_if(|_, (v, _)| v.get().is_likely_unshared())
                        .map(|(_, x)| x),
                );
            }
            gone.extend(all.insert(v.addr(), (lean_obj::Shared::new(v.clone()), of)));
        });
        // (behind the lock)
        drop(gone);
    });
}

/// What the value `v` was made of, if that was noted ([`note_made_of`]).
fn made_of(v: &Obj) -> Option<std::sync::Arc<slean_record::Noted>> {
    MADE_OF.with(|all| {
        let all = all.lock().unwrap_or_else(|e| e.into_inner());
        let of = all.current().and_then(|all| all.get(&v.addr()));
        of.map(|(_, of)| of.clone())
    })
}

/// Whether something that's been worked out for the constant whose context is `ctx` needn't be what others would have got, had they asked
/// first: it's a program's ([`realize_const_of_a_program`]), or nobody noted what it was made of. (What's still being worked out isn't a
/// command's that has ended.)
pub fn worked_out_by_a_program(ctx: &RealizationContext) -> bool {
    use lean_types::lean::environment::RealizationContextApi as _;
    let is_a_program_s = |task: &Obj| {
        let v = lean_obj::LTask::<Obj>::cast_ref(task).try_get();
        v.is_some_and(|v| made_of(v).is_none_or(|of| of.is_volatile()))
    };
    let r = lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(ctx.realize_map_ref().as_obj());
    NameMapOf::<Obj>::cast_ref(&table_of(r).get()).foldl(false, |found, _, of_a_type| {
        let any = |found, _: &Obj, task: &Obj| found || is_a_program_s(task);
        slean_rt::containers::phash_map::foldl_obj(of_a_type, found, any)
    })
}

/// The command being elaborated is given `v`, which was realized for a constant of the file before: it has read what `v`
/// was made of, and nobody knows what where that wasn't noted (a loaded snapshot's values, and those of a program into
/// which Lean specialized `realizeValue`).
fn given_realized(v: &Obj) {
    if !slean_record::active() {
        return;
    }
    match made_of(v) {
        Some(of) => slean_record::given(&of),
        None => slean_record::record(Read::Volatile, 0),
    }
}

/// Which constants can have something realized in an environment (`localRealizationCtxMap`).
type Contexts = NameMapOf<RealizationContext>;

/// spec 043 FR27: the realization contexts below an edit, for the environments that are given back. Lean keeps with each
/// constant the environment it was declared in, and works out in it what is asked of the constant later. Each context of
/// a constant below the edit is made again: its environment has the edited constants as they are now, and nothing is
/// worked out in it yet.
pub struct LaterContexts<'a> {
    /// Those above the end of the edited commands, as they were.
    old: Contexts,
    /// What stands for each map met so far, by its address, with the map itself, so that no other gets the address.
    made: std::cell::RefCell<std::collections::HashMap<usize, (Contexts, Contexts)>>,
    /// Puts the edited constants into an environment, but for its contexts.
    patch: &'a dyn Fn(&LeanEnvironment) -> Result<LeanEnvironment, String>,
}

impl<'a> LaterContexts<'a> {
    /// The state at the end of the edited commands was `before` and is `now`.
    pub fn new(
        before: &LeanEnvironment,
        now: &LeanEnvironment,
        patch: &'a dyn Fn(&LeanEnvironment) -> Result<LeanEnvironment, String>,
    ) -> Result<LaterContexts<'a>, String> {
        let old = local_realization_ctxs(before).clone();
        let now = local_realization_ctxs(now).clone();
        if old.size() != now.size()
            || !old.foldl(true, |all, k, _| all && now.contains(quick_cmp, k))
        {
            return Err(
                "other constants of the edited commands can have something realized".into(),
            );
        }
        let made = std::cell::RefCell::new([(old.as_obj().addr(), (old.clone(), now))].into());
        Ok(LaterContexts { old, made, patch })
    }

    /// `env`, of a command below the edit, with these.
    pub fn of(&self, env: LeanEnvironment) -> Result<LeanEnvironment, String> {
        let contexts_of = |ctx: &RealizationContext| {
            local_realization_ctxs(LeanEnvironment::cast_ref(ctx.env().as_obj())).clone()
        };
        let made = |of: &Contexts| {
            let made = self.made.borrow();
            made.get(&of.as_obj().addr()).map(|(_, now)| now.clone())
        };
        let mut at = local_realization_ctxs(&env).clone();
        let mut now = made(&at);
        // A context's environment has those that were there before it. So from the last one on they lead up to a map that
        // was met before, the one at the end of the edited commands if no other. The last ones are of the last constants;
        // where they aren't, all are looked through.
        let (consts, all) = (env.async_consts_map().private(), at.clone());
        let consts = consts
            .rev_list()
            .iter()
            .map(|c| c.const_info().name().clone());
        let every = || {
            all.foldl(Vec::new(), |mut names, name, _| {
                names.push(name.clone());
                names
            })
        };
        let mut names = consts.chain(std::iter::once_with(every).flatten());
        let (mut met, mut left) = (Vec::new(), Vec::new());
        while now.is_none() {
            let is_last =
                |(before, ..): &(Contexts, _, _)| before.size().add(&Nat::small(1)) == at.size();
            let Some(i) = met.iter().position(is_last) else {
                let Some(name) = names.next() else { break };
                if let Some(ctx) = at
                    .get(quick_cmp, &name)
                    .filter(|_| !self.old.contains(quick_cmp, &name))
                {
                    met.push((contexts_of(ctx), name, ctx.clone()));
                }
                continue;
            };
            let (before, name, ctx) = met.swap_remove(i);
            now = made(&before);
            left.push((std::mem::replace(&mut at, before), name, ctx));
        }
        let mut now = now.ok_or("a later command's realizations aren't the file's")?;
        while let Some((at, name, ctx)) = left.pop() {
            let env = (self.patch)(LeanEnvironment::cast_ref(ctx.env().as_obj()))?;
            let env = env.with_local_realization_ctx_map(now.clone().into_obj());
            let ctx = RealizationContext::mk(
                lean_types::init::core::NonScalar::from_obj(env.into_obj()),
                ctx.opts().clone(),
                realize_map_ref(),
            );
            now = now.insert(quick_cmp, name, ctx);
            let made = (at.clone(), now.clone());
            self.made.borrow_mut().insert(at.as_obj().addr(), made);
        }
        Ok(env.with_local_realization_ctx_map(now.into_obj()))
    }
}

/// `Environment.realizeValue env forConst key realize` (its `BEq`, `Hashable` and `TypeName`
/// instances given): the value realized for `key` once per realization context, its task shared
/// by every later request; heartbeats are restored after (the realization's count is not
/// deterministic).
#[allow(clippy::too_many_arguments)]
pub fn realize_value(
    inst_beq: lean_types::init::prelude::BEq<Obj>,
    inst_hashable: lean_types::init::prelude::Hashable<Obj>,
    inst_type_name: lean_types::init::dynamic::TypeName<Obj>,
    env: LeanEnvironment,
    for_const: Name,
    key: Obj,
    realize: Obj,
) -> Result<Obj, ExtIoError> {
    use lean_types::lean::environment::RealizationContext;
    // `TypeName α` is a structure of one field: the type's name itself
    let type_name = Name::from_obj(inst_type_name.into_obj());
    let heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
    let imported = is_imported_const(&env, &for_const);
    let ctx: RealizationContext = if !imported {
        match local_realization_ctx(&env, &for_const) {
            Some(c) => c.clone(),
            None => {
                // v4.35 quotes the constant with ''.
                let q = "`";
                return Err(ext_io_user_error(&format!(
                    "trying to realize `{}` value but `enableRealizationsForConst` must be called \
                     for {q}{}{q} first",
                    type_name, for_const
                )));
            }
        }
    } else {
        match env.import_realization_ctx_q().get() {
            Some(c) => c.clone(),
            None => return Err(no_import_realizations()),
        }
    };
    // What a table has under a key stays there, and a step that lists what it asks has `ctx`, whose table that is, and the imports'
    // among its questions (spec 027 FR75).
    let res = slean_base::step::beside(|| {
        let asked = Asked {
            type_name: &type_name,
            key: &key,
            beq: &inst_beq,
            hashable: &inst_hashable,
        };
        realized(&env, for_const, &ctx, imported, &asked, &realize)
    });
    lean_types::externs::init::system::io::set_num_heartbeats(heartbeats);
    Ok(res)
}

/// The value for the key of `asked` in the table of the context `ctx` of `for_const`: the one that's there, or `realize`'s.
fn realized(
    env: &LeanEnvironment,
    for_const: Name,
    ctx: &RealizationContext,
    imported: bool,
    asked: &Asked<'_>,
    realize: &Obj,
) -> Obj {
    use lean_types::lean::environment::RealizationContextApi as _;
    let own = if imported {
        None
    } else {
        own_local_map(env, ctx)
    };
    let r = lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(
        own.as_ref().unwrap_or(ctx.realize_map_ref().as_obj()),
    );
    // The imported constants' context keeps its values in parts (`RealizeParts`), unless Lean's
    // code already filled its map. (Lean's `realizeValue` is the reference's only reader in the
    // source; the copies of its compiled code in other specializations ran only with a port
    // switched off or cross-checked, both deleted with the hybrid build, PLAN Phase 1 #4.)
    if imported {
        let slot = match realize_slot(r, asked) {
            Some(s) => Some(s),
            None => realize_parts_of(r).and_then(|()| realize_slot(r, asked)),
        };
        // parts this thread's entry could not hold (borrowed further up this thread's stack):
        // read through the reference
        let slot = slot.or_else(|| {
            let v = table_of(r).get();
            let parts = realize_class().get(&v)?;
            asked.slot(|h, compared, asked| parts.next(h, compared, asked))
        });
        if let Some(slot) = slot {
            return match slot {
                RealizeSlot::Found(t) => lean_obj::LTask::<Obj>::cast_ref(&t).get().clone(),
                RealizeSlot::Inserted(prom) => run_realization(env, for_const, ctx, realize, &prom),
            };
        }
    }
    let typed = |m: &Obj| -> Option<PersistentHashMap<Obj, Obj>> {
        NameMapOf::<Obj>::cast_ref(m)
            .get(quick_cmp, asked.type_name)
            .map(|v| PersistentHashMap::<Obj, Obj>::from_obj(v.clone()))
    };
    // an empty map has one representation whatever its key type
    let empty = || {
        PersistentHashMap::<Obj, Obj>::from_obj(PersistentHashMap::<Name, Obj>::empty().into_obj())
    };
    // The key's task in the map, else a new promise's, put in it if the reference still holds the
    // map it was made from: the reference is taken for a pointer test alone, and no code of the
    // key's instances runs while it is (every thread realizing a new key queued on the whole
    // insertion). The promise is made once the map lacks the key: (de)allocating it is expensive.
    let table = table_of(r);
    let mut prom: Option<lean_types::init::system::promise::Promise<Obj>> = None;
    let existing = loop {
        let snapshot = table.get();
        let m2 = typed(&snapshot).unwrap_or_else(empty);
        let found = crate::data::data::persistent_hash_map::find_q(
            asked.beq.clone(),
            asked.hashable.clone(),
            &m2,
            asked.key.clone(),
        );
        if let Some(t) = found.get() {
            break Some(t.clone());
        }
        let prom = prom.get_or_insert_with(lean_types::externs::init::system::promise::new);
        let m2 = crate::data::data::persistent_hash_map::insert(
            asked.beq.clone(),
            asked.hashable.clone(),
            m2,
            asked.key.clone(),
            slean_init::system::init::system::promise::result_bang(prom).into_obj(),
        );
        let mut built = Some(
            NameMapOf::<Obj>::from_obj(snapshot.clone())
                .insert(quick_cmp, asked.type_name.clone(), m2.into_obj())
                .into_obj(),
        );
        table_modify(&table, |m| match m.ptr_eq(&snapshot) {
            true => built.take().expect("built above"),
            false => m,
        });
        if built.is_none() {
            break None;
        }
    };
    match (existing, prom) {
        (None, Some(prom)) => run_realization(env, for_const, ctx, realize, &prom),
        // (another thread's: a promise of ours is dropped unresolved, one realization per key)
        (Some(t), _) => {
            let res = lean_obj::LTask::<Obj>::cast_ref(&t).get().clone();
            if !imported {
                given_realized(&res);
            }
            res
        }
        (None, None) => unreachable!("a key put without its promise"),
    }
}

// ----- `Environment.realizeConst` (Lean source: src/Lean/Environment.lean) -----
//
// Its realization result lives in a promise other branches read, and its kernel replay runs in
// tasks: every closure is a pap of the compiled code's own lambda (spec 003 FR13).

lean_obj::import! {
    pap fn rc_lam_3_pap(const_name: Obj, t: Obj, realize: Obj, tn_result: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__3___boxed" / 7;
}
// v4.36's other lambdas of `realizeConst` (v4.37 renumbered them, see below).

lean_obj::import! {
    pap fn rc_lam_0_pap(skip: Obj, old: Obj, exts: Obj, new_priv: Obj, kenv: Obj, do_check: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__0___boxed" / 7;
    pap fn rc_lam_1_pap(sync: Obj, exts: Obj, new_priv: Obj, kenv: Obj, do_check: Obj, new_checked: Obj, prio: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__1___boxed" / 8;
    pap fn rc_lam_2_pap(sync: Obj, exts: Obj, new_priv: Obj, new_checked: Obj, prio: Obj, old_checked: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__2___boxed" / 8;
    pap fn rc_lam_4_pap(new_priv: Obj) -> Closure = "l_Lean_Environment_realizeConst___lam__4" / 2;
    pap fn rc_lam_5_pap(ex_promise: Obj, kenv: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__5___boxed" / 4;
    pap fn rc_lam_6_pap(ex_promise: Obj, replay: Obj, env: Obj, do_check: Obj) -> Closure =
        "l_Lean_Environment_realizeConst___lam__6___boxed" / 6;
}

lean_obj::global! {
    /// `TypeName RealizeConstKey` (the key type's name).
    pub static TN_REALIZE_CONST_KEY: Obj =
        "l___private_Lean_Environment_0__Lean_Environment_instTypeNameRealizeConstKey";
    /// `TypeName RealizeConstResult`.
    pub static TN_REALIZE_CONST_RESULT: Obj =
        "l___private_Lean_Environment_0__Lean_Environment_instTypeNameRealizeConstResult";
    /// `BEq RealizeConstKey` (derived).
    pub static INST_BEQ_REALIZE_CONST_KEY: Obj =
        "l___private_Lean_Environment_0__Lean_Environment_instBEqRealizeConstKey";
    /// `Hashable RealizeConstKey` (derived).
    pub static INST_HASHABLE_REALIZE_CONST_KEY: Obj =
        "l___private_Lean_Environment_0__Lean_Environment_instHashableRealizeConstKey";
}

/// `realizeConst`'s `_lam_0`: `replayConsts.replayKernel skipExisting oldKEnv newKEnv exts
/// newPrivateConsts kenv doCheck`.
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_0", boxed)]
pub fn rc_lam_0(
    skip: u8,
    old: &Obj,
    exts: &Obj,
    new_priv: Obj,
    kenv: Obj,
    do_check: u8,
    new: &Obj,
) -> Obj {
    let (old, new) = (
        KernelEnvironment::cast_ref(old),
        KernelEnvironment::cast_ref(new),
    );
    let new_priv = List::from_obj(new_priv);
    let kenv = KernelEnvironment::from_obj(kenv);
    // spec 011 FR30: an extension that wasn't registered yet when this was realized, or when `kenv` was made, has no state there,
    // so there's nothing of it to replay (Lean's panics)
    let known = old.extensions().len().min(kenv.extensions().len());
    let exts = LArray::<EnvExtension<Obj>>::cast_ref(exts);
    let exts = match exts.len() > known {
        true => LArray::from_vec(exts.iter().take(known).cloned().collect()),
        false => exts.clone(),
    };
    crate::env::environment::replay_kernel_port(
        skip != 0,
        old,
        new,
        &exts,
        new_priv,
        kenv,
        do_check != 0,
    )
    .into_obj()
}

/// `_lam_1`: `newChecked.map fun newKEnv => replayKernel ..` (given the old kernel environment).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_1", boxed)]
pub fn rc_lam_1(
    sync: u8,
    exts: Obj,
    new_priv: Obj,
    kenv: Obj,
    do_check: u8,
    new_checked: Obj,
    prio: Obj,
    old: Obj,
) -> Obj {
    let f = rc_lam_0_pap(
        Obj::boxed(sync as usize),
        old,
        exts,
        new_priv,
        kenv,
        Obj::boxed(do_check as usize),
    );
    let prio = Nat::from_obj(prio).to_u64().unwrap_or(0) as u32;
    task_map_core_e(f.into_obj(), new_checked, prio, 0, 0)
}
/// `_lam_2`, the result's `replayKernel doCheck kenv`: `oldChecked.bind (sync := true) ..`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_2", boxed)]
pub fn rc_lam_2(
    sync: u8,
    exts: Obj,
    new_priv: Obj,
    new_checked: Obj,
    prio: Obj,
    old_checked: Obj,
    do_check: u8,
    kenv: Obj,
) -> Obj {
    let p = Nat::from_obj(prio.clone()).to_u64().unwrap_or(0) as u32;
    let f = rc_lam_1_pap(
        Obj::boxed(sync as usize),
        exts,
        new_priv,
        kenv,
        Obj::boxed(do_check as usize),
        new_checked,
        prio,
    );
    task_bind_core_e(old_checked, f.into_obj(), p, sync, 0)
}

/// `_lam_3`, the realization given to `realizeValue`: `realize` on the realizing branch (kernel
/// checks skipped), then the new constants (realized, with the extension states they saw) and
/// the kernel replay, as a `Dynamic`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_3", world, boxed)]
pub fn rc_lam_3(
    const_name: Obj,
    t: u8,
    realize: Obj,
    tn_result: Obj,
    realize_env: Obj,
    realize_opts: Obj,
) -> Obj {
    use lean_types::{Prod, ProdApi};
    let t = t != 0;
    let const_name = Name::from_obj(const_name);
    let realize_env = LeanEnvironment::from_obj(realize_env);
    let realize_opts = lean_types::lean::data::options::Options::from_obj(realize_opts);
    use lean_types::lean::environment::{
        AsyncConst, AsyncConstApi, AsyncConsts, AsyncConstsApi, RealizeConstResult,
        RealizeConstResultApi, VisibilityMap, VisibilityMapApi,
    };
    let renv = enter_async_realizing(const_name, realize_env);
    let opts = crate::data::data::options::set_bool(
        realize_opts,
        {
            use lean_types::lean::data::options::OptionApi;
            crate::lean_globals::lean::environment::SKIP_KERNEL_TC
                .get()
                .name()
                .clone()
        },
        t,
    );
    let r = Closure::from_obj(realize).into_apply3(
        renv.clone().into_obj(),
        opts.into_obj(),
        Obj::boxed(0),
    );
    let r = Prod::<LeanEnvironment, Obj>::from_obj(r);
    let (env2, dyn_v) = (r.fst().clone(), r.snd().clone());
    let new_of = |after: &AsyncConsts, before: &AsyncConsts| -> List<AsyncConst> {
        let n = after.size().sub(before.size()).to_u64().unwrap_or(0) as usize;
        let mut v: Vec<AsyncConst> = after.rev_list().iter().take(n).cloned().collect();
        v.reverse();
        let exts = env2.base().private().extensions().clone();
        let mapped: Vec<AsyncConst> = v
            .into_iter()
            .map(|c| {
                let c = c.with_is_realized(t);
                if c.exts_q().get().is_none() {
                    let pure = lean_obj::LTask::pure(exts.clone());
                    c.with_exts_q(LOption::some(Task::from_obj(pure.into_obj())))
                } else {
                    c
                }
            })
            .collect();
        List::from_vec(mapped)
    };
    let new_priv = new_of(
        env2.async_consts_map().private(),
        renv.async_consts_map().private(),
    );
    let new_pub = new_of(
        env2.async_consts_map().public(),
        renv.async_consts_map().public(),
    );
    let exts =
        lean_types::externs::init::system::st::r_ref_get_(lean_types::init::system::st::Ref::<
            Obj,
            Obj,
        >::cast_ref(
            crate::lean_globals::lean::environment::ENV_EXTENSIONS_REF
                .get()
                .as_obj(),
        ));
    let replay = rc_lam_2_pap(
        Obj::boxed(t as usize),
        exts,
        new_priv.clone().into_obj(),
        env2.checked().clone().into_obj(),
        Obj::boxed(0),
        renv.checked().clone().into_obj(),
    );
    let res = RealizeConstResult::mk(
        VisibilityMap::mk(new_priv, new_pub),
        replay.into_obj(),
        dyn_v,
    );
    // `Dynamic.mk res`: the value with its type's name
    Prod::<Obj, Obj>::new(tn_result, res.into_obj()).into_obj()
}
/// `_lam_4`: the replayed kernel environment, or (the exception resolving `exPromise`) the one
/// it started from.
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_5", world, boxed)]
pub fn rc_lam_5(ex_promise: &Obj, kenv: &Obj, r: Obj) -> Obj {
    let r = lean_types::init::prelude::Except::<Obj, Obj>::from_obj(r);
    match r.view() {
        lean_types::init::prelude::ExceptView::Error { a0: e } => {
            let p = lean_types::init::system::promise::Promise::<Obj>::cast_ref(ex_promise);
            lean_types::externs::init::system::promise::resolve(e.clone(), p);
            kenv.clone()
        }
        lean_types::init::prelude::ExceptView::Ok { a0: k } => k.clone(),
    }
}

/// `_lam_6`: `BaseIO.mapTask (res.replayKernel (doCheck := !env.isRealizing) kenv) _lam_5`
/// (`do_check` is the `true` it is given: a realization nested in another one adds its constants
/// unchecked, the outer one's replay checks them).
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_6", world, boxed)]
pub fn rc_lam_6(ex_promise: Obj, replay: Obj, env: &Obj, do_check: u8, kenv: Obj) -> Obj {
    let f = rc_lam_5_pap(ex_promise, kenv.clone());
    let do_check = !is_realizing(LeanEnvironment::cast_ref(env)) && do_check != 0;
    let t = Closure::from_obj(replay).into_apply2(Obj::boxed(do_check as usize), kenv);
    lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
        f.into_obj(),
        Task::from_obj(t),
        Nat::small(0),
        false,
    )
    .into_obj()
}

/// `_lam_4`: the realized constants added to `allRealizations` (by name).
#[lean_obj::lean_export("Lean.Environment.realizeConst._lam_4")]
pub fn rc_lam_4(new_priv: Obj, all: Obj) -> Obj {
    use lean_types::lean::environment::{AsyncConst, AsyncConstApi};
    let mut m = NameMapOf::<Obj>::from_obj(all);
    for c in List::<AsyncConst>::cast_ref(&new_priv).iter() {
        m = m.insert(
            quick_cmp,
            c.const_info().name().clone(),
            c.clone().into_obj(),
        );
    }
    m.into_obj()
}

/// `Environment.realizeConst`, called by Lean code. Lean's own realizations give the same whoever asks first, a program's needn't: it's
/// elaborated again after each edit, and so is whoever is given what it worked out (spec 043 FR31): [`realize_const`] says so of both.
#[lean_obj::lean_export("Lean.Environment.realizeConst", io, boxed, reads = unseen)]
pub fn realize_const_of_a_program(
    env: LeanEnvironment,
    for_const: Name,
    const_name: Name,
    realize: Obj,
) -> Result<
    lean_types::Prod<
        LeanEnvironment,
        lean_types::Prod<Task<LOption<lean_types::lean::environment::Exception>>, Obj>,
    >,
    ExtIoError,
> {
    let held = vec![
        realize,
        env.as_obj().clone(),
        for_const.as_obj().clone(),
        const_name.as_obj().clone(),
    ];
    let realize = Closure::from_fn_with(held, 3, |caps, args| {
        let [for_const, name] = [2, 3].map(|i| Name::cast_ref(&caps[i]));
        journal::a_program_realizes(LeanEnvironment::cast_ref(&caps[1]), for_const, name);
        crate::env::raw_fields::read_of_the_file(lean_obj::Reads::Unseen);
        Closure::cast_ref(&caps[0]).clone().into_apply(args)
    });
    realize_const(env, for_const, const_name, realize.into_obj())
}

/// `Environment.realizeConst env forConst constName realize`: the constant realized once per
/// realization context (`realizeValue` under its `RealizeConstKey`), then merged onto this branch:
/// its new constants observable here, the kernel replay chained to `checked`, `allRealizations`
/// extended; with the replay's exception promise and the realization's own result.
pub fn realize_const(
    env: LeanEnvironment,
    for_const: Name,
    const_name: Name,
    realize: Obj,
) -> Result<
    lean_types::Prod<
        LeanEnvironment,
        lean_types::Prod<Task<LOption<lean_types::lean::environment::Exception>>, Obj>,
    >,
    ExtIoError,
> {
    use lean_types::lean::environment::{
        AsyncConst, AsyncConstApi, RealizeConstResult, RealizeConstResultApi, VisibilityMap,
        VisibilityMapApi,
    };
    use lean_types::{Prod, ProdApi};
    // v4.36: checked here too, the error naming the constant; v4.35 leaves it to `realizeValue`.

    if !are_realizations_enabled_for_const(&env, &for_const) {
        return Err(ext_io_user_error(&format!(
            "trying to realize `{}` but `enableRealizationsForConst` must be called for `{}` first",
            const_name, for_const
        )));
    }

    let asked = (for_const.clone(), const_name.clone());
    let before =
        journal::Before::of(&env).map(|before| (before, for_const.clone(), const_name.clone()));
    let realize = match &before {
        Some((_, for_const, name)) => journal::watched(&env, for_const, name, realize),
        None => realize,
    };
    let tn_result = TN_REALIZE_CONST_RESULT.get().clone();
    let f = rc_lam_3_pap(
        const_name.clone().into_obj(),
        Obj::boxed(1),
        realize,
        tn_result.clone(),
    );
    let dyn_res = realize_value(
        lean_types::init::prelude::BEq::from_obj(INST_BEQ_REALIZE_CONST_KEY.get().clone()),
        lean_types::init::prelude::Hashable::from_obj(
            INST_HASHABLE_REALIZE_CONST_KEY.get().clone(),
        ),
        lean_types::init::dynamic::TypeName::from_obj(TN_REALIZE_CONST_KEY.get().clone()),
        env.clone(),
        for_const,
        const_name.into_obj(),
        f.into_obj(),
    )?;
    // `res.get? RealizeConstResult`
    let d = Prod::<Name, Obj>::from_obj(dyn_res);
    if d.fst() != Name::cast_ref(&tn_result) {
        // (A program with this module's private names can have realized something else under the key.)
        use lean_types::init::prelude::InhabitedApi as _;
        let error = slean_init::lean_globals::init::system::io_error::INST_INHABITED_ERROR.get();
        let (module, decl) = ("Lean.Environment", "Lean.Environment.realizeConst");
        let error = error.default().clone();
        return Err(crate::data::panic::unreachable_at(
            error, module, decl, 3260, 48,
        ));
    }
    if journal::is_a_programs(&env, &asked.0, &asked.1) {
        crate::env::raw_fields::read_of_the_file(lean_obj::Reads::Unseen);
    }
    let res = RealizeConstResult::from_obj(d.snd().clone());
    let ex_promise: lean_types::init::system::promise::Promise<Obj> =
        lean_types::externs::init::system::promise::new();
    let new_priv = realized_with_states_since(res.new_consts().private().clone(), &env);
    let new_pub = realized_with_states_since(res.new_consts().public().clone(), &env);
    // the realized constants become observable on this branch (keeping a generation they have)
    let mut env1 = env;
    for c in new_priv.iter() {
        if async_consts_find_q(env1.async_consts_map().private(), c.const_info().name())
            .get()
            .is_none()
        {
            env1 = register_const_added(env1, c.const_info().name().clone());
        }
    }
    let add_new = |mut consts: lean_types::lean::environment::AsyncConsts, l: &List<AsyncConst>| {
        for c in l.iter() {
            if async_consts_find_q(&consts, c.const_info().name())
                .get()
                .is_none()
            {
                consts = async_consts_add(consts, c.clone());
            }
        }
        consts
    };
    let private = add_new(env1.async_consts_map().private().clone(), &new_priv);
    let public = add_new(env1.async_consts_map().public().clone(), &new_pub);
    // `_lam_6` replays onto `checked` with `doCheck := !env.isRealizing` (given this environment
    // and `true`); `_lam_4` extends `allRealizations`.
    let (bind_fn, all_fn) = (
        rc_lam_6_pap(
            ex_promise.clone().into_obj(),
            res.replay_kernel().clone(),
            env1.clone().into_obj(),
            Obj::boxed(1),
        ),
        rc_lam_4_pap(new_priv.into_obj()),
    );
    let checked = slean_rt::task_reads::by_ports(|| {
        lean_types::externs::init::system::io::base_io_bind_task::<
            KernelEnvironment,
            KernelEnvironment,
        >(
            env1.checked().clone(),
            bind_fn.into_obj(),
            Nat::small(0),
            true,
        )
    });
    let all = task_map_core_e(
        all_fn.into_obj(),
        env1.all_realizations().clone().into_obj(),
        0,
        1,
        0,
    );
    let env2 = env1
        .with_checked(Task::from_obj(checked.into_obj()))
        .with_async_consts_map(VisibilityMap::mk(private, public))
        .with_all_realizations(Task::from_obj(all));
    let env2 = match before {
        Some((before, for_const, name)) => before.realized(env2, for_const, name),
        None => env2,
    };
    let ex = lean_types::externs::init::system::promise::result_q(&ex_promise);
    let dyn_v = {
        use lean_types::lean::environment::{RealizeConstResult, RealizeConstResultApi};
        RealizeConstResult::cast_ref(res.as_obj()).r#dyn().clone()
    };
    Ok(Prod::new(
        env2,
        Prod::new(Task::from_obj(ex.into_obj()), dyn_v),
    ))
}

/// `instInhabitedPersistentEnvExtensionState` (given the state's default): `{ importedEntries := #[],
/// state := default }`.
#[lean_obj::lean_export("Lean.instInhabitedPersistentEnvExtensionState", erased = [0, 1], red_arg(x2))]
pub fn inst_inhabited_persistent_env_extension_state(
    s: lean_types::init::prelude::Inhabited<Obj>,
) -> lean_types::init::prelude::Inhabited<
    lean_types::lean::environment::PersistentEnvExtensionState<Obj, Obj>,
> {
    // `Inhabited α` is a structure of one field: the default itself
    lean_types::init::prelude::Inhabited::from_obj(
        lean_types::lean::environment::PersistentEnvExtensionState::<Obj, Obj>::mk(
            LArray::new(),
            s.into_obj(),
        )
        .into_obj(),
    )
}

lean_obj::import! {
    pap fn ipee_lam_0_pap() -> Closure =
        "l_Lean_instInhabitedPersistentEnvExtension___redArg___lam__0___boxed" / 3;
    pap fn ipee_lam_1_pap() -> Closure =
        "l_Lean_instInhabitedPersistentEnvExtension___redArg___lam__1___boxed" / 1;
    pap fn ipee_lam_2_pap() -> Closure =
        "l_Lean_instInhabitedPersistentEnvExtension___redArg___lam__2___boxed" / 2;
    pap fn ees_lam_0_pap0() -> Closure = "l_Lean_EnvExtension_setState___redArg___lam__0___boxed" / 2;
}
/// `instInhabitedPersistentEnvExtension`'s `addImportedFn` (`_lam_0`, an `ImportM` action):
/// `throw default`.
#[lean_obj::lean_export(
    "Lean.instInhabitedPersistentEnvExtension._redArg._lam_0",
    world,
    boxed
)]
pub fn ipee_lam_0(_entries: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Err(ext_io_user_error(
        "(`Inhabited.default` for `IO.Error`)",
    )
    .into_obj()))
}
/// Its `statsFn` (`_lam_1`): `fun _ => .nil`.
#[lean_obj::lean_export("Lean.instInhabitedPersistentEnvExtension._redArg._lam_1", boxed)]
pub fn ipee_lam_1(_s: &Obj) -> Obj {
    lean_types::init::data::format::basic::Format::nil().into_obj()
}
/// Its `exportEntriesFn` (`_lam_2`): `fun _ _ => {}` (three empty entry arrays).
#[lean_obj::lean_export("Lean.instInhabitedPersistentEnvExtension._redArg._lam_2", boxed)]
pub fn ipee_lam_2(_env: &Obj, _s: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    OLeanEntries::<Obj>::mk(
        LArray::<Obj>::new().into_obj(),
        LArray::<Obj>::new().into_obj(),
        LArray::<Obj>::new().into_obj(),
    )
    .into_obj()
}
/// `instInhabitedPersistentEnvExtension`: the default extension, its functions the original's.
#[lean_obj::lean_export("Lean.instInhabitedPersistentEnvExtension", erased = [0, 1, 2], boxed, red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_persistent_env_extension(
    _inst: &lean_types::init::prelude::Inhabited<Obj>,
) -> lean_types::init::prelude::Inhabited<PersistentEnvExtension<Obj, Obj, Obj>> {
    // `Inhabited α` is a structure of one field: the default itself
    lean_types::init::prelude::Inhabited::from_obj(
        PersistentEnvExtension::<Obj, Obj, Obj>::mk(
            // `default`: `EnvExtension`'s derived instance
            EnvExtension::from_obj(
                crate::env::environment::derived::lean_inst_inhabited_env_extension().into_obj(),
            ),
            Name::anonymous(),
            ipee_lam_0_pap().into_obj(),
            ees_lam_0_pap0().into_obj(),
            ipee_lam_2_pap().into_obj(),
            ipee_lam_1_pap().into_obj(),
        )
        .into_obj(),
    )
}

// ----- `replayConsts.replayKernel` (Lean source: src/Lean/Environment.lean) -----

/// `replayConsts.replayKernel skipExisting oldEnv newEnv exts consts kenv`: the extensions'
/// replays first (kernel checking may need them), then each new constant (unsafe ones added
/// unchecked, the others through the kernel, uninterruptibly).
pub fn replay_kernel_port(
    skip_existing: bool,
    old: &KernelEnvironment,
    new: &KernelEnvironment,
    exts: &LArray<EnvExtension<Obj>>,
    consts: List<lean_types::lean::environment::AsyncConst>,
    kenv: KernelEnvironment,
    do_check: bool,
) -> lean_types::init::prelude::Except<lean_types::lean::environment::Exception, KernelEnvironment>
{
    use lean_types::init::prelude::{Except, ExceptApi};
    use lean_types::lean::declaration::{ConstantInfoView, Declaration, DeclarationApi};
    use lean_types::lean::environment::{AsyncConstApi, AsyncConstantInfoApi};
    let mut kenv = kenv;
    let names: List<Name> = List::from_vec(
        consts
            .iter()
            .map(|c| c.const_info().name().clone())
            .collect::<Vec<_>>(),
    );
    let inh = crate::lean_globals::lean::environment::INST_INHABITED_ENV_EXTENSION_STATE.get();
    for e in exts.iter() {
        if let Some(replay) = e.replay_q().get() {
            let s_old = get_state_impl_port(inh, e, old.extensions());
            let s_new = get_state_impl_port(inh, e, new.extensions());
            if slean_record::active() && !s_old.ptr_eq(&s_new) {
                let uses = keyed::ext_fp(&lean_types::names::of(crate::reuse::kept::MOD_USES));
                if ext_key(e) == uses {
                    crate::env::extra_mod_uses::asks_who_noted(uses, &s_old, &s_new);
                }
            }
            // (a program can have put one of its own there)
            let is_leans = lean_obj::states::runs_leans(replay);
            let given = |s: Obj| if is_leans { with_entries_built(s) } else { s };
            let f = Closure::cast_ref(replay).apply3(
                given(s_old),
                given(s_new),
                names.clone().into_obj(),
            );
            kenv = kenv.update_extensions(|exts| {
                modify_state_impl_port(e, exts, |s| Closure::from_obj(f).into_apply1(given(s)))
            });
        }
    }
    for c in consts.iter() {
        let name = c.const_info().name().clone();
        if skip_existing && kenv.constants_unrecorded().contains(&name) {
            continue;
        }
        let info = c.const_info().const_info_unrecorded().get().clone();
        if crate::data::vocab::declaration::is_unsafe(&info) {
            // unsafe declarations need no check (nor survive one, from the old code generator)
            kenv = kernel_add_from(kenv, new, &name, info);
            continue;
        }
        let decl = match info.view() {
            ConstantInfoView::ThmInfo { val } => Declaration::thm_decl(val.clone()),
            ConstantInfoView::DefnInfo { val } => Declaration::defn_decl(val.clone()),
            ConstantInfoView::AxiomInfo { val } => Declaration::axiom_decl(val.clone()),
            _ => {
                let msg = format!(
                    "PANIC at _private.Lean.Environment.0.Lean.Environment.replayConsts.replayKernel \
                     Lean.Environment:3088:17: {} must be definition/theorem",
                    name
                );
                let inh_k = lean_types::init::prelude::Inhabited::<KernelEnvironment>::from_obj(
                    kenv.clone().into_obj(),
                );
                let k = lean_types::externs::init::prelude::panic_core(
                    &inh_k,
                    lean_obj::LString::new(&msg),
                );
                return Except::ok(k);
            }
        };
        let r = if do_check {
            lean_types::externs::lean::environment::environment_add_decl_core_(
                kenv,
                0,
                0,
                &decl,
                &LOption::none(),
            )
        } else {
            lean_types::externs::lean::environment::environment_add_decl_without_checking_(
                kenv, &decl,
            )
        };
        match r.view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => kenv = a0.clone(),
            lean_types::init::prelude::ExceptView::Error { .. } => return r,
        }
    }
    Except::ok(kenv)
}

// ----- `Environment.replayConsts` (Lean source: src/Lean/Environment.lean) -----

lean_obj::import! {
    pap fn rcs_lam_0_pap(consts: Obj) -> Closure = "l_Lean_Environment_replayConsts___lam__0" / 2;
    pap fn rcs_lam_3_pap(
        skip: Obj,
        exts: Obj,
        consts: Obj,
        new_checked: Obj,
        prio: Obj,
        old_checked: Obj,
    ) -> Closure = "l_Lean_Environment_replayConsts___lam__3___boxed" / 7;
}

/// The constants `new` added over `old`, oldest first (`revList.take (new.size - old.size)
/// |>.reverse`).
fn rcs_new_consts(old: &AsyncConsts, new: &AsyncConsts) -> Vec<AsyncConst> {
    let k = match (new.size().to_u64(), old.size().to_u64()) {
        (Some(n), Some(o)) => n.saturating_sub(o) as usize,
        _ => 0,
    };
    let mut v: Vec<AsyncConst> = new.rev_list().iter().take(k).cloned().collect();
    v.reverse();
    v
}

/// `Environment.replayConsts dest oldEnv newEnv skipExisting`: the constants `newEnv` added over
/// `oldEnv` added to `dest` (unless present, with `skipExisting`), its kernel environment
/// replayed (a task over the three kernel environments, its closures the compiled lambdas') and
/// the private ones recorded as realizations.
#[lean_obj::lean_export("Lean.Environment.replayConsts", world, boxed)]
pub fn replay_consts(
    dest: LeanEnvironment,
    old: LeanEnvironment,
    new: LeanEnvironment,
    skip_existing: bool,
) -> LeanEnvironment {
    let Some(before) = journal::Before::of(&dest) else {
        return take_over(dest, old, new, skip_existing);
    };
    let lists = [&old, &new].map(journal::kept_list);
    let now = take_over(dest, old, new, skip_existing);
    before.took_over(now, lists, skip_existing)
}

fn take_over(
    dest: LeanEnvironment,
    old: LeanEnvironment,
    new: LeanEnvironment,
    skip_existing: bool,
) -> LeanEnvironment {
    let new_private = rcs_new_consts(
        old.async_consts_map().private(),
        new.async_consts_map().private(),
    );
    let new_public = rcs_new_consts(
        old.async_consts_map().public(),
        new.async_consts_map().public(),
    );
    let exts = env_extensions_ref().get();
    let add_all = |init: AsyncConsts, cs: &[AsyncConst]| -> AsyncConsts {
        cs.iter().fold(init, |acc, c| {
            if skip_existing
                && async_consts_find_q(&acc, c.const_info().name())
                    .get()
                    .is_some()
            {
                acc
            } else {
                async_consts_add(acc, c.clone())
            }
        })
    };
    let private = add_all(dest.async_consts_map().private().clone(), &new_private);
    let public = add_all(dest.async_consts_map().public().clone(), &new_public);
    let consts = List::from_vec(new_private).into_obj();
    let checked = task_bind_core_e(
        dest.checked().clone().into_obj(),
        rcs_lam_3_pap(
            Obj::boxed(skip_existing as usize),
            exts,
            consts.clone(),
            new.checked().clone().into_obj(),
            Obj::boxed(0),
            old.checked().clone().into_obj(),
        )
        .into_obj(),
        0,
        1,
        0,
    );
    let all = task_map_core_e(
        rcs_lam_0_pap(consts).into_obj(),
        dest.all_realizations().clone().into_obj(),
        0,
        1,
        0,
    );
    let map = lean_types::lean::environment::VisibilityMap::<AsyncConsts>::mk(private, public);
    dest.with_async_consts_map(map)
        .with_checked(Task::from_obj(checked))
        .with_all_realizations(Task::from_obj(all))
}

// `replayConsts`'s lambdas (its tasks' closures stay paps of their exported symbols)

lean_obj::import! {
    pap fn rcs_lam_1_pap(skip: Obj, old: Obj, exts: Obj, consts: Obj, kenv: Obj) -> Closure =
        "l_Lean_Environment_replayConsts___lam__1___boxed" / 6;
    pap fn rcs_lam_2_pap(
        skip: Obj,
        exts: Obj,
        consts: Obj,
        kenv: Obj,
        new_checked: Obj,
        prio: Obj,
    ) -> Closure = "l_Lean_Environment_replayConsts___lam__2___boxed" / 7;
}

fn rcs_prio(prio: &Obj) -> u32 {
    Nat::cast_ref(prio)
        .to_u64()
        .map_or(u32::MAX, |p| p.min(u32::MAX as u64) as u32)
}

/// `replayConsts`'s `allRealizations` step (`_lam_0`): each new private constant recorded as a
/// realization under its name.
#[lean_obj::lean_export("Lean.Environment.replayConsts._lam_0")]
pub fn rcs_lam_0(consts: Obj, all: Obj) -> Obj {
    let consts = List::<AsyncConst>::from_obj(consts);
    let mut all = TreeMap::<Name, AsyncConst>::from_obj(all);
    for c in consts.iter() {
        all = all.insert(quick_cmp, c.const_info().name().clone(), c.clone());
    }
    all.into_obj()
}

/// Its kernel replay (`_lam_1`): `replayKernel oldKEnv newKEnv exts consts kenv |>.toOption.getD
/// kenv`.
#[lean_obj::lean_export("Lean.Environment.replayConsts._lam_1", boxed)]
pub fn rcs_lam_1(skip: u8, old: &Obj, exts: &Obj, consts: Obj, kenv: Obj, new: &Obj) -> Obj {
    use lean_types::init::prelude::ExceptView;
    let r = replay_kernel_port(
        skip != 0,
        KernelEnvironment::cast_ref(old),
        KernelEnvironment::cast_ref(new),
        LArray::<EnvExtension<Obj>>::cast_ref(exts),
        List::from_obj(consts),
        KernelEnvironment::from_obj(kenv.clone()),
        true,
    );
    match r.view() {
        ExceptView::Ok { a0 } => a0.clone().into_obj(),
        ExceptView::Error { .. } => kenv,
    }
}

/// `oldEnv.checked.bind`'s step (`_lam_2`, given the old kernel environment): `newEnv.checked.map`
/// of the replay.
#[lean_obj::lean_export("Lean.Environment.replayConsts._lam_2", boxed)]
pub fn rcs_lam_2(
    skip: u8,
    exts: Obj,
    consts: Obj,
    kenv: Obj,
    new_checked: Obj,
    prio: Obj,
    old: Obj,
) -> Obj {
    let p = rcs_prio(&prio);
    task_map_core_e(
        rcs_lam_1_pap(Obj::boxed(skip as usize), old, exts, consts, kenv).into_obj(),
        new_checked,
        p,
        0,
        0,
    )
}

/// `dest.checked.bind`'s step (`_lam_3`, given the destination's kernel environment):
/// `oldEnv.checked.bind (sync := true)` of `_lam_2`.
#[lean_obj::lean_export("Lean.Environment.replayConsts._lam_3", boxed)]
pub fn rcs_lam_3(
    skip: u8,
    exts: Obj,
    consts: Obj,
    new_checked: Obj,
    prio: Obj,
    old_checked: Obj,
    kenv: Obj,
) -> Obj {
    let p = rcs_prio(&prio);
    task_bind_core_e(
        old_checked,
        rcs_lam_2_pap(
            Obj::boxed(skip as usize),
            exts,
            consts,
            kenv,
            new_checked,
            prio,
        )
        .into_obj(),
        p,
        1,
        0,
    )
}

// ----- `EnvExtension`'s state primitives (Lean source: src/Lean/Environment.lean; `unsafe` there,
// the states being type-erased `EnvExtensionState`s) -----

/// `invalidExtMsg`.
const INVALID_EXT_MSG: &str = "invalid environment extension has been accessed";

/// `panic! invalidExtMsg` in the private declaration `decl` at `line`, column 4.
fn invalid_ext_panic<T: Value>(default: T, decl: &str, line: u32) -> T {
    let msg = format!(
        "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.{decl} Lean.Environment:{line}:4: \
         {INVALID_EXT_MSG}"
    );
    let inh = lean_types::init::prelude::Inhabited::<T>::from_obj(default.into_obj());
    lean_types::externs::init::prelude::panic_core(&inh, lean_obj::LString::new(&msg))
}

fn ext_index<S: Value>(ext: &EnvExtension<S>, exts: &LArray<Obj>) -> Option<usize> {
    use lean_types::lean::environment::EnvExtensionApi;
    ext.idx()
        .to_u64()
        .map(|i| i as usize)
        .filter(|&i| i < exts.len())
}

/// `ext.getStateImpl exts`: the state at the extension's index (out of range, the default after
/// `panic! invalidExtMsg`).
pub fn get_state_impl_port<S: Value>(
    inh: &lean_types::init::prelude::Inhabited<Obj>,
    ext: &EnvExtension<S>,
    exts: &LArray<Obj>,
) -> Obj {
    match ext_index(ext, exts) {
        Some(i) => exts.get(i).expect("index checked").clone(),
        None => {
            use lean_types::init::prelude::InhabitedApi;
            invalid_ext_panic(inh.default().clone(), "getStateImpl", 1634)
        }
    }
}

/// `ext.modifyStateImpl exts f`: the state at the extension's index replaced by `f` of it, taken
/// out first so `f` may update it in place (out of range, `exts` after `panic! invalidExtMsg`).
pub fn modify_state_impl_port<S: Value>(
    ext: &EnvExtension<S>,
    exts: LArray<Obj>,
    f: impl FnOnce(Obj) -> Obj,
) -> LArray<Obj> {
    let Some(i) = ext_index(ext, &exts) else {
        return invalid_ext_panic(exts, "modifyStateImpl", 1628);
    };
    let mut exts = exts;
    {
        let mut m = exts.make_mut();
        let s = m.take(i);
        m.set(i, f(s));
    }
    exts
}

// spec 017 FR59: the entry points Lean code calls that hand an extension's whole state to it, with every
// imported entry in it: those an import left to be built when read are built first. slean's own
// functions call the functions they wrap, and read such entries through `pack_read`.

/// The tables that Lean registers itself, as they were before any program ran in a process that writes down what its
/// runs ask (spec 043 FR34). A program can have a copy of one with another name or another function, and an
/// initializer can put such a copy into the list of extensions: what it is goes by its index.
struct LeansTables {
    all: lean_obj::Shared<LArray<PersistentEnvExtension<Obj, Obj, Obj>>>,
    /// By an extension's index: the table's place in `all`, and whether an entry more in it can be an addition.
    by_index: Vec<Option<(usize, bool)>>,
}

/// (`None` where an index is no place in a list, or a table is in none of the lists that say how it's read: then nobody can say anything of a run.)
static LEAN_S_TABLES: crate::sync::OnceLock<Option<LeansTables>> = crate::sync::OnceLock::new();

/// A run begins: before its imports, whose initializers are programs.
pub(crate) fn before_programs() {
    if asked::on() {
        let leans = LEAN_S_TABLES.get_or_init(|| {
            let all = persistent_env_extensions_ref().get();
            let mut by_index = Vec::new();
            for (place, table) in all.iter().enumerate() {
                let index = table.to_env_extension().idx().to_small()?;
                by_index.resize(by_index.len().max(index + 1), None);
                let is = |t| lean_types::names::is(table.name(), t);
                let grows = slean_pack::changes::may_grow(is);
                if grows.is_none() {
                    slean_base::logln!("asked", "a table that nobody knows: {}", table.name());
                }
                by_index[index] = Some((place, grows?));
            }
            let all = lean_obj::Shared::new(all);
            Some(LeansTables { all, by_index })
        });
        if leans.is_none() {
            asked::everything("a table of Lean's, of which nobody knows how it's read");
        }
    }
}

/// The table of Lean's own that has the index of `ext`, and whether an entry more in it can be an addition.
fn lean_s_table(
    ext: &EnvExtension<Obj>,
) -> Option<(&'static PersistentEnvExtension<Obj, Obj, Obj>, bool)> {
    let tables = LEAN_S_TABLES.get()?.as_ref()?;
    let (place, grows) = (*tables.by_index.get(ext.idx().to_small()?)?)?;
    Some((tables.all.get().get(place)?, grows))
}

/// Whether `ext` is a table of Lean's own with something of a program's in it.
pub(crate) fn is_a_program_s(ext: &PersistentEnvExtension<Obj, Obj, Obj>) -> bool {
    let of = || lean_s_table(EnvExtension::cast_ref(ext.to_env_extension().as_obj()));
    asked::on() && of().is_some_and(|(e, _)| !e.ptr_eq(ext))
}

/// The module at place `m` of `env`'s imports is asked for its part of the table `ext`.
fn asked_for_table(ext: &PersistentEnvExtension<Obj, Obj, Obj>, env: &LeanEnvironment, m: &Nat) {
    asked_for_tables(ext, env, std::iter::once(m.cut()));
}

/// The modules at the places `of` of `env`'s imports are asked for their parts of the table `ext`, one after the other.
fn asked_for_tables(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    of: impl Iterator<Item = Cut> + Clone,
) {
    if asked::on() {
        let names = header_ref(env).module_names();
        let hash = |n: &Name| lean_types::computed::name_hash(n.as_obj());
        let module =
            |m: Cut| (m.of(names.as_slice())).map_or(slean_base::record::EACH_MODULE, hash);
        asked_table(
            EnvExtension::cast_ref(ext.to_env_extension().as_obj()),
            of.map(module),
        );
    }
}

/// The modules `modules`, by their names' hashes, are asked for their parts of the table `ext`. (An entry more counts as an
/// addition in some of Lean's own alone, and in any other it's another table to everybody.)
fn asked_table(ext: &EnvExtension<Obj>, modules: impl Iterator<Item = u64> + Clone) {
    if LEAN_S_TABLES.get().is_none_or(|tables| tables.is_none()) {
        asked::everything("a table, before the run began");
    } else if let Some((table, grows)) = lean_s_table(ext) {
        if grows {
            asked::table_of(table.name(), modules);
        }
    } else if let Some(index) = ext.idx().to_small() {
        asked::placed_table(index, modules);
    }
}

/// Whether `ext` is an extension that Lean doesn't register itself.
fn is_a_program_s_own(ext: &PersistentEnvExtension<Obj, Obj, Obj>) -> bool {
    // (where nobody knows Lean's, a run says that nothing can be said of it: `before_programs`)
    LEAN_S_TABLES.get().is_some_and(|tables| tables.is_some())
        && lean_s_table(EnvExtension::cast_ref(ext.to_env_extension().as_obj())).is_none()
}

/// The module at place `m` is asked for its part of the table `ext`, by whoever: of a program's nobody else says so, though it's asked for one name.
#[inline]
fn asked_for_a_program_s(
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    m: &Nat,
) {
    if asked::on() && is_a_program_s_own(ext) {
        asked_for_table(ext, env, m);
    }
}

/// An import calls the function of `ext`, which gets the entries that every module has for it. If that's a program's, nobody can say what it would do with others: that's a question for
/// each module's part (spec 043 FR34).
pub(crate) fn gets_every_entry(ext: &PersistentEnvExtension<Obj, Obj, Obj>) {
    if asked::on() && is_a_program_s_own(ext) && !crate::env::parallel_import::ignores_entries(ext)
    {
        given_whole(EnvExtension::cast_ref(ext.to_env_extension().as_obj()));
    }
}

/// The extension with the index `index` gets the entries that an import's modules have under the name `table`.
pub(crate) fn has_the_entries_of(index: usize, table: &Name) {
    if asked::on() {
        match LEAN_S_TABLES.get() {
            None => asked::everything("an import, before the run began"),
            // (then the run has said by now that nothing can be said of it)
            Some(None) => {}
            Some(Some(leans)) => {
                if !matches!(leans.by_index.get(index), Some(Some(_))) {
                    asked::placed(index, table);
                }
            }
        }
    }
}

/// Lean code is given the state of the extension `ext` without the modules' tables: something of the imports where it's
/// one of the four whose state has every module's entries of a table that answers by name (`changes.rs`: `BY_NAME`).
pub(crate) fn given_state(ext: &PersistentEnvExtension<Obj, Obj, Obj>) {
    use crate::lean_globals::lean as of;
    if asked::on() {
        let these = [
            of::namespace::NAMESPACES_EXT.get().as_obj(),
            of::meta::r#match::matcher_info::EXTENSION.get().as_obj(),
            of::class::CLASS_EXTENSION.get(),
            crate::env::collect_axioms::generic::EXPORTED_AXIOMS_EXT.get(),
        ];
        if these.iter().any(|e| is_table(ext, e)) {
            given_whole(EnvExtension::cast_ref(ext.to_env_extension().as_obj()));
        }
    }
}

/// Whether `ext` is the table `of`, or a copy of it.
pub(crate) fn is_table<A: Value, B: Value, S: Value>(
    ext: &PersistentEnvExtension<A, B, S>,
    of: &Obj,
) -> bool {
    let of = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(of);
    of.to_env_extension().idx() == ext.to_env_extension().idx()
}

/// Lean code is given the whole state of the extension `ext`, and with it what each module has of its table (spec 043
/// FR34): an entry more in one of them is something else to it.
pub(crate) fn given_whole(ext: &EnvExtension<Obj>) {
    if asked::on() {
        asked_table(ext, std::iter::once(slean_base::record::EACH_MODULE));
    }
}

/// The state `s` of an extension, its imported entries built where it has any.
fn with_entries_built(s: Obj) -> Obj {
    crate::env::pack_read::build_in_state(&s, true);
    s
}

/// `f`, given a state [`with_entries_built`].
fn on_built_entries(f: Obj) -> Obj {
    By::OnBuiltEntries.holding([f])
}

/// `f` of the state `s`, [`with_entries_built`].
pub(crate) fn on_built(f: Obj, s: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(with_entries_built(s))
}

/// `EnvExtension.getStateUnsafe` for Lean code ([`get_state_unsafe`]).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4 borrowed, x5, x6), red_arg_boxed)]
pub fn get_state_unsafe_export(
    inst: &Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> Obj {
    let s = get_state_unsafe(inst, ext, env, async_mode, async_decl, gen_recorded);
    given_whole(ext);
    with_entries_built(s)
}

/// `EnvExtension.getStateImpl` for Lean code that names it ([`get_state_impl_port`]): no function of
/// Lean's does, a program may (`open private`).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.getStateImpl", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn get_state_impl_export(
    inst: &Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
    exts: &LArray<Obj>,
) -> Obj {
    let s = get_state_impl_port(inst, ext, exts);
    given_whole(ext);
    s
}

/// `EnvExtension.modifyStateImpl` for Lean code that names it ([`modify_state_impl_port`]).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl", erased = [0], boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed)]
pub fn modify_state_impl_export(ext: &EnvExtension<Obj>, exts: LArray<Obj>, f: Obj) -> LArray<Obj> {
    given_whole(ext);
    modify_state_impl_port(ext, exts, |s| Closure::cast_ref(&f).apply1(s))
}

/// `EnvExtension.modifyStateCore` for Lean code ([`modify_state_core`]).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateCore", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6), red_arg_boxed)]
pub fn modify_state_core_export(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    given_whole(&ext);
    modify_state_core(
        ext,
        env,
        on_built_entries(f),
        async_mode,
        async_decl,
        bump_gen,
    )
}

/// `EnvExtension.modifyState` for Lean code ([`env_ext_modify_state`]).
pub fn env_ext_modify_state_export(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    given_whole(&ext);
    env_ext_modify_state(
        ext,
        env,
        on_built_entries(f),
        async_mode,
        async_decl,
        bump_gen,
        log,
    )
}

/// `dyn.get? AsyncConsts |>.getD default` (Lean source: src/Init/Dynamic.lean's `Dynamic.get?Impl`):
/// the value when the `Dynamic`'s type name is `AsyncConsts`'s.
fn async_consts_of_dynamic(dynamic: &Obj) -> AsyncConsts {
    use lean_types::init::dynamic::TypeNameApi;
    use lean_types::init::prelude::InhabitedApi;
    // a `Dynamic` is a `Name × NonScalar`, and a `TypeName` instance its type's name
    let p = lean_types::Prod::<Name, Obj>::cast_ref(dynamic);
    let type_name = Name::cast_ref(
        crate::lean_globals::lean::environment::INST_TYPE_NAME_ASYNC_CONSTS
            .get()
            .data(),
    );
    if p.fst() == type_name {
        AsyncConsts::from_obj(p.snd().clone())
    } else {
        crate::lean_globals::lean::environment::INST_INHABITED_ASYNC_CONSTS
            .get()
            .default()
            .clone()
    }
}

/// `c.aconsts.get`: the constants nested under `c` (`AsyncConst.aconsts`'s task is a synchronous
/// map of `aconstsImpl`, so this waits for that and converts).
pub fn aconsts_get(c: &AsyncConst) -> AsyncConsts {
    use lean_types::lean::environment::AsyncConstApi;
    async_consts_of_dynamic(c.aconsts_impl().get())
}

/// `ensureGensArraySize gens`: `gens` padded with zero generations up to the number of
/// generation-tracked extensions (`numTrackedExtsRef`).
pub fn ensure_gens_array_size_port(gens: LArray<Nat>) -> LArray<Nat> {
    {
        let n = num_tracked_exts();
        let mut gens = gens;
        while gens.len() < n {
            gens = gens.push(Nat::small(0));
        }
        gens
    }
}

// ----- Small definitions of src/Lean/Environment.lean -----

/// `setCheckedSync env newChecked` (private): `{ env with checked := .pure newChecked,
/// base.private := newChecked }` (the base updated in place, spec 016).
pub fn set_checked_sync(env: LeanEnvironment, new_checked: KernelEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::VisibilityMapApi as _;
    env.update_base(|base| base.with_private(new_checked.clone()))
        .with_checked(lean_types::Task::pure(new_checked))
}

/// The same, called by a program: a step by itself (spec 043 FR41).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.setCheckedSync")]
pub fn set_checked_sync_by_itself(
    env: LeanEnvironment,
    new_checked: KernelEnvironment,
) -> LeanEnvironment {
    journal::by_itself(env, "setCheckedSync", |env| {
        set_checked_sync(env, new_checked)
    })
}

/// `toString n` of an extension's name, for the panic messages below.
pub(crate) fn ext_name_string<S: Value>(ext: &EnvExtension<S>) -> String {
    env_ext_name(ext).to_string()
}

/// `panicUnrecordedRead ext` (private): the panic about a read of `ext` that
/// `Environment.isRecordingDeps` forbids, the `Inhabited` default after it.
pub fn panic_unrecorded_read(
    inh: &lean_types::init::prelude::Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
) -> Obj {
    use lean_types::lean::environment::EnvExtensionApi;
    let msg = format!(
        "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.panicUnrecordedRead \
         Lean.Environment:1639:2: environment extension `{}` (index {}) read while recording \
         dependencies, but it neither logs its writes (`logWrites`) nor is generation-tracked and \
         read with `(genRecorded := true)` (see `Environment.isRecordingDeps`)",
        ext_name_string(ext),
        ext.idx()
    );
    lean_types::externs::init::prelude::panic_core(inh, lean_obj::LString::new(&msg))
}

/// `panicUnloggedWrite ext env` (private): the panic about an unnamed write to an extension that
/// logs its writes, `env` after it.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.panicUnloggedWrite", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn panic_unlogged_write(ext: EnvExtension<Obj>, env: &LeanEnvironment) -> LeanEnvironment {
    let msg = format!(
        "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.panicUnloggedWrite \
         Lean.Environment:1715:2: environment extension `{}` logs writes, so a write must name \
         its declaration (`log := .decl`) or be marked `.unlogged`",
        ext_name_string(&ext)
    );
    let inh =
        lean_types::init::prelude::Inhabited::<LeanEnvironment>::from_obj(env.clone().into_obj());
    lean_types::externs::init::prelude::panic_core(&inh, lean_obj::LString::new(&msg))
}

// ----- `instance (m n) [MonadLift m n] [MonadEnv m] : MonadEnv n` (src/Lean/Environment.lean) -----

lean_obj::import! {
    pap fn monad_env_lift_modify_pap(modify_env: Obj, lift: Obj) -> Closure =
        "l_Lean_instMonadEnvOfMonadLift___redArg___lam__0" / 3;
}

/// The lifted `modifyEnv f` (`_lam_0`, given `m`'s `modifyEnv` and the lift): `liftM (modifyEnv
/// f : m Unit)`.
#[lean_obj::lean_export("Lean.instMonadEnvOfMonadLift._redArg._lam_0")]
pub fn monad_env_lift_modify_l(modify_env: Obj, lift: Obj, f: Obj) -> Obj {
    let x = Closure::from_obj(modify_env).into_apply1(f);
    Closure::from_obj(lift).into_apply2(Obj::boxed(0), x)
}

/// `instMonadEnvOfMonadLift`: `getEnv := liftM (getEnv : m Environment)`, `modifyEnv := fun f =>
/// liftM (modifyEnv f : m Unit)` (a `MonadLift` is its `monadLift`).
#[lean_obj::lean_export("Lean.instMonadEnvOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_env_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
) -> lean_types::lean::environment::MonadEnv<Obj> {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    let lift = lift.into_obj();
    let get_env = Closure::cast_ref(&lift).apply2(Obj::boxed(0), menv.get_env().clone());
    let modify_env = monad_env_lift_modify_pap(menv.modify_env().clone(), lift).into_obj();
    MonadEnv::<Obj>::mk(get_env, modify_env)
}

// ----- `ensureExtensionsArraySize` (private, src/Lean/Environment.lean) -----

lean_obj::import! {
    pap fn ensure_extensions_array_size_lam_0_pap(exts: Obj, ext_gens: Obj) -> Closure =
        "l___private_Lean_Environment_0__Lean_ensureExtensionsArraySize___lam__0" / 3;
}

/// `ensureExtensionsArraySize env` (private): the private kernel environment's extension states
/// and generations grown to the registered extensions (`EnvExtension.ensureExtensionsArraySize`,
/// `ensureGensArraySize`), set on both kernel environments (`modifyCheckedAsync`).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.ensureExtensionsArraySize",
    io,
    boxed
)]
pub fn ensure_extensions_array_size(env: LeanEnvironment) -> Result<LeanEnvironment, ExtIoError> {
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    let private = env.base().private();
    let exts = env_ext_ensure_extensions_array_size(private.extensions().clone())?;
    let ext_gens: LArray<Nat> = ensure_gens_array_size_port(private.ext_gens().clone());
    let f = ensure_extensions_array_size_lam_0_pap(exts.into_obj(), ext_gens.into_obj());
    let all = |env| modify_checked_async(env, f.into_obj());
    Ok(journal::by_itself(env, "ensureExtensionsArraySize", all))
}

/// `ensureExtensionsArraySize`'s `({ · with extensions := exts, extGens })` (`_lam_0`).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.ensureExtensionsArraySize._lam_0")]
pub fn ensure_extensions_array_size_lam_0(exts: Obj, ext_gens: Obj, k: Obj) -> Obj {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    let _ = &ext_gens;
    let k = KernelEnvironment::from_obj(k).with_extensions(LArray::from_obj(exts));

    k.with_ext_gens(LArray::from_obj(ext_gens)).into_obj()
}

/// `toString levelParams` in `AddConstAsyncResult.commitConst`'s error message (its `List.toString`
/// specialization at `Name`): `[a, b, c]`, each name as `Name.toString`.
#[lean_obj::lean_export(
    "List.toString._at_.Lean.Environment.AddConstAsyncResult.commitConst.spec_1"
)]
pub fn list_to_string_names(xs: lean_obj::Obj) -> lean_obj::LString {
    let xs = lean_types::List::<Name>::from_obj(xs);
    let mut s = String::from("[");
    for (i, n) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&n.to_string());
    }
    s.push(']');
    lean_obj::LString::new(&s)
}

/// `Environment.displayStats env` (Lean/Environment.lean): the direct imports, the imported
/// modules (memory-mapped ones and bytes), the number of imported constants, the trust level and
/// the number of extensions, then per persistent extension its name, its statistics (when not
/// `Format.nil`, nested by 2) and its number of imported entries, each line on stdout. An
/// extension's state is read with `async` mode as `sync`.
pub fn display_stats(
    env: LeanEnvironment,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _, FormatView};
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    use lean_types::lean::setup::ImportApi as _;
    asked::everything("how many constants the imports have");
    let println = |s: String| {
        slean_init::system::init::system::io::stream_put_str_ln(
            lean_types::externs::init::system::io::get_stdout(),
            lean_obj::LString::new(&s),
        )
        .map(drop)
    };
    let field = |o: &Obj, i: usize| o.ctor().expect("a structure").field(i).clone();
    let descrs: LArray<Obj> = LArray::from_obj(
        lean_obj::monad::LeanRef::<Obj>::new(
            crate::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
                .get()
                .clone(),
        )
        .expect("persistentEnvExtensionsRef is a reference")
        .get(),
    );
    let header = header(&env);
    // `toString env.header.imports`: `#[…]` of each import's `toString`
    let imports: Vec<String> = header
        .imports()
        .iter()
        .map(|i| {
            format!(
                "{}{}import {}{}",
                if i.is_exported() { "public " } else { "" },
                if i.is_meta() { "meta " } else { "" },
                if i.import_all() { "all " } else { "" },
                i.module()
            )
        })
        .collect();
    println(format!(
        "direct imports:                        #[{}]",
        imports.join(", ")
    ))?;
    let regions = header.regions();
    println(format!(
        "number of imported modules:            {}",
        regions.len()
    ))?;
    println(format!(
        "number of memory-mapped modules:       {}",
        regions.iter().filter(|r| r.is_memory_mapped()).count()
    ))?;
    // `(regions.map (·.size)).sum` in `USize`
    let bytes = regions
        .iter()
        .fold(0usize, |acc, r| r.size().wrapping_add(acc));
    println(format!("number of imported bytes:              {bytes}"))?;
    // `env.constants.map₁.size`: `ImportedConsts.size`, a count over the merged trees (a name
    // several modules declare counts once, at its merged node).
    let map1 = field(all_constants(env.clone()).as_obj(), 0);
    println(format!(
        "number of imported consts:             {}",
        slean_rt::containers::const_trie::fold(&map1, 0usize, |n, _, _| n + 1)
    ))?;
    println(format!(
        "trust level:                           {}",
        header.trust_level()
    ))?;
    // `env.base.private.extensions`
    let extensions = field(&field(&field(env.as_obj(), 0), 0), 3);
    println(format!(
        "number of extensions:                  {}",
        LArray::<Obj>::cast_ref(&extensions).len()
    ))?;
    let inst = crate::env::environment::inst_inhabited_persistent_env_extension_state(
        crate::lean_globals::lean::environment::INST_INHABITED_ENV_EXTENSION_STATE
            .get()
            .clone(),
    );
    let inst = Inhabited::<Obj>::from_obj(inst.into_obj());
    for descr in descrs.iter() {
        let ext = EnvExtension::<Obj>::from_obj(field(descr, 0));
        let name = Name::from_obj(field(descr, 1));
        println(format!("extension '{}'", name))?;
        // `.async _` read as `.sync`
        let mode = field(ext.as_obj(), 2);
        let mode = if mode.ctor().is_some_and(|c| c.tag() == 3) {
            Obj::boxed(0)
        } else {
            mode
        };
        let s = get_state_unsafe(
            &inst,
            &ext,
            env.clone(),
            AsyncMode::cast_ref(&mode),
            Name::anonymous(),
            false,
        );
        let stats = field(descr, 5);
        crate::env::pack_read::build_what_it_made_for(&stats, &s);
        let fmt = lean_obj::closure::Closure::cast_ref(&stats).apply1(field(&s, 1));
        let fmt = Format::from_obj(fmt);
        if !matches!(fmt.view(), FormatView::Nil) {
            let nested = Format::nest(lean_obj::Int::from_i64(2), fmt);
            let text = slean_init::core_data::init::data::format::basic::pretty(
                nested,
                slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                Nat::small(0),
                Nat::small(0),
            );
            println(format!("  {}", text.as_str()))?;
        }
        let entries = LArray::<Obj>::cast_ref(&field(&s, 0))
            .iter()
            .map(|es| crate::env::pack_read::entries_len(LArray::cast_ref(es)) as u64)
            .sum::<u64>();
        println(format!("  number of imported entries: {entries}"))?;
    }
    Ok(())
}

/// `Environment.dbgFormatAsyncState env` (src/Lean/Environment.lean): the asynchronous context's
/// declaration prefix, the async constants' names (oldest first) and the names of the private
/// kernel environment's `map₂`, each rendered as `repr` gives it (`Std.Format.pretty` at the default
/// width), as the compiled code builds them.
pub fn dbg_format_async_state(env: LeanEnvironment) -> lean_obj::LString {
    use lean_types::init::data::format::basic::Format;
    use lean_types::lean::environment::{
        AsyncContextApi as _, KernelEnvironmentApi as _, VisibilityMapApi as _,
    };
    let render = |f: Format| -> String {
        slean_init::core_data::init::data::format::basic::pretty(
            f,
            slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
            Nat::from_u64(0),
            Nat::from_u64(0),
        )
        .as_str()
        .to_owned()
    };
    let names_repr = |names: Vec<Name>| -> String {
        let list = List::from_vec(names);
        render(Format::from_obj(list_repr_names(
            slean_init::lean_globals::init::meta::defs::NAME_INST_REPR
                .get()
                .clone()
                .into_obj(),
            list.into_obj(),
        )))
    };
    // `repr (env.asyncCtx?.map (·.declPrefix))`: `Option.repr` at precedence 0.
    let prefix = match env.async_ctx_q().get() {
        None => "none".to_owned(),
        Some(ctx) => render(slean_init::core_data::init::data::repr::repr_add_app_paren(
            Format::append(
                Format::text(lean_obj::LString::new("some ")),
                slean_init::core_data::init::meta::defs::name_repr_prec(
                    ctx.decl_prefix().clone(),
                    &Nat::from_u64(1024),
                ),
            ),
            &Nat::from_u64(0),
        )),
    };
    let mut consts: Vec<Name> = async_consts(&env)
        .rev_list()
        .iter()
        .map(|c| c.const_info().name().clone())
        .collect();
    consts.reverse();
    // `map₂.toList`: the fold's entries, each consed on the front.
    let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(
        env.base().private().constants_unrecorded().map2(),
    );
    let mut keys: Vec<Name> = map2.foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    keys.reverse();
    lean_obj::LString::new(&format!(
        "asyncCtx.declPrefix: {prefix}\nasyncConsts: {}\n  \nbase.private.constants.map₂: {}",
        names_repr(consts),
        names_repr(keys)
    ))
}

lean_obj::import! {
    /// `List.repr` (Init's compiled code) with an element `Repr` instance.
    fn list_repr_names(inst: Obj, l: Obj) -> Obj = "l_List_repr___redArg";
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_nat_deceq_boxed_0() -> lean_obj::closure::Closure = "l_Nat_decEq___boxed" / 2;
        pap fn p_l_nat_reprfast_0() -> lean_obj::closure::Closure = "l_Nat_reprFast" / 1;
        pap fn p_l_uint64_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_ofNat___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.getMaxHeight._boxed_const_1", module = "Lean.Environment")] pub c_l_lean_getmaxheight_boxed_const_1 "Lean.getMaxHeight._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instBEqModuleIdx", module = "Lean.Environment")] pub c_l_lean_instbeqmoduleidx "Lean.instBEqModuleIdx" = { obj(p_l_nat_deceq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHashableModuleIdx", module = "Lean.Environment")] pub c_l_lean_insthashablemoduleidx "Lean.instHashableModuleIdx" = { obj(p_l_uint64_ofnat_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToStringModuleIdx", module = "Lean.Environment")] pub c_l_lean_insttostringmoduleidx "Lean.instToStringModuleIdx" = { obj(p_l_nat_reprfast_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_instimpl_lean_environment_1385329916_hygctx_hyg_23 "_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.AsyncConsts")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.instTypeNameAsyncConsts", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_insttypenameasyncconsts "_private.Lean.Environment.0.Lean.instTypeNameAsyncConsts" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.AsyncConsts")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.59", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_instimpl_lean_environment_2952203382_hygctx_hyg_59 "_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.59" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.Environment.RealizeConstKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstKey", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_insttypenamerealizeconstkey "_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstKey" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.Environment.RealizeConstKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.35", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_instimpl_lean_environment_2375967707_hygctx_hyg_35 "_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.35" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.Environment.RealizeConstResult")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstResult", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_insttypenamerealizeconstresult "_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstResult" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Environment.0.Lean.Environment.RealizeConstResult")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "environment/derived.rs"]
pub mod derived;

// ----- spec 043: the state a batch run with `--incr-load` ends with, patched -----

/// Lists of constants with one of them replaced, by the address of the list as it was and the constant put there, each with
/// that list, so that no other gets the address. A command's list goes on as the list of the command before it: it does
/// here too, and only what the command added is made anew.
#[derive(Default)]
pub struct ReplacedLists(
    std::cell::RefCell<std::collections::HashMap<(usize, usize), [List<AsyncConst>; 2]>>,
);

impl ReplacedLists {
    /// `list` with `c` in the place of the constant of its name.
    fn replace(&self, list: &List<AsyncConst>, c: &AsyncConst) -> Result<List<AsyncConst>, String> {
        let mut known = self.0.borrow_mut();
        let key = |list: &List<AsyncConst>| (list.as_obj().addr(), c.as_obj().addr());
        let (mut before, mut rest) = (Vec::new(), list.clone());
        let mut now = loop {
            if let Some([_, now]) = known.get(&key(&rest)) {
                break now.clone();
            }
            let lean_types::containers::ListView::Cons { head, tail } = rest.view() else {
                let name = c.const_info().name();
                return Err(format!("{name} is not in the asynchronous constants' list"));
            };
            if head.const_info().name() == c.const_info().name() {
                break List::cons(c.clone(), tail.clone());
            }
            before.push(head.clone());
            let tail = tail.clone();
            rest = tail;
        };
        for head in before.into_iter().rev() {
            now = List::cons(head, now);
        }
        known.insert(key(list), [list.clone(), now.clone()]);
        Ok(now)
    }
}

/// spec 043 FR3: who made a constant below the edited commands that one run of these alone made as well. A proof adds to the kernel's environment what it made on
/// a branch of its own: its lemmas, and `f.congr_simp` for an `f` from above that it's the first to ask for. A later proof that asked for that, too, has it on
/// its own branch: then it's there from that proof on, whatever the edited one makes now.
pub struct MadeBelow(std::collections::HashMap<Name, Vec<Name>>);

impl MadeBelow {
    /// Who of those that `end` has and `before` hadn't made one of `wanted`.
    pub fn of(before: &LeanEnvironment, end: &LeanEnvironment, wanted: &[Name]) -> Self {
        let mut made: std::collections::HashMap<Name, Vec<Name>> =
            wanted.iter().map(|n| (n.clone(), Vec::new())).collect();
        if wanted.is_empty() {
            return MadeBelow(made);
        }
        let mut above = Above {
            before: async_consts(before),
            since: Default::default(),
        };
        for c in above.added_on(async_consts(end)) {
            let by = c.const_info().name();
            let mut makes = |n: &Name| {
                if let Some(all) = made.get_mut(n)
                    && all.last() != Some(by)
                {
                    all.push(by.clone());
                }
            };
            makes(by);
            above.made_for(&c, &mut makes);
            above.since.insert(by.clone());
        }
        MadeBelow(made)
    }

    /// Whether `env`, one of the later commands', has `n` from them.
    pub(crate) fn has(&self, env: &LeanEnvironment, n: &Name) -> bool {
        let by = self.0.get(n).into_iter().flatten();
        by.into_iter()
            .any(|c| async_consts_find(async_consts(env), c).is_some())
    }
}

/// The constants that a branch had, by their names, when another one left it: those of `before`, and `since`. The other one has them behind its own ones. It
/// can have an earlier version of one of them, with all that this one's proof made: a command that was given back below an edit has its own branch as it was
/// before that.
struct Above<'a> {
    before: &'a AsyncConsts,
    since: std::collections::HashSet<Name>,
}

impl Above<'_> {
    /// The constants that were made on the branch with `on` since it left the one with these, the first one first.
    fn added_on(&self, on: &AsyncConsts) -> Vec<AsyncConst> {
        let is_above = |c: &&AsyncConst| {
            let n = c.const_info().name();
            self.since.contains(n) || async_consts_find(self.before, n).is_some()
        };
        let its = on.rev_list().iter();
        let mut its: Vec<_> = its.take_while(|c| !is_above(c)).cloned().collect();
        its.reverse();
        its
    }

    /// The names of what was made for the next constant, `c`, on a branch of its own, and on the branches of that: each to `makes`.
    fn made_for(&mut self, c: &AsyncConst, makes: &mut impl FnMut(&Name)) {
        let its = self.added_on(&aconsts_get(c));
        for c in &its {
            makes(c.const_info().name());
            self.made_for(c, makes);
            self.since.insert(c.const_info().name().clone());
        }
        for c in &its {
            self.since.remove(c.const_info().name());
        }
    }
}

/// spec 043 FR3: `old` with the local constants `names` as `new` holds them, in every map that
/// holds a local constant: the asynchronous constants (private and public), the base kernel
/// environments (private and public) and the checked one. The state a run whose later commands
/// come from its snapshot ends with is the snapshot's, with the edited commands' constants (a
/// theorem's new proof) in place of the snapshot's, those that were realized in the edited commands with them (but for those that both runs
/// have alike, [`has_alike`]). `both` are what the two runs of the edited commands left, the snapshot's and the new one. One that neither has on its own branch was made on a proof's: whoever has it on his below made it
/// himself, and keeps it. And one that only a proof of one of the two runs made gets into what the kernel has, or out of it, unless somebody below made it, too (`below`). `Err` when
/// a constant is not held by the same maps in both but for that, the checked environment of either is not computed, or the imported constants
/// aren't the same, over which the new ones were checked (spec 014 FR105). `lists` is one for all states of a run.
pub fn replace_local_constants(
    old: LeanEnvironment,
    [before, new]: [&LeanEnvironment; 2],
    names: &[Name],
    below: &MadeBelow,
    lists: &ReplacedLists,
) -> Result<LeanEnvironment, String> {
    let (Some(ok), Some(nk)) = (old.checked().try_get(), new.checked().try_get()) else {
        return Err("a checked environment is still being computed".into());
    };
    slean_kernel_lean::environment::has_the_imports_of(nk, ok)?;
    let mut env = old;
    for n in names {
        for public in [false, true] {
            let pick = |e: &LeanEnvironment| -> AsyncConsts {
                let m = e.async_consts_map();
                if public {
                    m.public().clone()
                } else {
                    m.private().clone()
                }
            };
            let kpick = |e: &LeanEnvironment| -> KernelEnvironment {
                if public {
                    e.base().public().clone()
                } else {
                    e.base().private().clone()
                }
            };
            let has_it_itself = |e: &&LeanEnvironment| {
                async_consts_find(&pick(e), n).is_some()
                    || kpick(e).constants_unrecorded().local().find(n).is_some()
            };
            if ![before, new].iter().any(has_it_itself) {
                continue;
            }
            let (oac, nac) = (pick(&env), pick(new));
            match (
                async_consts_find(&oac, n).is_some(),
                async_consts_find(&nac, n),
            ) {
                (false, None) => {}
                (true, Some(c)) => {
                    let ac = async_consts_replace(oac, c.clone(), lists)?;
                    env = env.update_async_consts_map(|m| {
                        if public {
                            m.with_public(ac)
                        } else {
                            m.with_private(ac)
                        }
                    });
                }
                _ => {
                    return Err(format!(
                        "{} is not an asynchronous constant of both runs",
                        n
                    ));
                }
            }
            let (ok, nk) = (kpick(&env), kpick(new));
            match (
                ok.constants_unrecorded().local().find(n).is_some(),
                nk.constants_unrecorded().local().find(n).cloned(),
            ) {
                (false, None) => {}
                (true, Some(c)) => {
                    let k = kernel_add_from(ok, &nk, n, c);
                    env = env.update_base(|b| {
                        if public {
                            b.with_public(k)
                        } else {
                            b.with_private(k)
                        }
                    });
                }
                _ => {
                    return Err(format!("{} is not in both runs' base environments", n));
                }
            }
        }
        let (Some(ok), Some(nk)) = (env.checked().try_get().cloned(), new.checked().try_get())
        else {
            return Err("a checked environment is still being computed".into());
        };
        let here = ok.constants_unrecorded().local().find(n).cloned();
        let k = match (here, nk.constants_unrecorded().local().find(n).cloned()) {
            (None, None) => continue,
            (Some(_), None) if below.has(&env, n) => continue,
            (Some(_), None) => slean_kernel_lean::environment::without_constant(ok, n),
            (Some(here), Some(c)) if below.has(&env, n) => {
                if !crate::reuse::kept::same(here.as_obj(), c.as_obj()) {
                    return Err(format!("a later command made another {n}"));
                }
                continue;
            }
            (_, Some(c)) => kernel_add_from(ok, nk, n, c),
        };
        env = env.with_checked(Task::pure(k));
    }
    let (mut all, realized) = {
        let of = |e: &LeanEnvironment| {
            NameMapOf::<AsyncConst>::cast_ref(e.all_realizations().get()).clone()
        };
        (of(&env), of(new))
    };
    let mut any = false;
    for n in names {
        let here = all.contains(quick_cmp, n);
        all = match realized.get(quick_cmp, n) {
            _ if here && below.has(&env, n) => continue,
            Some(c) => all.insert(quick_cmp, n.clone(), c.clone()),
            None if here => all.erase(quick_cmp, n),
            None => continue,
        };
        any = true;
    }
    Ok(match any {
        true => env.with_all_realizations(Task::pure(all.into_obj())),
        false => env,
    })
}

/// spec 043 FR3: whether two environments have the constant `n` alike, or neither has it, in each of the places where
/// [`replace_local_constants`] puts the one's in the place of the other's.
pub fn has_alike(both: [&LeanEnvironment; 2], n: &Name) -> bool {
    use crate::reuse::kept::same;
    let consts = |e: &LeanEnvironment| {
        let all = e.async_consts_map();
        let realized = NameMapOf::<AsyncConst>::cast_ref(e.all_realizations().get());
        [
            async_consts_find(all.private(), n).cloned(),
            async_consts_find(all.public(), n).cloned(),
            realized.get(quick_cmp, n).cloned(),
        ]
    };
    let infos = |e: &LeanEnvironment| {
        [e.base().private(), e.base().public(), e.checked().get()]
            .map(|k| k.constants_unrecorded().local().find(n).cloned())
    };
    let ([was, now], [was_infos, now_infos]) = (both.map(consts), both.map(infos));
    let one = |(was, now): (&Option<AsyncConst>, &Option<AsyncConst>)| match (was, now) {
        (Some(was), Some(now)) => was.as_obj().ptr_eq(now.as_obj()),
        (was, now) => was.is_none() && now.is_none(),
    };
    let info = |(was, now): (&Option<ConstantInfo>, &Option<ConstantInfo>)| match (was, now) {
        (Some(was), Some(now)) => same(was.as_obj(), now.as_obj()),
        (was, now) => was.is_none() && now.is_none(),
    };
    was.iter().zip(&now).all(one) && was_infos.iter().zip(&now_infos).all(info)
}

/// `aconsts` with the constant of `c`'s name replaced by `c`, in its map, its list (its place
/// kept) and its trie of user names; `Err` when `aconsts` does not hold it directly.
fn async_consts_replace(
    aconsts: AsyncConsts,
    c: AsyncConst,
    lists: &ReplacedLists,
) -> Result<AsyncConsts, String> {
    let name = c.const_info().name().clone();
    let list = lists.replace(aconsts.rev_list(), &c)?;
    let map = NameMapOf::<AsyncConst>::cast_ref(aconsts.map())
        .clone()
        .insert(quick_cmp, name.clone(), c.clone());
    let trie = crate::data::data::name_trie::insert(
        aconsts.normalized_trie().clone(),
        &private_to_user_name(&name),
        c.into_obj(),
    );
    Ok(AsyncConsts::mk(
        aconsts.size().clone(),
        list,
        map.into_obj(),
        trie,
    ))
}

/// spec 043 FR3: `old` with the keys `keys` of the declaration-keyed map extension at `idx`
/// (`MapDeclarationExtension`, its state a `NameMap`) as `new` maps them (a key `new` does not map
/// is removed), where the environment keeps that state: the checked environment for the `async`
/// mode (`declRangeExt`'s, `mkMapDeclarationExtension`'s default), the private base one for
/// `local`. `Err` when a state is not such a map.
pub fn replace_map_keys(
    old: LeanEnvironment,
    new: &LeanEnvironment,
    idx: usize,
    keys: &[Name],
) -> Result<LeanEnvironment, String> {
    fn patch(os: Obj, ns: &Obj, keys: &[Name]) -> Obj {
        let os = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&os).clone();
        let ns = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(ns);
        let nmap = TreeMap::<Name, Obj>::cast_ref(ns.state());
        let mut omap = TreeMap::<Name, Obj>::cast_ref(os.state()).clone();
        for k in keys {
            omap = match nmap.get(quick_cmp, k) {
                Some(v) => omap.insert(quick_cmp, k.clone(), v.clone()),
                None => omap.erase(quick_cmp, k),
            };
        }
        os.with_state(omap.into_obj()).into_obj()
    }
    let at = |exts: &LArray<Obj>| -> Option<Obj> { exts.get(idx).cloned() };
    let mut env = old;
    // The private base environment's state (`local`, `mainOnly`).
    if let (Some(os), Some(ns)) = (
        at(env.base().private().extensions()),
        at(new.base().private().extensions()),
    ) && !os.ptr_eq(&ns)
    {
        let patched = patch(os, &ns, keys);
        env = env.update_base(|b| {
            b.update_private(|k| {
                k.update_extensions(|mut exts| {
                    {
                        let mut a = exts.make_mut();
                        a.set(idx, patched);
                    }
                    exts
                })
            })
        });
    }
    // The checked environment's state (`sync`, `async`).
    let (Some(ok), Some(nk)) = (env.checked().try_get().cloned(), new.checked().try_get()) else {
        return Err("a checked environment is still being computed".into());
    };
    if let (Some(os), Some(ns)) = (at(ok.extensions()), at(nk.extensions()))
        && !os.ptr_eq(&ns)
    {
        let patched = patch(os, &ns, keys);
        let k = ok.update_extensions(|mut exts| {
            {
                let mut a = exts.make_mut();
                a.set(idx, patched);
            }
            exts
        });
        env = env.with_checked(Task::pure(k));
    }
    Ok(env)
}

/// [`replace_map_keys`] for an extension whose state the edited commands left as it was on their own branch, and otherwise in the kernel's environment alone: what a
/// proof said there of the constants that it made on a branch of its own. That goes as the constants do ([`replace_local_constants`]).
pub fn replace_checked_map_keys(
    old: LeanEnvironment,
    new: &LeanEnvironment,
    idx: usize,
    keys: &[Name],
    below: &MadeBelow,
) -> Result<LeanEnvironment, String> {
    let (Some(ok), Some(nk)) = (old.checked().try_get().cloned(), new.checked().try_get()) else {
        return Err("a checked environment is still being computed".into());
    };
    let state = |k: &KernelEnvironment| k.extensions().get(idx).cloned();
    let (Some(os), Some(ns)) = (state(&ok), state(nk)) else {
        return Ok(old);
    };
    let os = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&os).clone();
    let ns = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&ns);
    let now = TreeMap::<Name, Obj>::cast_ref(ns.state());
    let mut map = TreeMap::<Name, Obj>::cast_ref(os.state()).clone();
    for n in keys.iter().filter(|n| !below.has(&old, n)) {
        map = match now.get(quick_cmp, n) {
            Some(v) => map.insert(quick_cmp, n.clone(), v.clone()),
            None => map.erase(quick_cmp, n),
        };
    }
    let state = os.with_state(map.into_obj()).into_obj();
    let k = ok.update_extensions(|mut exts| {
        exts.make_mut().set(idx, state);
        exts
    });
    Ok(old.with_checked(Task::pure(k)))
}

/// spec 043 FR3: `final_` with the values of the declaration-keyed map extension at `idx` that
/// `before` does not map (the keys the later commands added) mapped by `f`, where the environment
/// keeps that state (the private base environment, the checked one): the later commands'
/// declaration ranges moved by the lines an edit added or removed above them.
pub fn map_later_values(
    final_: LeanEnvironment,
    before: &LeanEnvironment,
    idx: usize,
    f: &dyn Fn(&Obj) -> Obj,
) -> Result<LeanEnvironment, String> {
    fn patch(fs: Obj, bs: &Obj, f: &dyn Fn(&Obj) -> Obj) -> Obj {
        let fs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs).clone();
        let bs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(bs);
        let bmap = TreeMap::<Name, Obj>::cast_ref(bs.state());
        let fmap = TreeMap::<Name, Obj>::cast_ref(fs.state()).clone();
        let later: Vec<(Name, Obj)> = fmap.foldl(Vec::new(), |mut v, k, x| {
            if !bmap.contains(quick_cmp, k) {
                v.push((k.clone(), f(x)));
            }
            v
        });
        let fmap = later
            .into_iter()
            .fold(fmap, |m, (k, x)| m.insert(quick_cmp, k, x));
        fs.with_state(fmap.into_obj()).into_obj()
    }
    let at = |exts: &LArray<Obj>| -> Option<Obj> { exts.get(idx).cloned() };
    let mut env = final_;
    if let (Some(fs), Some(bs)) = (
        at(env.base().private().extensions()),
        at(before.base().private().extensions()),
    ) && !fs.ptr_eq(&bs)
    {
        let patched = patch(fs, &bs, f);
        env = env.update_base(|b| {
            b.update_private(|k| {
                k.update_extensions(|mut exts| {
                    {
                        let mut a = exts.make_mut();
                        a.set(idx, patched);
                    }
                    exts
                })
            })
        });
    }
    let (Some(fk), Some(bk)) = (env.checked().try_get().cloned(), before.checked().try_get())
    else {
        return Err("a checked environment is still being computed".into());
    };
    if let (Some(fs), Some(bs)) = (at(fk.extensions()), at(bk.extensions()))
        && !fs.ptr_eq(&bs)
    {
        let patched = patch(fs, &bs, f);
        let k = fk.update_extensions(|mut exts| {
            {
                let mut a = exts.make_mut();
                a.set(idx, patched);
            }
            exts
        });
        env = env.with_checked(Task::pure(k));
    }
    Ok(env)
}

/// spec 043 FR12: `env` with the state of the persistent extension at `idx` (a `NameMap`, as
/// `declRangeExt`'s) replaced in each of its two views by what `f` gives for it: its private base
/// environment's (`f(false, map)`) and its checked environment's (`f(true, map)`); `None` leaves a
/// view as it is.
pub fn map_name_map_state(
    env: LeanEnvironment,
    idx: usize,
    f: &mut dyn FnMut(bool, &TreeMap<Name, Obj>) -> Result<Option<TreeMap<Name, Obj>>, String>,
) -> Result<LeanEnvironment, String> {
    let at = |exts: &LArray<Obj>| -> Option<Obj> { exts.get(idx).cloned() };
    let mut env = env;
    if let Some(s) = at(env.base().private().extensions()) {
        let st = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).clone();
        if let Some(m) = f(false, TreeMap::<Name, Obj>::cast_ref(st.state()))? {
            let patched = st.with_state(m.into_obj()).into_obj();
            env = env.update_base(|b| {
                b.update_private(|k| {
                    k.update_extensions(|mut exts| {
                        {
                            let mut a = exts.make_mut();
                            a.set(idx, patched);
                        }
                        exts
                    })
                })
            });
        }
    }
    let Some(k) = env.checked().try_get().cloned() else {
        return Err("a checked environment is still being computed".into());
    };
    if let Some(s) = at(k.extensions()) {
        let st = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).clone();
        if let Some(m) = f(true, TreeMap::<Name, Obj>::cast_ref(st.state()))? {
            let patched = st.with_state(m.into_obj()).into_obj();
            let k = k.update_extensions(|mut exts| {
                {
                    let mut a = exts.make_mut();
                    a.set(idx, patched);
                }
                exts
            });
            env = env.with_checked(Task::pure(k));
        }
    }
    Ok(env)
}

/// spec 043 FR3: `final_` with the entries of the simple persistent extension at `idx` (its state
/// a pair of a list, newest first, and a `PersistentArray` of the same entries: Lean's
/// `moduleDocExt`) as the new run has them: those that it has where `before` ends, in `now`, and behind them the ones that `final_` has more than `before`,
/// mapped by `f`. `Err` when `final_` doesn't begin with `before`'s: a command below may have put back an earlier environment. (They're compared by what's in them: the same can be another object,
/// where a command below ran again.)
pub fn map_later_list_entries(
    final_: LeanEnvironment,
    [before, now]: [&LeanEnvironment; 2],
    idx: usize,
    f: &dyn Fn(&Obj) -> Obj,
) -> Result<LeanEnvironment, String> {
    use crate::reuse::kept::same;
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    type Entries = lean_types::Prod<List<Obj>, PersistentArray<Obj>>;
    let at =
        |e: &LeanEnvironment| -> Option<Obj> { e.base().private().extensions().get(idx).cloned() };
    let (Some(fs), Some(bs), Some(ns)) = (at(&final_), at(before), at(now)) else {
        return Ok(final_);
    };
    if fs.ptr_eq(&ns) {
        return Ok(final_);
    }
    let of = |s: &Obj| {
        let state = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(s).state();
        Entries::cast_ref(state).clone()
    };
    let (all, old, new) = (of(&fs), of(&bs), of(&ns));
    let other = "the extension's list does not end with the earlier one's";
    // (an array made by hand can say any size)
    let size = |a: &Entries| PersistentArrayExt::size(a.snd()).to_small();
    let none = "the extension's array hasn't all the entries that it says";
    let (Some(from), Some(to)) = (size(&old), size(&all)) else {
        return Err(none.into());
    };
    let [listed, before] = [&all, &old].map(|a| a.fst().iter().count());
    let (Some(more), true) = (listed.checked_sub(before), to >= from) else {
        return Err(other.into());
    };
    let mut its = all.fst().iter().skip(more).zip(old.fst().iter());
    let both = |i| all.snd().get(i).zip(old.snd().get(i));
    if !its.all(|(a, b)| same(a, b)) || !(0..from).all(|i| both(i).is_some_and(|(a, b)| same(a, b)))
    {
        return Err(other.into());
    }
    let later: Vec<Obj> = all.fst().iter().take(more).map(f).collect();
    let list = later
        .into_iter()
        .rev()
        .fold(new.fst().clone(), |list, e| List::cons(e, list));
    let mut arr = new.snd().clone();
    for i in from..to {
        arr = arr.push(all.snd().get(i).map(f).ok_or(none)?);
    }
    let patched = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs).clone();
    let patched = patched
        .with_state(lean_types::Prod::new(list, arr).into_obj())
        .into_obj();
    Ok(final_.update_base(|b| {
        b.update_private(|k| {
            k.update_extensions(|mut exts| {
                {
                    let mut a = exts.make_mut();
                    a.set(idx, patched);
                }
                exts
            })
        })
    }))
}

/// spec 043 FR3: `final_` with the entry list of the simple persistent extension at `idx` (a list
/// of the module's entries, newest first, each added only when not there yet: Lean's
/// `extraModUses`) as a run would have built it whose edited commands added `new_after`'s entries
/// (from `before`) where the snapshot's run added `old_after`'s: the later commands' entries that
/// the edited commands now add are dropped from where those commands added them (they would not
/// add them again). `Err` when the edited commands no longer add an entry they added (a later
/// command may have tried to add it, unrecorded), or a list does not end with the earlier one's. All that goes by their own branch: whoever adds one asks the list
/// that he has there, and what a proof added, on a branch of its own, is in the kernel's environment alone. There the edited commands' entries, all of them,
/// are the new run's, and the later ones' stand behind them.
pub fn patch_dedup_list(
    final_: LeanEnvironment,
    before: &LeanEnvironment,
    old_after: &LeanEnvironment,
    new_after: &LeanEnvironment,
    idx: usize,
    same: &dyn Fn(&Obj, &Obj) -> bool,
) -> Result<LeanEnvironment, String> {
    /// The entries of `l` before those that `stop` has, with which it ends, newest first.
    fn prefix(
        l: &List<Obj>,
        stop: &List<Obj>,
        same: &dyn Fn(&Obj, &Obj) -> bool,
    ) -> Result<Vec<Obj>, String> {
        let mut later: Vec<Obj> = l.iter().cloned().collect();
        let earlier = later.split_off(later.len().saturating_sub(stop.iter().count()));
        match earlier.iter().zip(stop.iter()).all(|(a, b)| same(a, b)) {
            true if earlier.len() == stop.iter().count() => Ok(later),
            _ => Err("the extension's list does not end with the earlier one's".into()),
        }
    }
    let state = |s: &Obj| {
        PersistentEnvExtensionState::<Obj, Obj>::cast_ref(s)
            .state()
            .clone()
    };
    let list = |s: &Obj| {
        lean_types::Prod::<List<Obj>, Obj>::from_obj(state(s))
            .fst()
            .clone()
    };
    let at = |exts: &LArray<Obj>| -> Option<Obj> { exts.get(idx).cloned() };
    let own = |e: &LeanEnvironment| at(e.base().private().extensions());
    let added: Vec<Obj> = match [before, old_after, new_after].map(own) {
        [Some(b), Some(o), Some(n)] => {
            let old_adds = prefix(&list(&o), &list(&b), same)?;
            let new_adds = prefix(&list(&n), &list(&b), same)?;
            if !old_adds.iter().all(|o| new_adds.iter().any(|n| same(o, n))) {
                return Err("the edited commands no longer add an entry they added".into());
            }
            let is_new = |n: &Obj| !old_adds.iter().any(|o| same(o, n));
            new_adds.into_iter().filter(is_new).collect()
        }
        _ => Vec::new(),
    };
    let all = persistent_env_extensions_ref().get();
    let of = all
        .iter()
        .find(|e| e.to_env_extension().idx().to_small() == Some(idx));
    let add = of
        .ok_or("no extension has that index")?
        .add_entry_fn()
        .as_obj();
    let add = Closure::from_obj(add.clone());
    let patch = |fs: Obj, os: &Obj, ns: &Obj| -> Result<Obj, String> {
        let later = prefix(&list(&fs), &list(os), same)?;
        let later = later
            .into_iter()
            .rev()
            .filter(|e| !added.iter().any(|a| same(a, e)));
        let all = later.fold(state(ns), |all, e| add.clone().into_apply2(all, e));
        let st = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs).clone();
        Ok(st.with_state(all).into_obj())
    };
    let mut env = final_;
    if let (Some(fs), Some(bs), Some(os), Some(ns)) =
        (own(&env), own(before), own(old_after), own(new_after))
        && !(os.ptr_eq(&bs) && ns.ptr_eq(&bs))
    {
        let patched = patch(fs, &os, &ns)?;
        env = env.update_base(|b| {
            b.update_private(|k| {
                k.update_extensions(|mut exts| {
                    {
                        let mut a = exts.make_mut();
                        a.set(idx, patched);
                    }
                    exts
                })
            })
        });
    }
    let checked = |e: &LeanEnvironment| e.checked().try_get().cloned();
    let (Some(fk), Some(bk), Some(ok), Some(nk)) = (
        checked(&env),
        checked(before),
        checked(old_after),
        checked(new_after),
    ) else {
        return Err("a checked environment is still being computed".into());
    };
    if let (Some(fs), Some(bs), Some(os), Some(ns)) = (
        at(fk.extensions()),
        at(bk.extensions()),
        at(ok.extensions()),
        at(nk.extensions()),
    ) && !(os.ptr_eq(&bs) && ns.ptr_eq(&bs))
    {
        let patched = patch(fs, &os, &ns)?;
        let k = fk.update_extensions(|mut exts| {
            {
                let mut a = exts.make_mut();
                a.set(idx, patched);
            }
            exts
        });
        env = env.with_checked(Task::pure(k));
    }
    Ok(env)
}

/// spec 043 FR3: the names of the constants the module itself added to `env`:
/// the private base environment's, the asynchronous ones' and the checked environment's local
/// constants (those an asynchronous theorem's task added, its auxiliary lemmas, are in the last
/// two only).
pub fn local_constant_names(
    env: &LeanEnvironment,
) -> std::collections::BTreeMap<slean_base::names::Name, Name> {
    let mut out = std::collections::BTreeMap::new();
    let mut add = |n: &Name| {
        out.insert(lean_types::names::kept(n), n.clone());
    };
    let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(
        env.base().private().constants_unrecorded().map2(),
    );
    map2.foldl((), |(), k, _| add(k));
    for c in async_consts(env).rev_list().iter() {
        add(c.const_info().name());
    }
    if let Some(k) = env.checked().try_get() {
        let map2 =
            PersistentHashMap::<Name, ConstantInfo>::cast_ref(k.constants_unrecorded().map2());
        map2.foldl((), |(), n, _| add(n));
    }
    out
}
