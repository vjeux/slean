//! Lean/Environment.lean on the safe API, with slean's recording for incremental elaboration
//! (spec 031): extension state reads and writes, constant lookups and
//! additions, and every path of theirs, Lean's panics included, in Rust (the all-Rust binary has no
//! compiled original to fall back on).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::compat::{CompatWriteLog, env_ext_name};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantVal, ConstantValApi, DefinitionSafety, DefinitionValApi,
};
use lean_types::lean::environment::{
    AsyncBranch, AsyncConst, AsyncConstApi, AsyncConstantInfo, AsyncConstantInfoApi, AsyncConsts,
    AsyncConstsApi, AsyncContextApi, AsyncMode, AsyncModeView, ConstantKind, Diagnostics,
    DiagnosticsApi, EnvExtension, EnvironmentHeader, EnvironmentHeaderApi, KernelEnvironment,
    KernelEnvironmentApi, LeanEnvironment, LeanEnvironmentApi, OLeanEntries, OLeanEntriesApi,
    OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi, PersistentEnvExtensionState,
    PersistentEnvExtensionStateApi, RealizationContext, RealizationContextApi, VisibilityMapApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::setup::Import;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{List, Task};
use slean_rt::containers::const_map::ConstMapExt;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{HashMapExt, PersistentHashMapExt, TreeMapExt};

type ConstMap = lean_types::compat::KernelConstants;
use lean_types::prelude::*;
use slean_record::{ConstPart, Fp, keyed};
use std::cell::Cell;

type LOption<T> = lean_types::Option<T>;

/// The recording key of an extension: its name's fingerprint, kept per thread by the extension's
/// index (a name is fixed at registration; the name object is compared, so another extension object
/// at the same index is hashed again). Every state access of a recorded run asks for it.
fn ext_key<T: Value>(ext: &EnvExtension<T>) -> Fp {
    use lean_types::lean::environment::EnvExtensionApi as _;
    thread_local! {
        static KEYS: std::cell::RefCell<Vec<Option<(Name, Fp)>>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }
    let name = env_ext_name(ext);
    let Some(idx) = ext.idx().to_small().filter(|&i| i < 1 << 16) else {
        return keyed::ext_fp(&name);
    };
    KEYS.with(|keys| {
        if let Some(Some((n, fp))) = keys.borrow().get(idx)
            && n.as_obj().ptr_eq(name.as_obj())
        {
            return *fp;
        }
        let fp = keyed::ext_fp(&name);
        let mut keys = keys.borrow_mut();
        if keys.len() <= idx {
            keys.resize(idx + 1, None);
        }
        keys[idx] = Some((name, fp));
        fp
    })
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
fn imported(env: &LeanEnvironment, n: &Name) -> bool {
    base_get(env).constants().imported_get(n).is_some()
}

/// Records a read of the constant `n`'s `part` when the file may have added it, and sinks it as
/// a read of the imports' state (spec 043 FR13: an absent constant may be one an import adds).
fn record_local(env: &LeanEnvironment, n: &Name, part: ConstPart) {
    if slean_record::import_reads::on() {
        slean_record::import_reads::record_imported(keyed::name_fp(n), part);
    }
    if slean_record::active() && !imported(env, n) {
        slean_record::record_local(keyed::name_fp(n), part);
    }
}

/// spec 043 FR13: a read of extension `ext` at the key `key` of an imported module's entries,
/// sunk as a read of the imports' state (a frame records only the file's own entries).
pub(crate) fn sink_ext_key(ext: &EnvExtension<Obj>, key: &Name) {
    if slean_record::import_reads::on() {
        slean_record::import_reads::sink(slean_record::Read::ExtKey {
            ext: ext_key(ext),
            key: keyed::name_fp(key),
        });
    }
}

/// spec 043 FR13: the extensions whose state holds the file's own entries alone (a map or tag
/// declaration extension: their imported entries are read module by module, through
/// `getModuleEntries`, which records them), by recording key (the fingerprint of the
/// extension's name, the declaration that registers it: the same extension in every session,
/// whatever index a session gives it).
static LOCAL_ONLY: std::sync::RwLock<rustc_hash::FxHashSet<Fp>> = std::sync::RwLock::new(
    rustc_hash::FxHashSet::with_hasher(rustc_hash::FxBuildHasher),
);

/// spec 043 FR13: `ext`'s state holds the file's own entries alone (its imported entries are
/// not folded into it at import).
pub(crate) fn mark_local_only(ext: &EnvExtension<Obj>) {
    LOCAL_ONLY
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .insert(ext_key(ext));
}

fn local_only(ext: &EnvExtension<Obj>) -> bool {
    let k = ext_key(ext);
    LOCAL_ONLY
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .contains(&k)
}

/// A read of `ext`'s state: recorded in the current frame (spec 031 FR88) and, unless it is a
/// persistent extension's folded state (`persistent`: `PersistentEnvExtension.getState`, not its
/// imported entries) that holds the file's own entries alone, sunk as a read of the imports'
/// state (spec 043 FR13).
fn record_state_read(ext: &EnvExtension<Obj>, persistent: bool) {
    if !slean_record::wants_reads() {
        return;
    }
    if slean_record::import_reads::on() && !(persistent && local_only(ext)) {
        slean_record::record_ext(ext_key(ext));
    } else if slean_record::active() {
        slean_record::record_ext_frame(ext_key(ext));
    }
}

/// A lookup of `key` in extension `ext` (its imported modules' entries and its state), which the
/// caller makes under `unrecorded`: recorded in the current frame as a read of the state (the
/// file's own entries may be any), sunk as a read of that key of the imports' state (spec 043
/// FR13).
pub(crate) fn keyed_lookup(ext: &EnvExtension<Obj>, key: &Name) {
    if slean_record::active() {
        slean_record::record_ext_frame(ext_key(ext));
    }
    sink_ext_key(ext, key);
}

/// spec 043 FR13: a read of extension `ext`'s imported entries, whole, sunk as a read of the
/// imports' state (a keyed caller sinks its key and reads them under `unrecorded`).
fn sink_ext(ext: &EnvExtension<Obj>) {
    if slean_record::import_reads::on() {
        slean_record::import_reads::sink(slean_record::Read::Ext { ext: ext_key(ext) });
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
    exts.get(i)
        .cloned()
        .map(|s| crate::env::lazy_import::force(i, s))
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

thread_local! {
    /// The extension whose `addEntry` recorded its entry: the state write its original makes next
    /// (through `modifyStateCore`) is that entry, so it is not recorded again. Any next write on
    /// the thread clears it.
    static ENTRY_WRITE: Cell<Option<Fp>> = const { Cell::new(None) };
}

static STATE_FN: std::sync::Once = std::sync::Once::new();

/// Records a write of `ext`'s state: with the state before the write when the environment keeps
/// it, so that a command's net no-op writes (a scope pushed and popped) are told at its end.
fn record_write(ext: &EnvExtension<Obj>, env: &LeanEnvironment) {
    if !slean_record::recording_enabled() {
        return;
    }
    let fp = ext_key(ext);
    if ENTRY_WRITE.with(|e| e.take()) == Some(fp) {
        return;
    }
    match local_state(ext, env) {
        Some((idx, before)) => {
            STATE_FN.call_once(|| keyed::set_state_fn(state_at));
            keyed::write_state(fp, idx, before);
        }
        None => slean_record::write_ext(fp),
    }
}

/// Records a write of `ext`'s state by an operation whose effect depends only on the state before
/// it and on `op` (a scope pushed or popped, a namespace's scoped entries activated): versioned
/// as the entry `op`, like an added entry, instead of by the state's difference (a push shifts
/// the scope stack, so a positional diff walks every scope's state); the state write the
/// operation makes next is not recorded again.
pub(crate) fn record_op_write(ext: &EnvExtension<Obj>, op: &Obj) {
    if !slean_record::recording_enabled() {
        return;
    }
    let fp = ext_key(ext);
    keyed::write_entry(fp, op);
    ENTRY_WRITE.with(|e| e.set(Some(fp)));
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
    record_state_read(ext, false);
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
             Lean.Environment:1611:4: invalid environment extension has been accessed",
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
    record_state_read(ext, false);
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
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    get_slot(ext, env, async_mode, async_decl, gen_recorded)
        .map(|s| crate::env::lazy_import::force(idx, s))
}

/// The extension state slot `getStateUnsafe` reads, as stored: a lazy imported state not forced
/// (crate::env::lazy_import); `None` where it panics.
fn get_slot(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> Option<Obj> {
    if unrecorded_read(ext, env, gen_recorded) {
        return None;
    }
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    // spec 011 FR30: an extension registered since the states were made has its initial state
    let at = |exts: &LArray<Obj>| exts.get(idx).cloned().or_else(|| initial_state(ext));
    let local = env.base().private().extensions();
    let branch = match async_mode.view() {
        AsyncModeView::Sync => return at(env.checked().get().extensions()),
        AsyncModeView::Async { branch } => branch,
        _ => return at(local),
    };
    // `asyncDecl` anonymous: Lean's `panic!` there is discarded by its compiler (its `Unit` result
    // is unused), so the lookups below run on the anonymous name
    if base_get(env).constants().contains(async_decl) {
        return at(local);
    }
    let ac = async_consts(env);
    if let Some(c) = async_consts_find(ac, async_decl) {
        match branch {
            AsyncBranch::AsyncEnv => {
                return match c.exts_q().get() {
                    Some(t) => at(t.get()),
                    None => at(local),
                };
            }
            AsyncBranch::MainEnv => {
                if !c.is_realized() {
                    return at(local);
                }
                if let Some(t) = c.exts_q().get() {
                    return at(t.get());
                }
            }
        }
    }
    match find_rec_and_parent(ac, async_decl) {
        Some((c, parent)) => {
            // `parentExts?`: the parent's, or the local state at the top.
            let parent_exts = match &parent {
                Some(pc) => pc.exts_q().get().map(|t| t.get()),
                None => Some(local),
            };
            let own = c.exts_q().get().map(|t| t.get());
            let exts = match branch {
                AsyncBranch::AsyncEnv => own.or(parent_exts),
                AsyncBranch::MainEnv => {
                    if c.is_realized() {
                        own
                    } else {
                        parent_exts
                    }
                }
            };
            if let Some(exts) = exts {
                return at(exts);
            }
        }
        None => {
            let all = NameMapOf::<AsyncConst>::cast_ref(env.all_realizations().get());
            if let Some(c) = all.get(quick_cmp, async_decl)
                && let Some(t) = c.exts_q().get()
            {
                return at(t.get());
            }
        }
    }
    at(local)
}

/// `modifyStateCore`, behind every write of an extension's state: records the write.
pub fn modify_state_core(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    record_write(&ext, &env);
    // `local`, and `mainOnly` outside asynchronous contexts, update `base.private.extensions` in
    // place; the other modes (through `modifyCheckedAsync`'s task) and every panic are the
    // original's.
    let local = match async_mode.view() {
        AsyncModeView::Local => true,
        AsyncModeView::MainOnly => env.async_ctx_q().get().is_none(),
        _ => false,
    };
    let private = env.base().private();
    let idx = ext.idx().to_u64().and_then(|i| usize::try_from(i).ok());
    let gen_idx: Option<Option<usize>> = match ext.gen_idx_q().get() {
        Some(i) if bump_gen => Some(i.to_u64().and_then(|i| usize::try_from(i).ok())),
        _ => None,
    };
    let in_range = |i: Option<usize>, n: usize| i.is_some_and(|i| i < n);
    let gen_in_range = gen_idx.is_none_or(|g| in_range(g, private.ext_gens().len()));
    let fast = local && in_range(idx, private.extensions().len()) && gen_in_range;
    if !fast {
        return modify_state_core_slow(ext, env, f, async_mode, async_decl, bump_gen);
    }
    let (idx, gen_idx) = (idx.unwrap_or_default(), gen_idx.flatten());
    let _ = gen_idx;
    let f = Closure::from_obj(f);
    // `{ env with base.private.extensions := ext.modifyStateImpl .. f }` (and the generation bump
    // before it), each field updated in place (spec 016) so that `f` updates a state nothing
    // else holds in place.
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    env.update_base(|base| {
        base.update_private(|k| {
            let k = match gen_idx {
                Some(g) => k
                    .update_ext_gens(|mut gens| {
                        {
                            let mut gm = gens.make_mut();
                            let v = gm.take(g);
                            gm.set(g, v.add(&Nat::small(1)));
                        }
                        gens
                    })
                    .update_tracked_gen(|t| t.add(&Nat::small(1))),
                None => k,
            };
            k.update_extensions(|mut exts| {
                {
                    let mut a = exts.make_mut();
                    let s = crate::env::lazy_import::force(idx, a.take(idx));
                    a.set(idx, f.apply1(s));
                }
                exts
            })
        })
    })
}

/// `modifyStateCore`'s other paths (Lean/Environment.lean:1652): the generation bump (out of range,
/// a panic), then by mode: `mainOnly` panics in an asynchronous context and otherwise updates the
/// extensions in place like `local`; `async` checks its declaration against the asynchronous
/// context; `sync` and `async` panic in a realization context for an extension without `replay?`,
/// and otherwise go through `modifyCheckedAsync`. Each panic returns the environment as given.
///
/// The panics are decided first, on the environment as given, and in Lean's order: none of them
/// reads what the generation bump changes. The environment is then held once while the bump and
/// `f` update it, in place. Kept beside its update for the panics, as before, it
/// made every write of a `sync` extension copy the environment, its base, its kernel environment
/// and its extension array (each `Decl.saveImpure` of a 10,000-entry table's compilation).
fn modify_state_core_slow(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    use lean_types::lean::environment::{KernelEnvironmentApi as _, VisibilityMapApi as _};
    let panic = |env: &LeanEnvironment, line: u32, col: u32, msg: &str| -> LeanEnvironment {
        let msg = format!(
            "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.modifyStateCore \
             Lean.Environment:{line}:{col}: {msg}"
        );
        let inh = Inhabited::<LeanEnvironment>::from_obj(env.clone().into_obj());
        lean_types::externs::init::prelude::panic_core(&inh, lean_obj::LString::new(&msg))
    };
    // The generation bump, or its panic (whose environment the write goes on with): an index past
    // the generations, even with those of the extensions registered since the environment was made
    // added (spec 011 FR30).
    let gen_idx = match ext.gen_idx_q().get() {
        Some(g) if bump_gen => Some(g.to_u64().map_or(usize::MAX, |g| g as usize)),
        _ => None,
    };
    let bump =
        gen_idx.filter(|&g| g < env.base().private().ext_gens().len() || g < num_tracked_exts());
    let mut env = env;
    if gen_idx.is_some() && bump.is_none() {
        env = panic(&env, 1664, 8, INVALID_EXT_MSG);
    }
    if let Some((line, col, msg)) = mode_panic(&ext, &env, async_mode, &async_decl) {
        return panic(&env, line, col, &msg);
    }
    if let Some(g) = bump {
        env = env.update_base(|base| {
            base.update_private(|k| {
                let k = if g < k.ext_gens().len() {
                    k
                } else {
                    k.update_ext_gens(ensure_gens_array_size_port)
                };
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
        });
    }
    match async_mode.view() {
        AsyncModeView::MainOnly | AsyncModeView::Local => env.update_base(|base| {
            base.update_private(|k| {
                k.update_extensions(|exts| {
                    modify_state_impl_port(&ext, exts, |s| Closure::cast_ref(&f).apply1(s))
                })
            })
        }),
        _ => modify_checked_async(env, msc_lam_0_pap(ext.into_obj(), f).into_obj()),
    }
}

/// The panic of `modifyStateCore`'s mode, if any (its line, column and message): `mainOnly` in an
/// asynchronous context; `async` without its declaration or outside the asynchronous context;
/// `sync` and `async` in a realization context, for an extension without `replay?`.
fn mode_panic(
    ext: &EnvExtension<Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
) -> Option<(u32, u32, String)> {
    use lean_types::lean::environment::AsyncContextApi as _;
    match async_mode.view() {
        AsyncModeView::MainOnly => env.async_ctx_q().get().map(|ctx| {
            let descr = async_context_descr(ctx.clone());
            let msg = format!(
                "environment extension is marked as `mainOnly` but used in {}",
                descr.as_str()
            );
            (1670, 13, msg)
        }),
        AsyncModeView::Local => None,
        view => {
            if matches!(view, AsyncModeView::Async { .. }) {
                if matches!(
                    async_decl.view(),
                    lean_types::init::prelude::NameView::Anonymous
                ) {
                    let msg = "called on `async` extension, must set `asyncDecl` in that case";
                    return Some((1677, 15, msg.to_string()));
                }
                if let Some(ctx) = env.async_ctx_q().get() {
                    if !env_ext_async_may_modify(ext, env.clone(), async_decl.clone(), async_mode) {
                        let msg = format!(
                            "`asyncDecl` `{}` is outside current context {}",
                            name_to_string(async_decl),
                            name_to_string(ctx.decl_prefix())
                        );
                        return Some((1681, 17, msg));
                    }
                }
            }
            if ext.replay_q().get().is_none() {
                if let Some(ctx) = env.async_ctx_q().get() {
                    if let Some(n) = ctx.realizing_stack().iter().next() {
                        let msg = format!(
                            "environment extension must set `replay?` field to be used in \
                             realization context '{}'",
                            name_to_string(n)
                        );
                        return Some((1685, 15, msg));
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
            modify_state_impl_port(ext, exts, |s| Closure::cast_ref(&f).apply1(s))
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
        let efp = slean_record::keyed::entry_digest(&b);
        slean_record::write_ext_entry(fp, efp);
        if efp.is_some() {
            ENTRY_WRITE.with(|e| e.set(Some(fp)));
        }
    }
    // `ext.toEnvExtension.modifyState env fun s => { s with state := ext.addEntryFn s.state b }`
    let add = ext.add_entry_fn().clone();
    let f = pea_lam_0_pap(add, b);
    let e = EnvExtension::<Obj>::from_obj(ext.to_env_extension().clone().into_obj());
    env_ext_modify_state(e, env, f.into_obj(), async_mode, async_decl, true, log)
}

// ----- Persistent extensions (OLeanEntries, PersistentEnvExtension) -----

/// `OLeanEntries.uniform a`: the same entries at every level.
pub fn olean_entries_uniform(a: Obj) -> OLeanEntries<Obj> {
    OLeanEntries::mk(a.clone(), a.clone(), a)
}
/// `OLeanEntries.get e level`.
pub fn olean_entries_get(e: &OLeanEntries<Obj>, level: OLeanLevel) -> Obj {
    match level {
        OLeanLevel::Exported => e.exported().clone(),
        OLeanLevel::Server => e.server().clone(),
        OLeanLevel::Private => e.private().clone(),
    }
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
    let exts = match level {
        OLeanLevel::Exported => env.base().private().extensions(),
        _ => env.server_base_exts(),
    };
    let idx = ext
        .to_env_extension()
        .idx()
        .to_u64()
        .and_then(|i| usize::try_from(i).ok());
    // `(ext.toEnvExtension.getStateImpl exts).importedEntries[m]!`
    let state = match idx.and_then(|i| exts.get(i).map(|s| (i, s))) {
        Some((i, s)) => crate::env::lazy_import::force(i, s.clone()),
        None => get_state_impl_panic(&default_persistent_state(&inst)),
    };
    let entries = imported_entries(&state, m).unwrap_or_else(array_get_panic);
    sink_ext(EnvExtension::<Obj>::cast_ref(
        ext.to_env_extension().as_obj(),
    ));
    // spec 017 FR59: a pack-held module's entries of an extension read only through here, built
    // when first read.
    crate::env::pack_read::deferred_entries(&entries).unwrap_or(entries)
}
/// `PersistentEnvExtension.getModuleIREntries ext env m`: the interpreter's, `#[]` past the end.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.getModuleIREntries", erased = [0, 1, 2], boxed, red_arg(x3, x4 borrowed, x5 borrowed, x6 borrowed), red_arg_boxed)]
pub fn get_module_ir_entries(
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
    let entries = imported_entries(&state, m).unwrap_or_else(|| LArray::from_vec(Vec::new()));
    sink_ext(EnvExtension::<Obj>::cast_ref(
        ext.to_env_extension().as_obj(),
    ));
    // spec 017 FR59: a pack-held module's IR declarations, built when first read.
    crate::env::pack_read::deferred_entries(&entries).unwrap_or(entries)
}

/// spec 017 FR59: [`get_module_ir_entries`]'s entries as imported: a pack-held module's deferred
/// marker left as it is (the interpreter's lookup of one declaration builds it alone,
/// `pack_read::deferred_entry`).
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
    sink_ext(EnvExtension::<Obj>::cast_ref(
        ext.to_env_extension().as_obj(),
    ));
    imported_entries(&state, m).unwrap_or_else(|| LArray::from_vec(Vec::new()))
}
/// `PersistentEnvExtension.getState ext env asyncMode asyncDecl genRecorded`: the state part of
/// `EnvExtension.getState` (recorded there).
pub fn persistent_get_state(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> Obj {
    persistent_state_ref(
        || inst.default().clone(),
        ext,
        &env,
        async_mode,
        &async_decl,
        gen_recorded,
    )
}
/// `PersistentEnvExtension.getState` on a borrowed environment, the `Inhabited` default built only
/// where the original needs it (its panic paths): no allocation and no reference-count traffic
/// on the shared environment on the way to the state.
/// The state `computeExtEntries` passes to `ext`'s `exportEntriesFn`: [`persistent_state_ref`]'s,
/// except that a lazy imported state no read or write needed is not computed when the exported
/// entries do not depend on it (crate::env::lazy_import::unmodified_export_state).
pub(crate) fn persistent_export_state(
    default: impl FnOnce() -> Obj,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
) -> Result<Obj, Obj> {
    let e = EnvExtension::<Obj>::cast_ref(ext.to_env_extension().as_obj());
    if let Some(idx) = e.idx().to_u64().and_then(|i| usize::try_from(i).ok())
        && let Some(raw) = get_slot(e, env, async_mode, &Name::anonymous(), false)
        && let Some(r) = crate::env::lazy_import::unmodified_export_state(idx, &raw, e.mk_initial())
    {
        record_state_read(e, true);
        return r;
    }
    Ok(persistent_state_ref(
        default,
        ext,
        env,
        async_mode,
        &Name::anonymous(),
        false,
    ))
}

pub(crate) fn persistent_state_ref(
    default: impl FnOnce() -> Obj,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: &LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: &Name,
    gen_recorded: bool,
) -> Obj {
    let e = EnvExtension::<Obj>::cast_ref(ext.to_env_extension().as_obj());
    record_state_read(e, true);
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
    PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s)
        .state()
        .clone()
}

// ----- Constants -----

/// `Environment.registerConstAdded env n`: the constant `n` is added now on this branch, unless it
/// already was (`slean_record::const_added` records it).
#[lean_obj::lean_export("Lean.Environment.registerConstAdded")]
pub fn register_const_added(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    if slean_record::recording_enabled() {
        slean_record::const_added(keyed::name_fp(&n));
    }
    // spec 043 FR13: the file's constant depends on no import adding one of its name.
    if slean_record::import_reads::on() {
        slean_record::import_reads::record_imported(keyed::name_fp(&n), ConstPart::Exists);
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
    record_local(&env, &n, ConstPart::Body);
    LOption::from_option(find_info(&env, &n, skip_realize))
}
/// `env.find? n skipRealize` for Rust callers (slean-meta's constant lookups): the arguments
/// borrowed and no `Option` object, the same read recorded as [`find_q`]'s.
pub fn find(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    record_local(env, n, ConstPart::Body);
    find_info(env, n, skip_realize)
}
fn find_info(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> Option<ConstantInfo> {
    if let Some(c) = map1_find_memo(env, n) {
        return Some(c);
    }
    if let Some(c) = env_async_find_read(env, n, |c| c.const_info().const_info().get().clone()) {
        return Some(c);
    }
    find_found_rest(env, n, skip_realize).map(|f| f.constant_info())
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
    record_local(&env, &n, async_read_part(found.as_ref()));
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
    record_local(env, n, async_read_part(found.as_ref()));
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
    record_local(&env, &n, ConstPart::Interface);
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
    record_local(env, n, ConstPart::Interface);
    find_const_val(env, n, skip_realize)
}
/// `env.contains n skipRealize` (`(env.findAsync? n skipRealize).isSome`) for Rust callers:
/// borrowed, the same read recorded as [`contains`]'s, and nothing cloned.
pub fn contains_name(env: &LeanEnvironment, n: &Name, skip_realize: bool) -> bool {
    find_async_with(env, n, skip_realize, |c| c.is_some())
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
            let consts = base_get(env).constants();
            let imported = id_memoized(&MAP1_FIND_MEMO, consts.imported_obj(), n.obj(), || {
                consts.imported_get(n).cloned()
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

/// `env.find? n skipRealize` lending the constant (see "Lending lookups"); records the read
/// [`find`] records.
pub fn find_info_with<R>(
    env: &LeanEnvironment,
    n: &Name,
    skip_realize: bool,
    f: impl FnOnce(Option<&ConstantInfo>) -> R,
) -> R {
    record_local(env, n, ConstPart::Body);
    let f = Once::new(f);
    if let Some(r) = stage_read(env, n, |s| match s {
        Stage::Imported(c) => Some(f.call(Some(c))),
        Stage::Local(c) => Some(f.call(Some(c.const_info().const_info().get()))),
        Stage::Neither => None,
    }) {
        return r;
    }
    match find_found_rest(env, n, skip_realize) {
        Some(Found::Async(c)) => f.call(Some(c.const_info().const_info().get())),
        Some(Found::AsyncOwned(c)) => f.call(Some(c.const_info().const_info().get())),
        Some(Found::Kernel(c)) => f.call(Some(c)),
        None => f.call(None),
    }
}

/// `env.find? (skipRealize := true) (mkSmartUnfoldingNameFor f)` lending the constant (see "Lending
/// lookups"), `sunfold` building that name: slean-meta's `unfoldDefinition?` asks it at every
/// unfolding under smart unfolding, each time with a new name object, which no identity memo knew, so
/// each lookup ran every stage (the imported constants' hash map, the file's constants, the nested
/// constants' trie, the kernel's map) and refilled the memos above with a key never asked again:
/// ~490 K lookups in a Mathlib module, nearly all finding nothing. The answer depends only on the
/// environment and `f`, so it is memoized by their identities (spec 017 FR29). While a frame
/// records, the lookup runs as [`find_info_with`], recording its read.
pub fn find_smart_unfolding_with<R>(
    env: &LeanEnvironment,
    f: &Name,
    sunfold: impl FnOnce() -> Name,
    read: impl FnOnce(Option<&ConstantInfo>) -> R,
) -> R {
    if slean_record::active() {
        return find_info_with(env, &sunfold(), true, read);
    }
    let read = Once::new(read);
    id_memoized_read(
        &SUNFOLD_FIND_MEMO,
        env.as_obj(),
        f.obj(),
        || find_info_with(env, &sunfold(), true, |c| c.cloned()),
        |c| read.call(c.as_ref()),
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
        record_local(env, n, async_read_part(c));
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
        record_local(env, n, kind_read_part(c.as_ref().map(AsyncOrInfo::kind)));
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
            _ => f(Some(a.const_info().get())),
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
            _ => Some(a.const_info().get().clone()),
        },
    })
}

/// [`find`], or [`find_meta`] under `meta`, as the native engines decode a constant Meta's
/// environment has and its kernel environment lacks: typed by its signature, as `inferType` types
/// a constant (`getConstVal`: Lean v4.36.0's `src/Lean/Meta/InferType.lean`, `inferConstType`).
/// A theorem whose proof failed is `theorem c : sorry := sorry` to `find?`, its statement kept in
/// its signature.
pub fn find_for_engine(env: &LeanEnvironment, n: &Name, meta: bool) -> Option<ConstantInfo> {
    use lean_types::lean::declaration::{ConstantValApi as _, TheoremValApi as _};
    let c = if meta {
        find_meta(env, n, false)?
    } else {
        find(env, n, false)?
    };
    Some(match (c.view(), find_const_val_info(env, n, false)) {
        (ConstantInfoView::ThmInfo { val }, Some(sig))
            if val.to_constant_val().r#type() != sig.r#type() =>
        {
            ConstantInfo::thm_info(val.clone().with_to_constant_val(sig))
        }
        _ => c,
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
    record_local(env, n, ConstPart::Interface);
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

/// `Kernel.Environment.find? env n` (`lean_environment_find`): up to v4.36 `constants.find?'`,
/// the imported map first (imported declarations are never overwritten); v4.37's
/// `constants.find?`, the current module's map first (a local name would walk a trie path).
#[lean_obj::lean_export("Lean.Kernel.Environment.find?", symbol = "lean_environment_find")]
pub fn kernel_find_q(env: KernelEnvironment, n: Name) -> LOption<ConstantInfo> {
    let c = env.constants().find_prime(&n);
    LOption::from_option(c.cloned())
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
    let n = crate::data::vocab::declaration::ci_name(&cinfo);
    let cs = env.constants().clone().insert(n, cinfo);
    env.with_constants(cs)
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
#[lean_obj::lean_export("Lean.Kernel.Environment.enableDiag", boxed)]
pub fn enable_diag(env: KernelEnvironment, flag: bool) -> KernelEnvironment {
    let d = env.diagnostics().clone().with_enabled(flag);
    env.with_diagnostics(d)
}
/// `Kernel.Environment.isDiagnosticsEnabled env`.
#[lean_obj::lean_export("Lean.Kernel.Environment.isDiagnosticsEnabled", boxed)]
pub fn is_diagnostics_enabled(env: &KernelEnvironment) -> bool {
    env.diagnostics().enabled()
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
#[lean_obj::lean_export("Lean.ConstantKind.ofConstantInfo", boxed, ret_repr = u8)]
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
/// `AsyncConstantInfo.toConstantInfo c`: its info (blocks until it is there).
#[lean_obj::lean_export("Lean.AsyncConstantInfo.toConstantInfo")]
pub fn aci_to_constant_info(c: AsyncConstantInfo) -> ConstantInfo {
    c.const_info().get().clone()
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
#[lean_obj::lean_export("Lean.AsyncConstantInfo.ofConstantInfo")]
pub fn aci_of_constant_info(c: ConstantInfo) -> AsyncConstantInfo {
    aci_of(c)
}
/// `AsyncConstantInfo.isUnsafe c`: theorems never are (without waiting for their proofs).
#[lean_obj::lean_export("Lean.AsyncConstantInfo.isUnsafe", boxed)]
pub fn aci_is_unsafe(c: AsyncConstantInfo) -> bool {
    match c.kind() {
        ConstantKind::Thm => false,
        _ => crate::data::vocab::declaration::is_unsafe(c.const_info().get()),
    }
}
type NameMapOf<V> = TreeMap<Name, V>;
fn private_to_user_name(n: &Name) -> Name {
    crate::core::private_name::private_to_user_name(n.clone())
}
/// `AsyncConsts.find? aconsts declName`, borrowed from the map (the environment's objects are
/// shared between threads, so every reference count change is an atomic operation).
fn async_consts_find<'a>(ac: &'a AsyncConsts, n: &Name) -> Option<&'a AsyncConst> {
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
/// The imported constant `n` of `env` (`env.base.constants.map₁[n]?`): no task waited for and
/// no read recorded, for the compiler's reads of the imports' types (spec 047 FR12).
pub fn find_imported(env: &LeanEnvironment, n: &Name) -> Option<ConstantInfo> {
    map1_find_memo(env, n)
}
fn map1_find_memo(env: &LeanEnvironment, n: &Name) -> Option<ConstantInfo> {
    id_memoized(&ENV_MAP1_FIND_MEMO, env.as_obj(), n.obj(), || {
        let consts = base_get(env).constants();
        id_memoized(&MAP1_FIND_MEMO, consts.imported_obj(), n.obj(), || {
            consts.imported_get(n).cloned()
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
            Found::Async(c) => c.const_info().const_info().get().clone(),
            Found::AsyncOwned(c) => c.const_info().const_info().get().clone(),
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
    if !skip_realize && crate::env::resolve_name::reserved(env, n) {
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
    let map2 = base_get(env).constants().local();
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
/// `Environment.findAsyncCore? env n skipRealize` (private, exported for its compiled callers:
/// `findConstVal?` and `find?` inlined into compiled code call it after their own `map₁` check, so
/// it records the read [`find_async_q`] records).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.findAsyncCore?", boxed)]
pub fn find_async_core_q(
    env: LeanEnvironment,
    n: Name,
    skip_realize: bool,
) -> LOption<AsyncConstantInfo> {
    // Up to v4.34 (`LEAN_MINOR <= 34`) no local kernel map read: see `find_found_rest`.
    let found = find_async_core(&env, &n, skip_realize);
    record_local(&env, &n, async_read_part(found.as_ref()));
    LOption::from_option(found)
}

// ----- The declaration change log (>= v4.36) -----

use lean_types::lean::environment::{DeclChangeLog, DeclChangeLogApi};

/// `DeclChangeLog.push log declName`.
#[lean_obj::lean_export("Lean.DeclChangeLog.push")]
pub fn decl_change_log_push(log: DeclChangeLog, n: Name) -> DeclChangeLog {
    let size = log.size().add(&Nat::small(1));
    DeclChangeLog::mk(size, List::cons(n, log.entries().clone()))
}
fn all_since(log: &DeclChangeLog, from_pos: &Nat, p: impl Fn(&Name) -> bool) -> bool {
    let k = log.size().sub(from_pos).to_u64().unwrap_or(u64::MAX);
    log.entries().iter().take(k as usize).all(p)
}
/// `DeclChangeLog.allSince log fromPos p`: `p` holds for the entries logged since `fromPos`.
#[lean_obj::lean_export("Lean.DeclChangeLog.allSince", boxed)]
pub fn decl_change_log_all_since(log: DeclChangeLog, from_pos: &Nat, p: Obj) -> bool {
    let p = Closure::from_obj(p);
    all_since(&log, from_pos, |d| {
        p.apply1(d.clone().into_obj()).unbox() == Some(1)
    })
}

// ----- Environment accessors -----

pub(crate) fn header_ref(env: &LeanEnvironment) -> &EnvironmentHeader {
    env.base().private().header()
}
/// `Environment.trackedGen env`.
#[lean_obj::lean_export("Lean.Environment.trackedGen", boxed)]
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
#[lean_obj::lean_export("Lean.Environment.imports", boxed)]
pub fn imports(env: &LeanEnvironment) -> LArray<Import> {
    header_ref(env).imports().clone()
}
/// `Environment.allImportedModuleNames env`.
#[lean_obj::lean_export("Lean.Environment.allImportedModuleNames", boxed)]
pub fn all_imported_module_names(env: &LeanEnvironment) -> LArray<Name> {
    lean_types::compat::env_header_module_names(header_ref(env))
}

/// `header.moduleNames` on <= v4.35, where it is not a field but `header.modules.map (·.module)`:
/// remembered for the last header seen on this thread (held, so its address stays its own). The
/// v4.36 ports call it where v4.36 reads a field: the IR interpreter's lookup of the module that
/// declares a function, `getModuleFor?`, `MapDeclarationExtension.insert`. With Mathlib's ~9,000
/// modules, building the array each time was 40% of grh-compact's SplitPrimeReciprocity on v4.35
/// (spec 036 FR4). A [`Kept`](slean_rt::containers::regions::Kept): the names may lie in the imports'
/// regions, which `freeRegions` unmaps (spec 003 FR17).
#[allow(dead_code)]
fn module_names_memo(header: &EnvironmentHeader) -> LArray<Name> {
    thread_local! {
        static MEMO: std::cell::RefCell<slean_rt::containers::regions::Kept<(lean_obj::Obj, LArray<Name>)>> =
            const { std::cell::RefCell::new(slean_rt::containers::regions::Kept::empty()) };
    }
    MEMO.with(|m| {
        let mut kept = m.borrow_mut();
        if let Some((h, names)) = kept.get()
            && h.ptr_eq(header.as_obj())
        {
            return names.clone();
        }
        let names = lean_types::compat::env_header_module_names(header);
        let old = kept.replace((header.as_obj().clone(), names.clone()));
        drop(kept);
        drop(old);
        names
    })
}
/// `Environment.toKernelEnv env` (`lean_elab_environment_to_kernel_env`): `checked.get`.
#[lean_obj::lean_export(
    "Lean.Environment.toKernelEnv",
    symbol = "lean_elab_environment_to_kernel_env"
)]
pub fn to_kernel_env(env: LeanEnvironment) -> KernelEnvironment {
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
fn const_added_gen_u(env: &LeanEnvironment, n: &Name) -> Nat {
    let _ = (env, n);

    NameNatMap::cast_ref(env.const_added_gens())
        .find(n)
        .cloned()
        .unwrap_or_else(|| Nat::small(0))
}
/// `Environment.constAddedGen env n`: 0 for constants not added on this branch.
#[lean_obj::lean_export("Lean.Environment.constAddedGen", boxed)]
pub fn const_added_gen(env: &LeanEnvironment, n: &Name) -> Nat {
    const_added_gen_u(env, n)
}
/// `Environment.logDeclChange env declName`.
#[lean_obj::lean_export("Lean.Environment.logDeclChange")]
pub fn log_decl_change(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    let _ = &n;

    {
        if const_added_gen_u(&env, &n) <= *env.recording_const_gen() {
            let log = decl_change_log_push(env.decl_change_log().clone(), n);
            env.with_decl_change_log(log)
        } else {
            env
        }
    }
}
/// `Environment.checkDeclChangeLog env fromPos baseConstGen`.
#[lean_obj::lean_export("Lean.Environment.checkDeclChangeLog", boxed)]
pub fn check_decl_change_log(env: LeanEnvironment, from_pos: &Nat, base_const_gen: Nat) -> bool {
    let _ = (&env, from_pos, &base_const_gen);

    {
        let log = env.decl_change_log();
        from_pos <= log.size()
            && all_since(log, from_pos, |d| {
                const_added_gen_u(&env, d) > base_const_gen
            })
    }
}
/// `Environment.markRecordingStart env`.
#[lean_obj::lean_export("Lean.Environment.markRecordingStart")]
pub fn mark_recording_start(env: LeanEnvironment) -> LeanEnvironment {
    {
        if env.const_gen() <= env.recording_const_gen() {
            env
        } else {
            let g = env.const_gen().clone();
            env.with_recording_const_gen(g)
        }
    }
}
/// `Environment.raiseRecordingConstGen env gen`.
#[lean_obj::lean_export("Lean.Environment.raiseRecordingConstGen")]
pub fn raise_recording_const_gen(env: LeanEnvironment, r#gen: Nat) -> LeanEnvironment {
    let _ = &r#gen;

    {
        if r#gen <= *env.recording_const_gen() {
            env
        } else {
            env.with_recording_const_gen(r#gen)
        }
    }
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
#[lean_obj::lean_export("Lean.Environment.asyncPrefix?")]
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
/// `Environment.unlockAsync env`.
#[lean_obj::lean_export("Lean.Environment.unlockAsync")]
pub fn unlock_async(env: LeanEnvironment) -> LeanEnvironment {
    env.with_async_ctx_q(LOption::from_option(None))
}
/// `Environment.constants env`: the kernel's (blocks on `checked`).
#[lean_obj::lean_export("Lean.Environment.constants")]
pub fn constants(env: LeanEnvironment) -> ConstMap {
    env.checked().get().constants().clone()
}

/// `Environment.hasExposedBody env n`: a body visible in the public scope.
#[lean_obj::lean_export("Lean.Environment.hasExposedBody", boxed)]
pub fn has_exposed_body(env: LeanEnvironment, n: Name) -> bool {
    let env = set_exporting(env, true);
    find_q(env, n, false)
        .get()
        .is_some_and(|c| crate::data::vocab::declaration::has_value(c, false))
}
/// `Kernel.Environment.getModuleIdxFor? env n`: up to v4.36 `const2ModIdx[n]?`; in v4.37 the
/// module index of `constants.map₁` and `importedExtraConsts` (`findConstModIdxCached?`,
/// `findExtraModIdxCached?`), the latter first for a name that looks like the code generator's.
pub(crate) fn module_idx_for(env: &LeanEnvironment, n: &Name) -> Option<Nat> {
    // spec 043 FR13: which module holds `n`, whether any does, is a read of the imports.
    if slean_record::import_reads::on() {
        slean_record::import_reads::record_imported(keyed::name_fp(n), ConstPart::Exists);
    }
    {
        use lean_types::lean::environment::KernelEnvironmentApi as _;
        use slean_rt::containers::const_trie::find_mod_idx;
        let k = base_get(env);
        let (consts, extra) = (
            k.constants().imported_obj(),
            k.imported_extra_consts().as_obj(),
        );
        let (first, second) = if slean_rt::containers::const_map::looks_like_codegen_name(n) {
            (extra, consts)
        } else {
            (consts, extra)
        };
        match find_mod_idx(first, n) {
            0 => match find_mod_idx(second, n) {
                0 => None,
                i => Some(Nat::from_u64(i as u64 - 1)),
            },
            i => Some(Nat::from_u64(i as u64 - 1)),
        }
    }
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
fn local_realization_ctxs(env: &LeanEnvironment) -> &NameMapOf<RealizationContext> {
    NameMapOf::<RealizationContext>::cast_ref(env.local_realization_ctx_map())
}
/// `Environment.areRealizationsEnabledForConst env c`.
#[lean_obj::lean_export("Lean.Environment.areRealizationsEnabledForConst", boxed)]
pub fn are_realizations_enabled_for_const(env: &LeanEnvironment, c: &Name) -> bool {
    is_imported_const(env, c) || local_realization_ctxs(env).contains(quick_cmp, c)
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
    record_local(env, n, ConstPart::Kind);
    async_consts_find(async_consts(env), n).is_some() || base_get(env).constants().contains(n)
}
/// `env.contains n (skipRealize := true)` where `containsOnBranch env n` answered `false` (the
/// last test of name resolution's `containsDeclOrReserved`): that answer already covers the
/// imported constants (`map₁`, and `map₂` once switched; it is empty before) and the current
/// branch's own constants, so of `findAsync?`'s lookups only the nested constants of the longest
/// prefix remain. The same answer and the same recorded read as [`contains`], without its
/// per-name memos: name resolution asks mostly for names that do not exist, and each such miss
/// inserted an entry, evicting (and atomically releasing) one that a later lookup would hit.
pub(crate) fn contains_off_branch(env: &LeanEnvironment, n: &Name) -> bool {
    let found = async_consts_find_rec(async_consts(env), n);
    record_local(
        env,
        n,
        async_read_part(found.as_ref().map(|c| c.const_info())),
    );
    found.is_some()
}
/// `Environment.realizationEnvContains env forConst c`.
#[lean_obj::lean_export("Lean.Environment.realizationEnvContains", boxed)]
pub fn realization_env_contains(env: LeanEnvironment, for_const: &Name, c: Name) -> bool {
    let env = set_exporting(env, false);
    if is_imported_const(&env, for_const) {
        return is_imported_const(&env, &c);
    }
    match local_realization_ctxs(&env).get(quick_cmp, for_const) {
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
#[lean_obj::lean_export("Lean.Environment.isSafeDefinition", boxed)]
pub fn is_safe_definition(env: LeanEnvironment, n: Name) -> bool {
    match find_async_q(env, n, false).get() {
        Some(c) if c.kind() == ConstantKind::Defn => match c.const_info().get().view() {
            ConstantInfoView::DefnInfo { val } => val.safety() == DefinitionSafety::Safe,
            _ => false,
        },
        _ => false,
    }
}
/// `Environment.getModuleIdx? env moduleName`.
#[lean_obj::lean_export("Lean.Environment.getModuleIdx?", boxed)]
pub fn get_module_idx_q(env: &LeanEnvironment, m: &Name) -> LOption<Nat> {
    LOption::from_option(header_ref(env).module_name2_idx().get(m).cloned())
}
/// `ConstantVal.instantiateTypeLevelParams c ls` (v4.37's compiled form borrows both).
#[lean_obj::lean_export(
    "Lean.ConstantVal.instantiateTypeLevelParams",
    boxed,
    types(
        x0 = "&lean_types::lean::declaration::ConstantVal",
        x1 = "&lean_types::List<lean_types::lean::level::Level>"
    )
)]
pub fn constant_val_instantiate_type_level_params(
    c: impl std::borrow::Borrow<ConstantVal>,
    ls: impl std::borrow::Borrow<List<Level>>,
) -> Expr {
    instantiate_val_type(c.borrow(), ls.borrow())
}
fn instantiate_val_type(c: &ConstantVal, ls: &List<Level>) -> Expr {
    instantiate_level_params_call(c.r#type(), c.level_params(), ls)
}
/// `Expr.instantiateLevelParams e ps us` through Lean's compiled function, which borrows the
/// lists from v4.37 (where it calls the native `lean_expr_instantiate_level_params`).
pub fn instantiate_level_params_call(e: &Expr, ps: &List<Name>, us: &List<Level>) -> Expr {
    crate::meta::level_params::exports::instantiate_level_params(e, ps.clone(), us.clone())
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
    instantiate_level_params_call(&v, cv.level_params(), ls.borrow())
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
    record_local(env, n, ConstPart::Body);
    if let Some(c) = map1_find_memo(env, n) {
        return defn_height(&c);
    }
    let aci_height = |aci: &AsyncConstantInfo| match aci.kind() {
        ConstantKind::Defn => defn_height(aci.const_info().get()),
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
#[lean_obj::lean_export("Lean.getMaxHeight", boxed)]
pub fn get_max_height(env: LeanEnvironment, e: Expr) -> u32 {
    max_height(&env, &e)
}
fn max_height(env: &LeanEnvironment, e: &Expr) -> u32 {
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
    let mut visited: slean_leanobj::fx::FxHashSet<usize> = Default::default();
    let mut seen: slean_leanobj::fx::FxHashMap<u64, Vec<Name>> = Default::default();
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

fn name_str_of(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
}
/// `AsyncContext.mayContain ctx n`: the declaration prefix is a prefix of the user name of `n`
/// without macro scopes.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncContext.mayContain", boxed)]
pub fn async_context_may_contain(
    ctx: &lean_types::lean::environment::AsyncContext,
    n: &Name,
) -> bool {
    use lean_types::lean::environment::AsyncContextApi;
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(n);
    crate::data::data::name::is_prefix_of(ctx.decl_prefix(), &private_to_user_name(&erased))
}
/// `AsyncContext.descr ctx`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncContext.descr")]
pub fn async_context_descr(ctx: lean_types::lean::environment::AsyncContext) -> lean_obj::LString {
    let ctx = &ctx;
    use lean_types::lean::environment::AsyncContextApi;
    let s = match ctx.realizing_stack().iter().next() {
        Some(n) => format!("realization context '{}'", name_str_of(n)),
        None => format!("async context '{}'", name_str_of(ctx.decl_prefix())),
    };
    lean_obj::LString::new(&s)
}
/// `AsyncConsts.add aconsts aconst`: indexed by name and by user name (a duplicate user name is
/// Lean's panic, then `aconsts`).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncConsts.add")]
pub fn async_consts_add(aconsts: AsyncConsts, aconst: AsyncConst) -> AsyncConsts {
    let name = aconst.const_info().name().clone();
    let normalized = private_to_user_name(&name);
    let trie = aconsts.normalized_trie().clone();
    if let Some(prev) = crate::data::data::name_trie::find_q(trie.clone(), &normalized).get() {
        let prev = AsyncConst::cast_ref(prev);
        let msg = format!(
            "PANIC at _private.Lean.Environment.0.Lean.AsyncConsts.add Lean.Environment:503:4: \
             duplicate normalized declaration name {} vs. {}",
            name_str_of(&name),
            name_str_of(prev.const_info().name())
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
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncConsts.find?", boxed)]
pub fn async_consts_find_q(aconsts: &AsyncConsts, n: &Name) -> LOption<AsyncConst> {
    LOption::from_option(async_consts_find(aconsts, n).cloned())
}
/// `AsyncConsts.findPrefix? aconsts declName`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncConsts.findPrefix?")]
pub fn async_consts_find_prefix_q(aconsts: AsyncConsts, n: Name) -> LOption<AsyncConst> {
    LOption::from_option(async_consts_find_prefix(&aconsts, &n))
}
/// `AsyncConsts.findRec? aconsts declName`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncConsts.findRec?")]
pub fn async_consts_find_rec_q(aconsts: AsyncConsts, n: Name) -> LOption<AsyncConst> {
    LOption::from_option(async_consts_find_rec(&aconsts, &n))
}
/// `AsyncConsts.findRecAndParent? aconsts declName`: also the constant whose nested constants
/// hold it.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.AsyncConsts.findRecAndParent?")]
pub fn async_consts_find_rec_and_parent_q(
    aconsts: AsyncConsts,
    n: Name,
) -> LOption<lean_types::Prod<AsyncConst, LOption<AsyncConst>>> {
    LOption::from_option(
        find_rec_and_parent(&aconsts, &n)
            .map(|(c, parent)| lean_types::Prod::new(c, LOption::from_option(parent))),
    )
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
/// `skipTheoremSubDecls`), each name once.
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
    let mut seen: slean_leanobj::fx::FxHashSet<usize> = Default::default();
    // Each constant's answer by its name object: a constant occurs at many positions, its name
    // shared, and each lookup goes through the environment's maps.
    let mut safe_names: slean_leanobj::fx::FxHashSet<usize> = Default::default();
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
    let f = ees_lam_0_pap(s).into_obj();
    env_ext_modify_state(ext, env, f, async_mode, Name::anonymous(), true, log)
}
/// `EnvExtension.isGenTracked ext`.
#[lean_obj::lean_export("Lean.EnvExtension.isGenTracked", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn env_ext_is_gen_tracked(ext: &EnvExtension<Obj>) -> bool {
    let _ = ext;

    ext.gen_idx_q().get().is_some()
}
/// `EnvExtension.getGenAt env genIdx`: `extGens[genIdx]!` (past the end, `lean_array_get_panic`'s
/// message and 0).
#[lean_obj::lean_export("Lean.EnvExtension.getGenAt", boxed)]
pub fn env_ext_get_gen_at(env: &LeanEnvironment, gen_idx: &Nat) -> Nat {
    let _ = (env, gen_idx);

    {
        let gens = base_get(env).ext_gens();
        match gen_idx.to_small().and_then(|i| gens.get(i)) {
            Some(g) => g.clone(),
            // spec 011 FR30: an extension registered since the environment was made is at
            // its first generation
            None if gen_idx.to_small().is_some_and(|i| i < num_tracked_exts()) => Nat::small(0),
            None => lean_types::externs::init::prelude::panic_core(
                &Inhabited::mk(Nat::small(0)),
                lean_obj::LString::new("Error: index out of bounds"),
            ),
        }
    }
}
/// `EnvExtension.getGen ext env` (an extension without generation tracking: Lean's panic, then 0).
#[lean_obj::lean_export("Lean.EnvExtension.getGen", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn env_ext_get_gen(ext: EnvExtension<Obj>, env: &LeanEnvironment) -> Nat {
    let _ = (&ext, env);

    match ext.gen_idx_q().get() {
        Some(i) => env_ext_get_gen_at(env, i),
        None => {
            let msg = format!(
                "PANIC at Lean.EnvExtension.getGen Lean.Environment:1832:4: environment extension \
                     `{}` (index {}) is not generation-tracked",
                ext_name_string(&ext),
                ext.idx()
            );
            lean_types::externs::init::prelude::panic_core(
                &Inhabited::mk(Nat::small(0)),
                lean_obj::LString::new(&msg),
            )
        }
    }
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
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.findAsyncConst?", boxed)]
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
pub fn persistent_modify_state(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let g = pems_lam_0_pap(f).into_obj();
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
    let g = pess_lam_0_pap(s).into_obj();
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
#[lean_obj::lean_export("Lean.takeNewEntries", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn take_new_entries(new_entries: List<Obj>, old_entries: &List<Obj>) -> List<Obj> {
    let rev = take_new_entries_rev(&new_entries, old_entries);
    let mut v: Vec<Obj> = rev.iter().cloned().collect();
    v.reverse();
    List::from_vec(v)
}

// ----- Environment branches (`asyncCtx?`) -----

/// `Environment.realizingStack env`: the ongoing realizations, innermost first.
#[lean_obj::lean_export("Lean.Environment.realizingStack", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.enterAsync", boxed)]
pub fn enter_async(decl_name: &Name, env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{AsyncContext, AsyncContextApi};
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(decl_name);
    let ctx = AsyncContext::mk(private_to_user_name(&erased), realizing_stack(&env));
    with_async_ctx(env, Some(ctx))
}
/// `Environment.enterAsyncRealizing declName env`: a branch realizing `declName`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.enterAsyncRealizing")]
pub fn enter_async_realizing(decl_name: Name, env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::{AsyncContext, AsyncContextApi};
    let ctx = AsyncContext::mk(
        Name::anonymous(),
        List::cons(decl_name, realizing_stack(&env)),
    );
    with_async_ctx(env, Some(ctx))
}
/// `Environment.mkFallbackConstInfo constName kind`: a `sorry`-typed stand-in (Lean's panic for
/// another kind).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.mkFallbackConstInfo", boxed, repr(x1 = u8))]
pub fn mk_fallback_const_info(const_name: Name, kind: ConstantKind) -> ConstantInfo {
    use lean_types::lean::declaration::{
        AxiomVal, AxiomValApi, ConstantInfoApi, ConstantVal, ConstantValApi, DefinitionSafety,
        DefinitionVal, DefinitionValApi, ReducibilityHints, ReducibilityHintsApi, TheoremVal,
        TheoremValApi,
    };
    let c = |n: &str, lvls: Vec<lean_types::lean::level::Level>| {
        crate::data::vocab::expr::mk_const(
            crate::data::data::options::name(n),
            List::from_vec(lvls),
        )
    };
    let lvl = |n: u64| crate::data::vocab::level::of_nat(&Nat::from_u64(n));
    let app2 = |f: Expr, a: Expr, b: Expr| crate::data::vocab::expr::mk_app2(f, a, b);
    let sort0 = crate::data::vocab::expr::mk_sort(lvl(0));
    let ty = app2(c("sorryAx", vec![lvl(1)]), sort0, c("Bool.true", vec![]));
    let val = ConstantVal::mk(const_name.clone(), List::nil(), ty.clone());
    let value = || {
        app2(
            c("sorryAx", vec![lvl(0)]),
            ty.clone(),
            c("Bool.true", vec![]),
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
                 Lean.Environment:1153:11: unsupported constant kind Lean.ConstantKind.{ctor}"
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
    if let Some(ctx) = env.async_ctx_q().get() {
        let names = crate::data::vocab::declaration::get_top_level_names(decl.clone());
        if let Some(n) = names.iter().find(|n| !async_context_may_contain(ctx, n)) {
            let msg = format!(
                "cannot add declaration {} to environment as it is restricted to the prefix {}",
                name_str_of(n),
                name_str_of(ctx.decl_prefix())
            );
            return Except::error(Exception::other(lean_obj::LString::new(&msg)));
        }
    }
    let r = if do_check {
        lean_types::externs::lean::environment::add_decl_check(
            env,
            max_heartbeats,
            max_rec_depth,
            decl,
            cancel_tk_q,
        )
    } else {
        lean_types::externs::lean::environment::environment_add_decl_without_checking(env, decl)
    };
    let mut env = match r.view() {
        ExceptView::Ok { a0 } => a0.clone(),
        _ => return r,
    };
    for n in crate::data::vocab::declaration::get_names(decl.clone()).iter() {
        env = register_const_added(env, n.clone());
        let kenv = env.checked().get().clone();
        let Some(info) = crate::env::environment::kernel_find_q(kenv, n.clone())
            .get()
            .cloned()
        else {
            continue;
        };
        env = add_sync_async_const(env, info);
    }
    Except::ok(env)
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
    let kenv = kernel_add(env.checked().get().clone(), cinfo.clone());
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

/// `EnvExtension.ensureExtensionsArraySize exts`: the initial states of the extensions registered
/// since `exts` was made, appended.
#[lean_obj::lean_export("Lean.EnvExtension.ensureExtensionsArraySize", io, boxed)]
pub fn env_ext_ensure_extensions_array_size(exts: LArray<Obj>) -> Result<LArray<Obj>, ExtIoError> {
    // `loop exts.size exts`
    let mut i = exts.len();
    let mut exts = exts;
    loop {
        let env_extensions = registered_extensions();
        match env_extensions.get(i) {
            Some(ext) => {
                let s = run_io_closure(ext.mk_initial())?;
                exts = exts.push(s);
                i += 1;
            }
            None => return Ok(exts),
        }
    }
}

/// `EnvExtension.mkInitialExtStates`: every registered extension's initial state.
#[lean_obj::lean_export("Lean.EnvExtension.mkInitialExtStates", io, boxed)]
pub fn env_ext_mk_initial_ext_states() -> Result<LArray<Obj>, ExtIoError> {
    let mut out = Vec::new();
    for ext in registered_extensions() {
        out.push(run_io_closure(ext.mk_initial())?);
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
    // a new slot: plain extensions' names are not unique (`decl_name%` of a helper that registers
    // several, such as the compiler's cache extensions)
    register_env_extension_at(
        None, mk_initial, replay_q, async_mode, name, track_gen, log_writes,
    )
}

/// [`register_env_extension`] in the slot `slot` when a persistent extension is registered again
/// under its name (spec 011 FR30: its index, the index every environment holds its state at, and
/// its generation index stay; its entry in the registry is the new one), else in a new slot.
fn register_env_extension_at(
    slot: Option<usize>,
    mk_initial: Obj,
    replay_q: lean_types::Option<Obj>,
    async_mode: lean_types::lean::environment::AsyncMode,
    name: Name,
    track_gen: bool,
    log_writes: bool,
) -> Result<EnvExtension<Obj>, ExtIoError> {
    let exts = LArray::<Obj>::from_obj(env_extensions_ref().get());
    let again = slot.and_then(|i| exts.get(i).map(|e| (i, EnvExtension::<Obj>::cast_ref(e))));
    let idx = Nat::small(again.as_ref().map_or(exts.len(), |(i, _)| *i));
    let _ = track_gen;
    let gen_idx_q = if let Some((_, old)) = &again {
        old.gen_idx_q().clone()
    } else if track_gen {
        // `numTrackedExtsRef.modifyGet fun n => (n, n + 1)`
        let r = num_tracked_exts_ref();
        let n = Nat::from_obj(r.get());
        r.set(Nat::add(&n, &Nat::small(1)).into_obj());
        lean_types::Option::some(n)
    } else {
        lean_types::Option::none()
    };
    let again = again.map(|(i, _)| i);
    let ext = lean_types::compat::env_ext_mk(
        idx, mk_initial, async_mode, replay_q, name, gen_idx_q, log_writes,
    );
    // safety: `EnvExtensionState` is opaque, so we can upcast to it
    // `envExtensionsRef.modify`: taken out of the reference, the array grows in place even when
    // multi-threaded (spec 010 FR53: a session's registry), once this read's reference is gone
    drop(exts);
    env_extensions_ref().modify(|exts| {
        let exts = LArray::<Obj>::from_obj(exts);
        match again {
            Some(i) => exts.set(i, ext.clone().into_obj()),
            None => exts.push(ext.clone().into_obj()),
        }
        .into_obj()
    });
    Ok(ext)
}

// ---- spec 011 FR30: the module whose initializers registered each persistent extension ----

thread_local! {
    /// The hash of the name of the module whose `[init]` declarations this thread runs
    /// ([`running_inits_of`]).
    static INIT_MODULE: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// By position among the persistent extensions, the hash of the name of the module whose
/// initializers registered each one; `None` for one registered outside a module's initializers
/// (while the binary initialized: a builtin, part of every import closure).
static DEFINED_BY: std::sync::Mutex<Vec<Option<u64>>> = std::sync::Mutex::new(Vec::new());

/// `Name.hash n`: the cached hash at scalar offset 0 (the anonymous name hashes to 1723).
pub(crate) fn name_hash(n: &Name) -> u64 {
    n.as_obj().ctor().map_or(1723, |c| c.u64(0))
}

/// spec 011 FR30: `f`, run as the `[init]` declarations of the module `module`: the persistent
/// extensions they register are that module's ([`defined_outside`]), and so is what they add to
/// another registry ([`initializing_module`]).
pub fn running_inits_of<R>(module: &Name, f: impl FnOnce() -> R) -> R {
    let prev = INIT_MODULE.with(|m| m.replace(Some(name_hash(module))));
    let r = f();
    INIT_MODULE.with(|m| m.set(prev));
    r
}

/// spec 011 FR32: the module whose `[init]` declarations this thread runs, by the hash of its name
/// (`Name.hash`), or `None` outside them (the binary's builtin initialization, part of every
/// import closure). A process-wide registry that `initialize` declarations fill tags each entry
/// with it, so that each environment sees the entries of its own imports ([`closure_rank`]), as a
/// fresh process importing them would have registered them.
pub fn initializing_module() -> Option<u64> {
    INIT_MODULE.with(std::cell::Cell::get)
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

/// `env`'s modules by the hash of their names, with their indices, kept for the latest
/// environments' module lists (each held, so that its address names it while kept).
fn module_ranks(env: &LeanEnvironment) -> std::sync::Arc<rustc_hash::FxHashMap<u64, usize>> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    type Kept = Vec<(
        lean_obj::Shared<LArray<Name>>,
        std::sync::Arc<rustc_hash::FxHashMap<u64, usize>>,
    )>;
    static KEPT: std::sync::Mutex<Kept> = std::sync::Mutex::new(Vec::new());
    let names = header(env).module_names().clone();
    let addr = names.as_obj().addr();
    if let Some((_, r)) = KEPT
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .find(|(n, _)| n.get().as_obj().addr() == addr)
    {
        return r.clone();
    }
    let ranks: rustc_hash::FxHashMap<u64, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (name_hash(n), i))
        .collect();
    let ranks = std::sync::Arc::new(ranks);
    let mut kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
    if kept.len() >= 8 {
        kept.remove(0);
    }
    kept.push((lean_obj::Shared::new(names), ranks.clone()));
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
    kept.sort_by_key(|&(r, i)| (r, i));
    Some(kept.into_iter().map(|(_, i)| i).collect())
}

/// spec 011 FR32: a registry whose entries are a list or an array in registration order: the
/// tag of each entry ([`initializing_module`]).
pub struct ListTags {
    tags: std::sync::Mutex<Vec<Option<u64>>>,
}

impl Default for ListTags {
    fn default() -> Self {
        Self::new()
    }
}

impl ListTags {
    pub const fn new() -> Self {
        ListTags {
            tags: std::sync::Mutex::new(Vec::new()),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Vec<Option<u64>>> {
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
/// hashes of the names.
pub struct KeyedTags {
    any: std::sync::atomic::AtomicBool,
    keys: std::sync::RwLock<Option<rustc_hash::FxHashMap<u64, KeyRegistrations>>>,
}

/// Who registered a key of a [`KeyedTags`] registry.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct KeyRegistrations {
    builtin: bool,
    modules: Vec<u64>,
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
            keys: std::sync::RwLock::new(None),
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
            .entry(name_hash(key))
            .or_default();
        match initializing_module() {
            None => r.builtin = true,
            Some(m) => {
                if !r.modules.contains(&m) {
                    r.modules.push(m);
                }
                self.any.store(true, std::sync::atomic::Ordering::Release);
            }
        }
    }

    /// Whether `env` sees `key`: one the builtin initialization registered (or a key never noted),
    /// or one a module of `env`'s imports registered (any key in process scope). One lookup for a builtin key, and none while
    /// no module registered a key; nothing allocated.
    pub fn visible(&self, env: &LeanEnvironment, key: &Name) -> bool {
        if !self.any.load(std::sync::atomic::Ordering::Acquire) || process_scope() {
            return true;
        }
        let keys = self.keys.read().unwrap_or_else(|e| e.into_inner());
        let Some(r) = keys.as_ref().and_then(|k| k.get(&name_hash(key))) else {
            return true;
        };
        if r.builtin || r.modules.is_empty() {
            return true;
        }
        let ranks = module_ranks(env);
        r.modules.iter().any(|m| ranks.contains_key(m))
    }
}

/// spec 011 FR30, spec 044 FR3: [`DEFINED_BY`] as the registries' scope sees it: empty in process
/// scope. A session's registry (a global cell) holds its own imports' extensions, registered in
/// its own order, every one of them its own; a module recorded at a position while no session was
/// bound is another closure's, and its tag hid the session's own extension at that position (left
/// at its initial state by [`defined_outside`], its entries left out of the module's `.olean` by
/// [`persistent_extensions_visible`]).
fn position_tags() -> Vec<Option<u64>> {
    if process_scope() {
        Vec::new()
    } else {
        DEFINED_BY.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }
}

/// spec 011 FR30: a function telling, by position among the persistent extensions, those an
/// initializer of a module outside `modules` (an import closure's) registered: another closure's,
/// which this closure's import leaves at their initial state.
pub fn defined_outside(
    modules: &LArray<lean_types::lean::environment::EffectiveImport>,
) -> impl Fn(usize) -> bool + use<> {
    use lean_types::lean::environment::EffectiveImportApi as _;
    use lean_types::lean::setup::ImportApi as _;
    let defined = position_tags();
    let closure: std::collections::HashSet<u64> = if defined.iter().any(Option::is_some) {
        modules
            .iter()
            .map(|m| name_hash(m.to_import().module()))
            .collect()
    } else {
        Default::default()
    };
    move |i| {
        defined
            .get(i)
            .copied()
            .flatten()
            .is_some_and(|h| !closure.contains(&h))
    }
}

/// spec 011 FR32: the builtin module whose `lean_module_init!` body registered each persistent
/// extension (when `DEFINED_BY[i]` is `None`), so `persistent_extensions_visible` orders builtin
/// extensions by `initialize_Lean`'s canonical DFS order even when a driver defers frontend
/// initializers (`begin_deferral`, spec 031 FR85).
static BUILTIN_MODULE: std::sync::Mutex<Vec<Option<&'static str>>> =
    std::sync::Mutex::new(Vec::new());

/// spec 011 FR32: a builtin module's rank in `initialize_Lean`'s canonical DFS init order.
pub fn builtin_init_rank(module: &str) -> Option<usize> {
    crate::module_init::builtin_init_rank(module)
}

/// Orders `len` persistent extensions: builtin ones (`tags[i] == None`) first by their defining
/// builtin module's `builtin_rank`, then imported `[init]` ones (`tags[i] == Some(h)`) by
/// `imported_rank` (leaving out entries outside `env`'s closure). Returns `None` when every
/// extension is visible and already in order.
pub fn visible_persistent_order(
    tags: &[Option<u64>],
    builtins: &[Option<&'static str>],
    len: usize,
    builtin_rank: impl Fn(&str) -> Option<usize>,
    imported_rank: impl Fn(u64) -> Option<usize>,
) -> Option<Vec<usize>> {
    let ranked: Vec<(usize, Option<(u8, usize)>)> = (0..len)
        .map(|i| {
            let key = match tags.get(i).copied().flatten() {
                None => {
                    let r = builtins
                        .get(i)
                        .copied()
                        .flatten()
                        .and_then(&builtin_rank)
                        .unwrap_or(usize::MAX);
                    Some((0u8, r))
                }
                Some(h) => imported_rank(h).map(|r| (1u8, r)),
            };
            (i, key)
        })
        .collect();
    let in_order =
        ranked.iter().all(|(_, r)| r.is_some()) && ranked.windows(2).all(|w| w[0].1 <= w[1].1);
    if in_order {
        return None;
    }
    let mut kept: Vec<((u8, usize), usize)> = ranked
        .into_iter()
        .filter_map(|(i, r)| r.map(|r| (r, i)))
        .collect();
    kept.sort_by_key(|&(r, i)| (r, i));
    Some(kept.into_iter().map(|(_, i)| i).collect())
}

/// spec 011 FR30, FR32: the positions of the persistent extensions `env` sees (`len` of them
/// registered), in the order a fresh process running full `lean_initialize()` and importing `env`'s
/// modules registers them: the builtin ones in `initialize_Lean` DFS order, then each imported
/// module's in `env`'s order, each module's in its order; another closure's are left out. `None`
/// when that is every one in registration order.
pub fn persistent_extensions_visible(env: &LeanEnvironment, len: usize) -> Option<Vec<usize>> {
    let defined = position_tags();
    // Builtin extensions are put in `initialize_Lean`'s DFS order only in a process that deferred
    // initializers (`begin_deferral`, spec 031 FR85), whose registrations that order restores.
    // Elsewhere their registration order is the program's own, which is the order stock writes:
    // a program that initializes from another root writes its extensions in its own order (v4.37's
    // `leanir` step lists `LCNF.baseExt` before `deprecatedModuleExt` in its `.ir.sig`, which
    // `Lean`'s DFS ranks the other way round: lean-tests' tests/lake/tests/moduleCodegen on
    // lean-4.37.0).
    let builtins = if slean_leanobj::port::deferred_count() > 0 {
        BUILTIN_MODULE
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    } else {
        Vec::new()
    };
    if defined.iter().all(Option::is_none) && builtins.iter().all(Option::is_none) {
        return None;
    }
    let ranks = if defined.iter().any(Option::is_some) {
        Some(module_ranks(env))
    } else {
        None
    };
    visible_persistent_order(
        &defined,
        &builtins,
        len,
        crate::module_init::builtin_init_rank,
        |h| ranks.as_ref().and_then(|r| r.get(&h).copied()),
    )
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
    let p_exts_ref = lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
            .get()
            .clone(),
    )
    .expect("persistentEnvExtensionsRef: an IO.Ref");
    let p_exts = LArray::<PersistentEnvExtension<Obj, Obj, Obj>>::from_obj(p_exts_ref.get());
    // spec 011 FR30: an extension registered again under its name (stock Lean: "invalid
    // environment extension, '…' has already been used") keeps its place and its environment
    // extension's slot, its entries the new ones
    let again = p_exts
        .iter()
        .position(|ext| lean_types::externs::init::prelude::name_beq(ext.name(), core.name()));
    let slot = again.and_then(|i| {
        use lean_types::lean::environment::EnvExtensionApi;
        p_exts
            .get(i)?
            .to_env_extension()
            .idx()
            .to_u64()
            .map(|x| x as usize)
    });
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
    let (track_gen, log_writes) = (core.track_gen(), core.log_writes());
    let ext = register_env_extension_at(
        slot,
        mk_initial.into_obj(),
        replay_q,
        core.async_mode().clone(),
        core.name().clone(),
        track_gen,
        log_writes,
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
    // element by element, at each of its modules' registrations), once the reads' references are
    // gone
    drop(p_exts);
    let mut pos = 0;
    p_exts_ref.modify(|p_exts| {
        let p_exts = LArray::<Obj>::from_obj(p_exts);
        pos = again.unwrap_or(p_exts.len());
        match again {
            Some(i) => p_exts.set(i, p_ext.clone().into_obj()),
            None => p_exts.push(p_ext.clone().into_obj()),
        }
        .into_obj()
    });
    // spec 011 FR30: the module whose initializers registered it (kept when registered again
    // outside a module's)
    // spec 044 FR3: a session's registry is its own; its positions' modules would be another
    // session's
    if lean_obj::session::bound() {
        return Ok(p_ext);
    }
    let module = INIT_MODULE.with(std::cell::Cell::get);
    let mut defined = DEFINED_BY.lock().unwrap_or_else(|e| e.into_inner());
    if defined.len() <= pos {
        defined.resize(pos + 1, None);
    }
    if module.is_some() || again.is_none() {
        defined[pos] = module;
    }
    if module.is_none() {
        let mut builtins = BUILTIN_MODULE.lock().unwrap_or_else(|e| e.into_inner());
        if builtins.len() <= pos {
            builtins.resize(pos + 1, None);
        }
        if again.is_none() || builtins[pos].is_none() {
            builtins[pos] = slean_leanobj::port::current_init_module();
        }
    }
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
    let main_env = env.clone().with_checked(main_checked);
    let reserved = Name::str(
        Name::anonymous(),
        lean_obj::LString::new("__reserved__Environment_promiseChecked"),
    );
    let async_env = enter_async(&reserved, env);
    PromiseCheckedResult::mk(main_env, async_env, promise)
}

/// `PromiseCheckedResult.commitChecked res env`: `env`'s kernel environment resolves the
/// promise (outside an asynchronous branch, Lean's `assert!` panic).
#[lean_obj::lean_export("Lean.Environment.PromiseCheckedResult.commitChecked", world, boxed)]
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
                 Lean.Environment:1097:2: assertion violation: env.asyncCtx?.isSome\n  ",
            ),
        );
        return Obj::boxed(0);
    }
    lean_types::externs::init::system::promise::resolve(
        to_kernel_env(env),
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
    let s = St::from_obj(s);
    let new_state = Closure::cast_ref(&replay).apply4(
        St::cast_ref(&old).state().clone(),
        St::cast_ref(&new).state().clone(),
        consts,
        s.state().clone(),
    );
    s.with_state(new_state).into_obj()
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
    fn task_map_core_e(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    pap fn kernel_reset_diag_pap() -> Closure = "l_Lean_Kernel_Environment_resetDiag" / 1;
    pap fn set_main_module_lam_0_pap(m: Obj) -> Closure = "l_Lean_Environment_setMainModule___lam__0" / 2;
}

/// `modifyCheckedAsync env f` (private): `f` over the checked environment (a synchronous task
/// map) and over the private base.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.modifyCheckedAsync")]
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
    // A task of the environment's own (its checked part, mapped), whose effects a rollback
    // discards with the environment: a native `simp` run's journal does not count it (spec 027
    // FR27).
    env.update_checked(|t| {
        lean_types::Task::from_obj(slean_rt::refs::spawns_unwatched(|| {
            task_map_core_e(g, t.into_obj(), 0, 1, 0)
        }))
    })
    .update_base(|base| {
        base.update_private(|private| {
            KernelEnvironment::from_obj(Closure::cast_ref(&f).apply1(private.into_obj()))
        })
    })
}

/// `Kernel.resetDiag env`: the unfold counters cleared, in both kernel environments.
#[lean_obj::lean_export("Lean.Kernel.resetDiag")]
pub fn kernel_reset_diag_env(env: LeanEnvironment) -> LeanEnvironment {
    modify_checked_async(env, kernel_reset_diag_pap().into_obj())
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

lean_obj::import! {
    /// `IO.mkRef a` (`ST.Prim.mkRef`).
    fn st_mk_ref_e(a: Obj) -> Obj = "lean_st_mk_ref";
}

/// `Environment.enableRealizationsForConst env opts c`: a realization context for `c` (an unknown
/// constant, or one outside the async context, is Lean's panic, then `env`).
#[lean_obj::lean_export("Lean.Environment.enableRealizationsForConst", world, boxed)]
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
            1018,
            4,
            format!("declaration {} not found in environment", name_str_of(&c)),
        );
        return env;
    }
    if let Some(ctx) = env.async_ctx_q().get() {
        if !async_context_may_contain(ctx, &c) {
            panic(
                1022,
                6,
                format!(
                    "{} is outside current context {}",
                    name_str_of(&c),
                    name_str_of(ctx.decl_prefix())
                ),
            );
            return env;
        }
    }
    if local_realization_ctxs(&env).contains(quick_cmp, &c) {
        return env;
    }
    let r = st_mk_ref_e(NameMapOf::<Obj>::empty().into_obj());
    let rc = RealizationContext::mk(
        lean_types::init::core::NonScalar::from_obj(env.clone().into_obj()),
        opts,
        r,
    );
    let m = local_realization_ctxs(&env)
        .clone()
        .insert(quick_cmp, c, rc);
    env.with_local_realization_ctx_map(m.into_obj())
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
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    if check_meta {
        let r = crate::compiler_ir::compiler::ir::meta::eval_check_meta(
            env.clone(),
            const_name.clone(),
        );
        if let ExceptView::Error { a0 } = r.view() {
            return StrExcept::error(a0.clone());
        }
    }
    lean_types::externs::lean::environment::eval_const_core::<Obj>(env, opts, const_name)
}

fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
}

/// `throwUnexpectedType typeName constName` (private): ``"unexpected type at 'c', `T` expected"``.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.throwUnexpectedType", erased = [0], red_arg(x1, x2))]
pub fn throw_unexpected_type(type_name: Name, const_name: Name) -> Obj {
    use lean_types::init::prelude::ExceptApi;
    let msg = format!(
        "unexpected type at '{}', `{}` expected",
        name_to_string(&const_name),
        name_to_string(&type_name)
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
    use lean_types::lean::expr::ExprView;
    let found = find_q(env.clone(), const_name.clone(), false);
    let Some(info) = found.get() else {
        let msg = format!("Unknown constant `{}`", name_to_string(&const_name));
        return StrExcept::error(lean_obj::LString::new(&msg)).into_obj();
    };
    let ty = crate::data::vocab::declaration::ci_type(info);
    match ty.view() {
        ExprView::Const { decl_name, .. } if *decl_name == type_name => {
            eval_const(&env, opts, &const_name, true).into_obj()
        }
        _ => throw_unexpected_type(type_name, const_name),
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
    env.with_checked(Task::from_obj(t.into_obj()))
}

// ---- `Kernel.enableDiag`, `Kernel.setDiagnostics`, `Kernel.getDiagnostics` ----

lean_obj::import! {
    pap fn kernel_enable_diag_lam_0_pap(flag: Obj) -> Closure = "l_Lean_Kernel_enableDiag___lam__0___boxed" / 2;
    pap fn kernel_set_diagnostics_lam_0_pap(diag: Obj) -> Closure = "l_Lean_Kernel_setDiagnostics___lam__0" / 2;
}

/// `Kernel.enableDiag`'s update (`_lam_0`, given the flag): `(·.enableDiag flag)`.
#[lean_obj::lean_export("Lean.Kernel.enableDiag._lam_0", boxed)]
pub fn kernel_enable_diag_lam_0(flag: u8, k: Obj) -> Obj {
    enable_diag(KernelEnvironment::from_obj(k), flag != 0).into_obj()
}

/// `Kernel.enableDiag env flag`: diagnostics on or off, in both kernel environments.
#[lean_obj::lean_export("Lean.Kernel.enableDiag", boxed)]
pub fn kernel_enable_diag(env: LeanEnvironment, flag: bool) -> LeanEnvironment {
    modify_checked_async(
        env,
        kernel_enable_diag_lam_0_pap(Obj::boxed(flag as usize)).into_obj(),
    )
}

/// `Kernel.setDiagnostics`'s update (`_lam_0`, given the diagnostics): `(·.setDiagnostics diag)`.
#[lean_obj::lean_export("Lean.Kernel.setDiagnostics._lam_0")]
pub fn kernel_set_diagnostics_lam_0(diag: Obj, k: Obj) -> Obj {
    set_diagnostics(KernelEnvironment::from_obj(k), Diagnostics::from_obj(diag)).into_obj()
}

/// `Kernel.setDiagnostics env diag`: the diagnostics of both kernel environments.
#[lean_obj::lean_export("Lean.Kernel.setDiagnostics")]
pub fn kernel_set_diagnostics(env: LeanEnvironment, diag: Diagnostics) -> LeanEnvironment {
    modify_checked_async(
        env,
        kernel_set_diagnostics_lam_0_pap(diag.into_obj()).into_obj(),
    )
}

/// `Kernel.getDiagnostics env`: the checked environment's diagnostics.
#[lean_obj::lean_export("Lean.Kernel.getDiagnostics")]
pub fn kernel_get_diagnostics(env: LeanEnvironment) -> Diagnostics {
    env.checked().get().diagnostics().clone()
}

/// `takeNewEntriesRevUnsafe newEntries oldEntries` (private): the entries of `newEntries` before
/// it reaches `oldEntries` (by pointer), reversed.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.takeNewEntriesRevUnsafe", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn take_new_entries_rev_unsafe(new_entries: List<Obj>, old_entries: &List<Obj>) -> List<Obj> {
    use lean_types::ListApi;
    let old = old_entries.clone().into_obj();
    let mut acc = List::<Obj>::nil();
    let mut l = new_entries.into_obj();
    loop {
        if l.ptr_eq(&old) {
            return acc;
        }
        let cur = List::<Obj>::from_obj(l);
        let next = match cur.view() {
            lean_types::containers::ListView::Nil => return acc,
            lean_types::containers::ListView::Cons { head, tail } => {
                acc = List::cons(head.clone(), acc);
                tail.clone().into_obj()
            }
        };
        l = next;
    }
}

// ---- `setDefHeightOverride` ----

lean_obj::import! {
    pap fn sdho_lam_0_pap(decl_name: Obj, height: Obj) -> Closure = "l_Lean_setDefHeightOverride___lam__0___boxed" / 3;
}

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
                let msg = format!(
                    "PANIC at Lean.setDefHeightOverride Lean.Environment:3419:8: definition height \
                 override for `{}` is already set",
                    name_str_of(&n)
                );
                lean_types::externs::init::prelude::panic_core(
                    &Inhabited::mk(dm.into_obj()),
                    lean_obj::LString::new(&msg),
                )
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
    let f = sdho_lam_0_pap(decl_name.clone().into_obj(), Obj::boxed(height as usize)).into_obj();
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

// ---- The state updates handed to `modifyStateCore`, as paps of their exported lambdas ----
//
// An asynchronous extension's update runs in `modifyCheckedAsync`'s task, possibly on the thread
// that finishes the kernel check: as a Lean closure its fixed arguments are marked multi-threaded
// with it, which a Rust closure's captures are not (their reference counts would race).

lean_obj::import! {
    /// `Task.bind x f prio sync` (lean.h's `lean_task_bind`: not kept alive).
    fn task_bind_core_e(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
    pap fn pc_lam_0_pap(env: Obj) -> Closure = "l_Lean_Environment_promiseChecked___lam__0___boxed" / 2;
    pap fn pea_lam_0_pap(add: Obj, b: Obj) -> Closure =
        "l_Lean_PersistentEnvExtension_addEntry___redArg___lam__0" / 3;
    pap fn pems_lam_0_pap(f: Obj) -> Closure =
        "l_Lean_PersistentEnvExtension_modifyState___redArg___lam__0" / 2;
    pap fn pess_lam_0_pap(s: Obj) -> Closure =
        "l_Lean_PersistentEnvExtension_setState___redArg___lam__0" / 2;
    pap fn ees_lam_0_pap(s: Obj) -> Closure = "l_Lean_EnvExtension_setState___redArg___lam__0___boxed" / 2;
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
    let s = PersistentEnvExtensionState::<Obj, Obj>::from_obj(s);
    let st = Closure::from_obj(add).apply2(s.state().clone(), b);
    s.with_state(st).into_obj()
}

/// `PersistentEnvExtension.modifyState`'s update (`_lam_0`, given `f`): `{ s with state := f s.state }`.
#[lean_obj::lean_export("Lean.PersistentEnvExtension.modifyState._redArg._lam_0")]
pub fn pems_lam_0(f: Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    let s = PersistentEnvExtensionState::<Obj, Obj>::from_obj(s);
    let st = Closure::from_obj(f).apply1(s.state().clone());
    s.with_state(st).into_obj()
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
    // Tasks of the environment's own constants and realizations, whose effects a rollback
    // discards with the environment, or which Lean shares across branches anyway: a native
    // `simp` run's journal does not count them (spec 027 FR27).
    slean_rt::refs::spawns_unwatched(move || {
        use lean_types::lean::environment::{
            AddConstAsyncResult, AddConstAsyncResultApi, AsyncConst, AsyncConstApi,
            AsyncConstantInfo, AsyncConstantInfoApi, AsyncContextApi, VisibilityMap,
            VisibilityMapApi,
        };
        if check_may_contain {
            if let Some(ctx) = env.async_ctx_q().get() {
                if !async_context_may_contain(ctx, &const_name) {
                    let msg = format!(
                        "{}{} to environment as it is restricted to the prefix {}",
                        M_CANNOT_ADD_DECL.get().as_str(),
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            const_name.clone(),
                            true
                        )
                        .as_str(),
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            ctx.decl_prefix().clone(),
                            true
                        )
                        .as_str(),
                    );
                    return Err(slean_init::system::init::system::io_error::user_error(
                        lean_obj::LString::new(&msg),
                    ));
                }
            }
        }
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
        let const_res =
            lean_types::externs::init::system::promise::result_q(&const_promise).into_obj();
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
                let info = if kind_u8 == ConstantKind::Thm as u8
                    && ek_u8 == ConstantKind::Axiom as u8
                {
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
                let pub_aconsts =
                    task_map_sync(aca_lam_5_pap(inst()).into_obj(), const_res.clone());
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
    })
}

// ----- AddConstAsyncResult commits (Lean source: src/Lean/Environment.lean) -----

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}
fn commit_error(msg: String) -> lean_types::init::system::io_error::Error {
    slean_init::system::init::system::io_error::user_error(lean_obj::LString::new(&msg))
}
/// `toString` of a level-parameter list (`List.toString`): `[u, v]`.
fn names_str(l: &List<Name>) -> String {
    let parts: Vec<String> = l.iter().map(name_str).collect();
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
#[lean_obj::lean_export("Lean.Environment.AddConstAsyncResult.commitSignature", io, boxed)]
pub fn commit_signature(
    res: lean_types::lean::environment::AddConstAsyncResult,
    sig: ConstantVal,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::AddConstAsyncResultApi;
    if sig.name() != res.const_name() {
        return Err(commit_error(format!(
            "AddConstAsyncResult.commitSignature: constant has name {} but expected {}",
            name_str(sig.name()),
            name_str(res.const_name())
        )));
    }
    lean_types::externs::init::system::promise::resolve(sig, res.sig_promise());
    Ok(())
}

/// `AddConstAsyncResult.commitConst res env info? exportedInfo?`: resolves the constant promise
/// with the constant (found in `env` when not given) after checking it against the reserved
/// name, kind and signature.
#[lean_obj::lean_export("Lean.Environment.AddConstAsyncResult.commitConst", io, boxed)]
pub fn commit_const(
    res: lean_types::lean::environment::AddConstAsyncResult,
    env: LeanEnvironment,
    info_q: LOption<ConstantInfo>,
    exported_info_q: LOption<ConstantInfo>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    // Tasks of the environment's own constants and realizations, whose effects a rollback
    // discards with the environment, or which Lean shares across branches anyway: a native
    // `simp` run's journal does not count them (spec 027 FR27).
    slean_rt::refs::spawns_unwatched(move || {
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
                        name_str(res.const_name())
                    )));
                }
            },
        };
        let val = crate::data::vocab::declaration::to_constant_val(&info);
        commit_signature(res.clone(), val.clone())?;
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
                    match find_q(set_exporting(env.clone(), true), const_name.clone(), false).get()
                    {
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
    })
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
    lean_types::externs::init::system::promise::resolve(v, p)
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
    let then = cce_lam_0_pap(res.all_realizations_promise().clone().into_obj());
    let chain = cce_lam_1_pap(
        res.checked_env_promise().clone().into_obj(),
        env.clone().into_obj(),
        then.into_obj(),
    );
    if !slean_init::system::init::system::promise::is_resolved(::lean_obj::retype_ref(
        res.const_promise(),
    )) {
        commit_const(res.clone(), env.clone(), LOption::none(), LOption::none())?;
    }
    slean_init::system::init::system::io::base_io_chain_task(
        ::lean_obj::retype(env.checked().clone()),
        chain.into_obj(),
        Nat::small(0),
        true,
    );
    Ok(())
}

// ----- `Environment.ofKernelEnv`, `OLeanLevel`'s `Ord` (Lean source: src/Lean/Environment.lean) -----

/// `Environment.ofKernelEnv env`: `{ base.private := env, base.public := env,
/// importRealizationCtx? := none }`, every other field its default.
#[lean_obj::lean_export("Lean.Environment.ofKernelEnv")]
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

/// `mkEmptyEnvironment trustLevel`: an environment with only the initial extension states, its
/// constant map switched to stage 2 (as `finalizeImport` leaves it), fails while initializing.
#[lean_obj::lean_export("Lean.mkEmptyEnvironment", io, boxed)]
pub fn mk_empty_environment(trust_level: u32) -> Result<LeanEnvironment, ExtIoError> {
    use slean_rt::containers::HashMapExt;

    use lean_types::lean::environment::{Diagnostics, DiagnosticsApi};
    if lean_types::externs::init::system::io::initializing() {
        return Err(ext_io_user_error(
            "environment objects cannot be created during initialization",
        ));
    }
    let exts = env_ext_mk_initial_ext_states()?;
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
    // `SMap.empty.switch` up to v4.36, v4.37's `{}` (`ConstMap`).
    let constants = slean_rt::containers::const_map::empty();
    let ext_gens = crate::env::environment::ensure_gens_array_size_port(LArray::new());
    let kenv = lean_types::compat::kernel_env_mk(
        constants,
        false,
        Diagnostics::mk(PersistentHashMap::<Name, Nat>::empty().into_obj(), false),
        slean_rt::containers::const_map::empty_const_mod_idx(),
        exts.clone(),
        exts,
        ext_gens,
        Nat::small(0),
        header,
    );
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
/// keys and tasks ([`RealizeParts::lean_map`]). A thread finds the parts of a reference through
/// its own [`REALIZE_PARTS`] entry (the reference is read once), so a lookup touches neither the
/// reference nor any object other threads count.
struct RealizeParts {
    parts: Box<[std::sync::Mutex<RealizePart>]>,
}

/// One part: the keys (with their type's name) and their tasks, by hash, and the `BEq` and
/// `Hashable` instances of the key types it holds, with which Lean's map is rebuilt.
#[derive(Default)]
struct RealizePart {
    entries: std::collections::HashMap<
        u64,
        Vec<RealizeEntry>,
        std::hash::BuildHasherDefault<std::hash::DefaultHasher>,
    >,
    insts: Vec<RealizeInsts>,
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
        Some(self.lean_map())
    }
}

impl RealizeParts {
    fn new() -> Self {
        RealizeParts {
            parts: (0..REALIZE_PARTS_COUNT)
                .map(|_| std::sync::Mutex::new(RealizePart::default()))
                .collect(),
        }
    }

    /// Lean's map of these keys and tasks, `NameMap (PHashMap α (Task Dynamic))`: what Lean's
    /// `realizeValue` would have put in the reference.
    fn lean_map(&self) -> Obj {
        use lean_types::init::prelude::{BEq, Hashable};
        struct Of {
            type_name: Name,
            beq: Obj,
            hashable: Obj,
            entries: Vec<(Obj, Obj)>,
        }
        let mut types: Vec<Of> = Vec::new();
        let mut entries: Vec<(Name, Obj, Obj)> = Vec::new();
        for part in self.parts.iter() {
            let part = part
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for i in &part.insts {
                if !types.iter().any(|t| &t.type_name == i.type_name.get()) {
                    types.push(Of {
                        type_name: i.type_name.get().clone(),
                        beq: i.beq.get().clone(),
                        hashable: i.hashable.get().clone(),
                        entries: Vec::new(),
                    });
                }
            }
            for es in part.entries.values() {
                for e in es {
                    entries.push((
                        e.type_name.get().clone(),
                        e.key.get().clone(),
                        e.task.get().clone(),
                    ));
                }
            }
        }
        for (type_name, key, task) in entries {
            if let Some(t) = types.iter_mut().find(|t| t.type_name == type_name) {
                t.entries.push((key, task));
            }
        }
        let mut m = NameMapOf::<Obj>::empty();
        for t in types {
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

    /// The key's task, or a new promise's task inserted for it: exactly one promise per key, as
    /// Lean's map gives.
    fn slot(
        &self,
        inst_beq: &lean_types::init::prelude::BEq<Obj>,
        inst_hashable: &lean_types::init::prelude::Hashable<Obj>,
        type_name: &Name,
        key: &Obj,
    ) -> RealizeSlot {
        use lean_types::init::prelude::{BEqApi, HashableApi};
        // `hash key`: a `UInt64`, boxed
        let h = Closure::cast_ref(inst_hashable.hash()).apply1(key.clone());
        let h = h.ctor().map_or(0, |c| c.u64(0));
        let part = &self.parts[(h % REALIZE_PARTS_COUNT as u64) as usize];
        let mut part = part
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let part = &mut *part;
        let entries = part.entries.entry(h).or_default();
        for e in entries.iter() {
            if e.type_name.get() == type_name
                && Closure::cast_ref(inst_beq.beq())
                    .apply2(key.clone(), e.key.get().clone())
                    .unbox()
                    == Some(1)
            {
                return RealizeSlot::Found(e.task.get().clone());
            }
        }
        let prom: lean_types::init::system::promise::Promise<Obj> =
            lean_types::externs::init::system::promise::new();
        // The promise's task only maps `getOrBlock` over the key's one promise and writes no
        // `IO.Ref` a run can observe: a native `simp` run that declines after making it leaves
        // it here, and a rerun reads its value back (spec 027 FR27).
        let t = slean_rt::refs::spawns_unwatched(|| {
            slean_init::system::init::system::promise::result_bang(&prom)
        });
        entries.push(RealizeEntry {
            type_name: lean_obj::Shared::new(type_name.clone()),
            key: lean_obj::Shared::new(key.clone()),
            task: lean_obj::Shared::new(t.into_obj()),
        });
        if !part.insts.iter().any(|i| i.type_name.get() == type_name) {
            part.insts.push(RealizeInsts {
                type_name: lean_obj::Shared::new(type_name.clone()),
                beq: lean_obj::Shared::new(inst_beq.clone().into_obj()),
                hashable: lean_obj::Shared::new(inst_hashable.clone().into_obj()),
            });
        }
        RealizeSlot::Inserted(prom)
    }
}

/// The class of the parts' external objects.
fn realize_class() -> lean_obj::external::ExternalClass<RealizeParts> {
    static CLASS: std::sync::LazyLock<lean_obj::external::ExternalClass<RealizeParts>> =
        std::sync::LazyLock::new(lean_obj::external::ExternalClass::of);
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
    let old = REALIZE_PARTS
        .try_with_fresh(|c| c.try_borrow_mut().ok().map(|mut c| std::mem::take(&mut *c)))
        .ok()
        .flatten();
    // a `Kept`: released, or forgotten if regions were unmapped since
    drop(old);
}

/// Installs parts in the realization reference `r` if it holds Lean's empty map, and makes them
/// this thread's entry; `None` when it holds a map Lean's code filled (`realizeValue` then works
/// on that map).
pub fn realize_parts_of(r: &lean_types::init::system::st::Ref<Obj, Obj>) -> Option<()> {
    let class = realize_class();
    let v = lean_types::externs::init::system::st::r_ref_get_(r);
    let carrier = if class.get(&v).is_some() {
        v
    } else if v.unbox() == Some(1) {
        // Lean's empty `NameMap` (`Std.DTreeMap.Internal.Impl.leaf`): parts are put in its place
        drop(v);
        let taken = lean_types::externs::init::system::st::r_ref_take(r);
        if class.get(&taken).is_some() {
            // installed by another thread meanwhile
            lean_types::externs::init::system::st::r_ref_put_(r, taken.clone());
            taken
        } else if taken.unbox() == Some(1) {
            let carrier = class.wrap(RealizeParts::new());
            lean_types::externs::init::system::st::r_ref_put_(r, carrier.clone());
            carrier
        } else {
            lean_types::externs::init::system::st::r_ref_put_(r, taken);
            return None;
        }
    } else {
        return None;
    };
    static IDLE: std::sync::Once = std::sync::Once::new();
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
enum RealizeSlot {
    Found(Obj),
    Inserted(lean_types::init::system::promise::Promise<Obj>),
}

/// [`RealizeParts::slot`] in the parts of `r` (this thread's [`REALIZE_PARTS`] entry); `None`
/// when this thread has no parts for `r`.
fn realize_slot(
    r: &lean_types::init::system::st::Ref<Obj, Obj>,
    inst_beq: &lean_types::init::prelude::BEq<Obj>,
    inst_hashable: &lean_types::init::prelude::Hashable<Obj>,
    type_name: &Name,
    key: &Obj,
) -> Option<RealizeSlot> {
    REALIZE_PARTS
        .try_with_fresh(|c| {
            // borrowed while looking up only (a `Task.get` may run other code on this thread)
            let c = c.try_borrow().ok()?;
            let (r0, carrier) = c.current()?;
            if !r0.ptr_eq(r.as_obj()) {
                return None;
            }
            let parts = realize_class().get(carrier)?;
            Some(parts.slot(inst_beq, inst_hashable, type_name, key))
        })
        .ok()
        .flatten()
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
    // `RealizationContext` is private: its saved environment is one
    let renv = LeanEnvironment::from_obj(ctx.env().clone().into_obj());
    // realizations may recursively realize other constants for `forConst`
    let local = local_realization_ctxs(&renv)
        .clone()
        .insert(quick_cmp, for_const, ctx.clone());
    let renv = renv
        .with_local_realization_ctx_map(local.into_obj())
        .with_import_realization_ctx_q(env.import_realization_ctx_q().clone());
    let res = Closure::cast_ref(realize).apply3(
        renv.into_obj(),
        ctx.opts().clone().into_obj(),
        Obj::boxed(0),
    );
    lean_types::externs::init::system::promise::resolve(res.clone(), prom);
    res
}

/// `Environment.realizeValue env forConst key realize` (its `BEq`, `Hashable` and `TypeName`
/// instances given): the value realized for `key` once per realization context, its task shared
/// by every later request; heartbeats are restored after (the realization's count is not
/// deterministic).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Environment.realizeValue", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, void), red_arg_boxed)]
pub fn realize_value(
    inst_beq: lean_types::init::prelude::BEq<Obj>,
    inst_hashable: lean_types::init::prelude::Hashable<Obj>,
    inst_type_name: lean_types::init::dynamic::TypeName<Obj>,
    env: LeanEnvironment,
    for_const: Name,
    key: Obj,
    realize: Obj,
) -> Result<Obj, ExtIoError> {
    // Tasks of the environment's own constants and realizations, whose effects a rollback
    // discards with the environment, or which Lean shares across branches anyway: a native
    // `simp` run's journal does not count them (spec 027 FR27).
    slean_rt::refs::spawns_unwatched(move || {
        use lean_types::lean::environment::{RealizationContext, RealizationContextApi};
        // `TypeName α` is a structure of one field: the type's name itself
        let type_name = Name::from_obj(inst_type_name.into_obj());
        let heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
        let imported = is_imported_const(&env, &for_const);
        let ctx: RealizationContext = if !imported {
            match local_realization_ctxs(&env).get(quick_cmp, &for_const) {
                Some(c) => c.clone(),
                None => {
                    // v4.35 quotes the constant with ''.
                    let q = "`";
                    return Err(ext_io_user_error(&format!(
                        "trying to realize `{}` value but `enableRealizationsForConst` must be called \
                     for {q}{}{q} first",
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            type_name, true
                        )
                        .as_str(),
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            for_const, true
                        )
                        .as_str()
                    )));
                }
            }
        } else {
            match env.import_realization_ctx_q().get() {
                Some(c) => c.clone(),
                None => {
                    return Err(ext_io_user_error(
                        "Environment.realizeConst: `realizedImportedConsts` is empty",
                    ));
                }
            }
        };
        let r =
            lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(ctx.realize_map_ref().as_obj());
        // The imported constants' context keeps its values in parts (`RealizeParts`), unless Lean's
        // code already filled its map. (Lean's `realizeValue` is the reference's only reader in the
        // source; the copies of its compiled code in other specializations ran only with a port
        // switched off or cross-checked, both deleted with the hybrid build, PLAN Phase 1 #4.)
        if imported {
            let slot = match realize_slot(r, &inst_beq, &inst_hashable, &type_name, &key) {
                Some(s) => Some(s),
                None => realize_parts_of(r)
                    .and_then(|()| realize_slot(r, &inst_beq, &inst_hashable, &type_name, &key)),
            };
            // parts this thread's entry could not hold (borrowed further up this thread's stack):
            // read through the reference
            let slot = slot.or_else(|| {
                let v = lean_types::externs::init::system::st::r_ref_get_(r);
                realize_class()
                    .get(&v)
                    .map(|p| p.slot(&inst_beq, &inst_hashable, &type_name, &key))
            });
            if let Some(slot) = slot {
                let res = match slot {
                    RealizeSlot::Found(t) => lean_obj::LTask::<Obj>::cast_ref(&t).get().clone(),
                    RealizeSlot::Inserted(prom) => {
                        run_realization(&env, for_const, &ctx, &realize, &prom)
                    }
                };
                lean_types::externs::init::system::io::set_num_heartbeats(heartbeats);
                return Ok(res);
            }
        }
        let typed = |m: &Obj| -> Option<PersistentHashMap<Obj, Obj>> {
            NameMapOf::<Obj>::cast_ref(m)
                .get(quick_cmp, &type_name)
                .map(|v| PersistentHashMap::<Obj, Obj>::from_obj(v.clone()))
        };
        // First the key, non-atomically: (de)allocating the promise is expensive.
        let snapshot = lean_types::externs::init::system::st::r_ref_get_(r);
        if let Some(m2) = typed(&snapshot) {
            if let Some(t) = crate::data::data::persistent_hash_map::find_q(
                inst_beq.clone(),
                inst_hashable.clone(),
                &m2,
                key.clone(),
            )
            .get()
            {
                let res = lean_obj::LTask::<Obj>::cast_ref(t).get().clone();
                lean_types::externs::init::system::io::set_num_heartbeats(heartbeats);
                return Ok(res);
            }
        }
        // Then atomically. The map with the key's promise is built from the snapshot before the
        // reference is taken, and put if the reference still holds the snapshot: the exclusive
        // section is a pointer test, where every thread realizing a new key (one per imported
        // function's information in `exact?`'s parallel tree building) queued on the whole insertion.
        // A change by another thread in between is handled as before, under the reference.
        let prom: lean_types::init::system::promise::Promise<Obj> =
            lean_types::externs::init::system::promise::new();
        // an empty map has one representation whatever its key type
        let empty = || {
            PersistentHashMap::<Obj, Obj>::from_obj(
                PersistentHashMap::<Name, Obj>::empty().into_obj(),
            )
        };
        let with_key = |m: Obj, m2: PersistentHashMap<Obj, Obj>| -> Obj {
            let t = slean_init::system::init::system::promise::result_bang(&prom);
            let m2 = crate::data::data::persistent_hash_map::insert(
                inst_beq.clone(),
                inst_hashable.clone(),
                m2,
                key.clone(),
                t.into_obj(),
            );
            NameMapOf::<Obj>::from_obj(m)
                .insert(quick_cmp, type_name.clone(), m2.into_obj())
                .into_obj()
        };
        let built = with_key(snapshot.clone(), typed(&snapshot).unwrap_or_else(empty));
        /// The realization map taken from its reference, put back when dropped unless replaced: the
        /// take is the lock, released on every path (an unwinding panic included).
        struct Taken<'a> {
            r: &'a lean_types::init::system::st::Ref<Obj, Obj>,
            m: Option<Obj>,
        }
        impl Taken<'_> {
            fn map(&self) -> &Obj {
                self.m.as_ref().expect("the taken map until it is put")
            }
            /// `m` put in place of the taken map.
            fn put(mut self, m: Obj) {
                drop(self.m.take());
                lean_types::externs::init::system::st::r_ref_put_(self.r, m);
            }
        }
        impl Drop for Taken<'_> {
            fn drop(&mut self) {
                if let Some(m) = self.m.take() {
                    lean_types::externs::init::system::st::r_ref_put_(self.r, m);
                }
            }
        }
        let taken = Taken {
            r,
            m: Some(lean_types::externs::init::system::st::r_ref_take(r)),
        };
        let existing: Option<Obj> = if taken.map().ptr_eq(&snapshot) {
            taken.put(built);
            None
        } else {
            drop(built);
            // re-checked under the reference: another thread's promise for the key wins, ours is
            // dropped unresolved (one realization per key)
            let m2 = typed(taken.map()).unwrap_or_else(empty);
            let found = crate::data::data::persistent_hash_map::find_q(
                inst_beq.clone(),
                inst_hashable.clone(),
                &m2,
                key.clone(),
            )
            .get()
            .cloned();
            match found {
                Some(t) => {
                    drop(taken);
                    Some(t)
                }
                None => {
                    let m = with_key(taken.map().clone(), m2);
                    taken.put(m);
                    None
                }
            }
        };
        drop(snapshot);
        let res = match existing {
            Some(t) => lean_obj::LTask::<Obj>::cast_ref(&t).get().clone(),
            None => run_realization(&env, for_const, &ctx, &realize, &prom),
        };
        lean_types::externs::init::system::io::set_num_heartbeats(heartbeats);
        Ok(res)
    })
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
    let (exts, new_priv) = (LArray::cast_ref(exts), List::from_obj(new_priv));
    let kenv = KernelEnvironment::from_obj(kenv);
    crate::env::environment::replay_kernel_port(
        skip != 0,
        old,
        new,
        exts,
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
    let r =
        Closure::cast_ref(&realize).apply3(renv.clone().into_obj(), opts.into_obj(), Obj::boxed(0));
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
    let t = Closure::cast_ref(&replay).apply2(Obj::boxed(do_check as usize), kenv);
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

/// `Environment.realizeConst env forConst constName realize`: the constant realized once per
/// realization context (`realizeValue` under its `RealizeConstKey`), then merged onto this branch:
/// its new constants observable here, the kernel replay chained to `checked`, `allRealizations`
/// extended; with the replay's exception promise and the realization's own result.
#[lean_obj::lean_export("Lean.Environment.realizeConst", io, boxed)]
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
    slean_rt::refs::spawns_unwatched(move || {
        use lean_types::lean::environment::{
            AsyncConst, AsyncConstApi, RealizeConstResult, RealizeConstResultApi, VisibilityMap,
            VisibilityMapApi,
        };
        use lean_types::{Prod, ProdApi};
        // v4.36: checked here too, the error naming the constant; v4.35 leaves it to `realizeValue`.

        if !are_realizations_enabled_for_const(&env, &for_const) {
            return Err(ext_io_user_error(&format!(
                "trying to realize `{}` but `enableRealizationsForConst` must be called for `{}` first",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    const_name, true
                )
                .as_str(),
                slean_init::core_data::init::data::to_string::name::name_to_string(for_const, true)
                    .as_str()
            )));
        }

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
            // `unreachable!`: the key's result has the result type
            panic!("realizeConst: a realization result of another type");
        }
        let res = RealizeConstResult::from_obj(d.snd().clone());
        let ex_promise: lean_types::init::system::promise::Promise<Obj> =
            lean_types::externs::init::system::promise::new();
        let new_priv = res.new_consts().private().clone();
        let new_pub = res.new_consts().public().clone();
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
        let add_new = |mut consts: lean_types::lean::environment::AsyncConsts,
                       l: &List<AsyncConst>| {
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
        let checked = lean_types::externs::init::system::io::base_io_bind_task::<
            KernelEnvironment,
            KernelEnvironment,
        >(
            env1.checked().clone(),
            bind_fn.into_obj(),
            Nat::small(0),
            true,
        );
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
        let ex = lean_types::externs::init::system::promise::result_q(&ex_promise);
        let dyn_v = {
            use lean_types::lean::environment::{RealizeConstResult, RealizeConstResultApi};
            RealizeConstResult::cast_ref(res.as_obj()).r#dyn().clone()
        };
        Ok(Prod::new(
            env2,
            Prod::new(Task::from_obj(ex.into_obj()), dyn_v),
        ))
    })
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
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.Environment.replayConsts.replayKernel",
    boxed
)]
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
            let f = Closure::cast_ref(replay).apply3(s_old, s_new, names.clone().into_obj());
            let exts2 = modify_state_impl_port(e, kenv.extensions().clone(), |s| {
                Closure::cast_ref(&f).apply1(s)
            });
            kenv = kenv.with_extensions(exts2);
        }
    }
    for c in consts.iter() {
        let name = c.const_info().name().clone();
        if skip_existing && kernel_find_q(kenv.clone(), name.clone()).get().is_some() {
            continue;
        }
        let info = crate::env::environment::aci_to_constant_info(c.const_info().clone());
        if crate::data::vocab::declaration::is_unsafe(&info) {
            // unsafe declarations need no check (nor survive one, from the old code generator)
            kenv = kernel_add(kenv, info);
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
                    slean_init::core_data::init::data::to_string::name::name_to_string(name, true)
                        .as_str()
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

/// spec 011 FR30: the state of an extension registered after an environment's extension states
/// were made (by another import closure's initializers): its initial state, `ext.mkInitial` run
/// (stock Lean: `panic! invalidExtMsg`); `None` for an index past the registry, or when it fails.
fn initial_state<S: Value>(ext: &EnvExtension<S>) -> Option<Obj> {
    use lean_types::lean::environment::EnvExtensionApi;
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    let registered = LArray::<Obj>::from_obj(env_extensions_ref().get()).len();
    if idx >= registered {
        return None;
    }
    run_io_closure(ext.mk_initial()).ok()
}

/// spec 011 FR30: `exts` grown to hold the state of the extension `ext`: the initial states of the
/// extensions registered since it was made, up to `ext`'s (stock Lean: `panic! invalidExtMsg`);
/// `None` for an index past the registry, or when an initial state fails.
fn grown<S: Value>(ext: &EnvExtension<S>, exts: LArray<Obj>) -> Option<(usize, LArray<Obj>)> {
    use lean_types::lean::environment::EnvExtensionApi;
    let idx = usize::try_from(ext.idx().to_u64()?).ok()?;
    let registry = registered_extensions();
    if idx >= registry.len() {
        return None;
    }
    let mut exts = exts;
    for e in &registry[exts.len()..=idx] {
        exts = exts.push(run_io_closure(e.mk_initial()).ok()?);
    }
    Some((idx, exts))
}

/// `ext.getStateImpl exts`: the state at the extension's index (out of range, the initial state
/// of an extension registered since, spec 011 FR30; past the registry, the default after
/// `panic! invalidExtMsg`).
pub fn get_state_impl_port<S: Value>(
    inh: &lean_types::init::prelude::Inhabited<Obj>,
    ext: &EnvExtension<S>,
    exts: &LArray<Obj>,
) -> Obj {
    match ext_index(ext, exts) {
        Some(i) => crate::env::lazy_import::force(i, exts.get(i).expect("index checked").clone()),
        None => initial_state(ext).unwrap_or_else(|| {
            use lean_types::init::prelude::InhabitedApi;
            invalid_ext_panic(inh.default().clone(), "getStateImpl", 1611)
        }),
    }
}

/// `ext.setStateImpl exts s`: `s` at the extension's index (out of range, `exts` grown first,
/// spec 011 FR30; past the registry, `exts` after `panic! invalidExtMsg`).
pub fn set_state_impl_port<S: Value>(
    ext: &EnvExtension<S>,
    exts: LArray<Obj>,
    s: Obj,
) -> LArray<Obj> {
    match ext_index(ext, &exts) {
        Some(i) => exts.set(i, s),
        None => match grown(ext, exts.clone()) {
            Some((i, exts)) => exts.set(i, s),
            None => invalid_ext_panic(exts, "setStateImpl", 1594),
        },
    }
}

/// `ext.modifyStateImpl exts f`: the state at the extension's index replaced by `f` of it, taken
/// out first so `f` may update it in place (out of range, `exts` grown first, spec 011 FR30; past
/// the registry, `exts` after `panic! invalidExtMsg`).
pub fn modify_state_impl_port<S: Value>(
    ext: &EnvExtension<S>,
    exts: LArray<Obj>,
    f: impl FnOnce(Obj) -> Obj,
) -> LArray<Obj> {
    let (i, mut exts) = match ext_index(ext, &exts) {
        Some(i) => (i, exts),
        None => match grown(ext, exts.clone()) {
            Some(g) => g,
            None => return invalid_ext_panic(exts, "modifyStateImpl", 1605),
        },
    };
    {
        let mut m = exts.make_mut();
        let s = crate::env::lazy_import::force(i, m.take(i));
        m.set(i, f(s));
    }
    exts
}

/// `ext.modifyStateImpl exts f` (src/Lean/Environment.lean; its erased state type dropped), as
/// compiled code calls it (`modifyStateCore`'s inlined code): [`modify_state_impl_port`] applying
/// the closure `f`.
pub fn modify_state_impl_entry(ext: &EnvExtension<Obj>, exts: LArray<Obj>, f: Obj) -> LArray<Obj> {
    modify_state_impl_port(ext, exts, |s| Closure::cast_ref(&f).apply1(s))
}

/// spec 017 FR23: whether the extension with index `idx` may hold a pure scoped extension's lazy
/// states.
fn scoped_lazy(idx: &Nat) -> bool {
    idx.to_u64()
        .is_some_and(|i| crate::env::lazy_import::scoped_may_be_lazy(i as usize))
}

/// An extension's state `s`, a persistent extension's `{ importedEntries, state }`, with a pure
/// scoped extension's lazy states forced.
fn forced_slot(s: Obj) -> Obj {
    use lean_types::lean::environment::{
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi,
    };
    let p = PersistentEnvExtensionState::<Obj, Obj>::from_obj(s);
    let state = p.state().clone();
    p.with_state(crate::env::scoped_env_extension::force_lazy_states(state))
        .into_obj()
}

/// `f` on a state `force` gives first.
fn forcing(f: Obj, force: fn(Obj) -> Obj) -> Obj {
    Closure::from_fn_with(vec![f], 1, move |caps, mut args| {
        let s = args.pop().expect("one argument");
        Closure::cast_ref(&caps[0]).apply1(force(s))
    })
    .into_obj()
}

// spec 017 FR23: the entry points Lean code calls (the exports), which hand an extension's whole
// state to it, with a pure scoped extension's lazy states forced first: Lean code may read a
// scoped extension's state stack itself (`ext.ext.modifyState env fun st => match st.stateStack
// with | top :: _ => … top.state …`), and must find the state the reference computed at import
// there, not the thunk standing for it. slean's own functions call the functions they wrap, so
// scope operations still copy lazy states without forcing them.

/// `EnvExtension.getStateUnsafe` for Lean code ([`get_state_unsafe`], lazy states forced).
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
    if scoped_lazy(ext.idx()) {
        forced_slot(s)
    } else {
        s
    }
}

/// `EnvExtension.modifyStateCore` for Lean code ([`modify_state_core`], `f` given lazy states
/// forced).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateCore", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6), red_arg_boxed)]
pub fn modify_state_core_export(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
) -> LeanEnvironment {
    let f = if scoped_lazy(ext.idx()) {
        forcing(f, forced_slot)
    } else {
        f
    };
    modify_state_core(ext, env, f, async_mode, async_decl, bump_gen)
}

/// `EnvExtension.modifyStateImpl` for Lean code ([`modify_state_impl_entry`], `f` given lazy
/// states forced).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl", erased = [0], boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed)]
pub fn modify_state_impl_entry_export(
    ext: &EnvExtension<Obj>,
    exts: LArray<Obj>,
    f: Obj,
) -> LArray<Obj> {
    let f = if scoped_lazy(ext.idx()) {
        forcing(f, forced_slot)
    } else {
        f
    };
    modify_state_impl_entry(ext, exts, f)
}

/// `EnvExtension.modifyState` for Lean code ([`env_ext_modify_state`], `f` given lazy states
/// forced).
#[lean_obj::lean_export("Lean.EnvExtension.modifyState", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6, x7), red_arg_boxed)]
pub fn env_ext_modify_state_export(
    ext: EnvExtension<Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let f = if scoped_lazy(ext.idx()) {
        forcing(f, forced_slot)
    } else {
        f
    };
    env_ext_modify_state(ext, env, f, async_mode, async_decl, bump_gen, log)
}

/// `PersistentEnvExtension.getState` for Lean code ([`persistent_get_state`], lazy states
/// forced).
#[lean_obj::lean_export("Lean.PersistentEnvExtension.getState", erased = [0, 1, 2], boxed, red_arg(x3, x4 borrowed, x5, x6 borrowed, x7, x8), red_arg_boxed)]
pub fn persistent_get_state_export(
    inst: Inhabited<Obj>,
    ext: &PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    async_mode: &AsyncMode,
    async_decl: Name,
    gen_recorded: bool,
) -> Obj {
    let lazy = scoped_lazy(ext.to_env_extension().idx());
    let s = persistent_get_state(inst, ext, env, async_mode, async_decl, gen_recorded);
    if lazy {
        crate::env::scoped_env_extension::force_lazy_states(s)
    } else {
        s
    }
}

/// `PersistentEnvExtension.modifyState` for Lean code ([`persistent_modify_state`], `f` given lazy
/// states forced).
#[lean_obj::lean_export("Lean.PersistentEnvExtension.modifyState", erased = [0, 1, 2], boxed, red_arg(x3, x4, x5, x6 borrowed, x7, x8, x9), red_arg_boxed)]
pub fn persistent_modify_state_export(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    f: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    bump_gen: bool,
    log: CompatWriteLog,
) -> LeanEnvironment {
    let f = if scoped_lazy(ext.to_env_extension().idx()) {
        forcing(f, crate::env::scoped_env_extension::force_lazy_states)
    } else {
        f
    };
    persistent_modify_state(ext, env, f, async_mode, async_decl, bump_gen, log)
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

/// `ModuleIdx.toNat midx`: the index itself.
#[lean_obj::lean_export("Lean.ModuleIdx.toNat", boxed)]
pub fn module_idx_to_nat(midx: &Nat) -> Nat {
    midx.clone()
}

/// `VisibilityMap.const a` (private): `a` for both visibilities.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.VisibilityMap.const", erased = [0], red_arg(x1))]
pub fn visibility_map_const(a: Obj) -> lean_types::lean::environment::VisibilityMap<Obj> {
    use lean_types::lean::environment::{VisibilityMap, VisibilityMapApi};
    VisibilityMap::<Obj>::mk(a.clone(), a)
}

/// `useDefaultIfOtherFieldGiven default _otherField`: `default`.
#[lean_obj::lean_export("Lean.useDefaultIfOtherFieldGiven", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn use_default_if_other_field_given(default: &Obj, _other: &Obj) -> Obj {
    default.clone()
}

/// `setCheckedSync env newChecked` (private): `{ env with checked := .pure newChecked,
/// base.private := newChecked }` (the base updated in place, spec 016).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.setCheckedSync")]
pub fn set_checked_sync(env: LeanEnvironment, new_checked: KernelEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::VisibilityMapApi as _;
    env.update_base(|base| base.with_private(new_checked.clone()))
        .with_checked(lean_types::Task::pure(new_checked))
}

/// `getMainModule`: `return (← getEnv).header.mainModule`.
#[lean_obj::lean_export("Lean.getMainModule", erased = [0], red_arg(x1, x2))]
pub fn get_main_module(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&monad);
    d.bind_with(menv.get_env().clone(), vec![monad.into_obj()], |c, env| {
        let monad = lean_types::init::prelude::Monad::<Obj>::from_obj(c[0].clone());
        let env = LeanEnvironment::from_obj(env);
        crate::data::monad::Dict::new(&monad).pure(header(&env).main_module().clone().into_obj())
    })
}

/// `mkDefinitionValInferringUnsafe name levelParams type value hints`: the definition, `unsafe`
/// when its type or value mentions an unsafe constant.
#[lean_obj::lean_export("Lean.mkDefinitionValInferringUnsafe", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn mk_definition_val_inferring_unsafe(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    name: Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
    hints: lean_types::lean::declaration::ReducibilityHints,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&monad);
    let caps = vec![
        monad.into_obj(),
        name.into_obj(),
        level_params.into_obj(),
        ty.into_obj(),
        value.into_obj(),
        hints.into_obj(),
    ];
    d.bind_with(menv.get_env().clone(), caps, |c, env| {
        use lean_types::lean::declaration::{
            ConstantVal, ConstantValApi, DefinitionSafety, DefinitionVal, DefinitionValApi,
        };
        let monad = lean_types::init::prelude::Monad::<Obj>::from_obj(c[0].clone());
        let env = LeanEnvironment::from_obj(env);
        let name = Name::from_obj(c[1].clone());
        let ty = Expr::from_obj(c[3].clone());
        let value = Expr::from_obj(c[4].clone());
        let safety = if has_unsafe(env.clone(), &ty) || has_unsafe(env, &value) {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        let val = DefinitionVal::mk(
            ConstantVal::mk(name.clone(), List::from_obj(c[2].clone()), ty),
            value,
            lean_types::lean::declaration::ReducibilityHints::from_obj(c[5].clone()),
            safety,
            // `all := [name]`
            List::from_vec(vec![name]),
        );
        crate::data::monad::Dict::new(&monad).pure(val.into_obj())
    })
}

/// `mkThmOrUnsafeDef thm`: the theorem, or an opaque unsafe definition when its type or proof
/// mentions an unsafe constant.
#[lean_obj::lean_export("Lean.mkThmOrUnsafeDef", erased = [0], red_arg(x1, x2, x3))]
pub fn mk_thm_or_unsafe_def(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    thm: lean_types::lean::declaration::TheoremVal,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&monad);
    let caps = vec![monad.into_obj(), thm.into_obj()];
    d.bind_with(menv.get_env().clone(), caps, |c, env| {
        use lean_types::lean::declaration::{
            ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
            DefinitionValApi, ReducibilityHints, ReducibilityHintsApi, TheoremVal, TheoremValApi,
        };
        let monad = lean_types::init::prelude::Monad::<Obj>::from_obj(c[0].clone());
        let env = LeanEnvironment::from_obj(env);
        let thm = TheoremVal::from_obj(c[1].clone());
        let ty = thm.to_constant_val().r#type().clone();
        let decl = if has_unsafe(env.clone(), &ty) || has_unsafe(env, thm.value()) {
            Declaration::defn_decl(DefinitionVal::mk(
                thm.to_constant_val().clone(),
                thm.value().clone(),
                ReducibilityHints::opaque(),
                DefinitionSafety::Unsafe,
                thm.all().clone(),
            ))
        } else {
            Declaration::thm_decl(thm)
        };
        crate::data::monad::Dict::new(&monad).pure(decl.into_obj())
    })
}

// ----- `withExporting`, `withoutExporting` (Lean source: src/Lean/Environment.lean), over any
// monad -----

/// `(·.setExporting b)` as a Lean closure.
fn set_exporting_fn(b: bool) -> Obj {
    static ON: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| set_exporting_closure(true));
    static OFF: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| set_exporting_closure(false));
    if b { ON.get() } else { OFF.get() }.clone()
}
fn set_exporting_closure(b: bool) -> Obj {
    Closure::from_fn_with(vec![], 1, move |_c, mut args| {
        set_exporting(LeanEnvironment::from_obj(args.remove(0)), b).into_obj()
    })
    .into_obj()
}
/// `(·.1)` on pairs (a closed term).
static PROD_FST: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Closure::from_fn_with(vec![], 1, |_c, mut args| {
        lean_types::Prod::<Obj, Obj>::from_obj(args.remove(0))
            .fst()
            .clone()
    })
    .into_obj()
});

/// `withExporting x isExporting`: outside the module system, or when exporting already is
/// `isExporting`, just `x` (no `modifyEnv`, which would clear the caches); otherwise `x` with
/// exporting set, `try x finally` restoring it.
#[lean_obj::lean_export("Lean.withExporting", erased = [0, 1], boxed, red_arg(x2, x3, x4, x6, x7), red_arg_boxed)]
pub fn with_exporting(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    mfin: lean_types::init::control::except::MonadFinally<Obj>,
    _mopts: &lean_types::lean::data::options::MonadOptions<Obj>,
    x: Obj,
    is_exporting: bool,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&monad);
    let get_env = menv.get_env().clone();
    let caps = vec![monad.into_obj(), menv.into_obj(), mfin.into_obj(), x];
    d.bind_with(get_env, caps, move |c, env| {
        use lean_types::init::control::except::{MonadFinally, MonadFinallyApi};
        use lean_types::init::prelude::{ApplicativeApi, FunctorApi, Monad, MonadApi};
        let env = LeanEnvironment::from_obj(env);
        let old = env.is_exporting();
        if !header(&env).is_module() || old == is_exporting {
            return c[3].clone();
        }
        let monad = Monad::<Obj>::cast_ref(&c[0]).clone();
        let menv = lean_types::lean::environment::MonadEnv::<Obj>::cast_ref(&c[1]).clone();
        let modify = Closure::cast_ref(menv.modify_env()).clone();
        let set = modify.apply1(set_exporting_fn(is_exporting));
        let restore = modify.apply1(set_exporting_fn(old));
        let mfin = MonadFinally::<Obj>::cast_ref(&c[2]).clone();
        let x = c[3].clone();
        let d = crate::data::monad::Dict::new(&monad);
        d.bind_with(
            set,
            vec![monad.into_obj(), mfin.into_obj(), x, restore],
            |c, _| {
                let monad = Monad::<Obj>::cast_ref(&c[0]);
                let mfin = MonadFinally::<Obj>::cast_ref(&c[1]);
                // `tryFinally x restore`: `(·.1) <$> tryFinally' x (fun _ => restore)`
                let finalizer = Closure::from_fn_with(vec![c[3].clone()], 1, |c, _| c[0].clone());
                let y = Closure::cast_ref(mfin.try_finally_prime()).apply4(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    c[2].clone(),
                    finalizer.into_obj(),
                );
                Closure::cast_ref(monad.to_applicative().to_functor().map()).apply4(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    PROD_FST.get().clone(),
                    y,
                )
            },
        )
    })
}

/// `withoutExporting x when`: `withExporting (isExporting := false) x` when `when`, else `x`.
#[lean_obj::lean_export("Lean.withoutExporting", erased = [0, 1], boxed, red_arg(x2, x3, x4, x6, x7), red_arg_boxed)]
pub fn without_exporting(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    mfin: lean_types::init::control::except::MonadFinally<Obj>,
    mopts: &lean_types::lean::data::options::MonadOptions<Obj>,
    x: Obj,
    when: bool,
) -> Obj {
    if when {
        with_exporting(monad, menv, mfin, mopts, x, false)
    } else {
        x
    }
}

lean_obj::import! {
    /// `Kernel.isDefEq env lctx a b` (an extern of the kernel).
    fn kernel_is_def_eq_e(env: LeanEnvironment, lctx: lean_types::lean::local_context::LocalContext, a: Expr, b: Expr) -> Obj = "lean_kernel_is_def_eq";
}

/// `Kernel.isDefEqGuarded env lctx a b`: the kernel's answer, `false` on a kernel exception.
#[lean_obj::lean_export("Lean.Kernel.isDefEqGuarded", boxed)]
pub fn kernel_is_def_eq_guarded(
    env: LeanEnvironment,
    lctx: lean_types::lean::local_context::LocalContext,
    a: Expr,
    b: Expr,
) -> bool {
    use lean_types::init::prelude::ExceptView;
    let r = lean_types::init::prelude::Except::<Obj, Obj>::from_obj(kernel_is_def_eq_e(
        env, lctx, a, b,
    ));
    match r.view() {
        ExceptView::Ok { a0 } => a0.unbox() != Some(0),
        ExceptView::Error { .. } => false,
    }
}

/// `toString n` of an extension's name, for the panic messages below.
pub(crate) fn ext_name_string<S: Value>(ext: &EnvExtension<S>) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(env_ext_name(ext), true)
        .as_str()
        .to_string()
}

/// `panicUnrecordedRead ext` (private): the panic about a read of `ext` that
/// `Environment.isRecordingDeps` forbids, the `Inhabited` default after it.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.EnvExtension.panicUnrecordedRead", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn panic_unrecorded_read(
    inh: &lean_types::init::prelude::Inhabited<Obj>,
    ext: &EnvExtension<Obj>,
) -> Obj {
    use lean_types::lean::environment::EnvExtensionApi;
    let msg = format!(
        "PANIC at _private.Lean.Environment.0.Lean.EnvExtension.panicUnrecordedRead \
         Lean.Environment:1616:2: environment extension `{}` (index {}) read while recording \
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
         Lean.Environment:1692:2: environment extension `{}` logs writes, so a write must name \
         its declaration (`log := .decl`) or be marked `.unlogged`",
        ext_name_string(&ext)
    );
    let inh =
        lean_types::init::prelude::Inhabited::<LeanEnvironment>::from_obj(env.clone().into_obj());
    lean_types::externs::init::prelude::panic_core(&inh, lean_obj::LString::new(&msg))
}

/// `mkInitialExtensionStates` (private): `EnvExtension.mkInitialExtStates`.
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.mkInitialExtensionStates", io, boxed)]
pub fn mk_initial_extension_states()
-> Result<LArray<Obj>, lean_types::init::system::io_error::Error> {
    env_ext_mk_initial_ext_states()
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
    let x = Closure::cast_ref(&modify_env).apply1(f);
    Closure::cast_ref(&lift).apply2(Obj::boxed(0), x)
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
    Ok(modify_checked_async(env, f.into_obj()))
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
        s.push_str(
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                .as_str(),
        );
    }
    s.push(']');
    lean_obj::LString::new(&s)
}

/// `Environment.displayStats env` (Lean/Environment.lean): the direct imports, the imported
/// modules (memory-mapped ones and bytes), the number of imported constants, the trust level and
/// the number of extensions, then per persistent extension its name, its statistics (when not
/// `Format.nil`, nested by 2) and its number of imported entries, each line on stdout. An
/// extension's state is read with `async` mode as `sync`.
#[lean_obj::lean_export("Lean.Environment.displayStats", io, boxed)]
pub fn display_stats(
    env: LeanEnvironment,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _, FormatView};
    use lean_types::lean::compacted_region::CompactedRegionApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    use lean_types::lean::setup::ImportApi as _;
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
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    i.module().clone(),
                    true
                )
                .as_str()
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
    let map1 = field(constants(env.clone()).as_obj(), 0);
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
        println(format!(
            "extension '{}'",
            slean_init::core_data::init::data::to_string::name::name_to_string(name, true).as_str()
        ))?;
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
        let fmt = lean_obj::closure::Closure::cast_ref(&field(descr, 5)).apply1(field(&s, 1));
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
            .fold(0u64, |n, es| n + LArray::<Obj>::cast_ref(es).len() as u64);
        println(format!("  number of imported entries: {entries}"))?;
    }
    Ok(())
}

/// `Environment.dbgFormatAsyncState env` (src/Lean/Environment.lean): the asynchronous context's
/// declaration prefix, the async constants' names (oldest first) and the names of the private
/// kernel environment's `map₂`, each rendered as `repr` gives it (`Std.Format.pretty` at the default
/// width), as the compiled code builds them.
#[lean_obj::lean_export("Lean.Environment.dbgFormatAsyncState", world, boxed)]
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
    let map2 =
        PersistentHashMap::<Name, ConstantInfo>::cast_ref(env.base().private().constants().map2());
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
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_instimpl_lean_environment_1385329916_hygctx_hyg_23 "_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.AsyncConsts")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.instTypeNameAsyncConsts", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_insttypenameasyncconsts "_private.Lean.Environment.0.Lean.instTypeNameAsyncConsts" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.AsyncConsts")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.59", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_instimpl_lean_environment_2952203382_hygctx_hyg_59 "_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.59" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.Environment.RealizeConstKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstKey", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_insttypenamerealizeconstkey "_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstKey" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.Environment.RealizeConstKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.35", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_instimpl_lean_environment_2375967707_hygctx_hyg_35 "_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.35" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.Environment.RealizeConstResult")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstResult", module = "Lean.Environment")] pub c_private_lean_environment_0_lean_environment_insttypenamerealizeconstresult "_private.Lean.Environment.0.Lean.Environment.instTypeNameRealizeConstResult" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Environment.0.Lean.Environment.RealizeConstResult")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "environment/derived.rs"]
pub mod derived;

// ----- spec 043: the state a batch run with `--incr-load` ends with, patched -----

/// spec 043 FR3: `old` with the local constants `names` as `new` holds them, in every map that
/// holds a local constant: the asynchronous constants (private and public), the base kernel
/// environments (private and public) and the checked one. The state a run whose later commands
/// come from its snapshot ends with is the snapshot's, with the edited commands' constants (a
/// theorem's new proof) in place of the snapshot's. `Err` when a constant is not held by the same
/// maps in both, or the checked environment of either is not computed.
pub(crate) fn replace_local_constants(
    old: LeanEnvironment,
    new: &LeanEnvironment,
    names: &[Name],
) -> Result<LeanEnvironment, String> {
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
            let (oac, nac) = (pick(&env), pick(new));
            match (
                async_consts_find(&oac, n).is_some(),
                async_consts_find(&nac, n),
            ) {
                (false, None) => {}
                (true, Some(c)) => {
                    let ac = async_consts_replace(oac, c.clone())?;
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
                        name_str_of(n)
                    ));
                }
            }
            let kpick = |e: &LeanEnvironment| -> KernelEnvironment {
                if public {
                    e.base().public().clone()
                } else {
                    e.base().private().clone()
                }
            };
            let (ok, nk) = (kpick(&env), kpick(new));
            match (
                ok.constants().local().find(n).is_some(),
                nk.constants().local().find(n).cloned(),
            ) {
                (false, None) => {}
                (true, Some(c)) => {
                    let k = kernel_add(ok, c);
                    env = env.update_base(|b| {
                        if public {
                            b.with_public(k)
                        } else {
                            b.with_private(k)
                        }
                    });
                }
                _ => {
                    return Err(format!(
                        "{} is not in both runs' base environments",
                        name_str_of(n)
                    ));
                }
            }
        }
        let (Some(ok), Some(nk)) = (env.checked().try_get().cloned(), new.checked().try_get())
        else {
            return Err("a checked environment is still being computed".into());
        };
        match (
            ok.constants().local().find(n).is_some(),
            nk.constants().local().find(n).cloned(),
        ) {
            (false, None) => {}
            (true, Some(c)) => {
                let k = kernel_add(ok, c);
                env = env.with_checked(Task::pure(k));
            }
            _ => {
                return Err(format!(
                    "{} is not in both runs' checked environments",
                    name_str_of(n)
                ));
            }
        }
    }
    Ok(env)
}

/// `aconsts` with the constant of `c`'s name replaced by `c`, in its map, its list (its place
/// kept) and its trie of user names; `Err` when `aconsts` does not hold it directly.
fn async_consts_replace(aconsts: AsyncConsts, c: AsyncConst) -> Result<AsyncConsts, String> {
    let name = c.const_info().name().clone();
    let mut prefix = Vec::new();
    let mut rest = aconsts.rev_list().clone();
    let tail = loop {
        let next = match rest.view() {
            lean_types::containers::ListView::Nil => {
                return Err(format!(
                    "{} is not in the asynchronous constants' list",
                    name_str_of(&name)
                ));
            }
            lean_types::containers::ListView::Cons { head, tail } => {
                if quick_cmp(head.const_info().name(), &name) == std::cmp::Ordering::Equal {
                    break tail.clone();
                }
                prefix.push(head.clone());
                tail.clone()
            }
        };
        rest = next;
    };
    let mut list = List::cons(c.clone(), tail);
    for h in prefix.into_iter().rev() {
        list = List::cons(h, list);
    }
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
pub(crate) fn replace_map_keys(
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
    let at = |exts: &LArray<Obj>| -> Option<Obj> {
        let s = exts.get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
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

/// spec 043 FR3: `final_` with the values of the declaration-keyed map extension at `idx` that
/// `before` does not map (the keys the later commands added) mapped by `f`, where the environment
/// keeps that state (the private base environment, the checked one): the later commands'
/// declaration ranges moved by the lines an edit added or removed above them.
pub(crate) fn map_later_values(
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
    let at = |exts: &LArray<Obj>| -> Option<Obj> {
        let s = exts.get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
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
pub(crate) fn map_name_map_state(
    env: LeanEnvironment,
    idx: usize,
    f: &mut dyn FnMut(bool, &TreeMap<Name, Obj>) -> Result<Option<TreeMap<Name, Obj>>, String>,
) -> Result<LeanEnvironment, String> {
    let at = |exts: &LArray<Obj>| -> Option<Obj> {
        let s = exts.get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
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
/// a list of the module's entries, newest first, and a `PersistentArray` of them in order: Lean's
/// `moduleDocExt`) that `before` does not have mapped by `f`, in its private base environment:
/// the later commands' module documentation moved by the lines an edit added or removed above
/// them. `Err` when the list does not end with `before`'s.
pub(crate) fn map_later_list_entries(
    final_: LeanEnvironment,
    before: &LeanEnvironment,
    idx: usize,
    f: &dyn Fn(&Obj) -> Obj,
) -> Result<LeanEnvironment, String> {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let at = |e: &LeanEnvironment| -> Option<Obj> {
        let s = e.base().private().extensions().get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
    let (Some(fs), Some(bs)) = (at(&final_), at(before)) else {
        return Ok(final_);
    };
    if fs.ptr_eq(&bs) {
        return Ok(final_);
    }
    let fs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs).clone();
    let bs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&bs);
    let fpair = lean_types::Prod::<List<Obj>, PersistentArray<Obj>>::cast_ref(fs.state()).clone();
    let bpair = lean_types::Prod::<List<Obj>, PersistentArray<Obj>>::cast_ref(bs.state());
    // The list: the entries before `before`'s list, mapped, then `before`'s list itself.
    let stop = bpair.fst().as_obj().clone();
    let mut later = Vec::new();
    let mut l = fpair.fst().clone();
    loop {
        if l.as_obj().ptr_eq(&stop) {
            break;
        }
        let next = match l.view() {
            lean_types::containers::ListView::Nil => {
                return Err("the extension's list does not end with the earlier one's".into());
            }
            lean_types::containers::ListView::Cons { head, tail } => {
                later.push(f(head));
                tail.clone()
            }
        };
        l = next;
    }
    let mut list = bpair.fst().clone();
    for e in later.into_iter().rev() {
        list = List::cons(e, list);
    }
    // The array: the entries past `before`'s, mapped.
    let mut arr = fpair.snd().clone();
    for i in PersistentArrayExt::size(bpair.snd())..PersistentArrayExt::size(&arr) {
        let mapped = arr.get(i).map(f);
        if let Some(x) = mapped {
            arr = arr.set(i, x);
        }
    }
    let patched = fs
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
/// command may have tried to add it, unrecorded), or a list does not end with the earlier one's.
/// The state's set (the duplicates' test) is left as it was: nothing reads it once the last
/// command ran, and the exported entries are the list.
pub(crate) fn patch_dedup_list(
    final_: LeanEnvironment,
    before: &LeanEnvironment,
    old_after: &LeanEnvironment,
    new_after: &LeanEnvironment,
    idx: usize,
    same: &dyn Fn(&Obj, &Obj) -> bool,
) -> Result<LeanEnvironment, String> {
    /// The entries of `l` before the list `stop` (by identity), newest first.
    fn prefix(l: &List<Obj>, stop: &Obj) -> Result<Vec<Obj>, String> {
        let mut out = Vec::new();
        let mut l = l.clone();
        loop {
            if l.as_obj().ptr_eq(stop) {
                return Ok(out);
            }
            let next = match l.view() {
                lean_types::containers::ListView::Nil => {
                    return Err("the extension's list does not end with the earlier one's".into());
                }
                lean_types::containers::ListView::Cons { head, tail } => {
                    out.push(head.clone());
                    tail.clone()
                }
            };
            l = next;
        }
    }
    let list = |s: &Obj| -> List<Obj> {
        let st = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(s);
        lean_types::Prod::<List<Obj>, Obj>::cast_ref(st.state())
            .fst()
            .clone()
    };
    let patch = |fs: Obj, bs: &Obj, os: &Obj, ns: &Obj| -> Result<Obj, String> {
        let (lb, lk, nk, ln) = (list(bs), list(os), list(ns), list(&fs));
        let old_adds = prefix(&lk, lb.as_obj())?;
        let new_adds = prefix(&nk, lb.as_obj())?;
        if !old_adds.iter().all(|o| new_adds.iter().any(|n| same(o, n))) {
            return Err("the edited commands no longer add an entry they added".into());
        }
        let added: Vec<&Obj> = new_adds
            .iter()
            .filter(|n| !old_adds.iter().any(|o| same(o, n)))
            .collect();
        let later = prefix(&ln, lk.as_obj())?;
        let mut l = nk.clone();
        for e in later.into_iter().rev() {
            if !added.iter().any(|a| same(a, &e)) {
                l = List::cons(e, l);
            }
        }
        let st = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs).clone();
        let set = lean_types::Prod::<List<Obj>, Obj>::cast_ref(st.state())
            .snd()
            .clone();
        Ok(st
            .with_state(lean_types::Prod::new(l, set).into_obj())
            .into_obj())
    };
    let at = |exts: &LArray<Obj>| -> Option<Obj> {
        let s = exts.get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
    let mut env = final_;
    if let (Some(fs), Some(bs), Some(os), Some(ns)) = (
        at(env.base().private().extensions()),
        at(before.base().private().extensions()),
        at(old_after.base().private().extensions()),
        at(new_after.base().private().extensions()),
    ) && !(os.ptr_eq(&bs) && ns.ptr_eq(&bs))
    {
        let patched = patch(fs, &bs, &os, &ns)?;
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
        let patched = patch(fs, &bs, &os, &ns)?;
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

/// spec 043 FR2: the keys of the declaration-keyed map extension at `idx` that `final_` maps and
/// `before` does not (the declarations the later commands added), from wherever the environments
/// keep that state (the checked environment, the private base one).
pub(crate) fn later_keys(
    final_: &LeanEnvironment,
    before: &LeanEnvironment,
    idx: usize,
) -> Vec<Name> {
    let at = |exts: &LArray<Obj>| -> Option<Obj> {
        let s = exts.get(idx)?.clone();
        Some(crate::env::lazy_import::force(idx, s))
    };
    let keys = |fs: Obj, bs: Obj| -> Vec<Name> {
        let fs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&fs);
        let bs = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&bs);
        let bmap = TreeMap::<Name, Obj>::cast_ref(bs.state());
        TreeMap::<Name, Obj>::cast_ref(fs.state()).foldl(Vec::new(), |mut v, k, _| {
            if !bmap.contains(quick_cmp, k) {
                v.push(k.clone());
            }
            v
        })
    };
    let mut out = Vec::new();
    if let (Some(fk), Some(bk)) = (final_.checked().try_get(), before.checked().try_get())
        && let (Some(fs), Some(bs)) = (at(fk.extensions()), at(bk.extensions()))
    {
        out.extend(keys(fs, bs));
    }
    if let (Some(fs), Some(bs)) = (
        at(final_.base().private().extensions()),
        at(before.base().private().extensions()),
    ) {
        out.extend(keys(fs, bs));
    }
    out
}

/// spec 043 FR3: the names of the constants the module itself added to `env`, by their text:
/// the private base environment's, the asynchronous ones' and the checked environment's local
/// constants (those an asynchronous theorem's task added, its auxiliary lemmas, are in the last
/// two only).
pub(crate) fn local_constant_names(
    env: &LeanEnvironment,
) -> std::collections::BTreeMap<String, Name> {
    let mut out = std::collections::BTreeMap::new();
    let mut add = |n: &Name| {
        let k = slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
            .as_str()
            .to_string();
        out.entry(k).or_insert_with(|| n.clone());
    };
    let map2 =
        PersistentHashMap::<Name, ConstantInfo>::cast_ref(env.base().private().constants().map2());
    map2.foldl((), |(), k, _| add(k));
    for c in async_consts(env).rev_list().iter() {
        add(c.const_info().name());
    }
    if let Some(k) = env.checked().try_get() {
        let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(k.constants().map2());
        map2.foldl((), |(), n, _| add(n));
    }
    out
}
