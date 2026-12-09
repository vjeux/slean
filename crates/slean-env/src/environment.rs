//! Lean/Environment.lean on the safe API: the declarations slean extends with recording for
//! incremental elaboration (INCREMENTAL.md 11, spec 030). Extension state reads and writes, local
//! constant lookups and constant additions record, then run Lean's compiled original (export!'s
//! typed `originals`), so their results are the original's exactly. Every other declaration of the
//! module is Lean's compiled code, whose calls to these declarations bind to the ports (spec 002
//! DEC-8, FR9).

use crate::exports::lean_environment::originals as orig;
use lean_containers::HashMapExt;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::declaration::{ConstantInfo, ConstantVal};
use lean_types::lean::environment::{
    AsyncConstantInfo, AsyncMode, AsyncModeView, EnvExtension, KernelEnvironment, LeanEnvironment,
    PersistentEnvExtension, WriteLog,
};
use lean_types::prelude::*;
use slean_record::{ConstPart, Fp, keyed};
use std::cell::Cell;

type LOption<T> = lean_types::Option<T>;

/// The recording key of an extension: its name's fingerprint.
fn ext_key<T: Value>(ext: &EnvExtension<T>) -> Fp {
    keyed::ext_fp(ext.name())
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
    base_get(env).constants().map1().contains(n)
}

/// Records a read of the constant `n`'s `part` when the file may have added it.
fn record_local(env: &LeanEnvironment, n: &Name, part: ConstPart) {
    if slean_record::active() && !imported(env, n) {
        slean_record::record_local(keyed::name_fp(n), part);
    }
}

// ----- Extension states -----

/// Where an extension keeps its state in an environment, as the index slean-record gets back in
/// [`state_at`]: `env.base.private.extensions` for the `local` mode and `mainOnly` outside
/// asynchronous contexts, `env.checked.get.extensions` (flagged [`CHECKED`]) for `sync` and
/// `async`, which write through `modifyCheckedAsync`.
const CHECKED: usize = 1 << 40;

/// An extension's state in an environment (see [`CHECKED`]); `None` out of range.
fn state_at(env: &Obj, idx: usize) -> Option<Obj> {
    let env = LeanEnvironment::cast_ref(env);
    let exts = if idx & CHECKED != 0 {
        env.checked().get().extensions()
    } else {
        env.base().private().extensions()
    };
    exts.get(idx & !CHECKED).cloned()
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
    if slean_record::active() {
        slean_record::record_ext(ext_key(ext));
    }
    orig::get_state_unsafe(inst, ext, env, async_mode, async_decl, gen_recorded)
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
    orig::modify_state_core(ext, env, f, async_mode, async_decl, bump_gen)
}

/// `PersistentEnvExtension.addEntry`: records the entry, by content, as the extension's write.
pub fn add_entry(
    ext: PersistentEnvExtension<Obj, Obj, Obj>,
    env: LeanEnvironment,
    b: Obj,
    async_mode: &AsyncMode,
    async_decl: Name,
    log: WriteLog,
) -> LeanEnvironment {
    if slean_record::recording_enabled() {
        let fp = ext_key(ext.to_env_extension());
        // Closures by contents: an attribute's entry holds its handler (`macro_rules`, `syntax`).
        let efp = lean_obj::graph::Walk::new(ENTRY_BUDGET)
            .closures()
            .force_thunks()
            .fingerprint(&b);
        slean_record::write_ext_entry(fp, efp);
        if efp.is_some() {
            ENTRY_WRITE.with(|e| e.set(Some(fp)));
        }
    }
    orig::add_entry(ext, env, b, async_mode, async_decl, log)
}

/// The node budget of an entry's fingerprint, slean-record's.
const ENTRY_BUDGET: usize = 50_000;

// ----- Constants -----

/// `Environment.registerConstAdded`: the constant `n` is added now (`slean_record::const_added`).
pub fn register_const_added(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    if slean_record::recording_enabled() {
        slean_record::const_added(keyed::name_fp(&n));
    }
    orig::register_const_added(env, n)
}

/// `Environment.find?`: a read of a local constant's body.
pub fn find_q(env: LeanEnvironment, n: Name, skip_realize: bool) -> LOption<ConstantInfo> {
    record_local(&env, &n, ConstPart::Body);
    orig::find_q(env, n, skip_realize)
}

/// `Environment.findAsync?`: a read of a local constant's kind.
pub fn find_async_q(
    env: LeanEnvironment,
    n: Name,
    skip_realize: bool,
) -> LOption<AsyncConstantInfo> {
    record_local(&env, &n, ConstPart::Kind);
    orig::find_async_q(env, n, skip_realize)
}

/// `Environment.findConstVal?`: a read of a local constant's interface.
pub fn find_const_val_q(env: LeanEnvironment, n: Name, skip_realize: bool) -> LOption<ConstantVal> {
    record_local(&env, &n, ConstPart::Interface);
    orig::find_const_val_q(env, n, skip_realize)
}
