//! Lazy imported states (spec 017 FR23; Lean's `#17152` without its change of the extensions'
//! types): `finalizePersistentExtensions` gives an extension whose `addImportedFn` is pure by
//! construction (made by `registerSimplePersistentEnvExtension` or
//! `registerSimpleScopedEnvExtension`, the extensions `crate::parallel_import` runs on workers) a
//! thunk in place of its imported state, and the state is computed when a read or a write of the
//! extension first needs it, so a module pays only for the extensions it uses (on `import Lean`
//! the specialization cache alone is a third of them). On unless `SLEAN_LAZY_IMPORT=0`.
//!
//! The thunk sits in the extension's slot of the environment's extension states, where the
//! sequential loop puts `{ importedEntries, state := ← addImportedFn importedEntries }`, and only
//! there: an extension index is marked ([`may_be_lazy`]) before its first thunk is stored, and
//! only the slots of marked extensions are forced, so a state that happens to be a thunk is never
//! mistaken for one. Every path that reads or writes an extension's state forces it first
//! ([`force`]: `getStateUnsafe`, `getStateImpl`, `modifyStateCore`, `modifyStateImpl`,
//! `getModuleEntries`, slean-record's state reads), so what Lean code sees is the state the loop
//! computes: the same function on the same entries (neither constructor's `addImportedFn` reads
//! the `ImportM` context, so the thunk gets none, as the parallel workers do).
//!
//! The thunk's closure is a Rust function over the extension's `addImportedFn` and imported
//! entries, so any forcing computes the same state, the runtime's included (`lean_thunk_get`: the
//! first forcer runs the closure, concurrent forcers wait for its value). It restores the
//! thread's heartbeat count after the computation: the reference computes the state at import,
//! outside every command, so a command that forces it must not be charged for it
//! (`maxHeartbeats`). An import image cannot hold a Rust function, so saving one forces the
//! thunks it reaches (slean-olean-abi's `LiveGraph`); `.olean` writing does not force a state the
//! module never touched (`computeExtEntries`, [`unmodified_export_state`]).
//!
//! `SLEAN_LAZY_IMPORT=check` also computes each such state in the loop, forces the thunk at once
//! and reports any structural difference on stderr. The check modes that compare ports with their
//! compiled originals (`SLEAN_RUST_CHECK`, `SLEAN_BUILTIN_CHECK`) turn it off: an original reads
//! the slot without forcing it.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::{PersistentEnvExtensionState, PersistentEnvExtensionStateApi};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// What `SLEAN_LAZY_IMPORT` asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Off,
    On,
    Check,
}

/// The mode, read once: on unless `SLEAN_LAZY_IMPORT=0` or a check mode compares ports with their
/// originals.
pub fn mode() -> Mode {
    static M: OnceLock<Mode> = OnceLock::new();
    *M.get_or_init(|| {
        if std::env::var_os("SLEAN_RUST_CHECK").is_some() || lean_obj::builtin::checking() {
            return Mode::Off;
        }
        match std::env::var("SLEAN_LAZY_IMPORT").as_deref() {
            Ok("0") => Mode::Off,
            Ok("check") => Mode::Check,
            _ => Mode::On,
        }
    })
}

/// Extension indices that may hold a lazy state, one bit each (extensions past the last word are
/// never made lazy).
const WORDS: usize = 64;
static LAZY: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

/// Extension indices whose `exportEntriesFn` reads only the state's local entries (both
/// constructors' default: the entries added since the import), one bit each.
static EXPORT_LOCAL: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

fn bit(bits: &[AtomicU64; WORDS], idx: usize) -> bool {
    idx < WORDS * 64 && bits[idx / 64].load(Ordering::Relaxed) & (1 << (idx % 64)) != 0
}

fn set_bit(bits: &[AtomicU64; WORDS], idx: usize) -> bool {
    if idx >= WORDS * 64 {
        return false;
    }
    bits[idx / 64].fetch_or(1 << (idx % 64), Ordering::Relaxed);
    true
}

/// Whether the extension with index `idx` may hold a lazy state in some environment.
#[inline]
pub fn may_be_lazy(idx: usize) -> bool {
    bit(&LAZY, idx)
}

/// Records that the extension with index `idx` is pure by construction (called by the registration
/// ports of `registerSimplePersistentEnvExtension` and `registerSimpleScopedEnvExtension`): its
/// slot may hold a lazy state, in this process or in an import image saved by another one (whose
/// thunks it holds, computed when it was saved), so it is forced wherever it is a thunk, whatever
/// the mode.
pub fn note_pure(idx: Option<u64>) {
    if let Some(i) = idx {
        set_bit(&LAZY, i as usize);
    }
}

/// Records that the exported entries of the extension with index `idx` depend only on its local
/// entries (called by the registration ports of the pure constructors when that holds:
/// `registerSimpleScopedEnvExtension` always, `registerSimplePersistentEnvExtension` without
/// `exportEntriesFnEx?`).
pub fn note_export_local(idx: Option<u64>) {
    if let Some(i) = idx {
        set_bit(&EXPORT_LOCAL, i as usize);
    }
}

/// The kind tag of a runtime thunk object (`LeanThunk`).
const THUNK_TAG: u8 = 251;

lean_obj::import! {
    /// `Thunk.mk fn` (the boxed form: the erased type first).
    fn thunk_mk_boxed(alpha: Obj, f: Obj) -> Obj = "l_Thunk_mk___boxed";
    /// `Thunk.get t` (the boxed form, `t` owned): the runtime's forcing.
    fn thunk_get_boxed(alpha: Obj, t: Obj) -> Obj = "l_Thunk_get___boxed";
}

/// Whether `s`, the state at index `idx` of an environment's extension states, is a lazy state
/// (its thunk, computed or not): [`force`] gives its value.
#[inline]
pub fn is_lazy(idx: usize, s: &Obj) -> bool {
    may_be_lazy(idx) && s.tag() == Some(THUNK_TAG)
}

/// `s`, the state at index `idx` of an environment's extension states, with a lazy state forced:
/// the state the sequential loop computes.
#[inline]
pub fn force(idx: usize, s: Obj) -> Obj {
    if is_lazy(idx, &s) {
        thunk_get_boxed(Obj::boxed(0), s)
    } else {
        s
    }
}

/// Whether `s` (at index `idx`) is a lazy state no read or write has needed yet: its thunk's value
/// not computed. A thunk being computed by another thread counts as computed.
pub fn unforced(idx: usize, s: &Obj) -> bool {
    is_lazy(idx, s) && matches!(lean_obj::graph::node(s), lean_obj::graph::Node::Thunk(None))
}

/// The state the loop sets for an extension: `addImportedFn entries` (an `ImportM` action, given
/// no context: neither pure constructor's reads it) with its imported entries, the heartbeats it
/// allocates not charged to this thread.
fn compute(add_imported_fn: &Obj, entries: &Obj) -> Obj {
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let r = decode_est_out(Closure::cast_ref(add_imported_fn).apply3(
        entries.clone(),
        Obj::boxed(0),
        Obj::boxed(0),
    ));
    let _ = lean_calls::init::system::io::set_num_heartbeats(hb);
    match r {
        Ok(state) => PersistentEnvExtensionState::<Obj, Obj>::mk(
            LArray::<LArray<Obj>>::cast_ref(entries).clone(),
            state,
        )
        .into_obj(),
        // Neither constructor's `addImportedFn` throws (`pure`, and `mkInitial`/`ofOLeanEntry`
        // that return their argument).
        Err(_) => panic!("slean: a pure extension's addImportedFn failed"),
    }
}

/// The lazy state of the extension with index `idx` (pure by construction): a thunk computing
/// [`compute`] on `entries`; `None` when `idx` is past the extensions that can be lazy.
pub fn lazy_state(idx: usize, add_imported_fn: Obj, entries: Obj) -> Option<Obj> {
    if !may_be_lazy(idx) {
        return None;
    }
    let f = Closure::from_fn_with(vec![add_imported_fn, entries], 1, |caps, _unit| {
        compute(&caps[0], &caps[1])
    });
    Some(thunk_mk_boxed(Obj::boxed(0), f.into_obj()))
}

/// `SLEAN_LAZY_IMPORT=check`: `lazy` forced at once, compared with `eager` (the loop's state for
/// the same extension); any difference is reported on stderr.
pub fn check(name: &str, idx: usize, lazy: &Obj, eager: &Obj) {
    let forced = force(idx, lazy.clone());
    if let Some(d) = crate::parallel_import::graph_diff(&forced, eager) {
        eprintln!("slean: SLEAN_LAZY_IMPORT=check: {name}: the lazy state differs ({d})");
    }
}

/// The state `computeExtEntries` gives the `exportEntriesFn` of the extension with index `idx`
/// whose slot holds `s`, in place of forcing it, when that gives the same entries: a lazy state no
/// read or write needed (so its local entries are still none, as at the import) of an extension
/// whose exported entries depend only on its local entries. It is the extension's initial state
/// (`mkInitial`, which has no local entries either), so the imported state is never computed for
/// it. `None` otherwise (the caller reads the state as usual).
pub fn unmodified_export_state(idx: usize, s: &Obj, mk_initial: &Obj) -> Option<Result<Obj, Obj>> {
    if !(bit(&EXPORT_LOCAL, idx) && unforced(idx, s)) {
        return None;
    }
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let r = decode_est_out(Closure::cast_ref(mk_initial).apply1(Obj::boxed(0)));
    let _ = lean_calls::init::system::io::set_num_heartbeats(hb);
    Some(r.map(|init| {
        PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&init)
            .state()
            .clone()
    }))
}
