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
//! compiled originals (`SLEAN_RUST_CHECK`, `SLEAN_BUILTIN_CHECK`) turn it off, and so does a port
//! switched off by `SLEAN_RUST`: an original reads the slot without forcing it.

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

/// The mode, read once: on unless `SLEAN_LAZY_IMPORT=0`, a check mode compares ports with their
/// originals, or `SLEAN_RUST` switches a port off.
pub fn mode() -> Mode {
    static M: OnceLock<Mode> = OnceLock::new();
    *M.get_or_init(|| {
        mode_of(
            std::env::var_os("SLEAN_RUST_CHECK").is_some() || lean_obj::builtin::checking(),
            slean_leanobj::port::all_enabled(),
            std::env::var("SLEAN_LAZY_IMPORT").ok().as_deref(),
        )
    })
}

/// [`mode`] from its inputs: off whenever a compiled original may read an extension's slot
/// without forcing it, which a check mode does (it runs the originals) and so does a port
/// switched off (`SLEAN_RUST=all,-Lean.Environment` runs `getModuleEntries`' original, and any
/// module's original may hold a compiled copy of a state read); else as `SLEAN_LAZY_IMPORT` says.
fn mode_of(checking: bool, all_ports: bool, lazy_import: Option<&str>) -> Mode {
    if checking || !all_ports {
        return Mode::Off;
    }
    match lazy_import {
        Some("0") => Mode::Off,
        Some("check") => Mode::Check,
        _ => Mode::On,
    }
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

// ----- Scoped extensions: the top state's `state` computed on first use -----
//
// A scope operation (`section`, `namespace`, `open`, `set_option ... in`) reads or writes every
// scoped extension's state stack, which would force a lazy imported state whole. For an extension
// made by `registerSimpleScopedEnvExtension`, its `addImportedFn` (ScopedEnvExtension.lean) instead
// collects the scoped entries at once (a pass over the entries) and leaves the stack's one state's
// `state` (the descriptor's `σ`, built by `addEntry` from every global entry, the costly part) a
// thunk: scope operations copy, push and pop states without reading it. Only the ports of
// ScopedEnvExtension.lean read a state's `state` (`getState`, `addEntryFn`, `addLocalEntry`,
// `activateScoped`, `modifyState`; nothing else in Lean reads it), and each forces it first.

/// Extension indices of the pure scoped extensions, whose top state's `state` may be a thunk.
static LAZY_SCOPED: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

/// The names of the pure scoped extensions (unique: registration refuses a name used twice): the
/// writes that see only a descriptor check its name. Not its address: a descriptor an import image
/// holds (the closures of an extension registered by an `[init]` declaration) is another object
/// than the one this process registered.
fn lazy_descrs() -> &'static std::sync::Mutex<std::collections::HashSet<String>> {
    static D: OnceLock<std::sync::Mutex<std::collections::HashSet<String>>> = OnceLock::new();
    D.get_or_init(Default::default)
}

fn descr_name(descr: &Obj) -> String {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionDescrApi;
    let d =
        lean_types::lean::scoped_env_extension::ScopedEnvExtensionDescr::<Obj, Obj, Obj>::cast_ref(
            descr,
        );
    crate::module_data::name_string(d.name())
}

/// Records that the scoped extension with index `idx` and descriptor `descr` was made by
/// `registerSimpleScopedEnvExtension` (its `ofOLeanEntry` returns its entry, its `mkInitial` the
/// initial state, its `addEntry` and `finalizeImport` are pure).
pub fn note_pure_scoped(idx: Option<u64>, descr: &Obj) {
    if let Some(i) = idx {
        set_bit(&LAZY_SCOPED, i as usize);
    }
    lazy_descrs().lock().unwrap().insert(descr_name(descr));
}

/// Whether the scoped extension with index `idx` may hold a lazy `state`.
#[inline]
pub fn scoped_may_be_lazy(idx: usize) -> bool {
    bit(&LAZY_SCOPED, idx)
}

/// Whether `descr` is a pure scoped extension's descriptor.
pub fn descr_is_pure(descr: &Obj) -> bool {
    lazy_descrs().lock().unwrap().contains(&descr_name(descr))
}

/// `σ`, a state's `state` of a pure scoped extension, with a lazy one forced.
#[inline]
pub fn force_scoped(s: Obj) -> Obj {
    if s.tag() == Some(THUNK_TAG) {
        thunk_get_boxed(Obj::boxed(0), s)
    } else {
        s
    }
}

/// `σ`, a state's `state` of the extension with descriptor `descr`, forced when it is lazy (the
/// writes, which see only the descriptor).
pub fn force_scoped_of(descr: &Obj, s: Obj) -> Obj {
    if s.tag() == Some(THUNK_TAG) && descr_is_pure(descr) {
        thunk_get_boxed(Obj::boxed(0), s)
    } else {
        s
    }
}

/// The imported `state` of a pure scoped extension: a thunk computing `finalizeImport` of
/// `mkInitial`'s state with every global entry of `entries` added by `addEntry`, as
/// ScopedEnvExtension.addImportedFn does (`ofOLeanEntry` returns its entry), the heartbeats it
/// allocates not charged to the thread that forces it.
pub fn lazy_scoped_state(
    mk_initial: Obj,
    add_entry: Obj,
    finalize_import: Obj,
    entries: Obj,
) -> Obj {
    let f = Closure::from_fn_with(
        vec![mk_initial, add_entry, finalize_import, entries],
        1,
        |caps, _unit| scoped_state(&caps[0], &caps[1], &caps[2], &caps[3]),
    );
    thunk_mk_boxed(Obj::boxed(0), f.into_obj())
}

fn scoped_state(mk_initial: &Obj, add_entry: &Obj, finalize_import: &Obj, entries: &Obj) -> Obj {
    use lean_types::lean::scoped_env_extension::{Entry, EntryView};
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let mut s = match decode_est_out(Closure::cast_ref(mk_initial).apply1(Obj::boxed(0))) {
        Ok(s) => s,
        // the pure constructor's `mkInitial` returns its initial state
        Err(_) => panic!("slean: a pure scoped extension's mkInitial failed"),
    };
    let add = Closure::cast_ref(add_entry);
    for a in LArray::<LArray<Entry<Obj>>>::cast_ref(entries).iter() {
        for e in a.iter() {
            if let EntryView::Global { a0 } = e.view() {
                s = add.apply2(s, a0.clone());
            }
        }
    }
    let s = Closure::cast_ref(finalize_import).apply1(s);
    let _ = lean_calls::init::system::io::set_num_heartbeats(hb);
    s
}

#[cfg(test)]
mod tests {
    use super::{Mode, mode_of};

    /// spec 017 FR23: the lazy imported states are off whenever an original may read a slot: a
    /// check mode, or a port switched off (`SLEAN_RUST=all,-Lean.Environment` crashed on a
    /// `simp` file when `getModuleEntries`' original read a thunk as the extension's state).
    #[test]
    fn lazy_import_is_off_when_a_port_is_switched_off() {
        assert_eq!(mode_of(false, true, None), Mode::On);
        assert_eq!(mode_of(false, true, Some("check")), Mode::Check);
        assert_eq!(mode_of(false, true, Some("0")), Mode::Off);
        assert_eq!(mode_of(true, true, None), Mode::Off);
        assert_eq!(mode_of(false, false, None), Mode::Off);
        assert_eq!(mode_of(false, false, Some("check")), Mode::Off);
    }
}
