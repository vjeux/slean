//! Lazy imported states (spec 017 FR23; Lean's `#17152` without its change of the extensions'
//! types): `finalizePersistentExtensions` gives an extension whose `addImportedFn` is pure by
//! construction (made by `registerSimplePersistentEnvExtension` or
//! `registerSimpleScopedEnvExtension`, the extensions `crate::env::parallel_import` runs on workers) a
//! thunk in place of its imported state, and the state is computed when a read or a write of the
//! extension first needs it, so a module pays only for the extensions it uses (on `import Lean`
//! the specialization cache alone is a third of them). On for the default Lean version.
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
//! `SLEAN_DEBUG=lazy-import-check` also computes each such state in the loop, forces the thunk at once
//! and reports any structural difference on stderr. No compiled original of a ported module runs
//! (the port switch and the check modes, under which one read a slot without forcing it, were
//! deleted with the hybrid build), so nothing else turns it off.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::{PersistentEnvExtensionState, PersistentEnvExtensionStateApi};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// Whether imported states are lazy: off on non-default Lean versions, checked with
/// `SLEAN_DEBUG=lazy-import-check`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Off,
    On,
    Check,
}

/// The mode, read once: on, off on non-default Lean versions (where held compiled originals such
/// as v4.37's `replayKernel` read extension-state slots directly without forcing thunks; spec 017
/// FR23, spec 036 FR4).
pub fn mode() -> Mode {
    static M: OnceLock<Mode> = OnceLock::new();
    *M.get_or_init(|| mode_of(true, slean_base::debug("lazy-import-check")))
}

/// [`mode`] on the default Lean version or not, with `SLEAN_DEBUG=lazy-import-check` or not.
pub fn mode_of(default_version: bool, check: bool) -> Mode {
    if !default_version {
        Mode::Off
    } else if check {
        Mode::Check
    } else {
        Mode::On
    }
}

/// Extension indices that may hold a lazy state, one bit each (extensions past the last word are
/// never made lazy).
const WORDS: usize = 64;
pub static LAZY: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

/// Extension indices whose `exportEntriesFn` reads only the state's local entries (both
/// constructors' default: the entries added since the import), one bit each.
pub static EXPORT_LOCAL: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

pub fn bit(bits: &[AtomicU64; WORDS], idx: usize) -> bool {
    if let Some(marks) = session_marks(bits, idx) {
        return marks
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains(&idx);
    }
    idx < WORDS * 64 && bits[idx / 64].load(Ordering::Relaxed) & (1 << (idx % 64)) != 0
}

pub fn set_bit(bits: &[AtomicU64; WORDS], idx: usize) -> bool {
    if let Some(marks) = session_marks(bits, idx) {
        marks.lock().unwrap_or_else(|e| e.into_inner()).insert(idx);
        return true;
    }
    if idx >= WORDS * 64 {
        return false;
    }
    bits[idx / 64].fetch_or(1 << (idx % 64), Ordering::Relaxed);
    true
}

/// spec 044 FR3: the number of environment extensions when the pristine phase ended
/// ([`keep_pristine`]); `usize::MAX` in a process that runs no sessions.
static PRISTINE_EXTS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(usize::MAX);

/// spec 044 FR3: the end of the pristine phase: the marks of the extensions registered so far
/// are every session's, the later ones each session's own (an extension index past them is the
/// session's own, its registry being a global cell).
pub fn keep_pristine() {
    PRISTINE_EXTS.store(
        crate::env::environment::env_extension_count(),
        Ordering::Relaxed,
    );
}

/// Whether the extension index `idx` is one a session registered: past the pristine phase's, a
/// session being bound.
pub fn session_index(idx: usize) -> bool {
    idx >= PRISTINE_EXTS.load(Ordering::Relaxed) && lean_obj::session::bound()
}

/// The marks a session keeps of the extensions it registered, one set per bitset.
#[derive(Default)]
struct SessionMarks {
    sets: [std::sync::Mutex<std::collections::HashSet<usize>>; 3],
}

static SESSION_MARKS: lean_obj::session::SessionLocal<SessionMarks> =
    lean_obj::session::SessionLocal::new();

/// The bound session's set standing for `bits` at `idx`, when `idx` is one it registered.
fn session_marks(
    bits: &[AtomicU64; WORDS],
    idx: usize,
) -> Option<impl std::ops::Deref<Target = std::sync::Mutex<std::collections::HashSet<usize>>>> {
    if !session_index(idx) {
        return None;
    }
    let i = if std::ptr::eq(bits, &LAZY) {
        0
    } else if std::ptr::eq(bits, &EXPORT_LOCAL) {
        1
    } else {
        2
    };
    struct Set(std::sync::Arc<SessionMarks>, usize);
    impl std::ops::Deref for Set {
        type Target = std::sync::Mutex<std::collections::HashSet<usize>>;
        fn deref(&self) -> &Self::Target {
            &self.0.sets[self.1]
        }
    }
    Some(Set(SESSION_MARKS.get(), i))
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
    participate();
    if let Some(i) = idx {
        set_bit(&LAZY, i as usize);
    }
}

/// Records that the exported entries of the extension with index `idx` depend only on its local
/// entries (called by the registration ports of the pure constructors when that holds:
/// `registerSimpleScopedEnvExtension` always, `registerSimplePersistentEnvExtension` without
/// `exportEntriesFnEx?`).
pub fn note_export_local(idx: Option<u64>) {
    participate();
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

/// A persistent heap-allocated dummy `ImportM.Context` (tag-0 2-field constructor `{ env, opts }`):
/// pure extensions' `addImportedFn`s never read its fields, but compiled Lean (such as v4.37's
/// held `ScopedEnvExtension.addImportedFn`) emits `lean_inc_ref(ctx)` assuming a heap object
/// rather than a scalar `Obj::boxed(0)` (spec 017 FR23, spec 036 FR4).
pub(crate) fn dummy_import_ctx() -> Obj {
    static CTX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        use lean_types::ProdApi as _;
        lean_types::Prod::new(Obj::boxed(0), Obj::boxed(0)).into_obj()
    });
    CTX.get().clone()
}

/// The state the loop sets for an extension: `addImportedFn entries` (an `ImportM` action, given
/// a dummy context: neither pure constructor's reads it) with its imported entries, the heartbeats it
/// allocates not charged to this thread.
fn compute(add_imported_fn: &Obj, entries: &Obj) -> Obj {
    let hb = lean_types::externs::init::system::io::get_num_heartbeats();
    let r = decode_est_out(Closure::cast_ref(add_imported_fn).apply3(
        entries.clone(),
        dummy_import_ctx(),
        Obj::boxed(0),
    ));
    let _ = lean_types::externs::init::system::io::set_num_heartbeats(hb);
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

/// `SLEAN_DEBUG=lazy-import-check`: `lazy` forced at once, compared with `eager` (the loop's state for
/// the same extension); any difference is reported on stderr.
pub fn check(name: &str, idx: usize, lazy: &Obj, eager: &Obj) {
    let forced = force(idx, lazy.clone());
    if let Some(d) = crate::env::parallel_import::graph_diff(&forced, eager) {
        eprintln!("slean: lazy-import-check: {name}: the lazy state differs ({d})");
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
    let hb = lean_types::externs::init::system::io::get_num_heartbeats();
    let r = decode_est_out(Closure::cast_ref(mk_initial).apply1(Obj::boxed(0)));
    let _ = lean_types::externs::init::system::io::set_num_heartbeats(hb);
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
pub static LAZY_SCOPED: [AtomicU64; WORDS] = [const { AtomicU64::new(0) }; WORDS];

/// The names of the pure scoped extensions (unique: registration refuses a name used twice): the
/// writes that see only a descriptor check its name. Not its address: a descriptor an import image
/// holds (the closures of an extension registered by an `[init]` declaration) is another object
/// than the one this process registered.
pub fn lazy_descrs() -> &'static std::sync::Mutex<std::collections::HashSet<String>> {
    static D: OnceLock<std::sync::Mutex<std::collections::HashSet<String>>> = OnceLock::new();
    D.get_or_init(Default::default)
}

fn descr_name(descr: &Obj) -> String {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionDescrApi;
    let d =
        lean_types::lean::scoped_env_extension::ScopedEnvExtensionDescr::<Obj, Obj, Obj>::cast_ref(
            descr,
        );
    crate::env::module_data::name_string(d.name())
}

/// Records that the scoped extension with index `idx` and descriptor `descr` was made by
/// `registerSimpleScopedEnvExtension` (its `ofOLeanEntry` returns its entry, its `mkInitial` the
/// initial state, its `addEntry` and `finalizeImport` are pure).
pub fn note_pure_scoped(idx: Option<u64>, descr: &Obj) {
    participate();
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

/// Whether `s`, a state's `state` of a pure scoped extension, is lazy.
#[inline]
pub fn is_lazy_scoped(s: &Obj) -> bool {
    s.tag() == Some(THUNK_TAG)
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
    let hb = lean_types::externs::init::system::io::get_num_heartbeats();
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
    let _ = lean_types::externs::init::system::io::set_num_heartbeats(hb);
    s
}

/// spec 017 FR23, spec 034 FR6: computes every lazy imported state of `env` that no read has
/// needed yet, as the first read of each would (a thunk keeps its value, and a thread that forces
/// one another thread is computing waits for it), so that the reads after it find them computed:
/// for a process with cores to spare before its next reads, such as the REPL between an import's
/// answer and the session's next request. The states of pure scoped extensions are forced in their
/// stacks. Only the extensions whose index is `part` modulo `parts`: threads given the parts of one
/// environment compute its states in parallel, as the import's workers would (`parallel_import`).
/// Returns how many states it computed.
pub fn force_all(
    env: &lean_types::lean::environment::LeanEnvironment,
    part: usize,
    parts: usize,
) -> usize {
    use lean_types::ListApi as _;
    use lean_types::lean::environment::{
        KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
    };
    use lean_types::lean::scoped_env_extension::{StateApi as _, StateStack, StateStackApi as _};
    let unforced_thunk = |s: &Obj| {
        s.tag() == Some(THUNK_TAG)
            && matches!(lean_obj::graph::node(s), lean_obj::graph::Node::Thunk(None))
    };
    let mut n = 0;
    let mut visit = |exts: &LArray<Obj>| {
        for (idx, s) in exts.iter().enumerate() {
            if idx % parts.max(1) != part {
                continue;
            }
            // A pure scoped extension's imported state is lazy twice: the slot (its persistent
            // state, `addImportedFn`'s stack) and, in that stack, the top state's `state`.
            let s = if is_lazy(idx, s) {
                if unforced(idx, s) {
                    n += 1;
                }
                force(idx, s.clone())
            } else {
                s.clone()
            };
            if scoped_may_be_lazy(idx) && s.tag() != Some(THUNK_TAG) {
                let stack = PersistentEnvExtensionState::<Obj, Obj>::cast_ref(&s).state();
                for st in StateStack::<Obj, Obj, Obj>::cast_ref(stack)
                    .state_stack()
                    .iter()
                {
                    if unforced_thunk(st.state()) {
                        let _ = force_scoped(st.state().clone());
                        n += 1;
                    }
                }
            }
        }
    };
    visit(env.base().private().extensions());
    visit(env.checked().get().extensions());
    n
}

// ----- spec 011 FR19: this registry in an import image's initializers' state -----
//
// The registration ports of the pure constructors write the bitsets and names above when an
// `[init]` declaration registers an extension. A hit that restores the image's initializers' state
// instead of running those declarations (slean-image) puts them back through lean-obj's
// `init_snapshot` participant, which a miss's recording saved: without them, a restored
// extension's lazy state was never forced (its first read failed on a thunk).

/// This registry's participant's name, stable across processes.
const PARTICIPANT: &str = "slean-env.lazy-import";

/// Registers this registry with the initializers' state (once; from every `note_*`, which the
/// builtin registrations reach at startup, before any recording ends or restore runs).
fn participate() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        lean_obj::init_snapshot::participate(lean_obj::init_snapshot::Participant {
            name: PARTICIPANT,
            save: save_state,
            restore: restore_state,
        })
    });
}

/// The three bitsets' words (`LAZY`, `EXPORT_LOCAL`, `LAZY_SCOPED`, little-endian), then the pure
/// scoped extensions' names, sorted (a count, then each name's length and bytes).
pub fn save_state() -> Vec<u8> {
    let mut out = Vec::with_capacity(3 * WORDS * 8 + 256);
    for bits in [&LAZY, &EXPORT_LOCAL, &LAZY_SCOPED] {
        for w in bits {
            out.extend_from_slice(&w.load(Ordering::Relaxed).to_le_bytes());
        }
    }
    let mut names: Vec<String> = lazy_descrs()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .cloned()
        .collect();
    names.sort();
    put_u32(&mut out, names.len());
    for n in &names {
        put_u32(&mut out, n.len());
        out.extend_from_slice(n.as_bytes());
    }
    out
}

/// [`save_state`]'s bytes put back, added to what this process's builtin registrations set; false
/// (nothing changed) for bytes it did not write.
pub fn restore_state(b: &[u8]) -> bool {
    let Some((bits, mut rest)) = b.split_at_checked(3 * WORDS * 8) else {
        return false;
    };
    let Some(count) = take_u32(&mut rest) else {
        return false;
    };
    let mut names = Vec::new();
    for _ in 0..count {
        let Some(len) = take_u32(&mut rest) else {
            return false;
        };
        let Some((name, r)) = rest.split_at_checked(len) else {
            return false;
        };
        let Ok(name) = std::str::from_utf8(name) else {
            return false;
        };
        names.push(name.to_owned());
        rest = r;
    }
    if !rest.is_empty() {
        return false;
    }
    for (i, chunk) in bits.chunks_exact(8).enumerate() {
        let mut w = [0u8; 8];
        w.copy_from_slice(chunk);
        let set = [&LAZY, &EXPORT_LOCAL, &LAZY_SCOPED][i / WORDS];
        set[i % WORDS].fetch_or(u64::from_le_bytes(w), Ordering::Relaxed);
    }
    lazy_descrs()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .extend(names);
    true
}

/// `n` as 4 little-endian bytes (a length or count; a registry never holds 2^32 of anything).
pub(crate) fn put_u32(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes());
}

/// The next 4 little-endian bytes of `b` as a length or count, `b` advanced past them.
pub(crate) fn take_u32(b: &mut &[u8]) -> Option<usize> {
    let (n, rest) = b.split_at_checked(4)?;
    *b = rest;
    let mut w = [0u8; 4];
    w.copy_from_slice(n);
    Some(u32::from_le_bytes(w) as usize)
}
