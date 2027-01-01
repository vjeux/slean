//! Keyed recording for ports on the safe API (SAFETY.md tier 3): the reads and
//! writes a ported extension accessor records key by key, over lean-types handles: names by the
//! database's fingerprints, entries by what they are made of (`lean_obj::graph`).
//!
//! A ported lookup of a local declaration calls [`read`] with the extension and the name, then
//! reads the extension's state under [`crate::unrecorded`], so that the whole-extension read
//! underneath is not recorded; a ported write calls [`write`] and adds the entry unrecorded too.

use crate::Fp;
use lean_types::init::prelude::{Name, NameApi as _};
use slean_base::regions::Kept;

/// The database's fingerprint of a `Name` ([`crate::name_parts_fp`]), memoized per thread (a name never changes; with
/// `SLEAN_DEBUG=record-names` each name is hashed again, so that its text is registered).
pub fn name_fp(n: &Name) -> Fp {
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static MEMO: std::cell::RefCell<slean_base::hash::table::FxHashMap<Name, Fp>> =
            std::cell::RefCell::new(slean_base::hash::table::FxHashMap::default());
    }
    if crate::hints_enabled() {
        return name_fp_uncached(n);
    }
    MEMO.with_fresh(|memo| {
        if let Some(fp) = memo.borrow().get(n) {
            return *fp;
        }
        let fp = name_fp_uncached(n);
        let mut memo = memo.borrow_mut();
        // Bounded: the names of one file's declarations and their dependencies.
        if memo.len() > 1 << 16 {
            memo.clear();
        }
        memo.insert(n.clone(), fp);
        fp
    })
}

fn name_fp_uncached(n: &Name) -> Fp {
    lean_types::names::parts(n, |parts| {
        let fp = crate::name_parts_fp(parts);
        match lean_types::names::has_its_hash(n, parts) {
            true => fp,
            false => crate::name_fp_holding(fp, n.hash()),
        }
    })
}

/// The recording key of an extension: the fingerprint of its `EnvExtension`'s name, as the
/// environment's state accessors key their whole-extension reads and writes ([`name_fp`]'s memo:
/// hashing its parts with blake3 at every keyed read cost about 1% of a recording run).
pub fn ext_fp(ext_name: &Name) -> Fp {
    name_fp(ext_name)
}

/// [`read`] with the extension's fingerprint computed only while a frame records (spec 031
/// FR8): an extension's fingerprint hashes its name with blake3, too costly for every lookup of a
/// plain run.
pub fn read_lazy(ext: impl FnOnce() -> Fp, key: &Name) {
    if crate::active() {
        read(ext(), key);
    }
}

/// [`write`] with the extension's fingerprint computed only while recording is on (spec 031 FR94).
pub fn write_lazy(ext: impl FnOnce() -> Fp, key: &Name, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        write(ext(), key, entry);
    }
}

/// A read of extension `ext` at the declaration `key` only.
pub fn read(ext: Fp, key: &Name) {
    if crate::active() {
        crate::record_ext_key(ext, name_fp(key));
    }
}

/// [`read`] in the state that the branch has that asks ([`crate::Read::OwnExtKey`]).
pub fn read_own(ext: Fp, key: &Name) {
    if crate::active() {
        crate::record_own_ext_key(ext, name_fp(key));
    }
}

thread_local! {
    /// The walk of this thread's entry and state digests (closures and thunks by contents, XXH3:
    /// the options every digest here takes), reused so that a digest allocates nothing once its
    /// tables have room.
    static WALK: std::cell::RefCell<Option<lean_obj::graph::Walk>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` with this thread's walk, reset to `budget`; a digest run by a digest (the
/// code of a thunk that's asked for, writing an entry) gets a walk of its own.
fn with_walk<R>(budget: usize, f: impl FnOnce(&mut lean_obj::graph::Walk) -> R) -> R {
    let fresh = || {
        lean_obj::graph::Walk::new(budget)
            .in_memory()
            .closures()
            .thunks()
    };
    WALK.with(|w| match w.try_borrow_mut() {
        Ok(mut slot) => {
            let walk = slot.get_or_insert_with(fresh);
            walk.reset(budget);
            let r = f(walk);
            walk.is_over();
            r
        }
        Err(_) => f(&mut fresh()),
    })
}

/// An entry's digest, by what it is made of: what an added entry versions its extension by
/// (`None` past [`ENTRY_BUDGET`] or for an object with an identity only).
pub fn entry_digest(entry: &lean_obj::Obj) -> Option<Fp> {
    with_walk(ENTRY_BUDGET, |w| w.fingerprint(entry))
}

/// A write of extension `ext` at `key` with `entry`, versioned by the entry's structural
/// fingerprint ([`entry_digest`]); an entry too large to fingerprint writes the whole extension.
pub fn write(ext: Fp, key: &Name, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        match entry_digest(entry) {
            Some(v) => crate::write_ext_key(ext, name_fp(key), v),
            None => crate::write_ext(ext),
        }
    }
}

/// The node budget of an entry's fingerprint.
const ENTRY_BUDGET: usize = 50_000;

/// The node budget of a state diff.
const STATE_BUDGET: usize = 100_000;

/// spec 031 FR99: the key of an extension keyed by objects other than declaration names
/// (`auxLemmasExt`'s `AuxLemmaKey`): its structural fingerprint (an entry's, [`write_entry`]),
/// `None` when it is too large to fingerprint.
pub fn obj_key_fp(key: &lean_obj::Obj) -> Option<Fp> {
    entry_digest(key)
}

/// A read of extension `ext` at the object key `key` only ([`obj_key_fp`]): `false`, with nothing
/// recorded, when the key is too large to fingerprint, for the caller to read the whole state.
pub fn read_obj(ext: Fp, key: &lean_obj::Obj) -> bool {
    if !crate::active() {
        return true;
    }
    match obj_key_fp(key) {
        Some(k) => {
            crate::record_ext_key(ext, k);
            true
        }
        None => false,
    }
}

/// An entry added to persistent extension `ext` (the safe API's [`crate::write_ext_entry`]): the
/// extension's version moves by the entry's structural fingerprint; an entry too large to
/// fingerprint writes the whole extension.
pub fn write_entry(ext: Fp, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        crate::write_ext_entry(ext, entry_digest(entry));
    }
}

/// An extension's state in an environment, by its index among the environment's extension
/// states (`None` out of range): what the end-of-command no-op check compares.
pub type StateFn = fn(env: &lean_obj::Obj, idx: usize) -> Option<lean_obj::Obj>;

static STATE_FN: slean_base::sync::OnceLock<StateFn> = slean_base::sync::OnceLock::new();

/// Registers the [`StateFn`] of [`write_state`] (once; later calls are ignored), and with it the
/// end-of-command check of the states it keeps ([`drop_noop_states`]), so that binaries without
/// typed writers do not link that check.
pub fn set_state_fn(f: StateFn) {
    let _ = STATE_FN.set(f);
    crate::set_typed_noop_check(drop_noop_states);
}

thread_local! {
    /// The states before the current command frame's first typed write of each extension, on
    /// the thread that runs the command: (frame depth, extension, state index, state). Such a state can be one of an environment that the
    /// command imports and frees again (spec 003 FR17).
    static STATES_BEFORE: std::cell::RefCell<Vec<(usize, Fp, usize, Kept<lean_obj::Obj>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

slean_base::noted! {
    pub(crate) fn note { states: stack(STATES_BEFORE) }
}

/// A write of extension `ext`'s state, with its index among the environment's extension states
/// and its state before the write: at the end of the frame's command a state structurally equal
/// to the one before the command's first write makes the command's writes of it a net no-op (a
/// scope pushed and popped), so that its version stays.
/// Only the command's own thread keeps states; a write elsewhere is a plain write.
pub fn write_state(ext: Fp, idx: usize, before: lean_obj::Obj) {
    if crate::recording_enabled()
        && STATE_FN.get().is_some()
        && crate::frame_is_local()
        && !crate::frame_wrote(ext)
    {
        let depth = crate::frame_depth();
        STATES_BEFORE.with(|s| s.borrow_mut().push((depth, ext, idx, Kept::new(before))));
    }
    crate::write_ext(ext);
}

/// Whether `state` is a thunk that has its value.
fn is_asked(state: &lean_obj::Obj) -> bool {
    matches!(
        lean_obj::graph::node(state),
        lean_obj::graph::Node::Thunk(Some(_))
    )
}

/// The net no-op check of the states kept for the frame at `depth` that just finished:
/// each kept state is compared with the extension's state in `env`, the command's final
/// environment (`lean_obj::graph`'s diff). Unchanged drops the write, a fingerprinted change counts
/// like an added entry. Returns the number of net no-ops.
/// Without `rec`, where nobody reads what this would say of it, the states are only let go.
pub fn drop_noop_states(
    rec: Option<&mut crate::Recording>,
    depth: usize,
    env: &lean_obj::Obj,
) -> usize {
    let kept: Vec<(usize, Fp, usize, Kept<lean_obj::Obj>)> = STATES_BEFORE.with(|s| {
        let mut s = s.borrow_mut();
        let (mine, rest): (Vec<_>, Vec<_>) = s.drain(..).partition(|e| e.0 >= depth);
        *s = rest;
        mine
    });
    let (Some(rec), Some(state_at)) = (rec, STATE_FN.get()) else {
        return 0;
    };
    let mut noop = Vec::new();
    for (_, ext, idx, mut before) in kept {
        let after = state_at(env, idx);
        // Where the state before is a thunk that has been asked, so is the one after, as a walk does it: that runs the program's code, for
        // which no free may have to wait.
        let was_asked = slean_base::regions::reading(|| before.get().is_some_and(is_asked));
        if let Some(after) = after.as_ref().filter(|_| was_asked)
            && lean_obj::graph::thunk_closure_shared(after).is_some()
        {
            <lean_obj::LThunk<lean_obj::Obj> as lean_obj::Value>::cast_ref(after).get();
        }
        // (one of an environment that's freed since can't be compared any more: its write stays. A free on another thread waits.)
        let diff = slean_base::regions::reading(|| {
            let (after, before) = (after?, before.get()?);
            with_walk(STATE_BUDGET, |w| w.diff(&after, before))
        });
        match diff {
            Some(None) => noop.push(ext),
            Some(Some(d)) => {
                rec.opaque.retain(|e| *e != ext);
                rec.entries.push((ext, d));
            }
            None => {}
        }
    }
    rec.writes
        .retain(|w| !matches!(w, crate::Read::Ext { ext } if noop.contains(ext)));
    noop.len()
}
