//! Keyed recording for ports on the safe API (SAFETY.md tier 3): the reads and
//! writes a ported extension accessor records key by key, over lean-types handles, with the same
//! fingerprints as the raw recording (slean-leanobj's `fingerprint::name_fp` for names, `entry_fp`
//! for entries, through `lean_obj::graph`).
//!
//! A ported lookup of a local declaration calls [`read`] with the extension and the name, then
//! reads the extension's state under [`crate::unrecorded`], so that the whole-extension read
//! underneath is not recorded; a ported write calls [`write`] and adds the entry unrecorded too.

use crate::{Fp, NamePart};
use lean_types::init::prelude::{Name, NameView};

/// The database's fingerprint of a `Name` ([`crate::name_parts_fp`]), memoized per thread by the
/// name's cached hash and its structure (a name never changes; with `SLEAN_DEBUG=record-names` each
/// name is hashed again, so that its text is registered).
pub fn name_fp(n: &Name) -> Fp {
    use lean_obj::Value;
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static MEMO: std::cell::RefCell<rustc_hash::FxHashMap<u64, Vec<(Name, Fp)>>> =
            std::cell::RefCell::new(rustc_hash::FxHashMap::default());
    }
    if crate::hints_enabled() {
        return name_fp_uncached(n);
    }
    // `Name.hash`: the hash a name's constructor caches, 1723 for `anonymous`.
    let h = n.as_obj().ctor().map_or(1723, |c| c.u64(0));
    MEMO.with_fresh(|memo| {
        if let Some(bucket) = memo.borrow().get(&h)
            && let Some((_, fp)) = bucket.iter().find(|(m, _)| same_name(m, n))
        {
            return *fp;
        }
        let fp = name_fp_uncached(n);
        let mut memo = memo.borrow_mut();
        // Bounded: the names of one file's declarations and their dependencies.
        if memo.len() > 1 << 16 {
            memo.clear();
        }
        memo.entry(h).or_default().push((n.clone(), fp));
        fp
    })
}

fn name_fp_uncached(n: &Name) -> Fp {
    let mut parts = Vec::new();
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                parts.push(NamePart::Str(str.as_bytes()));
                cur = pre;
            }
            NameView::Num { pre, i } => {
                // `lean_uint64_of_nat`: the low 64 bits.
                let v = i
                    .to_u64()
                    .or_else(|| i.limbs().and_then(|l| l.first().copied()))
                    .unwrap_or(0);
                parts.push(NamePart::Num(v));
                cur = pre;
            }
        }
    }
    parts.reverse();
    crate::name_parts_fp(&parts)
}

/// The recording key of an extension: the fingerprint of its `EnvExtension`'s name, as the
/// environment's state accessors key their whole-extension reads and writes ([`name_fp`]'s memo:
/// hashing its parts with blake3 at every keyed read cost about 1% of a recording run).
pub fn ext_fp(ext_name: &Name) -> Fp {
    name_fp(ext_name)
}

/// Whether two names are equal: the same object, else the same parts.
fn same_name(a: &Name, b: &Name) -> bool {
    use lean_obj::Value;
    if a.as_obj().ptr_eq(b.as_obj()) {
        return true;
    }
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => true,
        (NameView::Str { pre: p, str: s }, NameView::Str { pre: q, str: t }) => {
            s.as_bytes() == t.as_bytes() && same_name(p, q)
        }
        (NameView::Num { pre: p, i }, NameView::Num { pre: q, i: j }) => {
            i.to_u64() == j.to_u64() && i.limbs() == j.limbs() && same_name(p, q)
        }
        _ => false,
    }
}

/// [`read`] with the extension's fingerprint computed only while a frame records (spec 031
/// FR8): an extension's fingerprint hashes its name with blake3, too costly for every lookup of a
/// plain run.
pub fn read_lazy(ext: impl FnOnce() -> Fp, key: &Name) {
    if crate::wants_reads() {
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
    if crate::wants_reads() {
        crate::record_ext_key(ext, name_fp(key));
    }
}

thread_local! {
    /// The walk of this thread's entry and state digests (closures by contents, thunks forced,
    /// XXH3: the options every digest here takes), reused so that a digest allocates nothing once
    /// its tables have room.
    static WALK: std::cell::RefCell<Option<lean_obj::graph::Walk>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `f` with this thread's walk, reset to `budget`; a digest run by a digest (a forced thunk's
/// code writing an entry) gets a walk of its own.
fn with_walk<R>(budget: usize, f: impl FnOnce(&mut lean_obj::graph::Walk) -> R) -> R {
    let fresh = || {
        lean_obj::graph::Walk::new(budget)
            .in_memory()
            .closures()
            .force_thunks()
    };
    WALK.with(|w| match w.try_borrow_mut() {
        Ok(mut slot) => {
            let walk = slot.get_or_insert_with(fresh);
            walk.reset(budget);
            f(walk)
        }
        Err(_) => f(&mut fresh()),
    })
}

/// An entry's digest, [`crate::entry_fp`]'s: what an added entry versions its extension by
/// (`None` past [`ENTRY_BUDGET`] or for an object with an identity only).
pub fn entry_digest(entry: &lean_obj::Obj) -> Option<Fp> {
    with_walk(ENTRY_BUDGET, |w| w.fingerprint(entry))
}

/// A write of extension `ext` at `key` with `entry`, versioned by the entry's structural
/// fingerprint ([`crate::entry_fp`]'s); an entry too large to fingerprint writes the whole
/// extension.
pub fn write(ext: Fp, key: &Name, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        match entry_digest(entry) {
            Some(v) => crate::write_ext_key(ext, name_fp(key), v),
            None => crate::write_ext(ext),
        }
    }
}

/// The node budget of an entry's fingerprint, [`crate::entry_fp`]'s.
const ENTRY_BUDGET: usize = 50_000;

/// The node budget of a state diff, [`crate::diff_fp`]'s.
const STATE_BUDGET: usize = 100_000;

/// spec 031 FR99: the key of an extension keyed by objects other than declaration names
/// (`auxLemmasExt`'s `AuxLemmaKey`): its structural fingerprint (an entry's, [`write_entry`]),
/// `None` when it is too large to fingerprint.
pub fn obj_key_fp(key: &lean_obj::Obj) -> Option<Fp> {
    entry_digest(key)
}

/// spec 043 FR14: the key a keyed read of an extension's entry looks up: a declaration name (the
/// entry, or its first field), else the structural digest of its first field
/// (`closedTermCacheExt`, `auxLemmasExt`: keyed by objects, [`obj_key_fp`]); `0` for none.
pub fn entry_key(entry: &lean_obj::Obj) -> Fp {
    use lean_obj::Value as _;
    if is_name(entry) {
        return name_fp(Name::cast_ref(entry));
    }
    let Some(c) = entry.ctor() else { return 0 };
    if c.num_objs() == 0 {
        return 0;
    }
    let f = c.field(0);
    if is_name(f) {
        return name_fp(Name::cast_ref(f));
    }
    obj_key_fp(f).unwrap_or(0)
}

/// Whether `o` is a `Name` (`anonymous`, the scalar 0; `str p s`, `num p n`: two fields and the
/// hash, down to `anonymous`).
fn is_name(o: &lean_obj::Obj) -> bool {
    let mut o = o;
    loop {
        if o.is_scalar() {
            return o.unbox() == Some(0);
        }
        let Some(c) = o.ctor() else { return false };
        if c.num_objs() != 2 || c.scalar_size() < 8 {
            return false;
        }
        let last = c.field(1);
        let ok = match c.tag() {
            1 => last.is_string(),
            2 => last.is_scalar() || last.tag() == Some(slean_rt_core::lean::LeanMPZ),
            _ => false,
        };
        if !ok {
            return false;
        }
        o = c.field(0);
    }
}

/// A read of extension `ext` at the object key `key` only ([`obj_key_fp`]): `false`, with nothing
/// recorded, when the key is too large to fingerprint, for the caller to read the whole state.
pub fn read_obj(ext: Fp, key: &lean_obj::Obj) -> bool {
    if !crate::wants_reads() {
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
    /// the thread that runs the command: (frame depth, extension, state index, state).
    static STATES_BEFORE: std::cell::RefCell<Vec<(usize, Fp, usize, lean_obj::Obj)>> =
        const { std::cell::RefCell::new(Vec::new()) };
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
        STATES_BEFORE.with(|s| s.borrow_mut().push((depth, ext, idx, before)));
    }
    crate::write_ext(ext);
}

/// The net no-op check of the states kept for the frame at `depth` that just finished:
/// each kept state is compared with the extension's state in `env`, the command's final
/// environment (`lean_obj::graph`'s diff, which digests as [`crate::diff_fp`] does). Unchanged
/// drops the write, a fingerprinted change counts like an added entry. Returns the number of net
/// no-ops.
pub fn drop_noop_states(rec: &mut crate::Recording, depth: usize, env: &lean_obj::Obj) -> usize {
    let kept: Vec<(usize, Fp, usize, lean_obj::Obj)> = STATES_BEFORE.with(|s| {
        let mut s = s.borrow_mut();
        let (mine, rest): (Vec<_>, Vec<_>) = s.drain(..).partition(|e| e.0 >= depth);
        *s = rest;
        mine
    });
    let Some(state_at) = STATE_FN.get() else {
        return 0;
    };
    let mut noop = Vec::new();
    for (_, ext, idx, before) in kept {
        let diff = state_at(env, idx)
            .and_then(|after| with_walk(STATE_BUDGET, |w| w.diff(&after, &before)));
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
