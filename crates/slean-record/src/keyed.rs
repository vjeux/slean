//! Keyed recording for ports on the safe API (INCREMENTAL.md 11; SAFETY.md tier 3): the reads and
//! writes a ported extension accessor records key by key, over lean-types handles, with the same
//! fingerprints as the raw recording (slean-leanobj's `fingerprint::name_fp` for names, `entry_fp`
//! for entries, through `lean_obj::graph`).
//!
//! A ported lookup of a local declaration calls [`read`] with the extension and the name, then
//! reads the extension's state under [`crate::unrecorded`], so that the whole-extension read
//! underneath is not recorded; a ported write calls [`write`] and adds the entry unrecorded too.

use crate::{Fp, NamePart};
use lean_types::init::prelude::{Name, NameView};

/// The database's fingerprint of a `Name` ([`crate::name_parts_fp`]).
pub fn name_fp(n: &Name) -> Fp {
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
/// environment's state accessors key their whole-extension reads and writes.
pub fn ext_fp(ext_name: &Name) -> Fp {
    name_fp(ext_name)
}

/// [`read`] with the extension's fingerprint computed only while a frame records (spec 030
/// FR8): an extension's fingerprint hashes its name with blake3, too costly for every lookup of a
/// plain run.
pub fn read_lazy(ext: impl FnOnce() -> Fp, key: &Name) {
    if crate::active() {
        read(ext(), key);
    }
}

/// [`write`] with the extension's fingerprint computed only while recording is on (spec 030 FR8).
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

/// A write of extension `ext` at `key` with `entry`, versioned by the entry's structural
/// fingerprint ([`crate::entry_fp`]'s); an entry too large to fingerprint writes the whole
/// extension.
pub fn write(ext: Fp, key: &Name, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        match lean_obj::graph::Walk::new(ENTRY_BUDGET)
            .closures()
            .force_thunks()
            .fingerprint(entry)
        {
            Some(v) => crate::write_ext_key(ext, name_fp(key), v),
            None => crate::write_ext(ext),
        }
    }
}

/// The node budget of an entry's fingerprint, [`crate::entry_fp`]'s.
const ENTRY_BUDGET: usize = 50_000;

/// The node budget of a state diff, [`crate::diff_fp`]'s.
const STATE_BUDGET: usize = 100_000;

/// An entry added to persistent extension `ext` (the safe API's [`crate::write_ext_entry`]): the
/// extension's version moves by the entry's structural fingerprint; an entry too large to
/// fingerprint writes the whole extension.
pub fn write_entry(ext: Fp, entry: &lean_obj::Obj) {
    if crate::recording_enabled() {
        crate::write_ext_entry(
            ext,
            lean_obj::graph::Walk::new(ENTRY_BUDGET)
                .closures()
                .force_thunks()
                .fingerprint(entry),
        );
    }
}

/// An extension's state in an environment, by its index among the environment's extension
/// states (`None` out of range): what the end-of-command no-op check compares.
pub type StateFn = fn(env: &lean_obj::Obj, idx: usize) -> Option<lean_obj::Obj>;

static STATE_FN: std::sync::OnceLock<StateFn> = std::sync::OnceLock::new();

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

/// A write of extension `ext`'s state (the safe API's [`crate::write_ext_state`]), with its index
/// among the environment's extension states and its state before the write: at the end of the
/// frame's command a state structurally equal to the one before the command's first write makes
/// the command's writes of it a net no-op (a scope pushed and popped), so that its version stays.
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

/// The typed half of [`crate::drop_noop_writes`] for the frame at `depth` that just finished:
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
        let diff = state_at(env, idx).and_then(|after| {
            lean_obj::graph::Walk::new(STATE_BUDGET)
                .closures()
                .force_thunks()
                .diff(&after, &before)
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
