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
        match lean_obj::graph::Walk::new(ENTRY_BUDGET).fingerprint(entry) {
            Some(v) => crate::write_ext_key(ext, name_fp(key), v),
            None => crate::write_ext(ext),
        }
    }
}

/// The node budget of an entry's fingerprint, [`crate::entry_fp`]'s.
const ENTRY_BUDGET: usize = 50_000;
