//! spec 017 FR48 tier 2: the proof-term cache that a module's own file has beside the module.

use crate::format::SectionKind;
use crate::raw::Pack;

/// Lake's hash of a file's bytes (`computeBinFileHash`, `Hash.ofByteArray`: MurmurHash64A, seed 11,
/// mixed into `Hash.nil`, which is the anonymous name's).
pub fn lake_hash(bytes: &[u8]) -> u64 {
    let nil = slean_base::names::ANONYMOUS_HASH;
    slean_term::hash::lean_mix_hash(nil, slean_term::hash::murmur64a(bytes, 11))
}

/// spec 017 FR48 tier 2: the proofs that a module's own file keeps, `entries`: a key each, the hash of a theorem's statement and proof syntax, and its blob, opaque
/// here. One per key, the first given.
pub fn section(mut entries: Vec<([u8; 32], Vec<u8>)>) -> crate::write::Section {
    // order: by their keys, so that one is found by halves; of one key the first given comes first
    entries.sort_by_key(|a| a.0);
    entries.dedup_by(|b, a| a.0 == b.0);
    crate::write::Section::Proofs(entries)
}

/// spec 017 FR48 tier 2: the proof-term cache that a module's own file has, its entries looked up in place.
pub struct ProofCache {
    pack: std::sync::Arc<Pack>,
}

impl ProofCache {
    /// The proof-term cache of the module's own file at `path`; `None` when it is none or stores none.
    pub fn of_path(path: &std::path::Path) -> Option<ProofCache> {
        let pack = crate::install::open(path).ok()?;
        let cache = ProofCache { pack };
        (cache.len() > 0).then_some(cache)
    }

    fn len(&self) -> u32 {
        self.pack.form().rows(SectionKind::ProofCache)
    }

    /// The entry `i`, in the order of their keys: its key, and what's kept under it.
    fn entry(&self, i: u32) -> Option<(&[u8; 32], &[u8])> {
        let entry = self.pack.form().bytes_of(SectionKind::ProofCache, i);
        entry.ok()?.split_first_chunk()
    }

    /// The blob stored for `key`, if any.
    pub fn find(&self, key: &[u8; 32]) -> Option<&[u8]> {
        let (mut from, mut to) = (0, self.len());
        while from < to {
            let mid = from + (to - from) / 2;
            let (its, blob) = self.entry(mid)?;
            match its.cmp(key) {
                std::cmp::Ordering::Less => from = mid + 1,
                std::cmp::Ordering::Greater => to = mid,
                std::cmp::Ordering::Equal => return Some(blob),
            }
        }
        None
    }

    /// The keys it stores, in order.
    pub fn keys(&self) -> impl Iterator<Item = [u8; 32]> + '_ {
        (0..self.len()).filter_map(|i| Some(*self.entry(i)?.0))
    }
}
