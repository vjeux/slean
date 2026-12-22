//! spec 017 FR48 tier 2, FR50: the records a module pack carries beside its tables, in the layouts
//! module packs hold: the proof-term cache (the `ProofCache` section) and Lake's hashes of the module's
//! part files (the `PartHashes` section), and the part files' suffixes they number.

use crate::format::SectionKind;
use crate::raw::Pack;

/// The files of a module's data chain, in order (`saveModuleDataParts`: the `.olean.server` and
/// `.olean.private` parts only for a module of the module system).
pub const DATA_SUFFIXES: [&str; 3] = [".olean", ".olean.server", ".olean.private"];
/// The files of a module's IR chain, in order.
pub const IR_SUFFIXES: [&str; 2] = [".ir.sig", ".ir"];

/// The part files a part hashes record numbers, in its order.
const PART_SUFFIXES: [&str; 5] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir.sig",
    ".ir",
];

/// Lake's hash of a file's bytes (`computeBinFileHash`, `Hash.ofByteArray`: MurmurHash64A, seed 11,
/// mixed into `Hash.nil`, 1723).
pub fn lake_hash(bytes: &[u8]) -> u64 {
    slean_term::hash::lean_mix_hash(1723, slean_term::hash::murmur64a(bytes, 11))
}

/// spec 017 FR50: one module's part hashes as a module pack records them: the number of parts,
/// then each part's suffix (its index in the part files' order: `.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig`, `.ir`) and Lake's hash of its bytes ([`lake_hash`]).
pub fn part_hashes_record(parts: &[(String, Vec<u8>)]) -> Vec<u8> {
    let known: Vec<(u8, u64)> = PART_SUFFIXES
        .iter()
        .enumerate()
        .filter_map(|(i, s)| {
            let (_, b) = parts.iter().find(|(x, _)| x == s)?;
            Some((i as u8, lake_hash(b)))
        })
        .collect();
    let mut out = vec![known.len() as u8];
    for (i, h) in known {
        out.push(i);
        out.extend_from_slice(&h.to_le_bytes());
    }
    out
}

/// Each module's part hashes from consecutive [`part_hashes_record`]s, in order: `(suffix, hash)`
/// per part.
pub fn parse_part_hashes(b: &[u8]) -> Result<Vec<Vec<(&'static str, u64)>>, String> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < b.len() {
        let n = b[pos] as usize;
        pos += 1;
        let mut m = Vec::with_capacity(n);
        for _ in 0..n {
            let e = b.get(pos..pos + 9).ok_or("a part hash past its section")?;
            let s = *PART_SUFFIXES
                .get(e[0] as usize)
                .ok_or("a part hash of no part")?;
            let mut h = [0u8; 8];
            h.copy_from_slice(&e[1..9]);
            m.push((s, u64::from_le_bytes(h)));
            pos += 9;
        }
        out.push(m);
    }
    Ok(out)
}

/// Slices each module's raw [`part_hashes_record`] out of a concatenated `PartHashes` section,
/// in module order.
pub fn split_part_hashes_records(b: &[u8]) -> Result<Vec<&[u8]>, String> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < b.len() {
        let start = pos;
        let n = b[pos] as usize;
        pos += 1;
        let next = pos
            .checked_add(n.checked_mul(9).ok_or("part hashes overflow")?)
            .ok_or("part hashes overflow")?;
        if next > b.len() {
            return Err("a part hash past its section".into());
        }
        out.push(&b[start..next]);
        pos = next;
    }
    Ok(out)
}

/// spec 017 FR50: the part hashes a module pack records ([`part_hashes_record`]).
pub fn parse_part_hashes_record(b: &[u8]) -> Result<Vec<(&'static str, u64)>, String> {
    let mut all = parse_part_hashes(b)?;
    if all.len() != 1 {
        return Err("part hashes of more than one module".into());
    }
    Ok(all.remove(0))
}

/// spec 017 FR48 tier 2: the proof-term cache record of `entries` (a key, the hash of a theorem's
/// statement and proof syntax, and its blob, opaque here): the entries sorted by key, one per key
/// (the first given), as a count (`u32`), a table of (key, offset, length: 32 + 8 + 8 bytes) and
/// the blobs, offsets counted from the record's start.
pub fn proof_cache_record(mut entries: Vec<([u8; 32], Vec<u8>)>) -> Vec<u8> {
    entries.sort_by_key(|a| a.0);
    entries.dedup_by(|b, a| a.0 == b.0);
    // (spec 017 FR69: the count is 32 bits; a cache may hold fewer entries, never others)
    entries.truncate(u32::MAX as usize);
    let mut out = (entries.len() as u32).to_le_bytes().to_vec();
    let mut off = (4 + 48 * entries.len()) as u64;
    for (k, blob) in &entries {
        out.extend_from_slice(k);
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&(blob.len() as u64).to_le_bytes());
        off += blob.len() as u64;
    }
    for (_, blob) in &entries {
        out.extend_from_slice(blob);
    }
    out
}

fn le_u64(b: &[u8]) -> Option<u64> {
    let mut a = [0u8; 8];
    a.copy_from_slice(b.get(..8)?);
    Some(u64::from_le_bytes(a))
}

/// The blob of `key` in a [`proof_cache_record`] (binary search in place), if it holds one.
pub fn proof_cache_find<'a>(record: &'a [u8], key: &[u8; 32]) -> Option<&'a [u8]> {
    let mut n = [0u8; 4];
    n.copy_from_slice(record.get(..4)?);
    let n = u32::from_le_bytes(n) as usize;
    let row = |i: usize| record.get(4 + 48 * i..4 + 48 * (i + 1));
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let r = row(mid)?;
        match r[..32].cmp(key) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => {
                let off = le_u64(&r[32..40])? as usize;
                let len = le_u64(&r[40..48])? as usize;
                return record.get(off..off.checked_add(len)?);
            }
        }
    }
    None
}

/// All `(key, blob)` entries stored in a [`proof_cache_record`], in order.
pub fn proof_cache_entries(record: &[u8]) -> impl Iterator<Item = ([u8; 32], &[u8])> {
    let n = record.get(..4).map_or(0, |b| {
        let mut a = [0u8; 4];
        a.copy_from_slice(b);
        u32::from_le_bytes(a) as usize
    });
    (0..n).filter_map(move |i| {
        let r = record.get(4 + 48 * i..4 + 48 * (i + 1))?;
        let key: [u8; 32] = r[..32].try_into().ok()?;
        let off = le_u64(&r[32..40])? as usize;
        let len = le_u64(&r[40..48])? as usize;
        let blob = record.get(off..off.checked_add(len)?)?;
        Some((key, blob))
    })
}

/// The keys of a [`proof_cache_record`], in order.
pub fn proof_cache_keys(record: &[u8]) -> impl Iterator<Item = [u8; 32]> + '_ {
    let n = record.get(..4).map_or(0, |b| {
        let mut a = [0u8; 4];
        a.copy_from_slice(b);
        u32::from_le_bytes(a) as usize
    });
    (0..n).filter_map(move |i| record.get(4 + 48 * i..4 + 48 * i + 32)?.try_into().ok())
}

/// spec 017 FR48 tier 2: the proof-term cache a module pack stores, mapped, its entries looked
/// up in place (nothing decoded).
pub struct ProofCache {
    pack: Pack,
}

impl ProofCache {
    /// The proof-term cache of the module pack at `path`; `None` when it is no pack or stores
    /// none.
    pub fn of_path(path: &std::path::Path) -> Option<ProofCache> {
        let pack = crate::adapter::open_mapped(path)?;
        pack.section(SectionKind::ProofCache).ok()?;
        Some(ProofCache { pack })
    }

    fn record(&self) -> &[u8] {
        self.pack
            .section(SectionKind::ProofCache)
            .map_or(&[], |(b, _)| b)
    }

    /// The blob stored for `key`, if any.
    pub fn find(&self, key: &[u8; 32]) -> Option<&[u8]> {
        proof_cache_find(self.record(), key)
    }

    /// The keys it stores, in order.
    pub fn keys(&self) -> impl Iterator<Item = [u8; 32]> + '_ {
        proof_cache_keys(self.record())
    }
}
