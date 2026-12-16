//! The proof tier (DATABASE.md "Tiers", spec 018 FR8): theorem values as blobs
//! ([`crate::proof`]), stored in the database file or in a companion `.proofs` file, or left out,
//! either plain or in zstd-compressed blocks (libzstd), read through a bounded cache
//! of decompressed blocks so that a long-running reader stays under its memory budget.
//!
//! A proof is found by its index (`ConstRec::value` of a theorem): `PROOF_OFFSETS` holds the
//! offsets of every blob in the uncompressed stream of all blobs. Plain, the stream is the
//! `PROOFS` section. Compressed, the stream is cut at blob boundaries into blocks of about
//! [`DEFAULT_BLOCK`] bytes, each compressed alone (`PROOF_BLOCKS` locates them in `PROOFS_Z`), so
//! that reading one proof decompresses one block, and the proofs of one module, consecutive,
//! share their blocks.

use crate::error::{Error, Result};
use crate::format::{self, sec};
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::ops::{Deref, Range};
use std::sync::{Arc, Mutex};

/// Uncompressed bytes per compressed block, at least (a block ends at the first blob boundary
/// past it).
pub const DEFAULT_BLOCK: usize = 256 * 1024;

/// The default budget of the cache of decompressed blocks (`SLEAN_TUNE=db-proof-cache-mb` overrides).
pub const DEFAULT_CACHE_BYTES: usize = 256 << 20;

/// The most zstd expands its input: a 128 KiB block from a 4-byte run-length block (spec 003 FR18:
/// a block claiming more than its compressed bytes could hold is refused before anything is
/// allocated for it).
const MAX_ZSTD_RATIO: u64 = 32 * 1024;
/// zstd's largest block.
const MAX_ZSTD_BLOCK: u64 = 128 * 1024;

/// `ProofMetaRec::kind`.
pub mod kind {
    /// No proofs: an interface-only database.
    pub const OMITTED: u32 = 0;
    /// The proof sections are in the database file.
    pub const INLINE: u32 = 1;
    /// The proof sections are in a companion file.
    pub const COMPANION: u32 = 2;
}

slean_olean::plain_record! {
/// The proof tier's descriptor (`PROOF_META`), in the database file and in a companion file,
/// which names the database it belongs to by `interface_id`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProofMetaRec {
    pub kind: u32,
    /// The number of proofs (theorem records' `value` indices are below it).
    pub count: u32,
    /// 1 when the blobs are in compressed blocks.
    pub compressed: u32,
    pub _pad: u32,
    /// Fingerprint of the database's interface tables ([`interface_id`]).
    pub interface_id: u128,
    /// Fingerprint of the proof sections ([`proofs_id`]).
    pub proofs_id: u128,
}
}

slean_olean::plain_record! {
/// A compressed block: the blobs `first..` up to the next block's `first` (or the last proof),
/// compressed into `PROOFS_Z[zoff..zoff + zlen]`.
#[derive(Clone, Copy, Debug, Default)]
pub struct BlockRec {
    pub first: u32,
    pub _pad: u32,
    pub zoff: u64,
    pub zlen: u64,
}
}

const _: () = assert!(std::mem::size_of::<ProofMetaRec>() == 48);
const _: () = assert!(std::mem::size_of::<BlockRec>() == 24);

/// The database's interface, as a companion file names it: BLAKE3-128 of the sizes of the term
/// store and of the module and constant tables (spec 018 FR8). Content-addressed: the same
/// closure built twice gets the same identifier.
pub fn interface_id(terms_len: usize, modules: &[u8], consts: &[u8], extra: &[u8]) -> u128 {
    let mut h = blake3::Hasher::new();
    h.update(b"slean-db interface 1");
    h.update(&(terms_len as u64).to_le_bytes());
    for s in [modules, consts, extra] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s);
    }
    first_u128(h)
}

/// The proof sections' fingerprint: BLAKE3-128 of their bytes.
pub fn proofs_id(offsets: &[u8], blocks: &[u8], data: &[u8]) -> u128 {
    let mut h = blake3::Hasher::new();
    h.update(b"slean-db proofs 1");
    for s in [offsets, blocks, data] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s);
    }
    first_u128(h)
}

fn first_u128(h: blake3::Hasher) -> u128 {
    u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap())
}

/// The proof sections of a build: `(PROOF_OFFSETS, PROOF_BLOCKS, PROOFS or PROOFS_Z)`, and the
/// meta record (`kind` and `interface_id` left for the caller).
pub struct Sections {
    pub offsets: Vec<u8>,
    pub blocks: Vec<u8>,
    pub data: Vec<u8>,
    pub meta: ProofMetaRec,
}

impl Sections {
    /// The sections as `(id, bytes)` pairs, the meta record first.
    pub fn into_list(self, meta: ProofMetaRec) -> Vec<(u32, Vec<u8>)> {
        let mut v = vec![
            (sec::PROOF_META, format::records_bytes(&[meta])),
            (sec::PROOF_OFFSETS, self.offsets),
        ];
        if meta.compressed != 0 {
            v.push((sec::PROOF_BLOCKS, self.blocks));
            v.push((sec::PROOFS_Z, self.data));
        } else {
            v.push((sec::PROOFS, self.data));
        }
        v
    }
}

/// Lay out the blobs of a build: `offsets` (`count + 1` of them) into the uncompressed stream
/// `stream`; with `block > 0`, compressed in blocks of at least `block` bytes (in parallel).
pub fn sections(stream: Vec<u8>, offsets: &[u64], block: usize) -> Sections {
    use rayon::prelude::*;
    let count = offsets.len().saturating_sub(1) as u32;
    let mut off_bytes = Vec::with_capacity(offsets.len() * 8);
    for &o in offsets {
        format::put_u64(&mut off_bytes, o);
    }
    if block == 0 {
        let id = proofs_id(&off_bytes, &[], &stream);
        return Sections {
            offsets: off_bytes,
            blocks: Vec::new(),
            data: stream,
            meta: ProofMetaRec {
                count,
                proofs_id: id,
                ..ProofMetaRec::default()
            },
        };
    }
    // Block boundaries: the first blob whose end passes the block size closes the block.
    let mut firsts: Vec<u32> = Vec::new();
    let mut start = 0u64;
    for i in 0..count {
        if i == 0 || offsets[i as usize] - start >= block as u64 {
            firsts.push(i);
            start = offsets[i as usize];
        }
    }
    let ranges: Vec<Range<usize>> = (0..firsts.len())
        .map(|b| {
            let lo = offsets[firsts[b] as usize] as usize;
            let hi = match firsts.get(b + 1) {
                Some(&n) => offsets[n as usize] as usize,
                None => offsets[count as usize] as usize,
            };
            lo..hi
        })
        .collect();
    let compressed: Vec<Vec<u8>> = ranges
        .par_iter()
        .map(|r| zstd::bulk::compress(&stream[r.clone()], 1).expect("zstd compresses a buffer"))
        .collect();
    let mut data = Vec::with_capacity(compressed.iter().map(Vec::len).sum());
    let mut blocks = Vec::with_capacity(firsts.len());
    for (b, z) in compressed.into_iter().enumerate() {
        blocks.push(BlockRec {
            first: firsts[b],
            _pad: 0,
            zoff: data.len() as u64,
            zlen: z.len() as u64,
        });
        data.extend_from_slice(&z);
    }
    let block_bytes = format::records_bytes(&blocks);
    let id = proofs_id(&off_bytes, &block_bytes, &data);
    Sections {
        offsets: off_bytes,
        blocks: block_bytes,
        data,
        meta: ProofMetaRec {
            count,
            compressed: 1,
            proofs_id: id,
            ..ProofMetaRec::default()
        },
    }
}

/// The bytes a [`ProofStore`] reads: a file mapping or an owned buffer.
pub trait Backing: AsRef<[u8]> + Send + Sync {
    /// Drop the pages of `range` from this process's resident memory, if they are a mapping
    /// that reads them back from its file (a hint: the bytes stay the same).
    fn release(&self, range: Range<usize>);
}

/// The blob of one proof: borrowed from the store's bytes, or a slice of a decompressed block.
pub enum ProofBytes<'a> {
    Plain(&'a [u8]),
    Block(Arc<[u8]>, Range<usize>),
}

impl Deref for ProofBytes<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            ProofBytes::Plain(b) => b,
            ProofBytes::Block(a, r) => &a[r.clone()],
        }
    }
}

/// A bounded cache of decompressed blocks, least recently used first out. Blocks a reader
/// still holds stay alive with it; the cache itself never holds more than its budget beyond
/// the block it just inserted.
pub struct BlockCache {
    budget: usize,
    st: Mutex<CacheState>,
}

#[derive(Default)]
struct CacheState {
    blocks: FxHashMap<u32, (Arc<[u8]>, u64)>,
    lru: BTreeMap<u64, u32>,
    bytes: usize,
    clock: u64,
    peak: usize,
    hits: u64,
    misses: u64,
}

/// Counters of a [`BlockCache`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    pub budget: usize,
    pub bytes: usize,
    pub peak: usize,
    pub blocks: usize,
    pub hits: u64,
    pub misses: u64,
}

impl BlockCache {
    pub fn new(budget: usize) -> BlockCache {
        BlockCache {
            budget,
            st: Mutex::new(CacheState::default()),
        }
    }

    /// Block `b`, from the cache or from `load` (run without the lock).
    fn get(&self, b: u32, load: impl FnOnce() -> Result<Vec<u8>>) -> Result<Arc<[u8]>> {
        {
            let mut st = self.st.lock().unwrap();
            st.clock += 1;
            let now = st.clock;
            if let Some((data, stamp)) = st.blocks.get_mut(&b) {
                let (data, old) = (data.clone(), std::mem::replace(stamp, now));
                st.lru.remove(&old);
                st.lru.insert(now, b);
                st.hits += 1;
                return Ok(data);
            }
            st.misses += 1;
        }
        let data: Arc<[u8]> = load()?.into();
        let mut st = self.st.lock().unwrap();
        if let Some((d, _)) = st.blocks.get(&b) {
            // Another reader decompressed it meanwhile.
            return Ok(d.clone());
        }
        st.clock += 1;
        let now = st.clock;
        st.bytes += data.len();
        st.blocks.insert(b, (data.clone(), now));
        st.lru.insert(now, b);
        while st.bytes > self.budget && st.lru.len() > 1 {
            let (&stamp, &victim) = st.lru.iter().next().unwrap();
            st.lru.remove(&stamp);
            if let Some((d, _)) = st.blocks.remove(&victim) {
                st.bytes -= d.len();
            }
        }
        st.peak = st.peak.max(st.bytes);
        Ok(data)
    }

    pub fn stats(&self) -> CacheStats {
        let st = self.st.lock().unwrap();
        CacheStats {
            budget: self.budget,
            bytes: st.bytes,
            peak: st.peak,
            blocks: st.blocks.len(),
            hits: st.hits,
            misses: st.misses,
        }
    }

    /// Drop every cached block.
    pub fn clear(&self) {
        let mut st = self.st.lock().unwrap();
        st.blocks.clear();
        st.lru.clear();
        st.bytes = 0;
    }
}

/// The cache budget a store starts with: `SLEAN_TUNE=db-proof-cache-mb`, else
/// [`DEFAULT_CACHE_BYTES`].
pub fn default_cache_budget() -> usize {
    slean_config::tune::<usize>("db-proof-cache-mb").map_or(DEFAULT_CACHE_BYTES, |mb| mb << 20)
}

/// An open proof tier.
pub struct ProofStore {
    bytes: Arc<dyn Backing>,
    pub meta: ProofMetaRec,
    offsets: Range<usize>,
    blocks: Range<usize>,
    data: Range<usize>,
    cache: BlockCache,
}

impl ProofStore {
    /// The proof tier whose sections are `sections` of `bytes` (a database file, or a companion
    /// file).
    pub fn from_sections(
        bytes: Arc<dyn Backing>,
        sections: &[(u32, Range<usize>)],
        meta: ProofMetaRec,
    ) -> Result<ProofStore> {
        let find = |id: u32| -> Result<Range<usize>> {
            sections
                .iter()
                .find(|s| s.0 == id)
                .map(|s| s.1.clone())
                .ok_or_else(|| Error::Corrupt(format!("missing proof section {id}")))
        };
        let offsets = find(sec::PROOF_OFFSETS)?;
        let (blocks, data) = if meta.compressed != 0 {
            (find(sec::PROOF_BLOCKS)?, find(sec::PROOFS_Z)?)
        } else {
            (0..0, find(sec::PROOFS)?)
        };
        let s = ProofStore {
            bytes,
            meta,
            offsets,
            blocks,
            data,
            cache: BlockCache::new(default_cache_budget()),
        };
        s.check_tables()?;
        Ok(s)
    }

    /// spec 003 FR14, FR18: the offsets and blocks a reader indexes with, checked when the store
    /// opens: one offset per proof and one past the last, in order, inside the stream; compressed,
    /// blocks starting at proof 0 in order, each inside the compressed section and holding no more
    /// than zstd can expand its bytes to (so that no block's size, read from the file, sizes an
    /// allocation zstd could not fill).
    fn check_tables(&self) -> Result<()> {
        let corrupt = |what: &str| Err(Error::Corrupt(format!("proof {what}")));
        let offs = self.offset_table()?;
        if offs.len() != self.meta.count as usize + 1 || !offs.is_sorted() {
            return corrupt("offsets");
        }
        let end = *offs.last().unwrap_or(&0);
        if self.meta.compressed == 0 {
            if end > self.sec(&self.data).len() as u64 {
                return corrupt("offsets past the proofs");
            }
            return Ok(());
        }
        let blocks = self.block_table()?;
        let zdata = self.sec(&self.data).len() as u64;
        for (i, b) in blocks.iter().enumerate() {
            let next = blocks.get(i + 1).map_or(Some(end), |n| {
                (n.first > b.first)
                    .then(|| offs.get(n.first as usize).copied())
                    .flatten()
            });
            let ok = (i > 0 || b.first == 0)
                && b.first < self.meta.count
                && b.zoff.checked_add(b.zlen).is_some_and(|e| e <= zdata)
                && next.is_some_and(|hi| {
                    let lo = offs[b.first as usize];
                    hi >= lo && hi - lo <= b.zlen.saturating_mul(MAX_ZSTD_RATIO) + MAX_ZSTD_BLOCK
                });
            if !ok {
                return corrupt(&format!("block {i}"));
            }
        }
        if self.meta.count > 0 && blocks.is_empty() {
            return corrupt("blocks");
        }
        Ok(())
    }

    fn sec(&self, r: &Range<usize>) -> &[u8] {
        &(*self.bytes).as_ref()[r.clone()]
    }

    fn offset_table(&self) -> Result<&[u64]> {
        format::records::<u64>(self.sec(&self.offsets))
    }

    fn block_table(&self) -> Result<&[BlockRec]> {
        format::records::<BlockRec>(self.sec(&self.blocks))
    }

    /// Change the cache's budget (drops what it holds).
    pub fn set_cache_budget(&mut self, bytes: usize) {
        self.cache = BlockCache::new(bytes);
    }

    pub fn cache_stats(&self) -> CacheStats {
        self.cache.stats()
    }

    /// Drop the resident pages of the stored proof sections (a reader done with a batch of
    /// proofs keeps no memory for their bytes; the cache of decompressed blocks keeps its budget).
    pub fn release_pages(&self) {
        self.bytes.release(self.data.clone());
    }

    /// Drop the cached blocks and the resident pages of the stored sections.
    pub fn release_all(&self) {
        self.cache.clear();
        self.release_pages();
    }

    /// The bytes the proof sections take in their file.
    pub fn stored_bytes(&self) -> usize {
        self.offsets.len() + self.blocks.len() + self.data.len()
    }

    /// The blob of proof `i`.
    pub fn blob(&self, i: u32) -> Result<ProofBytes<'_>> {
        let offs = self.offset_table()?;
        let bad = || Error::Corrupt(format!("proof {i}"));
        let (a, b) = match (offs.get(i as usize), offs.get(i as usize + 1)) {
            (Some(&a), Some(&b)) if a <= b => (a as usize, b as usize),
            _ => return Err(bad()),
        };
        if self.meta.compressed == 0 {
            return self
                .sec(&self.data)
                .get(a..b)
                .map(ProofBytes::Plain)
                .ok_or_else(bad);
        }
        let blocks = self.block_table()?;
        let k = blocks.partition_point(|blk| blk.first <= i);
        let Some(bi) = k.checked_sub(1) else {
            return Err(bad());
        };
        let blk = blocks[bi];
        // (Checked when the store opened; read with checks all the same.)
        let at = |p: u32| offs.get(p as usize).map(|&o| o as usize).ok_or_else(bad);
        let lo = at(blk.first)?;
        let hi = match blocks.get(bi + 1) {
            Some(n) => at(n.first)?,
            None => at(self.meta.count)?,
        };
        let (n, from, to) = match (hi.checked_sub(lo), a.checked_sub(lo), b.checked_sub(lo)) {
            (Some(n), Some(from), Some(to)) if to <= n => (n, from, to),
            _ => return Err(bad()),
        };
        let z = self
            .sec(&self.data)
            .get(blk.zoff as usize..)
            .and_then(|s| s.get(..blk.zlen as usize))
            .ok_or_else(bad)?;
        let block = self.cache.get(bi as u32, || {
            let fail = |e: String| Error::Corrupt(format!("proof block {bi}: {e}"));
            // spec 003 FR18: an allocation that fails is an error, not an abort.
            let mut out = Vec::new();
            out.try_reserve_exact(n).map_err(|e| fail(e.to_string()))?;
            out.resize(n, 0);
            let got = zstd::bulk::decompress_to_buffer(z, &mut out[..])
                .map_err(|e| fail(e.to_string()))?;
            if got != n {
                return Err(fail("size".into()));
            }
            Ok(out)
        })?;
        Ok(ProofBytes::Block(block, from..to))
    }
}
