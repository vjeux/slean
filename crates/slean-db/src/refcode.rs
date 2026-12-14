//! The references column's codec (spec 018 FR12, value store layout 4): each reference is written
//! as what predicts it best, an outcome byte and the count it needs, and a segment's streams go
//! under zstd.
//!
//! A value store's references are, per object in id order, its children: other objects (by id)
//! or boxed scalars (raw words, odd). Within a segment of the store, an object reference is
//! written, in order of preference, as:
//!
//! 1. a *sibling hit*: the target that followed the same previous sibling, in the same field
//!    of the same tag, the last time;
//! 2. a *cache hit*: one of the eight targets last referenced from the same (tag, field)
//!    context, by its index in that context's move-to-front cache;
//! 3. a *fresh* object: one made in this segment and not referenced yet, by how many such
//!    objects were made after it (objects are made just before their first parent, mostly);
//! 4. otherwise its move-to-front recency rank over every object, the list starting at each
//!    segment with every earlier object at its id (the caller keeps it).
//!
//! A segment's references are one block, written alone: its caches, sibling table and fresh
//! objects start afresh, so segments decode in parallel, and nothing of one segment is read to
//! decode another. A block holds four streams: the outcomes (one byte a reference: [`OP_ODD`] and
//! [`OP_WORD`] for scalars, [`OP_SIBLING`], [`OP_CACHE`] plus the cache index, [`OP_FRESH`],
//! [`OP_RANK`]), the scalars (an odd word's upper 63 bits as a varint, any other word's 8 bytes),
//! the fresh objects' places and the ranks (varints). Kept apart, each stream is regular enough
//! for zstd to code it about as small as a context-modeled range coder did (the Lean core's
//! references: 97.2 MB against 96.4 MB), and it decodes at zstd's speed.
//!
//! Layout: the column is the block count as a varint, then per block its reference count and
//! byte length as varints and its bytes. A block is a codec byte ([`RAW`]: the streams as they
//! are, `lean`'s own files; [`ZSTD`]: each stream one zstd frame, a shipped store: [`compress`]),
//! then per stream its length and its stored length as varints and its stored bytes.

use crate::error::{Error, Result};
use rustc_hash::FxHashMap;

/// The context of a reference: the referencing object's tag and the field's index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefCtx {
    pub tag: u8,
    pub field: u8,
}

/// A reference: an object, by its id, or a boxed scalar as its raw word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ref {
    Object(u32),
    Scalar(u64),
}

fn corrupt(m: &str) -> Error {
    Error::Corrupt(format!("references column: {m}"))
}

/// A boxed scalar (an odd word): its upper 63 bits as a varint in the scalars stream.
const OP_ODD: u8 = 0;
/// Any other scalar word: its 8 bytes in the scalars stream.
const OP_WORD: u8 = 1;
/// The sibling prediction's target.
const OP_SIBLING: u8 = 2;
/// The context cache's entry `op - OP_CACHE` (`OP_CACHE..OP_CACHE + CACHE`).
const OP_CACHE: u8 = 3;
/// A fresh object: its place in the places stream.
const OP_FRESH: u8 = OP_CACHE + CACHE as u8;
/// An object by its move-to-front rank, in the ranks stream.
const OP_RANK: u8 = OP_FRESH + 1;

/// A block's streams as they are.
pub const RAW: u8 = 0;
/// A block's streams, each one zstd frame.
pub const ZSTD: u8 = 1;

/// The streams of a block: outcomes, scalars, places, ranks.
const STREAMS: usize = 4;

/// Contexts: 64 tag classes by 16 fields.
const SC: usize = 64 * 16;
/// The entries of a context's move-to-front cache.
const CACHE: usize = 8;

/// A tag's class: the first 48 constructor tags each, the runtime's special tags each, the rest
/// together.
#[inline(always)]
fn tag_class(t: u8) -> usize {
    match t {
        0..=47 => usize::from(t),
        244.. => 48 + usize::from(t - 244),
        _ => 63,
    }
}

#[inline(always)]
fn sc_of(c: RefCtx) -> usize {
    tag_class(c.tag) << 4 | usize::from(c.field.min(15))
}

/// A segment's fresh objects (made, not referenced yet), oldest first: a place counts from the
/// newest, and most places are small (an object is mostly referenced soon after it is made), so
/// that a stack beats a tree.
struct Fresh {
    stack: Vec<u32>,
    is: Vec<bool>,
}

impl Fresh {
    fn new(n: usize) -> Fresh {
        Fresh {
            stack: Vec::with_capacity(n.min(1 << 16)),
            is: vec![false; n],
        }
    }

    fn total(&self) -> u32 {
        self.stack.len() as u32
    }

    /// Object `i` (of the segment) is made.
    fn push(&mut self, i: u32) {
        self.is[i as usize] = true;
        self.stack.push(i);
    }

    /// The place of fresh object `i` (how many fresh objects are newer), and it is fresh no more.
    fn take(&mut self, i: u32) -> u32 {
        let at = self
            .stack
            .iter()
            .rposition(|&x| x == i)
            .expect("a fresh object");
        self.stack.remove(at);
        self.is[i as usize] = false;
        (self.stack.len() - at) as u32
    }

    /// The fresh object at `place` (`place < total`), fresh no more.
    fn take_at(&mut self, place: u32) -> u32 {
        let at = self.stack.len() - 1 - place as usize;
        let i = self.stack.remove(at);
        self.is[i as usize] = false;
        i
    }
}

/// The predictors of one segment, the same on both sides.
struct State {
    caches: Vec<[u32; CACHE]>,
    filled: Vec<u8>,
    /// (tag, field, the previous sibling's target) → the target that followed it last.
    sib: FxHashMap<u64, u32>,
    fresh: Fresh,
    /// The segment's first object, and the first not made yet.
    first: u32,
    made: u32,
    /// The parent of the previous reference, and that reference's target.
    parent: u32,
    prev_target: u32,
}

/// The sibling table's key.
#[inline(always)]
fn sib_key(c: RefCtx, prev: u32) -> u64 {
    u64::from(c.tag) << 40 | u64::from(c.field) << 32 | u64::from(prev)
}

/// The previous sibling of a parent's first child.
const NO_SIBLING: u32 = u32::MAX - 1;

impl State {
    fn new(first: u32, objects: usize) -> State {
        State {
            caches: vec![[0; CACHE]; SC],
            filled: vec![0; SC],
            sib: FxHashMap::with_capacity_and_hasher(objects / 4, Default::default()),
            fresh: Fresh::new(objects),
            first,
            made: first,
            parent: u32::MAX,
            prev_target: NO_SIBLING,
        }
    }

    /// Before a reference of `parent`: the objects before it are made (fresh until referenced),
    /// and its previous sibling's target.
    fn enter(&mut self, parent: u32) -> Result<u32> {
        if parent < self.made.max(self.first) && parent != self.parent {
            return Err(corrupt("a parent out of order"));
        }
        while self.made < parent {
            let i = (self.made - self.first) as usize;
            if i >= self.fresh.is.len() {
                return Err(corrupt("an object past its segment"));
            }
            self.fresh.push(i as u32);
            self.made += 1;
        }
        if parent != self.parent {
            self.parent = parent;
            self.prev_target = NO_SIBLING;
        }
        Ok(self.prev_target)
    }

    /// Whether `t` is fresh: made in this segment, not referenced yet.
    fn is_fresh(&self, t: u32) -> bool {
        t >= self.first && t < self.made && self.fresh.is[(t - self.first) as usize]
    }

    /// After an object reference to `t`: the cache (miss: `t` in front) and the sibling table.
    fn record(&mut self, sc: usize, c: RefCtx, prev: u32, t: u32, hit: Option<usize>) {
        let cache = &mut self.caches[sc];
        match hit {
            Some(k) => cache.copy_within(0..k, 1),
            None => {
                cache.copy_within(0..CACHE - 1, 1);
                self.filled[sc] = (self.filled[sc] + 1).min(CACHE as u8);
            }
        }
        cache[0] = t;
        self.sib.insert(sib_key(c, prev), t);
        self.prev_target = t;
    }
}

/// The encoder of one segment's references (one block).
pub struct SegEnc {
    s: State,
    ops: Vec<u8>,
    scalars: Vec<u8>,
    places: Vec<u8>,
    ranks: Vec<u8>,
}

impl SegEnc {
    /// A segment whose objects are `first..first + objects`.
    pub fn new(first: u32, objects: usize) -> SegEnc {
        SegEnc {
            s: State::new(first, objects),
            ops: Vec::new(),
            scalars: Vec::new(),
            places: Vec::new(),
            ranks: Vec::new(),
        }
    }

    /// A boxed scalar (its raw word `w`), a child of `parent`.
    pub fn scalar(&mut self, _c: RefCtx, parent: u32, w: u64) {
        self.s.enter(parent).expect("parents in order");
        if w & 1 == 1 {
            self.ops.push(OP_ODD);
            put_var(&mut self.scalars, w >> 1);
        } else {
            self.ops.push(OP_WORD);
            self.scalars.extend_from_slice(&w.to_le_bytes());
        }
    }

    /// The object `t`, a child of `parent`, at move-to-front rank `rank` (which a decoder's
    /// caller resolves the same way).
    pub fn object(&mut self, c: RefCtx, parent: u32, t: u32, rank: u64) {
        let prev = self.s.enter(parent).expect("parents in order");
        let sc = sc_of(c);
        let s = &mut self.s;
        let filled = usize::from(s.filled[sc]);
        let k = s.caches[sc][..filled].iter().position(|&x| x == t);
        // 1. The sibling prediction.
        if s.sib.get(&sib_key(c, prev)) == Some(&t) {
            self.ops.push(OP_SIBLING);
            s.record(sc, c, prev, t, k);
            return;
        }
        // 2. The context's cache.
        if let Some(k) = k {
            self.ops.push(OP_CACHE + k as u8);
            s.record(sc, c, prev, t, Some(k));
            return;
        }
        // 3. A fresh object, by the fresh objects made after it.
        if s.is_fresh(t) {
            let after = s.fresh.take(t - s.first);
            self.ops.push(OP_FRESH);
            put_var(&mut self.places, u64::from(after));
            s.record(sc, c, prev, t, None);
            return;
        }
        // 4. Its rank.
        self.ops.push(OP_RANK);
        put_var(&mut self.ranks, rank);
        s.record(sc, c, prev, t, None);
    }

    /// The block's references and bytes (its streams raw: [`compress`] codes a column's).
    pub fn finish(self) -> (usize, Vec<u8>) {
        let refs = self.ops.len();
        (
            refs,
            block(
                RAW,
                [&self.ops, &self.scalars, &self.places, &self.ranks],
                0,
            ),
        )
    }
}

/// A block of `codec` holding `streams`, zstd at `level` for [`ZSTD`].
fn block(codec: u8, streams: [&[u8]; STREAMS], level: i32) -> Vec<u8> {
    let mut out = vec![codec];
    for s in streams {
        let stored = if codec == ZSTD {
            zstd::bulk::compress(s, level).expect("zstd compresses a buffer")
        } else {
            s.to_vec()
        };
        put_var(&mut out, s.len() as u64);
        put_var(&mut out, stored.len() as u64);
        out.extend_from_slice(&stored);
    }
    out
}

/// The streams of a block, undone from its codec. A malformed block is refused.
fn streams(bytes: &[u8]) -> Result<[Vec<u8>; STREAMS]> {
    let (&codec, rest) = bytes
        .split_first()
        .ok_or_else(|| corrupt("an empty block"))?;
    if codec != RAW && codec != ZSTD {
        return Err(corrupt("an unknown block codec"));
    }
    let mut pos = 0;
    let mut out: [Vec<u8>; STREAMS] = Default::default();
    for s in &mut out {
        let len = get_var(rest, &mut pos)?;
        let stored = get_var(rest, &mut pos)?;
        let end = usize::try_from(stored)
            .ok()
            .and_then(|l| pos.checked_add(l))
            .filter(|&e| e <= rest.len())
            .ok_or_else(|| corrupt("a block cut short"))?;
        let len = usize::try_from(len)
            .ok()
            .filter(|&l| l <= 1 << 32)
            .ok_or_else(|| corrupt("a stream too long"))?;
        *s = if codec == ZSTD {
            // Room for its length first, refused when it cannot be had (a malformed block).
            let mut d = Vec::new();
            // (At least a byte: libzstd wants room to write an empty frame's nothing into.)
            d.try_reserve_exact(len.max(1))
                .map_err(|_| corrupt("a stream too long"))?;
            zstd::bulk::Decompressor::new()
                .and_then(|mut z| z.decompress_to_buffer(&rest[pos..end], &mut d))
                .ok()
                .filter(|&n| n == len)
                .ok_or_else(|| corrupt("a stream that does not decompress to its length"))?;
            d
        } else if end - pos == len {
            rest[pos..end].to_vec()
        } else {
            return Err(corrupt("a raw stream of another length"));
        };
        pos = end;
    }
    if pos != rest.len() {
        return Err(corrupt("bytes after a block's streams"));
    }
    Ok(out)
}

/// The column `column` (from [`assemble`]) with each block's streams coded as zstd frames at
/// `level` (a shipped store's references); a block coded already is kept.
pub fn compress(column: &[u8], level: i32) -> Result<Vec<u8>> {
    use rayon::prelude::*;
    let blks = blocks(column)?;
    let coded: Vec<(usize, Vec<u8>)> = blks
        .par_iter()
        .map(|b| {
            let bytes = &column[b.start..b.end];
            if bytes.first() == Some(&ZSTD) {
                return Ok((b.refs, bytes.to_vec()));
            }
            let s = streams(bytes)?;
            Ok((b.refs, block(ZSTD, [&s[0], &s[1], &s[2], &s[3]], level)))
        })
        .collect::<Result<_>>()?;
    Ok(assemble(&coded))
}

/// The column `column` with every block's streams raw, as [`SegEnc::finish`] writes them (what a
/// store's content id is computed over); `None` when it is so already. A malformed block is
/// refused.
pub fn raw(column: &[u8]) -> Result<Option<Vec<u8>>> {
    let blks = blocks(column)?;
    if blks.iter().all(|b| column.get(b.start) != Some(&ZSTD)) {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(blks.len());
    for b in &blks {
        let s = streams(&column[b.start..b.end])?;
        out.push((b.refs, block(RAW, [&s[0], &s[1], &s[2], &s[3]], 0)));
    }
    Ok(Some(assemble(&out)))
}

/// The decoder of one segment's references (one block).
pub struct SegDec {
    s: State,
    st: [Vec<u8>; STREAMS],
    pos: [usize; STREAMS],
}

impl SegDec {
    /// The block `bytes` of a segment whose objects are `first..first + objects`.
    pub fn new(bytes: &[u8], first: u32, objects: usize) -> Result<SegDec> {
        Ok(SegDec {
            s: State::new(first, objects),
            st: streams(bytes)?,
            pos: [0; STREAMS],
        })
    }

    /// How many references the block holds: its operations, one byte each.
    pub fn refs(&self) -> usize {
        self.st[0].len()
    }

    fn var(&mut self, k: usize) -> Result<u64> {
        get_var(&self.st[k], &mut self.pos[k])
    }

    /// The next reference, a child of `parent` in context `c`; `rank` resolves a move-to-front
    /// rank to its object (or refuses it). The caller moves the object to the front, whichever
    /// way it was written.
    pub fn next(
        &mut self,
        c: RefCtx,
        parent: u32,
        rank: impl FnOnce(u64) -> Result<u32>,
    ) -> Result<Ref> {
        let prev = self.s.enter(parent)?;
        let sc = sc_of(c);
        let op = *self.st[0]
            .get(self.pos[0])
            .ok_or_else(|| corrupt("a block cut short"))?;
        self.pos[0] += 1;
        match op {
            OP_ODD => Ok(Ref::Scalar(self.var(1)? << 1 | 1)),
            OP_WORD => {
                let p = self.pos[1];
                let b = self.st[1]
                    .get(p..p + 8)
                    .ok_or_else(|| corrupt("a block cut short"))?;
                self.pos[1] += 8;
                Ok(Ref::Scalar(u64::from_le_bytes(
                    b.try_into().expect("8 bytes"),
                )))
            }
            OP_SIBLING => {
                let s = &mut self.s;
                let t = *s
                    .sib
                    .get(&sib_key(c, prev))
                    .ok_or_else(|| corrupt("a sibling hit without a prediction"))?;
                let filled = usize::from(s.filled[sc]);
                let k = s.caches[sc][..filled].iter().position(|&x| x == t);
                s.record(sc, c, prev, t, k);
                Ok(Ref::Object(t))
            }
            OP_FRESH => {
                let after = self.var(2)?;
                let s = &mut self.s;
                if after >= u64::from(s.fresh.total()) {
                    return Err(corrupt("a fresh object's place out of range"));
                }
                let t = s.first + s.fresh.take_at(after as u32);
                s.record(sc, c, prev, t, None);
                Ok(Ref::Object(t))
            }
            OP_RANK => {
                let r = self.var(3)?;
                let t = rank(r)?;
                self.s.record(sc, c, prev, t, None);
                Ok(Ref::Object(t))
            }
            _ if (OP_CACHE..OP_FRESH).contains(&op) => {
                let k = usize::from(op - OP_CACHE);
                let s = &mut self.s;
                if k >= usize::from(s.filled[sc]) {
                    return Err(corrupt("a cache index out of range"));
                }
                let t = s.caches[sc][k];
                s.record(sc, c, prev, t, Some(k));
                Ok(Ref::Object(t))
            }
            _ => Err(corrupt("an unknown outcome")),
        }
    }

    /// Checks that each of the block's streams was read to its end.
    pub fn done(&self) -> Result<()> {
        if (0..STREAMS).any(|k| self.pos[k] != self.st[k].len()) {
            return Err(corrupt("a block with references left over"));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------
// The column: one block per segment.

fn put_var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

fn get_var(b: &[u8], pos: &mut usize) -> Result<u64> {
    let mut v = 0u64;
    for shift in (0..64).step_by(7) {
        let c = *b.get(*pos).ok_or_else(|| corrupt("cut short"))?;
        *pos += 1;
        v |= u64::from(c & 0x7F) << shift;
        if c & 0x80 == 0 {
            return Ok(v);
        }
    }
    Err(corrupt("a varint too long"))
}

/// The column of the blocks (references, bytes) of the store's segments, in order.
pub fn assemble(blocks: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(blocks.iter().map(|b| b.1.len() + 10).sum::<usize>() + 10);
    put_var(&mut out, blocks.len() as u64);
    for (n, b) in blocks {
        put_var(&mut out, *n as u64);
        put_var(&mut out, b.len() as u64);
        out.extend_from_slice(b);
    }
    out
}

/// A block of a column: where its bytes are and how many references it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub start: usize,
    pub end: usize,
    pub refs: usize,
}

/// The blocks of a column (from [`assemble`]), from its headers alone, each checked to lie inside
/// it and the last to end it. A malformed column is refused.
pub fn blocks(bytes: &[u8]) -> Result<Vec<Block>> {
    let mut pos = 0;
    let nblocks = get_var(bytes, &mut pos)?;
    if nblocks > bytes.len() as u64 {
        return Err(corrupt("too many blocks"));
    }
    let mut out = Vec::with_capacity(nblocks as usize);
    for _ in 0..nblocks {
        let n = get_var(bytes, &mut pos)?;
        let len = get_var(bytes, &mut pos)?;
        if n > u64::from(u32::MAX) {
            return Err(corrupt("a block's reference count"));
        }
        let end = usize::try_from(len)
            .ok()
            .and_then(|l| pos.checked_add(l))
            .filter(|&e| e <= bytes.len())
            .ok_or_else(|| corrupt("a block cut short"))?;
        out.push(Block {
            start: pos,
            end,
            refs: n as usize,
        });
        pos = end;
    }
    if pos != bytes.len() {
        return Err(corrupt("bytes after the last block"));
    }
    Ok(out)
}

/// How many references a column holds, from its block headers alone. A malformed column is
/// refused.
pub fn count(bytes: &[u8]) -> Result<usize> {
    Ok(blocks(bytes)?.iter().map(|b| b.refs).sum())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deterministic segment of objects `first..first + n`: each object's children are scalars
    /// (odd and even words, the largest), recent objects (often fresh), repeats of a few shared
    /// ones, and far ones; with the move-to-front ranks a store's pass 3 would give them.
    fn sample(first: u32, n: usize, seed: u64) -> Vec<(RefCtx, u32, Ref, u64)> {
        let mut x = seed;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        // The move-to-front list over every object: earlier ones at their ids, then by use.
        let mut list: Vec<u32> = (0..first).collect();
        let mut out = Vec::new();
        for i in 0..n {
            let id = first + i as u32;
            let r = next();
            let tag = (r % 7) as u8 * 31;
            for f in 0..(r >> 8) % 5 {
                let r = next();
                let c = RefCtx {
                    tag,
                    field: f as u8,
                };
                let pick = match r >> 56 {
                    0..=29 => None,
                    _ if list.is_empty() => None,
                    30..=139 => Some(list.len() - 1 - (r as usize >> 9) % list.len().min(4)),
                    140..=219 => Some((r as usize >> 9) % list.len().min(16)),
                    _ => Some((r as usize >> 9) % list.len()),
                };
                match pick {
                    None => {
                        let w = match r % 4 {
                            0 => u64::MAX,
                            1 => r & !1,
                            _ => (r >> 3) << 1 | 1,
                        };
                        out.push((c, id, Ref::Scalar(w), 0));
                    }
                    Some(at) => {
                        let t = list.remove(at);
                        let rank = (list.len() - at) as u64;
                        list.push(t);
                        out.push((c, id, Ref::Object(t), rank));
                    }
                }
            }
            list.push(id);
        }
        out
    }

    fn encode(first: u32, n: usize, refs: &[(RefCtx, u32, Ref, u64)]) -> Vec<u8> {
        let mut e = SegEnc::new(first, n);
        for &(c, p, r, rank) in refs {
            match r {
                Ref::Scalar(w) => e.scalar(c, p, w),
                Ref::Object(t) => e.object(c, p, t, rank),
            }
        }
        let (count, bytes) = e.finish();
        assert_eq!(count, refs.len());
        bytes
    }

    /// The references a block decodes to (the ranks resolved from the sample's own).
    fn decode(
        first: u32,
        n: usize,
        refs: &[(RefCtx, u32, Ref, u64)],
        b: &[u8],
    ) -> Result<Vec<Ref>> {
        let mut d = SegDec::new(b, first, n)?;
        let mut out = Vec::new();
        for &(c, p, r, rank) in refs {
            let want = match r {
                Ref::Object(t) => Some((rank, t)),
                Ref::Scalar(_) => None,
            };
            out.push(d.next(c, p, |got| match want {
                Some((rank, t)) if got == rank => Ok(t),
                _ => Err(corrupt("a rank the sample did not code")),
            })?);
        }
        d.done()?;
        Ok(out)
    }

    /// spec 018 FR12: a segment's references decode to what was written (sibling and cache hits,
    /// fresh objects, ranks, scalars alike), for segments that start at 0 and past it, raw and
    /// under zstd ([`compress`]), and a column of blocks gives back their counts and bytes.
    #[test]
    fn references_round_trip() {
        for (first, n) in [
            (0u32, 0usize),
            (0, 1),
            (0, 3000),
            (5000, 2000),
            (70_000, 9000),
        ] {
            let refs = sample(first, n, 0x9e37_79b9_7f4a_7c15 ^ n as u64);
            let b = encode(first, n, &refs);
            let back = decode(first, n, &refs, &b).expect("decodes");
            let want: Vec<Ref> = refs.iter().map(|r| r.2).collect();
            assert_eq!(back, want, "first {first}, n {n}");
            let col = assemble(&[(refs.len(), b.clone()), (0, encode(0, 0, &[]))]);
            let blk = blocks(&col).unwrap();
            assert_eq!(blk.len(), 2);
            assert_eq!(&col[blk[0].start..blk[0].end], &b[..]);
            assert_eq!((blk[0].refs, blk[1].refs), (refs.len(), 0));
            assert_eq!(count(&col).unwrap(), refs.len());
            // Under zstd: the same references, and compressing again keeps it.
            let z = compress(&col, 19).unwrap();
            let zb = blocks(&z).unwrap();
            assert_eq!(z[zb[0].start], ZSTD);
            let back = decode(first, n, &refs, &z[zb[0].start..zb[0].end]).expect("decodes");
            assert_eq!(back, want, "zstd: first {first}, n {n}");
            assert_eq!(compress(&z, 19).unwrap(), z);
        }
    }

    /// spec 003 FR14: a malformed block is refused (or decodes to values the caller checks),
    /// never a panic: cut short, its bytes flipped, an unknown codec or outcome, a cache index or a
    /// fresh object's place out of range, a sibling hit without a prediction, a rank the caller
    /// refuses, parents out of order, streams left over; and a malformed column is refused.
    #[test]
    fn malformed_reference_columns_are_refused() {
        let (first, n) = (100u32, 3000usize);
        let refs = sample(first, n, 7);
        let b = encode(first, n, &refs);
        let col = assemble(&[(refs.len(), b.clone())]);
        let z = compress(&col, 3).unwrap();
        let zb = blocks(&z).unwrap();
        let bz = z[zb[0].start..zb[0].end].to_vec();
        for whole in [&b, &bz] {
            for cut in [0, 1, 2, 5, whole.len() / 2, whole.len() - 1] {
                assert!(
                    decode(first, n, &refs, &whole[..cut]).is_err(),
                    "cut at {cut}"
                );
            }
            let mut x = 12345u64;
            for i in 0..300 {
                let mut f = whole.clone();
                x = x
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let at = if i < 40 {
                    i % 12
                } else {
                    (x >> 33) as usize % f.len()
                };
                f[at] ^= 1 << (x % 8);
                let _ = decode(first, n, &refs, &f);
            }
        }
        let raw = |ops: &[u8], scalars: &[u8], places: &[u8], ranks: &[u8]| {
            block(RAW, [ops, scalars, places, ranks], 0)
        };
        let c = RefCtx { tag: 3, field: 0 };
        // An unknown codec, an unknown outcome.
        let mut bad = raw(&[OP_RANK], &[], &[], &[0]);
        bad[0] = 7;
        assert!(SegDec::new(&bad, 0, 4).is_err());
        let mut d = SegDec::new(&raw(&[OP_RANK + 1], &[], &[], &[]), 0, 4).unwrap();
        assert!(d.next(c, 0, |_| Ok(0)).is_err());
        // A cache index past the filled entries: the first reference, by rank, fills one entry;
        // the second, of another parent, asks for entry 7.
        let mut d = SegDec::new(&raw(&[OP_RANK, OP_CACHE + 7], &[], &[], &[0]), 0, 4).unwrap();
        assert_eq!(d.next(c, 2, |_| Ok(1)).unwrap(), Ref::Object(1));
        let err = d.next(c, 3, |_| Ok(1)).unwrap_err().to_string();
        assert!(err.contains("cache index"), "{err}");
        // A fresh object's place past the fresh objects: objects 0..3 made, a place of 9.
        let mut d = SegDec::new(&raw(&[OP_FRESH], &[], &[9], &[]), 0, 4).unwrap();
        let err = d.next(c, 3, |_| Ok(0)).unwrap_err().to_string();
        assert!(err.contains("place out of range"), "{err}");
        // A sibling hit with no prediction.
        let mut d = SegDec::new(&raw(&[OP_SIBLING], &[], &[], &[]), 0, 4).unwrap();
        let err = d.next(c, 1, |_| Ok(0)).unwrap_err().to_string();
        assert!(err.contains("sibling"), "{err}");
        // A rank the caller refuses.
        let mut d = SegDec::new(&raw(&[OP_RANK], &[], &[], &[5]), 0, 4).unwrap();
        assert!(d.next(c, 0, |_| Err(corrupt("refused"))).is_err());
        // Streams left over.
        let mut d = SegDec::new(&raw(&[OP_ODD], &[3, 4], &[], &[]), 0, 4).unwrap();
        assert_eq!(d.next(c, 0, |_| Ok(0)).unwrap(), Ref::Scalar(7));
        assert!(d.done().is_err());
        // Parents out of order.
        let mut d = SegDec::new(&b, first, n).unwrap();
        let c0 = refs[0].0;
        let _ = d.next(c0, first + 10, |_| Ok(first));
        assert!(
            d.next(c0, first + 2, |_| Ok(first)).is_err(),
            "a parent before the last"
        );
        // Columns.
        for cut in [0, 1, 2, col.len() - 1] {
            assert!(blocks(&col[..cut]).is_err(), "column cut at {cut}");
        }
        let mut longer = col.clone();
        longer.push(0);
        assert!(blocks(&longer).is_err());
        for n in [0usize, 1, 3, 100] {
            let junk: Vec<u8> = (0..n).map(|i| (i * 37 + 11) as u8).collect();
            let _ = blocks(&junk);
        }
    }
}
