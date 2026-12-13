//! The references column's codec (spec 018 FR12, value store layout 2): each reference is coded
//! by what predicts it best, then context-modeled binary range coding.
//!
//! A value store's references are, per object in id order, its children: other objects (by id)
//! or boxed scalars (raw words, odd). Within a segment of the store, an object reference is
//! coded, in order of preference, as:
//!
//! 1. a *sibling hit*: the target that followed the same previous sibling, in the same field
//!    of the same tag, the last time (a flag, coded only when there is such a prediction);
//! 2. a *cache hit*: one of the eight targets last referenced from the same (tag, field)
//!    context, by its index in that context's move-to-front cache;
//! 3. a *fresh* object: one made in this segment and not referenced yet, by how many such
//!    objects were made after it (objects are made just before their first parent, mostly);
//! 4. otherwise its move-to-front recency rank over every object, the list starting at each
//!    segment with every earlier object at its id (the caller keeps it).
//!
//! Every count (an index, a place, a rank, a scalar) is coded as its bucket, the bit length of
//! `v + 1`, through a 7-level bit tree whose probabilities depend on a context (the referencing
//! object's tag class and field, and for ranks and places the previous one's bucket class); the
//! three bits below the top bit of `v + 1` are modeled per (tag class and field, bucket); the
//! rest go raw. Probabilities are 16-bit, adapting fast at first (1/2, 1/3, ...) and then by
//! 1/32 per bit.
//!
//! A segment's references are one block, coded alone: its models, caches, sibling table and
//! fresh objects start afresh, so segments decode in parallel, and nothing of one segment is
//! read to decode another. Layout: the block count as a varint, then per block its reference
//! count and byte length as varints and its bytes.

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

// ---------------------------------------------------------------------------------------
// The range coder.

const PROB_BITS: u32 = 16;
const ONE: u32 = 1 << PROB_BITS;
/// The slowest adaptation: 1/32 per bit.
const MOVE: u8 = 5;
const TOP: u32 = 1 << 24;

/// A bit's probability of being 0 (in 1/65536ths), and how many bits it has seen (up to
/// [`MOVE`]): its adaptation rate is 1/2, 1/3, ... then 1/32.
#[derive(Clone, Copy)]
struct Prob {
    p: u16,
    n: u8,
}

const HALF: Prob = Prob {
    p: (ONE / 2) as u16,
    n: 0,
};

impl Prob {
    #[inline(always)]
    fn update(&mut self, bit: bool) {
        let s = u32::from(self.n + 1);
        if self.n < MOVE - 1 {
            self.n += 1;
        }
        let p = u32::from(self.p);
        // No clamp is needed: from 1/2, the four fast steps stay within [9,472, 56,064], and a
        // step of 1/32 never moves p below 31 or above 2^16 - 31.
        self.p = (if bit {
            p - (p >> s)
        } else {
            p + ((ONE - p) >> s)
        }) as u16;
    }
}

struct Enc {
    low: u64,
    range: u32,
    cache: u8,
    pending: u64,
    out: Vec<u8>,
}

impl Enc {
    fn new() -> Enc {
        Enc {
            low: 0,
            range: u32::MAX,
            cache: 0,
            pending: 1,
            out: Vec::new(),
        }
    }

    fn shift_low(&mut self) {
        if (self.low as u32) < 0xFF00_0000 || (self.low >> 32) != 0 {
            let carry = (self.low >> 32) as u8;
            let mut b = self.cache;
            while self.pending > 0 {
                self.out.push(b.wrapping_add(carry));
                b = 0xFF;
                self.pending -= 1;
            }
            self.cache = (self.low >> 24) as u8;
        }
        self.pending += 1;
        self.low = (self.low & 0x00FF_FFFF) << 8;
    }

    #[inline(always)]
    fn bit(&mut self, p: &mut Prob, b: bool) {
        let bound = (self.range >> PROB_BITS) * u32::from(p.p);
        if b {
            self.low += u64::from(bound);
            self.range -= bound;
        } else {
            self.range = bound;
        }
        p.update(b);
        while self.range < TOP {
            self.range <<= 8;
            self.shift_low();
        }
    }

    fn raw(&mut self, v: u64, n: u32) {
        for i in (0..n).rev() {
            self.range >>= 1;
            if (v >> i) & 1 == 1 {
                self.low += u64::from(self.range);
            }
            while self.range < TOP {
                self.range <<= 8;
                self.shift_low();
            }
        }
    }

    fn finish(mut self) -> Vec<u8> {
        for _ in 0..5 {
            self.shift_low();
        }
        self.out
    }
}

/// The decoder reads zeros past its bytes: a block cut short gives wrong values (which the
/// checks of [`SegDec::next`] or its caller catch), never a panic.
struct Dec<'a> {
    b: &'a [u8],
    i: usize,
    range: u32,
    code: u32,
}

impl<'a> Dec<'a> {
    fn new(b: &'a [u8]) -> Dec<'a> {
        let mut d = Dec {
            b,
            i: 1,
            range: u32::MAX,
            code: 0,
        };
        for _ in 0..4 {
            d.code = (d.code << 8) | u32::from(d.byte());
        }
        d
    }

    #[inline(always)]
    fn byte(&mut self) -> u8 {
        let c = self.b.get(self.i).copied().unwrap_or(0);
        self.i += 1;
        c
    }

    #[inline(always)]
    fn bit(&mut self, p: &mut Prob) -> bool {
        let bound = (self.range >> PROB_BITS) * u32::from(p.p);
        let b = if self.code < bound {
            self.range = bound;
            false
        } else {
            self.code -= bound;
            self.range -= bound;
            true
        };
        p.update(b);
        while self.range < TOP {
            self.range <<= 8;
            self.code = (self.code << 8) | u32::from(self.byte());
        }
        b
    }

    fn raw(&mut self, n: u32) -> u64 {
        let mut v = 0u64;
        for _ in 0..n {
            self.range >>= 1;
            let b = self.code >= self.range;
            if b {
                self.code -= self.range;
            }
            v = (v << 1) | u64::from(b);
            while self.range < TOP {
                self.range <<= 8;
                self.code = (self.code << 8) | u32::from(self.byte());
            }
        }
        v
    }
}

// ---------------------------------------------------------------------------------------
// The models.

/// Mantissa bits modeled per (context, bucket).
const MODELED: u32 = 3;
/// Buckets: 0 (the value `u64::MAX`, whose `v + 1` wraps to 0), 1..=64 (the bit length of
/// `v + 1`), and [`EVEN`] (a scalar whose raw word is even, its 64 bits raw).
const BUCKETS: usize = 66;
const EVEN: u32 = 65;
/// (tag class, field) contexts.
const SC: usize = 64 * 16;
/// Entries of a context's cache of recent targets.
const CACHE: usize = 8;

/// A tag's class: constructor tags below 48 as they are, the special objects (arrays, strings,
/// bignums, thunks, …, tags 244 on) after them, the rare constructors past 47 together.
#[inline(always)]
fn tag_class(t: u8) -> usize {
    match t {
        0..=47 => usize::from(t),
        244.. => 48 + usize::from(t - 244),
        _ => 63,
    }
}

#[inline(always)]
fn bucket_of(v: u64) -> u32 {
    64 - v.wrapping_add(1).leading_zeros()
}

#[inline(always)]
fn class(b: u32) -> usize {
    match b {
        0..=1 => 0,
        2 => 1,
        3 => 2,
        4..=5 => 3,
        6..=8 => 4,
        9..=12 => 5,
        13..=18 => 6,
        _ => 7,
    }
}

#[inline(always)]
fn sc_of(c: RefCtx) -> usize {
    tag_class(c.tag) << 4 | usize::from(c.field.min(15))
}

/// Counts: a bucket tree per context (`ctxs` of them), mantissa trees per (tag class and field,
/// bucket).
struct Counts {
    tree: Vec<Prob>,
    mant: Vec<Prob>,
    /// Contexts per (tag class, field): the tree context is `sc << shift | extra`.
    shift: u32,
}

impl Counts {
    fn new(shift: u32) -> Counts {
        Counts {
            tree: vec![HALF; (SC << shift) * 128],
            mant: vec![HALF; (SC * BUCKETS) << MODELED],
            shift,
        }
    }

    fn put(&mut self, e: &mut Enc, ctx: usize, v: u64, even: bool) -> u32 {
        let b = if even { EVEN } else { bucket_of(v) };
        let t = &mut self.tree[ctx * 128..ctx * 128 + 128];
        let mut node = 1usize;
        for i in (0..7).rev() {
            let bit = (b >> i) & 1 == 1;
            e.bit(&mut t[node], bit);
            node = node * 2 + usize::from(bit);
        }
        if even {
            e.raw(v, 64);
            return b;
        }
        if b <= 1 {
            return b;
        }
        let x = v.wrapping_add(1);
        let nb = b - 1;
        let m = nb.min(MODELED);
        let base = ((ctx >> self.shift) * BUCKETS + b as usize) << MODELED;
        let mt = &mut self.mant[base..base + (1 << MODELED)];
        let mut node = 1usize;
        for i in 0..m {
            let bit = (x >> (nb - 1 - i)) & 1 == 1;
            e.bit(&mut mt[node], bit);
            node = node * 2 + usize::from(bit);
        }
        if nb > m {
            e.raw(x & ((1u64 << (nb - m)) - 1), nb - m);
        }
        b
    }

    /// The next value and its bucket; `None` for a bucket no encoder writes.
    fn get(&mut self, d: &mut Dec<'_>, ctx: usize) -> Option<(u64, u32)> {
        let t = &mut self.tree[ctx * 128..ctx * 128 + 128];
        let mut node = 1usize;
        for _ in 0..7 {
            let bit = d.bit(&mut t[node]);
            node = node * 2 + usize::from(bit);
        }
        let b = (node - 128) as u32;
        match b {
            0 => return Some((u64::MAX, 0)),
            1 => return Some((0, 1)),
            EVEN => return Some((d.raw(64), EVEN)),
            66.. => return None,
            _ => {}
        }
        let nb = b - 1;
        let m = nb.min(MODELED);
        let base = ((ctx >> self.shift) * BUCKETS + b as usize) << MODELED;
        let mt = &mut self.mant[base..base + (1 << MODELED)];
        let mut node = 1usize;
        let mut x: u64 = 1;
        for _ in 0..m {
            let bit = d.bit(&mut mt[node]);
            node = node * 2 + usize::from(bit);
            x = (x << 1) | u64::from(bit);
        }
        if nb > m {
            x = (x << (nb - m)) | d.raw(nb - m);
        }
        Some((x - 1, b))
    }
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

/// The models and predictors of one segment, the same on both sides.
struct State {
    kind: Vec<Prob>,
    scalars: Counts,
    ranks: Counts,
    places: Counts,
    sib_hit: Vec<Prob>,
    cache_hit: Vec<Prob>,
    cache_idx: Vec<Prob>,
    fresh_flag: Vec<Prob>,
    caches: Vec<[u32; CACHE]>,
    filled: Vec<u8>,
    last_sib: Vec<bool>,
    last_hit: Vec<bool>,
    /// (tag, field, the previous sibling's target) → the target that followed it last.
    sib: FxHashMap<u64, u32>,
    fresh: Fresh,
    /// The segment's first object, and the first not made yet.
    first: u32,
    made: u32,
    /// The parent of the previous reference, and that reference's target.
    parent: u32,
    prev_target: u32,
    prev_rank: u32,
    prev_place: u32,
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
            kind: vec![HALF; SC],
            scalars: Counts::new(0),
            ranks: Counts::new(3),
            places: Counts::new(3),
            sib_hit: vec![HALF; SC * 2],
            cache_hit: vec![HALF; SC * 2],
            cache_idx: vec![HALF; SC * CACHE],
            fresh_flag: vec![HALF; SC * 2],
            caches: vec![[0; CACHE]; SC],
            filled: vec![0; SC],
            last_sib: vec![false; SC],
            last_hit: vec![false; SC],
            sib: FxHashMap::with_capacity_and_hasher(objects * 2, Default::default()),
            fresh: Fresh::new(objects),
            first,
            made: first,
            parent: u32::MAX,
            prev_target: NO_SIBLING,
            prev_rank: 0,
            prev_place: 0,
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

    /// After an object reference to `t`: the cache (miss: `t` in front) and the sibling table (a
    /// fresh object was taken from the fresh ones before).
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
    e: Enc,
    s: State,
    refs: usize,
}

impl SegEnc {
    /// A segment whose objects are `first..first + objects`.
    pub fn new(first: u32, objects: usize) -> SegEnc {
        SegEnc {
            e: Enc::new(),
            s: State::new(first, objects),
            refs: 0,
        }
    }

    /// A boxed scalar (its raw word `w`), a child of `parent`.
    pub fn scalar(&mut self, c: RefCtx, parent: u32, w: u64) {
        self.s.enter(parent).expect("parents in order");
        let sc = sc_of(c);
        self.e.bit(&mut self.s.kind[sc], true);
        if w & 1 == 1 {
            self.s.scalars.put(&mut self.e, sc, w >> 1, false);
        } else {
            self.s.scalars.put(&mut self.e, sc, w, true);
        }
        self.refs += 1;
    }

    /// The object `t`, a child of `parent`, at move-to-front rank `rank` (which a decoder's
    /// caller resolves the same way).
    pub fn object(&mut self, c: RefCtx, parent: u32, t: u32, rank: u64) {
        let prev = self.s.enter(parent).expect("parents in order");
        let sc = sc_of(c);
        let (e, s) = (&mut self.e, &mut self.s);
        e.bit(&mut s.kind[sc], false);
        self.refs += 1;
        // 1. The sibling prediction.
        if let Some(&p) = s.sib.get(&sib_key(c, prev)) {
            let hit = p == t;
            e.bit(&mut s.sib_hit[sc * 2 + usize::from(s.last_sib[sc])], hit);
            s.last_sib[sc] = hit;
            if hit {
                let k = s.caches[sc][..usize::from(s.filled[sc])]
                    .iter()
                    .position(|&x| x == t);
                s.record(sc, c, prev, t, k);
                return;
            }
        }
        // 2. The context's cache.
        let filled = usize::from(s.filled[sc]);
        if filled > 0 {
            let k = s.caches[sc][..filled].iter().position(|&x| x == t);
            e.bit(
                &mut s.cache_hit[sc * 2 + usize::from(s.last_hit[sc])],
                k.is_some(),
            );
            s.last_hit[sc] = k.is_some();
            if let Some(k) = k {
                let mut node = 1usize;
                for i in (0..3).rev() {
                    let bit = (k >> i) & 1 == 1;
                    e.bit(&mut s.cache_idx[sc * CACHE + node], bit);
                    node = node * 2 + usize::from(bit);
                }
                s.record(sc, c, prev, t, Some(k));
                return;
            }
        }
        // 3. A fresh object, by the fresh objects made after it.
        let fresh = s.is_fresh(t);
        if s.fresh.total() > 0 {
            e.bit(
                &mut s.fresh_flag[sc * 2 + usize::from(s.prev_place > 0)],
                fresh,
            );
        }
        if fresh {
            let after = s.fresh.take(t - s.first);
            let b = s
                .places
                .put(e, sc << 3 | class(s.prev_place), u64::from(after), false);
            s.prev_place = b.max(1);
            s.record(sc, c, prev, t, None);
            return;
        }
        s.prev_place = 0;
        // 4. Its rank.
        s.prev_rank = s.ranks.put(e, sc << 3 | class(s.prev_rank), rank, false);
        s.record(sc, c, prev, t, None);
    }

    /// The block's references and bytes.
    pub fn finish(self) -> (usize, Vec<u8>) {
        (self.refs, self.e.finish())
    }
}

/// The decoder of one segment's references (one block).
pub struct SegDec<'a> {
    d: Dec<'a>,
    s: State,
}

impl<'a> SegDec<'a> {
    /// The block `bytes` of a segment whose objects are `first..first + objects`.
    pub fn new(bytes: &'a [u8], first: u32, objects: usize) -> SegDec<'a> {
        SegDec {
            d: Dec::new(bytes),
            s: State::new(first, objects),
        }
    }

    /// The next reference, a child of `parent` in context `c`; `rank` resolves a move-to-front
    /// rank to its object (or refuses it). The caller moves the object to the front, whichever
    /// way it was coded.
    pub fn next(
        &mut self,
        c: RefCtx,
        parent: u32,
        rank: impl FnOnce(u64) -> Result<u32>,
    ) -> Result<Ref> {
        let prev = self.s.enter(parent)?;
        let sc = sc_of(c);
        let (d, s) = (&mut self.d, &mut self.s);
        if d.bit(&mut s.kind[sc]) {
            let (v, b) = s
                .scalars
                .get(d, sc)
                .ok_or_else(|| corrupt("a bad bucket"))?;
            return Ok(Ref::Scalar(if b == EVEN { v } else { v << 1 | 1 }));
        }
        // 1. The sibling prediction.
        if let Some(&p) = s.sib.get(&sib_key(c, prev)) {
            let hit = d.bit(&mut s.sib_hit[sc * 2 + usize::from(s.last_sib[sc])]);
            s.last_sib[sc] = hit;
            if hit {
                let k = s.caches[sc][..usize::from(s.filled[sc])]
                    .iter()
                    .position(|&x| x == p);
                s.record(sc, c, prev, p, k);
                return Ok(Ref::Object(p));
            }
        }
        // 2. The context's cache.
        let filled = usize::from(s.filled[sc]);
        if filled > 0 {
            let hit = d.bit(&mut s.cache_hit[sc * 2 + usize::from(s.last_hit[sc])]);
            s.last_hit[sc] = hit;
            if hit {
                let mut node = 1usize;
                for _ in 0..3 {
                    let bit = d.bit(&mut s.cache_idx[sc * CACHE + node]);
                    node = node * 2 + usize::from(bit);
                }
                let k = node - CACHE;
                if k >= filled {
                    return Err(corrupt("a cache index out of range"));
                }
                let t = s.caches[sc][k];
                s.record(sc, c, prev, t, Some(k));
                return Ok(Ref::Object(t));
            }
        }
        // 3. A fresh object.
        let fresh =
            s.fresh.total() > 0 && d.bit(&mut s.fresh_flag[sc * 2 + usize::from(s.prev_place > 0)]);
        if fresh {
            let (after, b) = s
                .places
                .get(d, sc << 3 | class(s.prev_place))
                .ok_or_else(|| corrupt("a bad bucket"))?;
            if b == EVEN || after >= u64::from(s.fresh.total()) {
                return Err(corrupt("a fresh object's place out of range"));
            }
            let t = s.first + s.fresh.take_at(after as u32);
            s.prev_place = b.max(1);
            s.record(sc, c, prev, t, None);
            return Ok(Ref::Object(t));
        }
        s.prev_place = 0;
        // 4. Its rank.
        let (r, b) = s
            .ranks
            .get(d, sc << 3 | class(s.prev_rank))
            .ok_or_else(|| corrupt("a bad bucket"))?;
        if b == EVEN {
            return Err(corrupt("an even word as a rank"));
        }
        s.prev_rank = b;
        let t = rank(r)?;
        s.record(sc, c, prev, t, None);
        Ok(Ref::Object(t))
    }

    /// Checks that the block was read to its end (and no further than a coder's flush).
    pub fn done(&self) -> Result<()> {
        if self.d.i > self.d.b.len() + 8 {
            return Err(corrupt("a block cut short"));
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
        let mut d = SegDec::new(b, first, n);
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

    /// spec 018 FR12: a segment's references decode to what was coded (sibling and cache hits,
    /// fresh objects, ranks, scalars alike), for segments that start at 0 and past it, and a
    /// column of blocks gives back their counts and bytes.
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
            let col = assemble(&[(refs.len(), b.clone()), (0, Vec::new())]);
            let blk = blocks(&col).unwrap();
            assert_eq!(blk.len(), 2);
            assert_eq!(&col[blk[0].start..blk[0].end], &b[..]);
            assert_eq!((blk[0].refs, blk[1].refs), (refs.len(), 0));
            assert_eq!(count(&col).unwrap(), refs.len());
        }
    }

    /// spec 003 FR14: a malformed block is refused (or decodes to values the caller checks),
    /// never a panic: cut short, its bytes flipped, a cache index or a fresh object's place out
    /// of range, a rank the caller refuses, parents out of order; and a malformed column is
    /// refused.
    #[test]
    fn malformed_reference_columns_are_refused() {
        let (first, n) = (100u32, 3000usize);
        let refs = sample(first, n, 7);
        let b = encode(first, n, &refs);
        for cut in [0, 1, 2, 5, b.len() / 2] {
            assert!(decode(first, n, &refs, &b[..cut]).is_err(), "cut at {cut}");
        }
        let mut x = 12345u64;
        for i in 0..300 {
            let mut f = b.clone();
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
        // A cache index past the filled entries. The first reference (objects 0 and 1 made, fresh)
        // is coded by rank as object 1, which fills one cache entry and the sibling table; the
        // second, of another parent, misses the sibling prediction and hits the cache at index 7.
        {
            let c = RefCtx { tag: 3, field: 0 };
            let sc = sc_of(c);
            let (mut e, mut s) = (Enc::new(), State::new(0, 4));
            e.bit(&mut s.kind[sc], false);
            e.bit(&mut s.fresh_flag[sc * 2], false);
            s.ranks.put(&mut e, sc << 3, 0, false);
            e.bit(&mut s.kind[sc], false);
            e.bit(&mut s.sib_hit[sc * 2], false);
            e.bit(&mut s.cache_hit[sc * 2], true);
            let mut node = 1usize;
            for i in (0..3).rev() {
                let bit = (7 >> i) & 1 == 1;
                e.bit(&mut s.cache_idx[sc * CACHE + node], bit);
                node = node * 2 + usize::from(bit);
            }
            let bytes = e.finish();
            let mut d = SegDec::new(&bytes, 0, 4);
            assert_eq!(d.next(c, 2, |_| Ok(1)).unwrap(), Ref::Object(1));
            let err = d.next(c, 3, |_| Ok(1)).unwrap_err().to_string();
            assert!(err.contains("cache index"), "{err}");
        }
        // A fresh object's place past the fresh objects: objects 0..3 made, a place of 9.
        {
            let (mut e, mut s) = (Enc::new(), State::new(0, 4));
            let c = RefCtx { tag: 5, field: 1 };
            let sc = sc_of(c);
            e.bit(&mut s.kind[sc], false);
            e.bit(&mut s.fresh_flag[sc * 2], true);
            s.places.put(&mut e, sc << 3, 9, false);
            let bytes = e.finish();
            let mut d = SegDec::new(&bytes, 0, 4);
            let err = d.next(c, 3, |_| Ok(0)).unwrap_err().to_string();
            assert!(err.contains("place out of range"), "{err}");
        }
        // A rank the caller refuses is refused, and parents out of order.
        {
            let (mut e, mut s) = (Enc::new(), State::new(0, 4));
            let c = RefCtx { tag: 1, field: 0 };
            let sc = sc_of(c);
            e.bit(&mut s.kind[sc], false);
            s.ranks.put(&mut e, sc << 3, 5, false);
            let bytes = e.finish();
            let mut d = SegDec::new(&bytes, 0, 4);
            assert!(d.next(c, 0, |_| Err(corrupt("refused"))).is_err());
        }
        let mut d = SegDec::new(&b, first, n);
        let c0 = refs[0].0;
        let _ = d.next(c0, first + 10, |_| Ok(first));
        assert!(
            d.next(c0, first + 2, |_| Ok(first)).is_err(),
            "a parent before the last"
        );
        // Columns.
        let col = assemble(&[(refs.len(), b.clone())]);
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
