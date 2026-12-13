//! The references column's codec: context-modeled binary range coding.
//!
//! A value store's references (each object's children, in emit order) are move-to-front
//! recency ranks of objects, and boxed scalars (raw words, odd). Each value is coded as its
//! bucket, the bit length of `v + 1`, through a 7-level bit tree whose probabilities depend on
//! a context: for a rank, the referencing object's tag, the field's index and the previous
//! rank's bucket class; for a scalar, the tag and field. The three bits below the top bit of
//! `v + 1` are modeled per (context, bucket); the rest go raw. Probabilities are 11-bit and
//! adapt by 1/32 per bit, as in LZMA.
//!
//! The column is cut into blocks of [`BLOCK`] references, each coded alone (its models start
//! afresh), so blocks decode in parallel. Layout: the block count as a varint, then per block
//! its reference count and byte length as varints and its bytes. The decoder is given every
//! reference's context up front (the store's other columns give them), and refuses a column
//! whose blocks do not add up to it, or that is cut short.

use crate::error::{Error, Result};

/// References per block.
pub const BLOCK: usize = 1 << 20;

/// The context of a reference: the referencing object's tag and the field's index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefCtx {
    pub tag: u8,
    pub field: u8,
}

/// A reference: an object's recency rank, or a boxed scalar as its raw (odd) word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ref {
    Rank(u64),
    Scalar(u64),
}

fn corrupt(m: &str) -> Error {
    Error::Corrupt(format!("references column: {m}"))
}

// ---------------------------------------------------------------------------------------
// The range coder.

const PROB_BITS: u32 = 11;
const ONE: u32 = 1 << PROB_BITS;
const MOVE: u32 = 5;
const HALF: u16 = (ONE / 2) as u16;
const TOP: u32 = 1 << 24;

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
    fn bit(&mut self, p: &mut u16, b: bool) {
        let bound = (self.range >> PROB_BITS) * u32::from(*p);
        if b {
            self.low += u64::from(bound);
            self.range -= bound;
            *p -= (u32::from(*p) >> MOVE) as u16;
        } else {
            self.range = bound;
            *p += ((ONE - u32::from(*p)) >> MOVE) as u16;
        }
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

/// The decoder reads zeros past its bytes: a column cut short gives wrong values (which the
/// caller's checks or [`decode`]'s length check catch), never a panic.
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
    fn bit(&mut self, p: &mut u16) -> bool {
        let bound = (self.range >> PROB_BITS) * u32::from(*p);
        let b = if self.code < bound {
            self.range = bound;
            *p += ((ONE - u32::from(*p)) >> MOVE) as u16;
            false
        } else {
            self.code -= bound;
            self.range -= bound;
            *p -= (u32::from(*p) >> MOVE) as u16;
            true
        };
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
// The model.

/// Mantissa bits modeled per (context, bucket).
const MODELED: u32 = 3;
/// Buckets: 0 (the value `u64::MAX`, whose `v + 1` wraps to 0), 1..=64 (the bit length of
/// `v + 1`), and [`EVEN`] (a scalar whose raw word is even, its 64 bits raw).
const BUCKETS: usize = 66;
const EVEN: u32 = 65;
/// Rank contexts: tag class (64) x field (16) x previous bucket class (8); scalar contexts: tag
/// class x field.
const RANK_CTX: usize = 64 * 16 * 8;
const SCALAR_CTX: usize = 64 * 16;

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

struct Model {
    /// Bucket trees: 128 nodes per context.
    tree: Vec<u16>,
    /// Mantissa trees: `1 << MODELED` nodes per (context, bucket).
    mant: Vec<u16>,
}

impl Model {
    fn new(ctxs: usize) -> Model {
        Model {
            tree: vec![HALF; ctxs * 128],
            mant: vec![HALF; ctxs * BUCKETS << MODELED],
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
        let base = (ctx * BUCKETS + b as usize) << MODELED;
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
        let base = (ctx * BUCKETS + b as usize) << MODELED;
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

#[inline(always)]
fn rank_ctx(c: RefCtx, prev: u32) -> usize {
    ((tag_class(c.tag) << 4 | usize::from(c.field.min(15))) << 3) | class(prev)
}

#[inline(always)]
fn scalar_ctx(c: RefCtx) -> usize {
    tag_class(c.tag) << 4 | usize::from(c.field.min(15))
}

fn encode_block(ctx: &[RefCtx], refs: &[Ref]) -> Vec<u8> {
    let mut e = Enc::new();
    let (mut ranks, mut scalars) = (Model::new(RANK_CTX), Model::new(SCALAR_CTX));
    let mut kind = vec![HALF; SCALAR_CTX];
    let mut prev = 0u32;
    for (&c, &r) in ctx.iter().zip(refs) {
        // The kind (a rank or a scalar) first, under (tag, field).
        e.bit(&mut kind[scalar_ctx(c)], matches!(r, Ref::Scalar(_)));
        match r {
            Ref::Rank(v) => prev = ranks.put(&mut e, rank_ctx(c, prev), v, false),
            // A raw word is odd (`n << 1 | 1`): its upper 63 bits are coded; an even one whole.
            Ref::Scalar(w) if w & 1 == 1 => {
                scalars.put(&mut e, scalar_ctx(c), w >> 1, false);
            }
            Ref::Scalar(w) => {
                scalars.put(&mut e, scalar_ctx(c), w, true);
            }
        }
    }
    e.finish()
}

/// Decodes one block of references with contexts `ctx`.
fn decode_block(bytes: &[u8], ctx: &[RefCtx]) -> Result<Vec<Ref>> {
    let mut d = Dec::new(bytes);
    let (mut ranks, mut scalars) = (Model::new(RANK_CTX), Model::new(SCALAR_CTX));
    let mut kind = vec![HALF; SCALAR_CTX];
    let mut prev = 0u32;
    let mut out = Vec::with_capacity(ctx.len());
    for &c in ctx {
        let is_scalar = d.bit(&mut kind[scalar_ctx(c)]);
        if is_scalar {
            let (v, b) = scalars
                .get(&mut d, scalar_ctx(c))
                .ok_or_else(|| corrupt("a bad bucket"))?;
            out.push(Ref::Scalar(if b == EVEN { v } else { v << 1 | 1 }));
        } else {
            let (v, b) = ranks
                .get(&mut d, rank_ctx(c, prev))
                .ok_or_else(|| corrupt("a bad bucket"))?;
            if b == EVEN {
                return Err(corrupt("an even word as a rank"));
            }
            prev = b;
            out.push(Ref::Rank(v));
        }
    }
    // The decoder reads at most a few bytes past what the encoder wrote.
    if d.i > bytes.len() + 8 {
        return Err(corrupt("a block cut short"));
    }
    Ok(out)
}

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

/// The references `refs` (with contexts `ctx`, as many) as the column's bytes.
pub fn encode(ctx: &[RefCtx], refs: &[Ref]) -> Vec<u8> {
    encode_blocks(ctx, refs, BLOCK)
}

/// [`encode`] with no block crossing one of `cuts` (reference indexes, ascending): each range
/// between them coded in blocks of its own, so that a decoder of the range needs no other block.
pub fn encode_split(ctx: &[RefCtx], refs: &[Ref], cuts: &[usize]) -> Vec<u8> {
    use rayon::prelude::*;
    assert_eq!(ctx.len(), refs.len(), "one context per reference");
    let mut ranges = Vec::new();
    let mut bounds: Vec<usize> = cuts
        .iter()
        .copied()
        .filter(|&c| c > 0 && c < refs.len())
        .collect();
    bounds.push(refs.len());
    let mut at = 0;
    for b in bounds {
        while at < b {
            let end = (at + BLOCK).min(b);
            ranges.push((at, end));
            at = end;
        }
    }
    let blocks: Vec<Vec<u8>> = ranges
        .par_iter()
        .map(|&(s, e)| encode_block(&ctx[s..e], &refs[s..e]))
        .collect();
    let mut out = Vec::new();
    put_var(&mut out, blocks.len() as u64);
    for (&(s, e), b) in ranges.iter().zip(&blocks) {
        put_var(&mut out, (e - s) as u64);
        put_var(&mut out, b.len() as u64);
        out.extend_from_slice(b);
    }
    out
}

/// [`encode`] with blocks of `block` references (at most [`BLOCK`]).
fn encode_blocks(ctx: &[RefCtx], refs: &[Ref], block: usize) -> Vec<u8> {
    use rayon::prelude::*;
    assert_eq!(ctx.len(), refs.len(), "one context per reference");
    assert!(block > 0 && block <= BLOCK);
    let blocks: Vec<Vec<u8>> = ctx
        .par_chunks(block)
        .zip(refs.par_chunks(block))
        .map(|(c, r)| encode_block(c, r))
        .collect();
    let mut out = Vec::new();
    put_var(&mut out, blocks.len() as u64);
    for (i, b) in blocks.iter().enumerate() {
        let n = block.min(refs.len() - i * block);
        put_var(&mut out, n as u64);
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

/// The blocks of a column (from [`encode`]), from its headers alone, each checked to lie inside it
/// and the last to end it. A malformed column is refused.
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
        if n == 0 || n > BLOCK as u64 {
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

/// The references of the block `b` of the column `bytes`, whose contexts are `ctx` (as many as the
/// block holds).
pub fn decode_one(bytes: &[u8], b: &Block, ctx: &[RefCtx]) -> Result<Vec<Ref>> {
    if ctx.len() != b.refs {
        return Err(corrupt("a block's contexts"));
    }
    decode_block(&bytes[b.start..b.end], ctx)
}

/// How many references a column (from [`encode`]) holds, from its block headers alone (so that a
/// decoder can bound the contexts it builds before building them). A malformed column is refused.
pub fn count(bytes: &[u8]) -> Result<usize> {
    let mut pos = 0;
    let nblocks = get_var(bytes, &mut pos)?;
    let mut total = 0usize;
    for _ in 0..nblocks {
        let n = get_var(bytes, &mut pos)?;
        let len = get_var(bytes, &mut pos)?;
        if n == 0 || n > BLOCK as u64 {
            return Err(corrupt("a block's reference count"));
        }
        pos = usize::try_from(len)
            .ok()
            .and_then(|l| pos.checked_add(l))
            .filter(|&e| e <= bytes.len())
            .ok_or_else(|| corrupt("a block cut short"))?;
        total += n as usize;
    }
    Ok(total)
}

/// The references of a column (from [`encode`]) whose contexts are `ctx`, its blocks decoded in
/// parallel. A column whose blocks do not hold `ctx.len()` references, or that is cut short or
/// malformed, is refused.
pub fn decode(bytes: &[u8], ctx: &[RefCtx]) -> Result<Vec<Ref>> {
    use rayon::prelude::*;
    let mut pos = 0;
    let nblocks = get_var(bytes, &mut pos)?;
    // Every block holds at least one reference.
    if nblocks > ctx.len() as u64 {
        return Err(corrupt("too many blocks"));
    }
    let mut spans: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(nblocks as usize);
    let mut at = 0usize;
    for _ in 0..nblocks {
        let n = get_var(bytes, &mut pos)?;
        let len = get_var(bytes, &mut pos)?;
        if n == 0 || n > BLOCK as u64 {
            return Err(corrupt("a block's reference count"));
        }
        let (n, len) = (
            n as usize,
            usize::try_from(len).map_err(|_| corrupt("a block's length"))?,
        );
        let end = pos
            .checked_add(len)
            .filter(|&e| e <= bytes.len())
            .ok_or_else(|| corrupt("a block cut short"))?;
        let stop = at
            .checked_add(n)
            .filter(|&s| s <= ctx.len())
            .ok_or_else(|| corrupt("more references than contexts"))?;
        spans.push((pos, end, at, stop));
        pos = end;
        at = stop;
    }
    if at != ctx.len() {
        return Err(corrupt("fewer references than contexts"));
    }
    if pos != bytes.len() {
        return Err(corrupt("bytes after the last block"));
    }
    let parts: Vec<Vec<Ref>> = spans
        .par_iter()
        .map(|&(s, e, a, b)| decode_block(&bytes[s..e], &ctx[a..b]))
        .collect::<Result<_>>()?;
    Ok(parts.concat())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deterministic sample: ranks mostly small, some large, `u64::MAX`; scalars odd and even.
    fn sample(n: usize, seed: u64) -> (Vec<RefCtx>, Vec<Ref>) {
        let mut x = seed;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let (mut ctx, mut refs) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for i in 0..n {
            let r = next();
            ctx.push(RefCtx {
                tag: (r % 7) as u8 * 31,
                field: (r >> 8) as u8 % 20,
            });
            refs.push(match r >> 56 {
                0..=199 => Ref::Rank((r >> 20) % (1 + (r >> 40) % 64)),
                200..=239 => Ref::Rank(r >> (r % 64)),
                240..=245 => Ref::Scalar((r >> 3) << 1 | 1),
                246..=250 => Ref::Scalar(r & !1),
                251 => Ref::Rank(u64::MAX),
                252 => Ref::Scalar(u64::MAX),
                _ => Ref::Rank(i as u64),
            });
        }
        (ctx, refs)
    }

    /// spec 018 FR10: the references column's codec gives back every reference, across block
    /// boundaries, ranks and scalars (odd and even words, the largest values) alike.
    #[test]
    fn references_round_trip() {
        for (n, block) in [
            (0, BLOCK),
            (1, BLOCK),
            (5000, BLOCK),
            (999, 1000),
            (1000, 1000),
            (1001, 1000),
            (20_017, 1000),
        ] {
            let (ctx, refs) = sample(n, 0x9e37_79b9_7f4a_7c15 ^ n as u64);
            let bytes = encode_blocks(&ctx, &refs, block);
            assert_eq!(decode(&bytes, &ctx).expect("decodes"), refs, "n = {n}");
        }
    }

    /// spec 003 FR14: a malformed references column is refused (or decodes to values the
    /// caller checks), never a panic: cut short, extended, its block index broken, its bytes
    /// flipped, or with other contexts.
    #[test]
    fn malformed_reference_columns_are_refused() {
        let (ctx, refs) = sample(4500, 7);
        let bytes = encode_blocks(&ctx, &refs, 1000);
        for cut in [0, 1, 2, 5, bytes.len() / 2, bytes.len() - 1] {
            assert!(decode(&bytes[..cut], &ctx).is_err(), "cut at {cut}");
        }
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(decode(&longer, &ctx).is_err());
        assert!(decode(&bytes, &ctx[..ctx.len() - 1]).is_err());
        let mut more = ctx.clone();
        more.push(RefCtx { tag: 0, field: 0 });
        assert!(decode(&bytes, &more).is_err());
        // The block count, a block's count and length, and the coded bytes, changed.
        let mut x = 12345u64;
        for i in 0..400 {
            let mut b = bytes.clone();
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let at = if i < 40 {
                i % 12
            } else {
                (x >> 33) as usize % b.len()
            };
            b[at] ^= 1 << (x % 8);
            let _ = decode(&b, &ctx);
        }
        // Junk.
        for n in [0usize, 1, 3, 100] {
            let junk: Vec<u8> = (0..n).map(|i| (i * 37 + 11) as u8).collect();
            let _ = decode(&junk, &ctx);
        }
    }
}

#[cfg(test)]
mod bench {
    use super::*;

    /// Sizes and speeds on a `slean-db values --dump-refs` file named by `REFDUMP` (12 bytes per
    /// reference: tag, field, formula, kind, u64 value; a scalar's value is its raw word).
    #[test]
    #[ignore]
    fn refdump_sizes_and_speeds() {
        let Ok(path) = std::env::var("REFDUMP") else {
            return;
        };
        let b = std::fs::read(&path).expect("read the dump");
        let (mut ctx, mut refs) = (Vec::new(), Vec::new());
        for c in b.chunks_exact(12) {
            ctx.push(RefCtx {
                tag: c[0],
                field: c[1],
            });
            let v = u64::from_le_bytes(c[4..12].try_into().unwrap());
            refs.push(if c[3] == 0 {
                Ref::Rank(v)
            } else {
                Ref::Scalar(v << 1 | 1)
            });
        }
        let t = std::time::Instant::now();
        let bytes = encode(&ctx, &refs);
        let te = t.elapsed().as_secs_f64();
        let t = std::time::Instant::now();
        let back = decode(&bytes, &ctx).expect("decodes");
        let td = t.elapsed().as_secs_f64();
        assert_eq!(back, refs);
        println!(
            "{path}: {} references -> {} bytes; encode {te:.2} s, decode {td:.2} s (parallel blocks)",
            refs.len(),
            bytes.len()
        );
    }
}
