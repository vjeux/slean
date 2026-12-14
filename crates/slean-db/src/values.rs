//! The value store (spec 018 FR12): every module part of a closure as one hash-consed,
//! pointer-free object graph, from which each part is re-compacted to the bytes of its `.olean`
//! file (slean-olean's port of Lean's compactor), so that a database can stand in for the module
//! files themselves.
//!
//! Objects are numbered in first-occurrence order (modules in closure order, each part's objects
//! in address order: children first) and hash-consed by content: identical objects anywhere in the
//! closure are stored once (Lean's compactor shares identical objects within a file the same way,
//! so a part re-compacted from the shared graph has the file's exact bytes), except bignums, which
//! Lean's compactor never shares. Each distinct object is encoded once, in three columns:
//! - `lens`: `len << 5 | formula` per object, `len` the length of its body and `formula` the cached
//!   field Lean computes from the children (a `Name`'s hash, a `Level`'s or an `Expr`'s data) that
//!   the body leaves out because Lean's own formula gives it back ([`derive`]), or 0;
//! - `bodies`: what the object's layout does not imply: a constructor's tag, field count and
//!   scalars; an array's length; a scalar array's element size, length and data; a string's bytes;
//!   a bignum's sign and limbs; a thunk's tag;
//! - `refs`: its children in order: a boxed scalar as its word (`n << 1 | 1`: odd), an object as `rank << 1`, its
//!   move-to-front rank (how many distinct objects were made or referenced since it last was,
//!   which [`decode`] replays over the same Fenwick tree: no table of ids is stored).
//!
//! A module table gives each module's name, the header of its parts and each part's root.

use crate::error::{Error, Result};
use crate::refcode::{self, Ref, RefCtx};
use rustc_hash::FxHashMap;
use slean_olean::closure::{ClosureModule, ModName};
use slean_olean::image::{
    Obj, TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_SCALAR_ARRAY, TAG_STRING, TAG_THUNK,
};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_olean::{Image, Ptr};
use std::sync::{Mutex, OnceLock};

mod lazy;
pub use lazy::Lazy;

fn corrupt(m: impl Into<String>) -> Error {
    Error::Corrupt(format!("value store: {}", m.into()))
}

fn put_var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push((v as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

/// A cursor over a column.
struct Cursor<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn var(&mut self) -> Result<u64> {
        let mut v = 0u64;
        let mut shift = 0;
        loop {
            let byte = *self
                .b
                .get(self.pos)
                .ok_or_else(|| corrupt("truncated column"))?;
            self.pos += 1;
            if shift >= 64 {
                return Err(corrupt("varint overflow"));
            }
            v |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(v);
            }
            shift += 7;
        }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| corrupt("truncated column"))?;
        let s = self
            .b
            .get(self.pos..end)
            .ok_or_else(|| corrupt("truncated column"))?;
        self.pos = end;
        Ok(s)
    }
}

/// What [`derive`] reads of the children: through an [`Image`] when encoding, through the
/// decoded nodes when decoding.
pub trait Objects {
    type Id: Copy;
    /// The first scalar word of a constructor (a `Name`'s hash, a `Level`'s or `Expr`'s data).
    fn word0(&self, c: Child<Self::Id>) -> Option<u64>;
    /// A string's bytes.
    fn string(&self, c: Child<Self::Id>) -> Option<&[u8]>;
    /// A `Nat`'s low 64 bits (a boxed scalar or a bignum).
    fn nat_low(&self, c: Child<Self::Id>) -> Option<u64>;
    /// A constructor's tag and fields.
    fn ctor(&self, c: Child<Self::Id>) -> Option<(u8, Vec<Child<Self::Id>>)>;
}

fn name_hash<O: Objects>(o: &O, c: Child<O::Id>) -> Option<u64> {
    match c {
        Child::Scalar(1) => Some(slean_term::hash::ANONYMOUS_NAME_HASH),
        Child::Scalar(_) => None,
        Child::Obj(_) => o.word0(c),
    }
}

fn level_data<O: Objects>(o: &O, c: Child<O::Id>) -> Option<u64> {
    match c {
        Child::Scalar(1) => slean_olean::encode::level_mk_data(2221, 0, false, false).ok(),
        Child::Scalar(_) => None,
        Child::Obj(_) => o.word0(c),
    }
}

fn small_nat<O: Objects>(o: &O, c: Child<O::Id>) -> Option<u64> {
    match c {
        Child::Scalar(s) => Some(s >> 1),
        Child::Obj(_) => {
            let _ = o;
            None
        }
    }
}

/// The formulas a constructor of `tag` with `nfields` fields and `nscalars` scalar bytes may have
/// its first scalar word given by.
fn formulas(tag: u8, nfields: usize, nscalars: usize) -> &'static [u8] {
    match (tag, nfields, nscalars) {
        (1, 2, 8) => &[1],
        (2, 2, 8) => &[2, 3],
        (3, 2, 8) => &[4],
        (1, 1, 8) => &[5, 6],
        (4, 1, 8) => &[7],
        (5, 1, 8) => &[8],
        (0, 1, 8) => &[9],
        (2, 1, 8) => &[10],
        (3, 1, 8) => &[11],
        (4, 2, 8) => &[12],
        (5, 2, 8) => &[13],
        (6 | 7, 3, 16) => &[14],
        (8, 4, 16) => &[15],
        (9, 1, 8) => &[16],
        (10, 2, 8) => &[17],
        (11, 3, 8) => &[18],
        _ => &[],
    }
}

/// The cached field formula `code` gives for a constructor with these fields: Lean's `Name.hash`
/// (`Name.str`, `Name.num`), `Level.data` and `Expr.data` (`slean_olean::encode`'s ports).
pub fn derive<O: Objects>(o: &O, code: u8, f: &[Child<O::Id>]) -> Option<u64> {
    use slean_olean::encode::{expr_mk_app_data, expr_mk_data, level_mk_data};
    use slean_term::hash::{lean_mix_hash as mix, lean_string_hash, name_num_hash, name_str_hash};
    let h = |d: u64| d as u32 as u64;
    let dep = |d: u64| ((d >> 32) & 255) as u32;
    let rng = |d: u64| d >> 44;
    let fl = |d: u64, b: u32| (d >> b) & 1 == 1;
    let ldep = |d: u64| d >> 40;
    let str_hash = |c| Some(lean_string_hash(std::str::from_utf8(o.string(c)?).ok()?));
    let binder = |dt: u64, db: u64| -> Option<u64> {
        let d = dep(dt).max(dep(db)) + 1;
        expr_mk_data(
            mix(d as u64, mix(h(dt), h(db))),
            rng(dt).max(rng(db).saturating_sub(1)),
            d,
            fl(dt, 40) || fl(db, 40),
            fl(dt, 41) || fl(db, 41),
            fl(dt, 42) || fl(db, 42),
            fl(dt, 43) || fl(db, 43),
        )
        .ok()
    };
    let unary = |hh: u64, db: u64| -> Option<u64> {
        let d = dep(db) + 1;
        expr_mk_data(
            mix(d as u64, hh),
            rng(db),
            d,
            fl(db, 40),
            fl(db, 41),
            fl(db, 42),
            fl(db, 43),
        )
        .ok()
    };
    let max2 = |seed: u64, du: u64, dv: u64| {
        level_mk_data(
            mix(seed, mix(h(du), h(dv))),
            ldep(du).max(ldep(dv)) + 1,
            fl(du, 32) || fl(dv, 32),
            fl(du, 33) || fl(dv, 33),
        )
        .ok()
    };
    match code {
        1 => Some(name_str_hash(
            name_hash(o, *f.first()?)?,
            str_hash(*f.get(1)?)?,
        )),
        2 => Some(name_num_hash(
            name_hash(o, *f.first()?)?,
            small_nat(o, *f.get(1)?)?,
        )),
        3 => max2(
            2251,
            level_data(o, *f.first()?)?,
            level_data(o, *f.get(1)?)?,
        ),
        4 => max2(
            2267,
            level_data(o, *f.first()?)?,
            level_data(o, *f.get(1)?)?,
        ),
        5 => {
            let du = level_data(o, *f.first()?)?;
            level_mk_data(mix(2243, h(du)), ldep(du) + 1, fl(du, 32), fl(du, 33)).ok()
        }
        6 => expr_mk_data(
            mix(13, mix(0, name_hash(o, *f.first()?)?)),
            0,
            0,
            true,
            false,
            false,
            false,
        )
        .ok(),
        7 => level_mk_data(mix(2239, name_hash(o, *f.first()?)?), 0, false, true).ok(),
        8 => level_mk_data(
            mix(2237, mix(0, name_hash(o, *f.first()?)?)),
            0,
            true,
            false,
        )
        .ok(),
        9 => {
            let i = small_nat(o, *f.first()?)?;
            expr_mk_data(mix(7, i), i + 1, 0, false, false, false, false).ok()
        }
        10 => expr_mk_data(
            mix(17, mix(0, name_hash(o, *f.first()?)?)),
            0,
            0,
            false,
            true,
            false,
            false,
        )
        .ok(),
        11 => {
            let dl = level_data(o, *f.first()?)?;
            expr_mk_data(mix(11, h(dl)), 0, 0, false, false, fl(dl, 32), fl(dl, 33)).ok()
        }
        12 => {
            let (mut lh, mut mv, mut pa) = (7u64, false, false);
            let mut l = *f.get(1)?;
            loop {
                match l {
                    Child::Scalar(1) => break,
                    Child::Scalar(_) => return None,
                    Child::Obj(_) => {
                        let (t, cf) = o.ctor(l)?;
                        if t != 1 || cf.len() != 2 {
                            return None;
                        }
                        let dl = level_data(o, cf[0])?;
                        lh = mix(lh, h(dl));
                        mv |= fl(dl, 32);
                        pa |= fl(dl, 33);
                        l = cf[1];
                    }
                }
            }
            expr_mk_data(
                mix(5, mix(name_hash(o, *f.first()?)?, lh)),
                0,
                0,
                false,
                false,
                mv,
                pa,
            )
            .ok()
        }
        13 => Some(expr_mk_app_data(
            o.word0(*f.first()?)?,
            o.word0(*f.get(1)?)?,
        )),
        14 => binder(o.word0(*f.get(1)?)?, o.word0(*f.get(2)?)?),
        15 => {
            let (dt, dv, db) = (
                o.word0(*f.get(1)?)?,
                o.word0(*f.get(2)?)?,
                o.word0(*f.get(3)?)?,
            );
            let d = dep(dt).max(dep(dv)).max(dep(db)) + 1;
            expr_mk_data(
                mix(d as u64, mix(h(dt), mix(h(dv), h(db)))),
                rng(dt).max(rng(dv)).max(rng(db).saturating_sub(1)),
                d,
                fl(dt, 40) || fl(dv, 40) || fl(db, 40),
                fl(dt, 41) || fl(dv, 41) || fl(db, 41),
                fl(dt, 42) || fl(dv, 42) || fl(db, 42),
                fl(dt, 43) || fl(dv, 43) || fl(db, 43),
            )
            .ok()
        }
        16 => {
            let (t, lf) = o.ctor(*f.first()?)?;
            let hv = match t {
                0 => o.nat_low(*lf.first()?)?,
                1 => str_hash(*lf.first()?)?,
                _ => return None,
            };
            expr_mk_data(mix(3, hv), 0, 0, false, false, false, false).ok()
        }
        17 => {
            let db = o.word0(*f.get(1)?)?;
            unary(h(db), db)
        }
        18 => {
            let (hs, i, db) = (
                name_hash(o, *f.first()?)?,
                small_nat(o, *f.get(1)?)?,
                o.word0(*f.get(2)?)?,
            );
            unary(mix(hs, mix(i, h(db))), db)
        }
        _ => None,
    }
}

/// An [`Image`] for [`derive`].
struct ImageObjects<'a>(&'a Image);

fn image_child(p: Ptr) -> Child<Ptr> {
    if p.is_scalar() {
        Child::Scalar(p.0)
    } else {
        Child::Obj(p)
    }
}

impl Objects for ImageObjects<'_> {
    type Id = Ptr;
    fn word0(&self, c: Child<Ptr>) -> Option<u64> {
        let Child::Obj(p) = c else { return None };
        let o = self.0.obj(p).ok()?;
        let s = o.scalars();
        (o.is_ctor() && s.len() >= 8).then(|| u64::from_le_bytes(s[..8].try_into().unwrap()))
    }
    fn string(&self, c: Child<Ptr>) -> Option<&[u8]> {
        let Child::Obj(p) = c else { return None };
        self.0.str(p).ok().map(str::as_bytes)
    }
    fn nat_low(&self, c: Child<Ptr>) -> Option<u64> {
        match c {
            Child::Scalar(s) => Some(s >> 1),
            Child::Obj(p) => {
                let o = self.0.obj(p).ok()?;
                (o.tag() == TAG_MPZ)
                    .then(|| o.mpz_limbs().ok())
                    .flatten()
                    .map(|(_, l)| l.first().copied().unwrap_or(0))
            }
        }
    }
    fn ctor(&self, c: Child<Ptr>) -> Option<(u8, Vec<Child<Ptr>>)> {
        let Child::Obj(p) = c else { return None };
        let o = self.0.obj(p).ok()?;
        o.is_ctor()
            .then(|| (o.tag(), o.fields().map(image_child).collect()))
    }
}

/// A child packed in a word (a boxed scalar as its odd word, an object as its id shifted left),
/// unpacked.
fn unpack(w: u64) -> Child<u32> {
    if w & 1 == 1 {
        Child::Scalar(w)
    } else {
        Child::Obj((w >> 1) as u32)
    }
}

/// The decoded objects in flat arrays, as [`derive`] and the compactor read them: per object its
/// tag, its children (packed, from `kid_at[i]` to `kid_at[i + 1]`) and its data (from `data_at[i]`
/// to `data_at[i + 1]`: a constructor's scalars, a scalar array's element size then its data, a
/// string's bytes, a bignum's sign byte then its limbs).
#[derive(Clone, Copy)]
struct Flat<'a> {
    tags: &'a [u8],
    kid_at: &'a [u32],
    kids: &'a [u32],
    big: &'a FxHashMap<u32, u64>,
    data_at: &'a [u32],
    data: &'a [u8],
}

/// A child word kept in [`Decoded::big`] (a scalar too large for 32 bits, or an object id past
/// 2^31): the 32-bit word of every other child is the child's 64-bit word (a boxed scalar's, odd,
/// or an object's id shifted left, even).
const BIG: u32 = u32::MAX;

/// A child's word in 32 bits, or [`BIG`] when it does not fit (then kept aside).
fn small(w: u64) -> Option<u32> {
    u32::try_from(w).ok().filter(|&s| s != BIG)
}

impl<'a> Flat<'a> {
    /// The children words of object `i`.
    fn kids(&self, i: usize) -> impl Iterator<Item = u64> + 'a {
        let (lo, hi) = (self.kid_at[i] as usize, self.kid_at[i + 1] as usize);
        let (kids, big) = (self.kids, self.big);
        (lo..hi).map(move |k| match kids[k] {
            BIG => big[&(k as u32)],
            s => u64::from(s),
        })
    }
    fn data(&self, i: usize) -> &'a [u8] {
        &self.data[self.data_at[i] as usize..self.data_at[i + 1] as usize]
    }
    fn obj(&self, c: Child<u32>) -> Option<usize> {
        match c {
            Child::Obj(i) if (i as usize) < self.tags.len() => Some(i as usize),
            _ => None,
        }
    }
}

impl Objects for Flat<'_> {
    type Id = u32;
    fn word0(&self, c: Child<u32>) -> Option<u64> {
        let i = self.obj(c)?;
        let d = self.data(i);
        (self.tags[i] <= TAG_MAX_CTOR && d.len() >= 8)
            .then(|| u64::from_le_bytes(d[..8].try_into().unwrap()))
    }
    fn string(&self, c: Child<u32>) -> Option<&[u8]> {
        let i = self.obj(c)?;
        (self.tags[i] == TAG_STRING).then(|| self.data(i))
    }
    fn nat_low(&self, c: Child<u32>) -> Option<u64> {
        match c {
            Child::Scalar(s) => Some(s >> 1),
            Child::Obj(_) => {
                let i = self.obj(c)?;
                let d = self.data(i);
                (self.tags[i] == TAG_MPZ).then(|| {
                    d.get(1..9)
                        .map_or(0, |l| u64::from_le_bytes(l.try_into().unwrap()))
                })
            }
        }
    }
    fn ctor(&self, c: Child<u32>) -> Option<(u8, Vec<Child<u32>>)> {
        let i = self.obj(c)?;
        (self.tags[i] <= TAG_MAX_CTOR).then(|| (self.tags[i], self.kids(i).map(unpack).collect()))
    }
}

/// The files of a module's data chain, in order (`saveModuleDataParts`: the `.olean.server` and
/// `.olean.private` parts only for a module of the module system).
pub const DATA_SUFFIXES: [&str; 3] = [".olean", ".olean.server", ".olean.private"];
/// The files of a module's IR chain, in order.
pub const IR_SUFFIXES: [&str; 2] = [".ir.sig", ".ir"];

/// The IR chain next to the `.olean` file `olean` (`X.ir.sig`, `X.ir`), if the module has one.
fn ir_chain(olean: &std::path::Path) -> Result<Option<Image>> {
    let sig = olean.with_extension("ir.sig");
    let ir = olean.with_extension("ir");
    if !sig.exists() || !ir.exists() {
        return Ok(None);
    }
    Ok(Some(Image::open_chain(&[sig, ir])?))
}

/// One chain of a module's parts in the store (one `saveModuleDataParts` call): whether it is the
/// IR chain, its parts' header fields and roots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chain {
    pub ir: bool,
    pub base_addr: u64,
    pub lean_version: String,
    pub githash: String,
    pub flags: u8,
    pub roots: Vec<Child<u32>>,
}

/// A module in the store: its name, how many objects its chains need (a prefix: the objects are
/// numbered in closure order), the package its files came from (the search-path entry that held
/// them: its index among the store's entries and its package's name, `""` for the toolchain's
/// library), and its chains (its data, then its IR if it has one).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleParts {
    pub name: String,
    /// The module's own content id (spec 038 FR2): the BLAKE3 hash of its parts' bytes, the same
    /// in every store that holds the module ([`module_id`]).
    pub id: [u8; 16],
    pub end: u32,
    pub entry: u32,
    pub package: String,
    pub chains: Vec<Chain>,
}

/// The value store's layout version (what the module table holds and how), for whoever ships stores
/// (spec 037's channels): 1 = count, content id and segment size, then the segment table, the
/// search-path entries' packages, and per module its bound, entry and chains; 2 = the same, its
/// references one block per segment, coded by sibling and cache hits, fresh objects and ranks
/// (refcode, perf-db, Dec 13); 3 = the same, each module's own content id after its name (spec 038 FR2);
/// 4 = the same, the references written as outcome and count streams under zstd, every coded
/// section libzstd's (no brotli), and the layout recorded in the store
/// ([`crate::format::sec::VALUES_LAYOUT`]): a store of another layout is refused.
pub const LAYOUT: u32 = 4;

/// The search-path entry a module's `.olean` at `path` came from (`path` without the module's own
/// relative path), and that entry's package: `<pkg>` for `.../.lake/packages/<pkg>/...`, the
/// workspace's directory name for `<root>/.lake/build/lib/lean`, `""` otherwise (the toolchain).
fn entry_of(path: &std::path::Path, name: &[String]) -> (String, String) {
    let mut dir = path.to_path_buf();
    for _ in 0..name.len() {
        dir.pop();
    }
    let d = dir.to_string_lossy().into_owned();
    let package = if let Some(i) = d.find("/.lake/packages/") {
        d[i + "/.lake/packages/".len()..]
            .split('/')
            .next()
            .unwrap_or("")
            .to_owned()
    } else if let Some(root) = d.strip_suffix("/.lake/build/lib/lean") {
        root.rsplit('/').next().unwrap_or("").to_owned()
    } else {
        String::new()
    };
    (d, package)
}

/// The store a delta store is written against (spec 018 FR14): its content id and object count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Base {
    pub id: [u8; 16],
    pub count: u32,
}

/// An encoded value store: its columns and module table.
#[derive(Clone, Debug, Default)]
pub struct Encoded {
    /// The objects this store holds (a delta store's are numbered after its base's).
    pub count: u32,
    /// A delta store's base (spec 018 FR14).
    pub base: Option<Base>,
    /// Objects per segment: the move-to-front list starts over (ids in order) at each segment, so
    /// that segments decode in parallel.
    pub segment: u32,
    pub lens: Vec<u8>,
    pub bodies: Vec<u8>,
    pub refs: Vec<u8>,
    pub modules: Vec<u8>,
    /// spec 038 FR6 tier 2: the proof-term cache entries stored with the modules
    /// ([`proof_cache_section`]; empty: none), not part of the content id.
    pub proof_cache: Vec<u8>,
    /// The Lake hashes of the modules' part files ([`crate::format::sec::VALUES_PART_HASHES`];
    /// empty: none), not part of the content id.
    pub part_hashes: Vec<u8>,
    /// The content id its file records ([`of_file`]): computed when it was written, over its
    /// references uncompressed, so that a store read back does not decompress them to name itself.
    pub recorded_id: Option<[u8; 16]>,
}

/// The active time slots of the move-to-front ranks: a bit per slot, and a Fenwick tree over the
/// counts of 512-slot blocks (small enough to stay in cache), so that a rank or its slot costs a
/// walk of the block tree and a few popcounts.
struct Fenwick {
    bits: Vec<u64>,
    blocks: Vec<i32>,
}

/// Words per block of the slot bitmap.
const BLOCK_WORDS: usize = 8;

/// Objects per segment of a store ([`Encoded::segment`]).
pub const SEGMENT: usize = 1 << 20;

impl Fenwick {
    /// Room for `n` slots, the first `k` of them active.
    fn with_prefix(n: usize, k: usize) -> Fenwick {
        let mut f = Fenwick::new(n.max(k));
        let (full, rest) = (k / 64, k % 64);
        f.bits[..full].fill(u64::MAX);
        if rest > 0 {
            f.bits[full] = (1u64 << rest) - 1;
        }
        // Each block's count, then the tree built over them in one pass.
        let nb = f.blocks.len() - 1;
        for b in 0..nb {
            let words = &f.bits
                [(b * BLOCK_WORDS).min(f.bits.len())..((b + 1) * BLOCK_WORDS).min(f.bits.len())];
            f.blocks[b + 1] = words.iter().map(|w| w.count_ones() as i32).sum();
        }
        for i in 1..=nb {
            let j = i + i.isolate_lowest_one();
            if j <= nb {
                f.blocks[j] += f.blocks[i];
            }
        }
        f
    }

    /// Room for `n` slots.
    fn new(n: usize) -> Fenwick {
        let words = n.div_ceil(64) + 1;
        Fenwick {
            bits: vec![0; words],
            blocks: vec![0; words.div_ceil(BLOCK_WORDS) + 1],
        }
    }
    /// Makes slot `i` active (`v = 1`) or inactive (`v = -1`).
    fn add(&mut self, i: usize, v: i32) {
        let (w, b) = (i / 64, i % 64);
        if v > 0 {
            self.bits[w] |= 1 << b;
        } else {
            self.bits[w] &= !(1 << b);
        }
        let mut j = w / BLOCK_WORDS + 1;
        while j < self.blocks.len() {
            self.blocks[j] += v;
            j += j.isolate_lowest_one();
        }
    }
    /// The number of active slots among `0..i`.
    fn sum(&self, i: usize) -> i64 {
        let w = i / 64;
        let blk = w / BLOCK_WORDS;
        let mut s = 0i64;
        let mut j = blk;
        while j > 0 {
            s += i64::from(self.blocks[j]);
            j -= j.isolate_lowest_one();
        }
        for x in &self.bits[blk * BLOCK_WORDS..w] {
            s += i64::from(x.count_ones());
        }
        if i % 64 != 0 {
            s += i64::from((self.bits[w] & ((1u64 << (i % 64)) - 1)).count_ones());
        }
        s
    }
    /// The slot holding the `k`-th active slot (1-based).
    fn find(&self, mut k: i64) -> Option<usize> {
        if k <= 0 {
            return None;
        }
        let n = self.blocks.len() - 1;
        let mut pos = 0usize;
        let mut step = n.next_power_of_two();
        while step > 0 {
            let next = pos + step;
            if next <= n && i64::from(self.blocks[next]) < k {
                pos = next;
                k -= i64::from(self.blocks[next]);
            }
            step >>= 1;
        }
        let start = pos * BLOCK_WORDS;
        let end = (start + BLOCK_WORDS).min(self.bits.len());
        for w in start..end {
            let c = i64::from(self.bits[w].count_ones());
            if k <= c {
                let mut x = self.bits[w];
                for _ in 1..k {
                    x &= x - 1;
                }
                return Some(w * 64 + x.trailing_zeros() as usize);
            }
            k -= c;
        }
        None
    }
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put_var(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

/// A module as the encoder takes it: its name, the path of its `.olean` (the search-path entry and
/// package it came from), its data chain and its IR chain.
pub struct Source<'a> {
    pub name: &'a ModName,
    pub path: &'a std::path::Path,
    pub data: &'a Image,
    pub ir: Option<&'a Image>,
}

/// spec 038 FR2: a module's own content id, the BLAKE3 hash of its parts' bytes (its data chain's
/// parts, then its IR chain's, each with its place and length), so that it is the same whether
/// the module comes from its own `.slean` or from a store of many.
pub fn module_id(m: &Source) -> [u8; 16] {
    let mut h = blake3::Hasher::new();
    let chains = [Some(m.data), m.ir];
    for (ci, img) in chains.iter().enumerate() {
        for (pi, b) in img.map(part_bytes).unwrap_or_default().iter().enumerate() {
            h.update(&[ci as u8, pi as u8]);
            h.update(&(b.len() as u64).to_le_bytes());
            h.update(b);
        }
    }
    h.finalize().as_bytes()[..16].try_into().expect("16 bytes")
}

/// A chain's parts' bytes.
fn part_bytes(img: &Image) -> Vec<&[u8]> {
    img.parts().iter().map(|p| p.bytes()).collect()
}

/// Whether two modules' chains have the same parts, byte for byte.
fn same_parts(a: &Source, b: &Source) -> bool {
    part_bytes(a.data) == part_bytes(b.data) && a.ir.map(part_bytes) == b.ir.map(part_bytes)
}

/// A module given as the bytes of its part files (spec 038 FR1): what `saveModuleData` and the IR
/// writer would write next to `path`, its `.olean`, as `(suffix, bytes)` for each of
/// [`DATA_SUFFIXES`] and [`IR_SUFFIXES`] it has (`.olean` at least).
pub struct PartsModule {
    pub name: ModName,
    pub path: std::path::PathBuf,
    pub parts: Vec<(String, Vec<u8>)>,
}

/// spec 038 FR1: the value store of modules given as their part files' bytes, in their order (a
/// module's own `.slean` is the store of that module alone), the same store [`encode`] makes of
/// the same files.
pub fn encode_parts(modules: Vec<PartsModule>) -> Result<Encoded> {
    with_parts(modules, |s| encode_impl(s, None, SEGMENT, None))
}

/// spec 038 FR6 tier 2: the [`Encoded::proof_cache`] section of proof-term cache `entries` (a key,
/// the hash of a theorem's statement and proof syntax, and its blob, opaque here): the entries
/// sorted by key, one per key (the first given), as a count (`u32`), a table of (key, offset,
/// length: 32 + 8 + 8 bytes) and the blobs, offsets counted from the section's start.
pub fn proof_cache_section(mut entries: Vec<([u8; 32], Vec<u8>)>) -> Vec<u8> {
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries.dedup_by(|b, a| a.0 == b.0);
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

/// The blob of `key` in a [`proof_cache_section`] (binary search in place), if it holds one.
pub fn proof_cache_find<'a>(section: &'a [u8], key: &[u8; 32]) -> Option<&'a [u8]> {
    let n = u32::from_le_bytes(section.get(..4)?.try_into().ok()?) as usize;
    let row = |i: usize| section.get(4 + 48 * i..4 + 48 * (i + 1));
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let r = row(mid)?;
        match r[..32].cmp(key) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => {
                let off = u64::from_le_bytes(r[32..40].try_into().ok()?) as usize;
                let len = u64::from_le_bytes(r[40..48].try_into().ok()?) as usize;
                return section.get(off..off.checked_add(len)?);
            }
        }
    }
    None
}

/// spec 038 FR6 tier 2: the proof-term cache stored in a `.slean` file (a module's own, or a store),
/// mapped, its entries looked up in place (nothing decoded).
pub struct ProofCache {
    bytes: crate::Bytes,
    range: std::ops::Range<usize>,
}

impl ProofCache {
    /// The proof-term cache of the `.slean` file at `path`; `None` when it stores none.
    pub fn of_path(path: &std::path::Path) -> Result<Option<ProofCache>> {
        let bytes = crate::map_file(path)?;
        let h = crate::format::parse_header(bytes.as_ref())?;
        let Some(i) = h
            .sections
            .iter()
            .position(|s| s.0 == crate::format::sec::VALUES_PROOF_CACHE)
        else {
            return Ok(None);
        };
        if h.codecs[i] != crate::format::codec::RAW {
            return Err(corrupt("a proof-term cache not stored raw"));
        }
        let range = h.sections[i].1.clone();
        Ok(Some(ProofCache { bytes, range }))
    }

    /// The blob stored for `key`, if any.
    pub fn find(&self, key: &[u8; 32]) -> Option<&[u8]> {
        proof_cache_find(&self.bytes.as_ref()[self.range.clone()], key)
    }

    /// The keys it stores, in order.
    pub fn keys(&self) -> impl Iterator<Item = [u8; 32]> + '_ {
        let s = &self.bytes.as_ref()[self.range.clone()];
        let n = s
            .get(..4)
            .map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap()) as usize);
        (0..n).filter_map(move |i| s.get(4 + 48 * i..4 + 48 * i + 32)?.try_into().ok())
    }
}

/// spec 038 FR2: [`encode_delta`] over modules given as their part files' bytes: the delta store
/// of `modules` against `base`, the store of their first `base_len` (a native workspace, whose
/// modules are `.slean` files, published as a delta over the toolchain's store).
pub fn encode_parts_delta(
    base: &Encoded,
    base_len: usize,
    modules: Vec<PartsModule>,
    segment: usize,
) -> Result<Encoded> {
    with_parts(modules, |s| {
        encode_impl(s, None, segment, Some((base, base_len)))
    })
}

/// The modules given as part files' bytes as [`Source`]s (their chains built in memory), for `f`.
fn with_parts<T>(modules: Vec<PartsModule>, f: impl FnOnce(&[Source]) -> Result<T>) -> Result<T> {
    let mut built: Vec<(ModName, std::path::PathBuf, Image, Option<Image>)> = Vec::new();
    for mut m in modules {
        let mut chain = |suffixes: &[&str]| -> Result<Vec<slean_olean::image::Part>> {
            let mut parts = Vec::new();
            for s in suffixes {
                if let Some(i) = m.parts.iter().position(|(x, _)| x == s) {
                    let bytes = std::mem::take(&mut m.parts[i].1);
                    parts.push(slean_olean::image::Part::from_vec(
                        slean_olean::image::add_extension(&m.path.with_extension(""), &s[1..]),
                        bytes,
                    )?);
                }
            }
            Ok(parts)
        };
        let data = chain(&DATA_SUFFIXES)?;
        if data.is_empty() {
            return Err(corrupt(format!("{}: no .olean part", m.name.join("."))));
        }
        let ir = chain(&IR_SUFFIXES)?;
        let ir = match ir.len() {
            0 => None,
            2 => Some(Image::from_parts(ir)?),
            _ => return Err(corrupt(format!("{}: half an IR chain", m.name.join(".")))),
        };
        built.push((m.name, m.path, Image::from_parts(data)?, ir));
    }
    let sources: Vec<Source> = built
        .iter()
        .map(|(name, path, data, ir)| Source {
            name,
            path,
            data,
            ir: ir.as_ref(),
        })
        .collect();
    f(&sources)
}

/// The modules of a closure as [`Source`]s, their IR chains opened (in parallel), for `f`.
fn with_sources<T>(closure: &[ClosureModule], f: impl FnOnce(&[Source]) -> Result<T>) -> Result<T> {
    use rayon::prelude::*;
    let irs: Vec<Option<Image>> = closure
        .par_iter()
        .map(|m| ir_chain(&m.path))
        .collect::<Result<_>>()?;
    let sources: Vec<Source> = closure
        .iter()
        .zip(&irs)
        .map(|(m, ir)| Source {
            name: &m.name,
            path: &m.path,
            data: &m.image,
            ir: ir.as_ref(),
        })
        .collect();
    f(&sources)
}

/// Encodes every part of `closure`'s modules (in its order: imports first).
pub fn encode(closure: &[ClosureModule]) -> Result<Encoded> {
    encode_traced(closure, None, SEGMENT)
}

/// [`encode`] with segments of `segment` objects (the move-to-front list starting over at each).
pub fn encode_segmented(closure: &[ClosureModule], segment: usize) -> Result<Encoded> {
    encode_traced(closure, None, segment.max(1))
}

/// A structural key: two 64-bit lanes mixed over an object's body, formula and children's keys.
/// Equal content gives equal keys; the converse is checked on every hit ([`encode_traced`]).
#[derive(Clone, Copy)]
struct Key(u64, u64);

impl Key {
    fn new() -> Key {
        Key(0x243f_6a88_85a3_08d3, 0x1319_8a2e_0370_7344)
    }
    fn add(&mut self, v: u64) {
        let m = (self.0 ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.0 = m ^ (m >> 29) ^ v.rotate_left(17);
        let m = (self.1.rotate_left(31) ^ 0x5851_f42d_4c95_7f2d ^ v)
            .wrapping_mul(0xbf58_476d_1ce4_e5b9);
        self.1 = m ^ (m >> 31);
    }
    fn bytes(&mut self, b: &[u8]) {
        self.add(b.len() as u64);
        let (words, rest) = b.as_chunks::<8>();
        for w in words {
            self.add(u64::from_le_bytes(*w));
        }
        let mut last = [0u8; 8];
        last[..rest.len()].copy_from_slice(rest);
        self.add(u64::from_le_bytes(last));
    }
    fn get(self) -> u128 {
        u128::from(self.0) << 64 | u128::from(self.1)
    }
}

/// One chain's objects after the parallel pass, in address order: each one's address, key,
/// formula, body (from `body_at[i]` to `body_at[i + 1]` in `bodies`) and children (from `kid_at[i]`
/// to `kid_at[i + 1]` in `kids`: a boxed scalar as its odd word, an object of the chain as its
/// index shifted left), and the chain's header and part roots (packed the same way).
struct ChainObjs {
    module: u32,
    ir: bool,
    base_addr: u64,
    lean_version: String,
    githash: String,
    flags: u8,
    addrs: Vec<u64>,
    keys: Vec<u128>,
    codes: Vec<u8>,
    body_at: Vec<usize>,
    bodies: Vec<u8>,
    kid_at: Vec<usize>,
    kids: Vec<u64>,
    roots: Vec<u64>,
}

impl ChainObjs {
    fn body(&self, i: usize) -> &[u8] {
        &self.bodies[self.body_at[i]..self.body_at[i + 1]]
    }
    fn kids(&self, i: usize) -> &[u64] {
        &self.kids[self.kid_at[i]..self.kid_at[i + 1]]
    }
}

/// The objects `lo..hi` (a base's outside its shared table) that `modules`' chains reach, through
/// objects past them (a delta's) and others of them, in order.
fn base_own_reached(
    lo: usize,
    hi: usize,
    modules: &[usize],
    chains: &[ChainObjs],
    reps: &[(u32, u32)],
    globals: &[Vec<u32>],
) -> Vec<u32> {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    let seen: Vec<AtomicU64> = (0..reps.len().div_ceil(64))
        .map(|_| AtomicU64::new(0))
        .collect();
    modules.par_iter().for_each(|&mi| {
        let mut stack: Vec<u32> = Vec::new();
        for (ci, ch) in chains
            .iter()
            .enumerate()
            .filter(|c| c.1.module as usize == mi)
        {
            stack.extend(
                ch.roots
                    .iter()
                    .filter(|&&r| r & 1 == 0)
                    .map(|&r| globals[ci][(r >> 1) as usize]),
            );
        }
        while let Some(id) = stack.pop() {
            let id = id as usize;
            if id < lo {
                continue;
            }
            let bit = 1u64 << (id % 64);
            if seen[id / 64].fetch_or(bit, Relaxed) & bit != 0 {
                continue;
            }
            let (ci, li) = reps[id];
            let g = &globals[ci as usize];
            for &w in chains[ci as usize].kids(li as usize) {
                if w & 1 == 0 {
                    stack.push(g[(w >> 1) as usize]);
                }
            }
        }
    });
    (lo..hi)
        .filter(|&i| seen[i / 64].load(Relaxed) & (1u64 << (i % 64)) != 0)
        .map(|i| i as u32)
        .collect()
}

/// Layout 4's numbering of objects `lo..hi` (spec 018 FR12): first the ones the chains of several of
/// `modules` reach (a shared table), then each module's own, in module order, each group in its old
/// order, so that children still come before their parents (a shared object's children are shared,
/// a module's own objects' children its own or shared) and a module's files need the shared table
/// and its own range only. `reps` and `globals` are renumbered in place; returns where the shared
/// table ends and where each of `modules`' own ranges ends.
fn renumber(
    lo: usize,
    hi: usize,
    modules: &[usize],
    chains: &[ChainObjs],
    reps: &mut [(u32, u32)],
    globals: &mut [Vec<u32>],
    front: usize,
) -> (usize, Vec<usize>, Vec<u32>) {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
    const NONE: u32 = u32::MAX;
    const SHARED: u32 = u32::MAX - 1;
    // Who reaches each object: a module's traversal goes on into an object's children only when it
    // changes its owner (none to itself, another module to shared), so that each object's children
    // are visited at most twice, and an object two modules reach is visited by two of them (by
    // induction from the roots), whatever the threads do.
    let owner: Vec<AtomicU32> = (lo..hi).map(|_| AtomicU32::new(NONE)).collect();
    let reps_r: &[(u32, u32)] = reps;
    let globals_r: &[Vec<u32>] = globals;
    modules.par_iter().enumerate().for_each(|(k, &mi)| {
        let me = k as u32;
        let mut stack: Vec<u32> = Vec::new();
        for (ci, ch) in chains
            .iter()
            .enumerate()
            .filter(|c| c.1.module as usize == mi)
        {
            stack.extend(
                ch.roots
                    .iter()
                    .filter(|&&r| r & 1 == 0)
                    .map(|&r| globals_r[ci][(r >> 1) as usize]),
            );
        }
        while let Some(id) = stack.pop() {
            let id = id as usize;
            if id < lo || id >= hi {
                continue;
            }
            let o = &owner[id - lo];
            let mut cur = o.load(Relaxed);
            let changed = loop {
                let want = match cur {
                    NONE => me,
                    SHARED => break false,
                    c if c == me => break false,
                    _ => SHARED,
                };
                match o.compare_exchange_weak(cur, want, Relaxed, Relaxed) {
                    Ok(_) => break true,
                    Err(x) => cur = x,
                }
            };
            if changed {
                let (ci, li) = reps_r[id];
                let g = &globals_r[ci as usize];
                for &w in chains[ci as usize].kids(li as usize) {
                    if w & 1 == 0 {
                        stack.push(g[(w >> 1) as usize]);
                    }
                }
            }
        }
    });
    // The new order: the last `front` objects (a delta's copies of its base's objects), then the
    // shared ones (and any no root reaches), then each module's own.
    let group = |i: usize| -> usize {
        if i + front >= hi - lo {
            return 0;
        }
        match owner[i].load(Relaxed) {
            NONE | SHARED => 1,
            m => m as usize + 2,
        }
    };
    let mut counts = vec![0usize; modules.len() + 2];
    for i in 0..hi - lo {
        counts[group(i)] += 1;
    }
    let mut next: Vec<usize> = Vec::with_capacity(counts.len());
    let mut at = lo;
    for c in &counts {
        next.push(at);
        at += c;
    }
    let mut perm = vec![0u32; hi - lo];
    for (i, p) in perm.iter_mut().enumerate() {
        let g = group(i);
        *p = next[g] as u32;
        next[g] += 1;
    }
    let old: Vec<(u32, u32)> = reps[lo..hi].to_vec();
    for (i, r) in old.into_iter().enumerate() {
        reps[perm[i] as usize] = r;
    }
    globals.par_iter_mut().for_each(|g| {
        for x in g.iter_mut() {
            let i = *x as usize;
            if i >= lo && i < hi {
                *x = perm[i - lo];
            }
        }
    });
    // A group ends where the next starts (`next[g]` is now its end).
    (next[1], next[2..].to_vec(), perm)
}

/// The parallel pass over one chain: every object normalized, its children resolved to earlier
/// objects of the chain, its key computed.
fn chain_objs(module: u32, ir: bool, img: &Image, path: &std::path::Path) -> Result<ChainObjs> {
    let parts = img.parts();
    let h = parts
        .first()
        .ok_or_else(|| corrupt("a chain without parts"))?
        .header();
    let most = if ir {
        IR_SUFFIXES.len()
    } else {
        DATA_SUFFIXES.len()
    };
    if parts.len() > most {
        return Err(corrupt(format!("{}: too many parts", path.display())));
    }
    let objs = ImageObjects(img);
    let mut c = ChainObjs {
        module,
        ir,
        base_addr: h.base_addr,
        lean_version: h.lean_version.clone(),
        githash: h.githash.clone(),
        flags: h.flags,
        addrs: Vec::new(),
        keys: Vec::new(),
        codes: Vec::new(),
        body_at: vec![0],
        bodies: Vec::new(),
        kid_at: vec![0],
        kids: Vec::new(),
        roots: Vec::new(),
    };
    let mut index: FxHashMap<u64, u32> = FxHashMap::default();
    let mut body = Vec::new();
    let local = |index: &FxHashMap<u64, u32>, p: Ptr| -> Result<u32> {
        index
            .get(&p.0)
            .copied()
            .ok_or_else(|| corrupt(format!("{p:?}: not an earlier object")))
    };
    for part in parts {
        if part.header().version != 2 {
            return Err(corrupt(format!(
                "{}: not a version 2 region",
                part.path().display()
            )));
        }
        let range = part.object_range();
        let mut addr = range.start;
        while addr < range.end {
            let o = img.obj(Ptr(addr))?;
            let size = o.aligned_size();
            let (code, children) = normalize(&objs, &o, &mut body)?;
            let mut k = Key::new();
            k.bytes(&body);
            k.add(u64::from(code));
            for ch in children {
                match ch {
                    Child::Scalar(v) => {
                        k.add(v);
                        c.kids.push(v);
                    }
                    Child::Obj(p) => {
                        let li = local(&index, p)?;
                        let ck = c.keys[li as usize];
                        k.add(ck as u64);
                        k.add((ck >> 64) as u64);
                        c.kids.push(u64::from(li) << 1);
                    }
                }
            }
            // A bignum is never shared by Lean's compactor: each one keyed apart.
            if o.tag() == TAG_MPZ {
                k.add(0xb16_b00b5);
                k.add(u64::from(module) << 1 | u64::from(ir));
                k.add(addr);
            }
            index.insert(addr, c.addrs.len() as u32);
            c.addrs.push(addr);
            c.keys.push(k.get());
            c.codes.push(code);
            c.bodies.extend_from_slice(&body);
            c.body_at.push(c.bodies.len());
            c.kid_at.push(c.kids.len());
            addr += size as u64;
        }
        let root = part.root();
        c.roots.push(if root.is_scalar() {
            root.0
        } else {
            u64::from(local(&index, root).map_err(|_| corrupt("a root outside its part"))?) << 1
        });
    }
    Ok(c)
}

/// [`encode`], noting where each value was first found (its module's index in `closure`, its
/// chain: 0 the data, 1 the IR; its address) in `trace`.
///
/// Three passes: every chain normalized and keyed in parallel; then, in closure order, each
/// object's key looked up (a hit is checked to have the same body, formula and children, else the
/// object counts as new), the first occurrence taking the next id; then the columns written in id
/// order, the references as move-to-front ranks.
pub fn encode_traced(
    closure: &[ClosureModule],
    trace: Option<&mut Vec<(u32, u8, u64)>>,
    segment: usize,
) -> Result<Encoded> {
    with_sources(closure, |s| encode_impl(s, trace, segment, None))
}

/// spec 018 FR14: the delta store of `closure` against `base`, the store of `closure`'s first
/// `base_len` modules (refused otherwise): the base's objects keep their ids, and only the objects
/// after them are written, with the module table of the modules after the base's (a whole
/// project's closure after the base's gives a store of the whole project: its modules the base has
/// cost their module table entries only).
pub fn encode_delta(
    base: &Encoded,
    base_len: usize,
    closure: &[ClosureModule],
    trace: Option<&mut Vec<(u32, u8, u64)>>,
    segment: usize,
) -> Result<Encoded> {
    with_sources(closure, |s| {
        encode_impl(s, trace, segment, Some((base, base_len)))
    })
}

fn encode_impl(
    closure: &[Source],
    trace: Option<&mut Vec<(u32, u8, u64)>>,
    segment: usize,
    base: Option<(&Encoded, usize)>,
) -> Result<Encoded> {
    let segment = segment.max(1);
    use rayon::prelude::*;
    // A delta store: a module after the base's whose files are a base module's (the same name and
    // bytes) is that module, its chains the base's (an unchanged module costs its table entry).
    let base_len = base.map_or(0, |b| b.1);
    let alias: Vec<Option<usize>> = {
        let by_name: FxHashMap<&ModName, usize> = closure[..base_len.min(closure.len())]
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name, i))
            .collect();
        closure
            .par_iter()
            .enumerate()
            .map(|(mi, m)| {
                let &bi = by_name.get(&m.name).filter(|_| mi >= base_len)?;
                same_parts(&closure[bi], m).then_some(bi)
            })
            .collect()
    };
    // Pass 1: the chains (each module's data chain, then its IR chain), in parallel.
    let per_module: Vec<Vec<ChainObjs>> = closure
        .par_iter()
        .enumerate()
        .map(|(mi, m)| -> Result<Vec<ChainObjs>> {
            if alias[mi].is_some() {
                return Ok(Vec::new());
            }
            let mut v = vec![chain_objs(mi as u32, false, m.data, m.path)?];
            if let Some(ir) = m.ir {
                v.push(chain_objs(mi as u32, true, ir, m.path)?);
            }
            Ok(v)
        })
        .collect::<Result<_>>()?;
    let chains: Vec<ChainObjs> = per_module.into_iter().flatten().collect();
    // Pass 2: ids by first occurrence.
    let mut table: FxHashMap<u128, u32> = FxHashMap::default();
    let mut reps: Vec<(u32, u32)> = Vec::new();
    let mut globals: Vec<Vec<u32>> = Vec::with_capacity(chains.len());
    let mut fresh: Vec<Vec<bool>> = Vec::with_capacity(chains.len());
    // Per module, how many objects its chains need: the ids given out once they are numbered.
    let mut ends: Vec<u32> = vec![0; closure.len()];
    for (ci, ch) in chains.iter().enumerate() {
        let n = ch.addrs.len();
        let mut g = Vec::with_capacity(n);
        let mut new = Vec::with_capacity(n);
        for li in 0..n {
            let key = ch.keys[li];
            let same = |id: u32, g: &[u32]| -> bool {
                let (rc, rl) = reps[id as usize];
                let (r, rl) = (&chains[rc as usize], rl as usize);
                let rg: &[u32] = if rc as usize == ci {
                    g
                } else {
                    &globals[rc as usize]
                };
                r.codes[rl] == ch.codes[li]
                    && r.body(rl) == ch.body(li)
                    && r.kids(rl).len() == ch.kids(li).len()
                    && r.kids(rl).iter().zip(ch.kids(li)).all(|(&a, &b)| {
                        if a & 1 == 1 || b & 1 == 1 {
                            a == b
                        } else {
                            rg[(a >> 1) as usize] == g[(b >> 1) as usize]
                        }
                    })
            };
            let id = match table.get(&key) {
                Some(&id) if same(id, &g) => {
                    new.push(false);
                    id
                }
                hit => {
                    let id = u32::try_from(reps.len()).map_err(|_| corrupt("too many objects"))?;
                    if hit.is_none() {
                        table.insert(key, id);
                    }
                    reps.push((ci as u32, li as u32));
                    new.push(true);
                    id
                }
            };
            g.push(id);
        }
        globals.push(g);
        fresh.push(new);
        ends[ch.module as usize] = reps.len() as u32;
    }
    drop(table);
    let shared_end: usize;
    // A delta store's copies of the base objects outside the base's shared table that its modules
    // reach: base object → its copy.
    let mut copy_of: FxHashMap<u32, u32> = FxHashMap::default();
    let mut copies = 0usize;
    // Pass 2b (layout 4): the objects renumbered, the ones several modules reach first, then each
    // module's own (a base's objects as its own store numbers them, then a delta's).
    {
        let base_end = if base_len == 0 {
            0
        } else {
            ends[base_len - 1] as usize
        };
        let base_mods: Vec<usize> = (0..base_len).filter(|&mi| alias[mi].is_none()).collect();
        let (base_shared, base_own, _) =
            renumber(0, base_end, &base_mods, &chains, &mut reps, &mut globals, 0);
        for (&mi, &e) in base_mods.iter().zip(&base_own) {
            ends[mi] = e as u32;
        }
        let mods: Vec<usize> = (base_len..closure.len())
            .filter(|&mi| alias[mi].is_none())
            .collect();
        if base.is_some() {
            // The base objects outside its shared table that the delta's modules reach, copied into
            // the delta (in their order, children first) and referenced there: the delta's modules
            // then need their base's shared table only (Mathlib's reach 0.5 M of the core's objects
            // so, 13 MB decoded).
            let reached = base_own_reached(base_shared, base_end, &mods, &chains, &reps, &globals);
            for &x in &reached {
                copy_of.insert(x, reps.len() as u32);
                reps.push(reps[x as usize]);
            }
            copies = reached.len();
            let ours: Vec<bool> = chains
                .iter()
                .map(|c| (c.module as usize) >= base_len)
                .collect();
            use rayon::prelude::*;
            globals
                .par_iter_mut()
                .zip(&ours)
                .filter(|(_, o)| **o)
                .for_each(|(g, _)| {
                    for x in g.iter_mut() {
                        if let Some(&c) = copy_of.get(x) {
                            *x = c;
                        }
                    }
                });
        }
        let hi = reps.len();
        let (shared, own_ends, perm) = renumber(
            base_end,
            hi,
            &mods,
            &chains,
            &mut reps,
            &mut globals,
            copies,
        );
        for (&mi, &e) in mods.iter().zip(&own_ends) {
            ends[mi] = e as u32;
        }
        for c in copy_of.values_mut() {
            *c = perm[*c as usize - base_end];
        }
        shared_end = shared;
    }
    for (mi, a) in alias.iter().enumerate() {
        if let Some(bi) = *a {
            ends[mi] = ends[bi];
        }
    }
    // A delta store: the objects of the base's modules keep their ids (they are numbered first, the
    // same as in the base's own store, which its module table's bounds confirm).
    let first = match base {
        None => 0,
        Some((b, base_len)) => {
            let first = if base_len == 0 {
                0
            } else {
                ends[base_len - 1] as usize
            };
            let bm = module_table(b)?.modules;
            let same = b.base.is_none()
                && b.count as usize == first
                && bm.len() == base_len
                && bm
                    .iter()
                    .zip(closure)
                    .zip(&ends)
                    .all(|((m, c), &e)| m.name == c.name.join(".") && m.end == e);
            if !same {
                return Err(corrupt(
                    "the base store is not the store of the closure's first modules",
                ));
            }
            first
        }
    };
    if let Some(t) = trace {
        t.extend(reps[first..].iter().map(|&(ci, li)| {
            let ch = &chains[ci as usize];
            (ch.module, u8::from(ch.ir), ch.addrs[li as usize])
        }));
    }
    // Pass 3: the columns in id order, the references as move-to-front ranks. The list starts over
    // at each segment (every object so far, in id order), so that a decoder can take up a segment
    // knowing only where it starts: segments decode in parallel. The segments (layout 4): the shared
    // table in segments of `segment` objects, then the modules' own ranges, a segment ending after
    // the module that brings it to `segment` objects, so that a module's own objects are in its
    // segment alone.
    let count = reps.len();
    let starts: Vec<usize> = {
        let mut s = Vec::new();
        let mut at = first;
        while at < shared_end {
            s.push(at);
            at = (at + segment).min(shared_end);
        }
        let mut open = shared_end.max(first);
        for mi in (base_len..closure.len()).filter(|&mi| alias[mi].is_none()) {
            let e = ends[mi] as usize;
            if e >= open + segment && e < count {
                s.push(open);
                open = e;
            }
        }
        if open < count {
            s.push(open);
        }
        s
    };
    let mut enc = Encoded {
        count: (count - first) as u32,
        base: base.map(|(b, _)| Base {
            id: b.content_id_bytes(),
            count: first as u32,
        }),
        segment: segment as u32,
        ..Encoded::default()
    };
    // Each segment's references (context, parent, reference, move-to-front rank), coded once the
    // segment is complete, the segments in parallel (refcode: one block per segment).
    let mut segs: Vec<(u32, usize, Vec<(RefCtx, u32, Ref, u64)>)> = Vec::new();
    let mut nrefs = 0usize;
    let mut seg_starts: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut last = vec![0usize; count];
    let mut last_seg = vec![u32::MAX; count];
    let mut fen = Fenwick::new(0);
    let mut now = 0usize;
    let mut seg = 0u32;
    let mut next_start = 0usize;
    for id in first..count {
        if starts.get(next_start) == Some(&id) {
            seg = next_start as u32;
            next_start += 1;
            let end = starts.get(next_start).copied().unwrap_or(count);
            seg_starts.push((end - id, enc.lens.len(), enc.bodies.len(), nrefs));
            segs.push((id as u32, end - id, Vec::new()));
            let refs_in: usize = reps[id..end]
                .iter()
                .map(|&(ci, li)| {
                    chains[ci as usize]
                        .kids(li as usize)
                        .iter()
                        .filter(|&&w| w & 1 == 0)
                        .count()
                })
                .sum();
            fen = Fenwick::with_prefix(end + refs_in + 2, id);
            now = id;
        }
        let (ci, li) = (reps[id].0 as usize, reps[id].1 as usize);
        let ch = &chains[ci];
        let body = ch.body(li);
        put_var(
            &mut enc.lens,
            (body.len() as u64) << 5 | u64::from(ch.codes[li]),
        );
        enc.bodies.extend_from_slice(body);
        let refs_here = &mut segs.last_mut().expect("a segment").2;
        for (fi, &w) in ch.kids(li).iter().enumerate() {
            let c = RefCtx {
                tag: body[0],
                field: fi.min(255) as u8,
            };
            nrefs += 1;
            if w & 1 == 1 {
                refs_here.push((c, id as u32, Ref::Scalar(w), 0));
            } else {
                let t = globals[ci][(w >> 1) as usize];
                // A copy of a base object: its children copied too are its copies'.
                let t = if id < first + copies {
                    copy_of.get(&t).copied().unwrap_or(t)
                } else {
                    t
                } as usize;
                // An object last placed before this segment is at its id.
                let lt = if last_seg[t] == seg { last[t] } else { t };
                let rank = (fen.sum(now) - fen.sum(lt + 1)) as u64;
                refs_here.push((c, id as u32, Ref::Object(t as u32), rank));
                fen.add(lt, -1);
                fen.add(now, 1);
                last[t] = now;
                last_seg[t] = seg;
                now += 1;
            }
        }
        fen.add(now, 1);
        last[id] = now;
        last_seg[id] = seg;
        now += 1;
    }
    drop(fresh);
    let blocks: Vec<(usize, Vec<u8>)> = {
        use rayon::prelude::*;
        segs.into_par_iter()
            .map(|(first, objects, refs)| {
                let mut e = refcode::SegEnc::new(first, objects);
                for (c, parent, r, rank) in refs {
                    match r {
                        Ref::Scalar(w) => e.scalar(c, parent, w),
                        Ref::Object(t) => e.object(c, parent, t, rank),
                    }
                }
                e.finish()
            })
            .collect()
    };
    enc.refs = refcode::assemble(&blocks);
    // The segment table: each segment's objects and where it starts (its first lens and bodies
    // bytes, its first reference and block), so that a decoder takes up a segment without reading
    // those before; then where the shared table ends (layout 4).
    put_var(&mut enc.modules, seg_starts.len() as u64);
    // One block per segment: segment k's is block k.
    for (k, &(objects, lens, bodies, refs)) in seg_starts.iter().enumerate() {
        put_var(&mut enc.modules, objects as u64);
        put_var(&mut enc.modules, lens as u64);
        put_var(&mut enc.modules, bodies as u64);
        put_var(&mut enc.modules, refs as u64);
        put_var(&mut enc.modules, k as u64);
    }
    put_var(&mut enc.modules, (shared_end.max(first) - first) as u64);
    // The search-path entries the modules came from, by their packages' names.
    let mut entries: Vec<(String, String)> = Vec::new();
    let entry_ids: Vec<u32> = closure[base_len..]
        .iter()
        .map(|m| {
            let e = entry_of(&m.path, &m.name);
            match entries.iter().position(|x| x.0 == e.0) {
                Some(i) => i as u32,
                None => {
                    entries.push(e);
                    (entries.len() - 1) as u32
                }
            }
        })
        .collect();
    put_var(&mut enc.modules, entries.len() as u64);
    for (_, package) in &entries {
        put_str(&mut enc.modules, package);
    }
    // The module table: each module's bound, entry, chains, their headers and roots (a delta
    // store's: the modules after its base's).
    let mut range = vec![(0usize, 0usize); closure.len()];
    let mut ci = 0;
    for (mi, r) in range.iter_mut().enumerate() {
        let start = ci;
        while ci < chains.len() && chains[ci].module == mi as u32 {
            ci += 1;
        }
        *r = (start, ci);
    }
    let ids: Vec<[u8; 16]> = closure[base_len..].par_iter().map(module_id).collect();
    // Lake's hash of each part file, for traces that need no decoding (perf-daemon).
    let hashes: Vec<Vec<(u8, u64)>> = closure[base_len..]
        .par_iter()
        .map(|m| {
            let data = part_bytes(m.data).into_iter().zip(0u8..);
            let ir =
                m.ir.map(part_bytes)
                    .unwrap_or_default()
                    .into_iter()
                    .zip(3u8..);
            data.chain(ir).map(|(b, s)| (s, lake_hash(b))).collect()
        })
        .collect();
    for hs in &hashes {
        enc.part_hashes.push(hs.len() as u8);
        for &(s, h) in hs {
            enc.part_hashes.push(s);
            enc.part_hashes.extend_from_slice(&h.to_le_bytes());
        }
    }
    for (mi, m) in closure.iter().enumerate().skip(base_len) {
        put_str(&mut enc.modules, &m.name.join("."));
        enc.modules.extend_from_slice(&ids[mi - base_len]);
        put_var(&mut enc.modules, u64::from(ends[mi]));
        put_var(&mut enc.modules, u64::from(entry_ids[mi - base_len]));
        let (start, ci) = range[alias[mi].unwrap_or(mi)];
        put_var(&mut enc.modules, (ci - start) as u64);
        for (k, ch) in chains[start..ci].iter().enumerate() {
            enc.modules.push(u8::from(ch.ir));
            enc.modules.extend_from_slice(&ch.base_addr.to_le_bytes());
            put_str(&mut enc.modules, &ch.lean_version);
            put_str(&mut enc.modules, &ch.githash);
            enc.modules.push(ch.flags);
            put_var(&mut enc.modules, ch.roots.len() as u64);
            for &r in &ch.roots {
                if r & 1 == 1 {
                    put_var(&mut enc.modules, r);
                } else {
                    put_var(
                        &mut enc.modules,
                        u64::from(globals[start + k][(r >> 1) as usize]) << 1,
                    );
                }
            }
        }
    }
    Ok(enc)
}

/// Writes `o`'s body (what its layout does not imply) into `body`, leaving out a first scalar
/// word one of Lean's formulas gives back from its children; returns that formula (0: none) and
/// its children.
fn normalize(objs: &ImageObjects, o: &Obj, body: &mut Vec<u8>) -> Result<(u8, Vec<Child<Ptr>>)> {
    body.clear();
    body.push(o.tag());
    let mut code = 0;
    let children: Vec<Child<Ptr>> = match o.tag() {
        0..=TAG_MAX_CTOR => {
            let fields: Vec<Child<Ptr>> = o.fields().map(image_child).collect();
            let s = o.scalars();
            body.push(fields.len() as u8);
            let mut from = 0;
            if s.len() >= 8 {
                let w = u64::from_le_bytes(s[..8].try_into().unwrap());
                if let Some(&c) = formulas(o.tag(), fields.len(), s.len())
                    .iter()
                    .find(|&&c| derive(objs, c, &fields) == Some(w))
                {
                    code = c;
                    from = 8;
                }
            }
            body.extend_from_slice(&s[from..]);
            fields
        }
        TAG_ARRAY => {
            let n = o.array_len()?;
            put_var(body, n as u64);
            (0..n)
                .map(|i| o.array_get(i).map(image_child))
                .collect::<slean_olean::Result<_>>()?
        }
        TAG_SCALAR_ARRAY => {
            let (elem, data) = o.sarray()?;
            body.push(elem as u8);
            put_var(body, data.len() as u64);
            body.extend_from_slice(data);
            Vec::new()
        }
        TAG_STRING => {
            body.extend_from_slice(o.str()?.as_bytes());
            Vec::new()
        }
        TAG_MPZ => {
            let (neg, limbs) = o.mpz_limbs()?;
            body.push(u8::from(neg));
            for l in limbs {
                body.extend_from_slice(&l.to_le_bytes());
            }
            Vec::new()
        }
        TAG_THUNK if o.thunk_closure()?.is_none() => vec![image_child(o.value()?)],
        t => {
            return Err(corrupt(format!(
                "{:?}: an object of tag {t} in a module part",
                o.ptr
            )));
        }
    };
    Ok((code, children))
}

/// A decoded value store: its objects in flat arrays (see [`Flat`]), and its module table.
#[derive(Clone, Debug, Default)]
pub struct Decoded {
    tags: Vec<u8>,
    /// Where each object's children start (`u32`: a store of up to 4 Gi children; the Mathlib
    /// store has 371 M), and where its data starts (up to 4 GiB; Mathlib: 1.2 GB): half the
    /// memory of 64-bit offsets, 1.2 GB less for the Mathlib store.
    kid_at: Vec<u32>,
    /// Each child's word in 32 bits ([`BIG`]: kept in `big`, by its index here): 1.5 GB less for
    /// the Mathlib store than 64-bit words.
    kids: Vec<u32>,
    big: FxHashMap<u32, u64>,
    data_at: Vec<u32>,
    data: Vec<u8>,
    pub modules: Vec<ModuleParts>,
}

impl Decoded {
    fn flat(&self) -> Flat<'_> {
        Flat {
            tags: &self.tags,
            kid_at: &self.kid_at,
            kids: &self.kids,
            big: &self.big,
            data_at: &self.data_at,
            data: &self.data,
        }
    }

    /// How many objects the store holds.
    pub fn len(&self) -> usize {
        self.tags.len()
    }

    /// Whether the store holds no object.
    pub fn is_empty(&self) -> bool {
        self.tags.is_empty()
    }

    /// How many objects, children and bytes of data the decoded store holds.
    pub fn sizes(&self) -> (usize, usize, usize) {
        (self.tags.len(), self.kids.len(), self.data.len())
    }
}

/// The module table of a store: each module's name, the number of objects its chains need (the
/// objects are numbered in closure order, so a module needs a prefix of them), and its chains.
/// The modules a store holds, in its order, with their packages and chains, read from its module
/// table alone (no column decoded; a delta store's too): what an index of stores lists (spec 037
/// FR2; perf-db).
pub fn modules(enc: &Encoded) -> Result<Vec<ModuleParts>> {
    module_table(enc).map(|t| t.modules)
}

/// A store's module table: its segments, where its shared table ends (layout 4: the objects several
/// of its modules reach, numbered first), and its modules.
struct Table {
    segs: Vec<SegStart>,
    shared_end: usize,
    modules: Vec<ModuleParts>,
}

fn module_table(enc: &Encoded) -> Result<Table> {
    let n = enc.count as usize;
    // A delta store's objects are numbered after its base's.
    let first = enc.base.map_or(0, |b| b.count as usize);
    let mut m = Cursor {
        b: &enc.modules,
        pos: 0,
    };
    let string = |m: &mut Cursor| -> Result<String> {
        let len = m.var()? as usize;
        String::from_utf8(m.take(len)?.to_vec()).map_err(|_| corrupt("a module table string"))
    };
    // The segment table: each segment's objects (none empty, all of them the store's).
    let nsegs = m.var()? as usize;
    if nsegs > n {
        return Err(corrupt("a segment table longer than the store"));
    }
    let mut segs = Vec::with_capacity(nsegs);
    let mut at = first;
    for _ in 0..nsegs {
        let objects = m.var()? as usize;
        if objects == 0 || objects > first + n - at {
            return Err(corrupt("a segment's objects"));
        }
        let s = SegStart {
            id: at,
            lens: m.var()? as usize,
            bodies: m.var()? as usize,
            refs: m.var()? as usize,
            block: m.var()? as usize,
        };
        let ordered = segs.last().is_none_or(|p: &SegStart| {
            p.lens <= s.lens && p.bodies <= s.bodies && p.refs <= s.refs && p.block <= s.block
        });
        if !ordered {
            return Err(corrupt("a segment's start"));
        }
        segs.push(s);
        at += objects;
    }
    if at != first + n {
        return Err(corrupt("segments that do not cover the store"));
    }
    let shared_end = usize::try_from(m.var()?)
        .ok()
        .filter(|&s| s <= n)
        .ok_or_else(|| corrupt("a shared table past the store"))?
        + first;
    // The search-path entries' packages.
    let nentries = m.var()? as usize;
    if nentries > enc.modules.len() {
        return Err(corrupt("a module table's entries"));
    }
    let mut packages = Vec::with_capacity(nentries);
    for _ in 0..nentries {
        packages.push(string(&mut m)?);
    }
    let mut modules = Vec::new();
    let mut prev_end = 0u32;
    while m.pos < m.b.len() {
        let name = string(&mut m)?;
        let id: [u8; 16] = m
            .take(16)?
            .try_into()
            .map_err(|_| corrupt("a module's id"))?;
        let end = u32::try_from(m.var()?)
            .ok()
            .filter(|&e| e as usize <= first + n && (enc.base.is_some() || e >= prev_end))
            .ok_or_else(|| corrupt("a module's object bound"))?;
        prev_end = end;
        let entry = u32::try_from(m.var()?)
            .ok()
            .filter(|&e| (e as usize) < packages.len())
            .ok_or_else(|| corrupt("a module's entry"))?;
        let package = packages[entry as usize].clone();
        let nchains = m.var()? as usize;
        if nchains > 2 {
            return Err(corrupt("a module with more than two chains"));
        }
        let mut chains = Vec::with_capacity(nchains);
        for _ in 0..nchains {
            let ir = m.take(1)?[0] != 0;
            let base_addr = u64::from_le_bytes(m.take(8)?.try_into().unwrap());
            let lean_version = string(&mut m)?;
            let githash = string(&mut m)?;
            let flags = m.take(1)?[0];
            let nparts = m.var()? as usize;
            let most = if ir {
                IR_SUFFIXES.len()
            } else {
                DATA_SUFFIXES.len()
            };
            if nparts == 0 || nparts > most {
                return Err(corrupt("a chain's part count"));
            }
            let mut roots = Vec::with_capacity(nparts);
            for _ in 0..nparts {
                let v = m.var()?;
                roots.push(if v & 1 == 1 {
                    Child::Scalar(v)
                } else {
                    let i = u32::try_from(v >> 1).ok().filter(|&i| i < end);
                    Child::Obj(i.ok_or_else(|| corrupt("a root out of range"))?)
                });
            }
            chains.push(Chain {
                ir,
                base_addr,
                lean_version,
                githash,
                flags,
                roots,
            });
        }
        modules.push(ModuleParts {
            name,
            id,
            end,
            entry,
            package,
            chains,
        });
    }
    Ok(Table {
        segs,
        shared_end,
        modules,
    })
}

/// Where a segment of a store starts: its first object, its place in `lens` and `bodies`, its first
/// reference and the references column's block it starts at.
#[derive(Clone, Copy, Debug)]
struct SegStart {
    id: usize,
    lens: usize,
    bodies: usize,
    refs: usize,
    block: usize,
}

/// Where one segment's objects go in the decoded arrays: its slices of them (decoded in place,
/// the segments in parallel), and the offsets its children and data start at.
struct SegSlices<'d> {
    tags: &'d mut [u8],
    /// After each object, where its children end (`Decoded::kid_at` past its first entry).
    kid_at: &'d mut [u32],
    kids: &'d mut [u32],
    /// After each object, where its data ends.
    data_at: &'d mut [u32],
    data: &'d mut [u8],
    kid_base: u64,
    data_base: u64,
}

/// The data bytes [`Decoded`] keeps for an object of body `b` and formula `code`: a derived word
/// (left zero until derived) and its scalars for a constructor; the element size and bytes of a
/// scalar array; a string's bytes; a bignum's sign and limbs.
fn data_len(b: &[u8], code: u8) -> Result<usize> {
    let tag = *b.first().ok_or_else(|| corrupt("an empty body"))?;
    Ok(match tag {
        0..=TAG_MAX_CTOR => {
            if b.len() < 2 {
                return Err(corrupt("a constructor without its field count"));
            }
            usize::from(code != 0) * 8 + b.len() - 2
        }
        TAG_SCALAR_ARRAY => {
            let mut c = Cursor {
                b: b.get(2..).ok_or_else(|| corrupt("a scalar array"))?,
                pos: 0,
            };
            1 + c.var()? as usize
        }
        TAG_STRING | TAG_MPZ => b.len() - 1,
        _ => 0,
    })
}

/// Decodes a value store as far as asked (spec 018 FR13: a module needs the objects up to its
/// bound, so hydrating it decodes a prefix of the store), whole segments at a time and the
/// segments in parallel (the move-to-front list starts over at each: [`Encoded::segment`]); the
/// derived fields are then computed in id order (an object's children come before it). A
/// malformed store is refused.
/// The store a [`Decoder`] reads: borrowed, or its own (a [`StoreReader`]'s, dropped with it).
enum EncRef<'a> {
    Borrowed(&'a Encoded),
    Owned(std::sync::Arc<Encoded>),
}

impl std::ops::Deref for EncRef<'_> {
    type Target = Encoded;
    fn deref(&self) -> &Encoded {
        match self {
            EncRef::Borrowed(e) => e,
            EncRef::Owned(e) => e,
        }
    }
}

pub struct Decoder<'a> {
    enc: EncRef<'a>,
    /// The id of the store's first object (a delta store's base's object count, else 0).
    first: usize,
    blocks: Vec<refcode::Block>,
    segs: Vec<SegStart>,
    /// Segments decoded so far.
    done: usize,
    d: Decoded,
    by_name: FxHashMap<String, usize>,
}

/// The number of children an object of this body has (its fields, its elements, its value).
fn kids_of(b: &[u8]) -> Result<u64> {
    let tag = *b.first().ok_or_else(|| corrupt("an empty body"))?;
    Ok(match tag {
        0..=TAG_MAX_CTOR => u64::from(
            *b.get(1)
                .ok_or_else(|| corrupt("a constructor without its field count"))?,
        ),
        TAG_ARRAY => Cursor { b: &b[1..], pos: 0 }.var()?,
        TAG_THUNK => 1,
        _ => 0,
    })
}

impl<'a> Decoder<'a> {
    /// A decoder at the store's first object (its module table read, where each segment starts
    /// found from `lens` and `bodies`).
    pub fn new(enc: &'a Encoded) -> Result<Decoder<'a>> {
        Decoder::fresh(EncRef::Borrowed(enc))
    }

    fn fresh(enc: EncRef<'a>) -> Result<Decoder<'a>> {
        if enc.base.is_some() {
            return Err(corrupt("a delta store decodes over its base"));
        }
        let n = enc.count as usize;
        let mut d = Decoded {
            tags: Vec::with_capacity(n),
            kid_at: Vec::with_capacity(n + 1),
            kids: Vec::new(),
            big: FxHashMap::default(),
            data_at: Vec::with_capacity(n + 1),
            data: Vec::new(),
            modules: Vec::new(),
        };
        d.kid_at.push(0);
        d.data_at.push(0);
        Decoder::start(enc, d)
    }

    /// spec 018 FR14: a decoder of the delta store `enc` over its base's objects (`base`, the base
    /// store of content id `base_id` decoded): the delta's objects are numbered after them, and its
    /// module table is the decoded one.
    pub fn with_base(enc: &'a Encoded, base: Decoded, base_id: [u8; 16]) -> Result<Decoder<'a>> {
        Decoder::over(EncRef::Borrowed(enc), base, base_id)
    }

    /// [`Decoder::new`] owning its store (a [`StoreReader`]'s: its columns freed with it).
    pub fn new_owned(enc: std::sync::Arc<Encoded>) -> Result<Decoder<'static>> {
        Decoder::fresh(EncRef::Owned(enc))
    }

    /// [`Decoder::with_base`] owning its store.
    pub fn with_base_owned(
        enc: std::sync::Arc<Encoded>,
        base: Decoded,
        base_id: [u8; 16],
    ) -> Result<Decoder<'static>> {
        Decoder::over(EncRef::Owned(enc), base, base_id)
    }

    fn over(enc: EncRef<'a>, base: Decoded, base_id: [u8; 16]) -> Result<Decoder<'a>> {
        let want = Base {
            id: base_id,
            count: u32::try_from(base.len()).map_err(|_| corrupt("too many objects"))?,
        };
        if enc.base != Some(want) {
            return Err(corrupt("a delta store over another base"));
        }
        Decoder::start(enc, base)
    }

    /// A decoder of `enc` continuing `d` (its objects, numbered before the store's).
    fn start(enc: EncRef<'a>, mut d: Decoded) -> Result<Decoder<'a>> {
        let first = d.len();
        let blocks = refcode::blocks(&enc.refs)?;
        let total: usize = blocks.iter().map(|b| b.refs).sum();
        let Table {
            segs,
            shared_end: _,
            modules,
        } = module_table(&enc)?;
        let by_name = modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.clone(), i))
            .collect();
        // Each segment starts at a block (the encoder splits the blocks there).
        let mut before = Vec::with_capacity(blocks.len() + 1);
        before.push(0usize);
        for b in &blocks {
            before.push(before.last().unwrap() + b.refs);
        }
        for s in &segs {
            if before.get(s.block) != Some(&s.refs) {
                return Err(corrupt("a segment that does not start at a block"));
            }
        }
        if segs
            .first()
            .is_some_and(|s| s.lens != 0 || s.bodies != 0 || s.refs != 0)
            || segs.last().is_some_and(|s| {
                s.lens > enc.lens.len() || s.bodies > enc.bodies.len() || s.refs > total
            })
        {
            return Err(corrupt("a segment table that does not fit the columns"));
        }
        d.kids.reserve(total);
        d.modules = modules;
        Ok(Decoder {
            enc,
            first,
            blocks,
            segs,
            done: 0,
            d,
            by_name,
        })
    }

    /// The objects decoded so far (and the module table).
    pub fn decoded(&self) -> &Decoded {
        &self.d
    }

    /// The index of module `name` in the module table.
    pub fn module(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    /// Decodes at least the objects up to `end`: the segments holding them not decoded yet, in
    /// parallel, then their derived fields in id order.
    pub fn advance_to(&mut self, end: usize) -> Result<()> {
        use rayon::prelude::*;
        // The segments starting before `end`.
        let end = end.min(self.total());
        let need = self.segs.partition_point(|s| s.id < end);
        if need <= self.done {
            return Ok(());
        }
        let total = self.total();
        let (enc, segs, blocks) = (&*self.enc, &self.segs[..], &self.blocks[..]);
        let ks: Vec<usize> = (self.done..need).collect();
        // Each segment's objects, children and data bytes, then the arrays grown once and split
        // into the segments' parts, which decode in parallel straight into them.
        let sizes: Vec<(usize, usize, usize)> = ks
            .par_iter()
            .map(|&k| seg_sizes(enc, segs, blocks, total, k))
            .collect::<Result<_>>()?;
        let d = &mut self.d;
        let (o0, k0, d0) = (d.tags.len(), d.kids.len(), d.data.len());
        let no: usize = sizes.iter().map(|s| s.0).sum();
        let nk: usize = sizes.iter().map(|s| s.1).sum();
        let nd: usize = sizes.iter().map(|s| s.2).sum();
        if k0 + nk > u32::MAX as usize || d0 + nd > u32::MAX as usize {
            return Err(corrupt(
                "a store too large to decode (more than 4 Gi children or 4 GiB of data)",
            ));
        }
        d.tags.resize(o0 + no, 0);
        d.kid_at.resize(o0 + 1 + no, 0);
        d.kids.resize(k0 + nk, 0);
        d.data_at.resize(o0 + 1 + no, 0);
        d.data.resize(d0 + nd, 0);
        let (mut tags, mut kid_at, mut kids) = (
            &mut d.tags[o0..],
            &mut d.kid_at[o0 + 1..],
            &mut d.kids[k0..],
        );
        let (mut data_at, mut data) = (&mut d.data_at[o0 + 1..], &mut d.data[d0..]);
        let (mut kid_base, mut data_base) = (k0 as u64, d0 as u64);
        let mut jobs = Vec::with_capacity(ks.len());
        for (&k, &(o, kk, dd)) in ks.iter().zip(&sizes) {
            let (t, rest) = std::mem::take(&mut tags).split_at_mut(o);
            tags = rest;
            let (ka, rest) = std::mem::take(&mut kid_at).split_at_mut(o);
            kid_at = rest;
            let (kd, rest) = std::mem::take(&mut kids).split_at_mut(kk);
            kids = rest;
            let (da, rest) = std::mem::take(&mut data_at).split_at_mut(o);
            data_at = rest;
            let (dt, rest) = std::mem::take(&mut data).split_at_mut(dd);
            data = rest;
            jobs.push((
                k,
                SegSlices {
                    tags: t,
                    kid_at: ka,
                    kids: kd,
                    data_at: da,
                    data: dt,
                    kid_base,
                    data_base,
                },
            ));
            kid_base += kk as u64;
            data_base += dd as u64;
        }
        // At most [`decode_threads`] segments at once: each holds its reference decoder's state
        // (its models and its sibling map, tens of MB) while it decodes (a whole Mathlib store
        // decoded on 166 threads at once peaked at 24 GB, 7 GB of it the decoded store).
        let decoded: Vec<(Vec<u8>, Vec<(u32, u64)>)> = run_on(decode_pool(), || {
            jobs.into_par_iter()
                .map(|(k, out)| segment_into(enc, segs, blocks, total, k, out))
                .collect::<Result<_>>()
        })?;
        let mut codes = Vec::with_capacity(decoded.len());
        for (c, big) in decoded {
            codes.push(c);
            self.d.big.extend(big);
        }
        // The derived fields, in id order (an object's children come before it).
        let mut i = o0;
        for c in codes {
            for code in c {
                if code != 0 {
                    let fields: Vec<Child<u32>> = self.d.flat().kids(i).map(unpack).collect();
                    let w = derive(&self.d.flat(), code, &fields)
                        .ok_or_else(|| corrupt("a derived field that does not derive"))?;
                    let at = self.d.data_at[i] as usize;
                    self.d.data[at..at + 8].copy_from_slice(&w.to_le_bytes());
                }
                i += 1;
            }
        }
        self.done = need;
        // Decoded whole: a decoder owning its store keeps only its module table (the columns
        // read, 1 GB for the Mathlib store, freed while its modules' files are built).
        if self.done == self.segs.len()
            && let EncRef::Owned(e) = &self.enc
            && !e.lens.is_empty()
        {
            self.enc = EncRef::Owned(std::sync::Arc::new(Encoded {
                count: e.count,
                base: e.base,
                segment: e.segment,
                modules: e.modules.clone(),
                recorded_id: Some(e.content_id_bytes()),
                ..Encoded::default()
            }));
        }
        Ok(())
    }

    /// Decodes the rest.
    pub fn finish(mut self) -> Result<Decoded> {
        self.advance_to(self.total())?;
        Ok(self.d)
    }

    /// The objects there are once decoded: the base's, then the store's.
    fn total(&self) -> usize {
        self.first + self.enc.count as usize
    }
}

/// Segment `k`'s end: its last object + 1, its last reference + 1, and where its lens and bodies
/// end (the next segment's starts, or the columns' ends).
fn seg_end(
    enc: &Encoded,
    segs: &[SegStart],
    blocks: &[refcode::Block],
    total: usize,
    k: usize,
) -> (usize, usize, usize, usize) {
    match segs.get(k + 1) {
        Some(t) => (t.id, t.refs, t.lens, t.bodies),
        None => (
            total,
            blocks.iter().map(|b| b.refs).sum(),
            enc.lens.len(),
            enc.bodies.len(),
        ),
    }
}

/// Segment `k`'s objects, children and data bytes (read from its lens and bodies), checked to end
/// where the next segment starts.
fn seg_sizes(
    enc: &Encoded,
    segs: &[SegStart],
    blocks: &[refcode::Block],
    total: usize,
    k: usize,
) -> Result<(usize, usize, usize)> {
    let s = segs[k];
    let (end_id, end_refs, end_lens, end_bodies) = seg_end(enc, segs, blocks, total, k);
    let (mut lens, mut bodies) = (
        Cursor {
            b: &enc.lens,
            pos: s.lens,
        },
        Cursor {
            b: &enc.bodies,
            pos: s.bodies,
        },
    );
    let (mut kids, mut data) = (0usize, 0usize);
    for _ in s.id..end_id {
        let lc = lens.var()?;
        let b = bodies.take((lc >> 5) as usize)?;
        kids += kids_of(b)? as usize;
        data += data_len(b, (lc & 31) as u8)?;
    }
    if kids != end_refs - s.refs || lens.pos != end_lens || bodies.pos != end_bodies {
        return Err(corrupt("a segment that does not end where the next starts"));
    }
    Ok((end_id - s.id, kids, data))
}

/// Decodes segment `k` on its own into `out`: its references' blocks with their contexts, then its
/// objects, replaying the move-to-front list from its start (every earlier object at its id).
/// Returns each object's formula (the derived fields are left zero).
fn segment_into(
    enc: &Encoded,
    segs: &[SegStart],
    blocks: &[refcode::Block],
    total: usize,
    k: usize,
    out: SegSlices<'_>,
) -> Result<(Vec<u8>, Vec<(u32, u64)>)> {
    let s = segs[k];
    // The children whose words do not fit in 32 bits ([`BIG`]), by their index in `kids`.
    let mut big: Vec<(u32, u64)> = Vec::new();
    let (end_id, end_refs, _, _) = seg_end(enc, segs, blocks, total, k);
    let cursors = || {
        (
            Cursor {
                b: &enc.lens,
                pos: s.lens,
            },
            Cursor {
                b: &enc.bodies,
                pos: s.bodies,
            },
        )
    };
    // Its block: the segment's references, decoded as its objects are (refcode, layout 2).
    let blk = blocks
        .get(s.block)
        .filter(|b| b.refs == end_refs - s.refs)
        .ok_or_else(|| corrupt("a segment without its block"))?;
    let count = end_id - s.id;
    let mut dec = refcode::SegDec::new(&enc.refs[blk.start..blk.end], s.id as u32, count)?;
    let refs = blk.refs;
    // Its objects, the move-to-front list replayed: one slot per object and per object reference,
    // an object not moved in this segment at its id.
    let mut fen = Fenwick::with_prefix(end_id + refs + 2, s.id);
    let mut slot_obj: Vec<u32> = Vec::with_capacity(count + refs);
    // Where each object moved in this segment is: the segment's own objects in an array, earlier
    // ones (fewer) in a table.
    let mut slot_new: Vec<u32> = vec![u32::MAX; count];
    let mut slot_old: FxHashMap<u32, u32> = FxHashMap::default();
    let mut now = s.id;
    let mut codes = Vec::with_capacity(count);
    let mut left = refs;
    let (mut lens, mut bodies) = cursors();
    let place = |fen: &mut Fenwick,
                 slot_obj: &mut Vec<u32>,
                 slot_new: &mut Vec<u32>,
                 slot_old: &mut FxHashMap<u32, u32>,
                 now: &mut usize,
                 t: u32| {
        fen.add(*now, 1);
        slot_obj.push(t);
        if (t as usize) >= s.id {
            slot_new[t as usize - s.id] = *now as u32;
        } else {
            slot_old.insert(t, *now as u32);
        }
        *now += 1;
    };
    let SegSlices {
        tags,
        kid_at,
        kids,
        data_at,
        data,
        kid_base,
        data_base,
    } = out;
    let (mut nk, mut nd) = (0usize, 0usize);
    // Appends to the segment's data (its size was counted from the same bodies).
    let put = |data: &mut [u8], nd: &mut usize, bytes: &[u8]| -> Result<()> {
        data.get_mut(*nd..*nd + bytes.len())
            .ok_or_else(|| corrupt("a segment's data"))?
            .copy_from_slice(bytes);
        *nd += bytes.len();
        Ok(())
    };
    for (j, id) in (s.id..end_id).enumerate() {
        let lc = lens.var()?;
        let (len, code) = ((lc >> 5) as usize, (lc & 31) as u8);
        let b = bodies.take(len)?;
        let tag = b[0];
        for fi in 0..kids_of(b)? {
            if left == 0 {
                return Err(corrupt("too few references"));
            }
            left -= 1;
            let c = RefCtx {
                tag,
                field: fi.min(255) as u8,
            };
            // A move-to-front rank's object (one active slot per object made so far).
            let resolve = |r: u64| -> Result<u32> {
                let rank = i64::try_from(r).map_err(|_| corrupt("a reference out of range"))?;
                let active = id as i64;
                let slot = fen
                    .find(active - rank)
                    .filter(|_| rank < active)
                    .ok_or_else(|| corrupt("a reference out of range"))?;
                Ok(if slot < s.id {
                    slot as u32
                } else {
                    slot_obj[slot - s.id]
                })
            };
            let w = match dec.next(c, id as u32, resolve)? {
                Ref::Scalar(v) => {
                    if v & 1 == 0 {
                        return Err(corrupt("a boxed scalar that is not odd"));
                    }
                    v
                }
                Ref::Object(t) => {
                    if t as usize >= id {
                        return Err(corrupt("a reference to an object not made yet"));
                    }
                    // Moved to the front, however it was coded.
                    let slot = if (t as usize) >= s.id {
                        slot_new[t as usize - s.id] as usize
                    } else {
                        slot_old.get(&t).map_or(t as usize, |&x| x as usize)
                    };
                    fen.add(slot, -1);
                    place(
                        &mut fen,
                        &mut slot_obj,
                        &mut slot_new,
                        &mut slot_old,
                        &mut now,
                        t,
                    );
                    u64::from(t) << 1
                }
            };
            *kids
                .get_mut(nk)
                .ok_or_else(|| corrupt("a segment's children"))? = match small(w) {
                Some(s) => s,
                None => {
                    big.push(((kid_base + nk as u64) as u32, w));
                    BIG
                }
            };
            nk += 1;
        }
        match tag {
            0..=TAG_MAX_CTOR => {
                if code != 0 {
                    put(data, &mut nd, &[0; 8])?;
                }
                put(data, &mut nd, &b[2..])?;
            }
            TAG_ARRAY => {}
            TAG_SCALAR_ARRAY => {
                let elem = *b.get(1).ok_or_else(|| corrupt("a scalar array"))?;
                let mut c = Cursor { b: &b[2..], pos: 0 };
                let len = c.var()? as usize;
                let bytes = c.take(len)?;
                if elem == 0 || len % usize::from(elem) != 0 {
                    return Err(corrupt("a scalar array's element size"));
                }
                put(data, &mut nd, &[elem])?;
                put(data, &mut nd, bytes)?;
            }
            TAG_STRING => {
                std::str::from_utf8(&b[1..]).map_err(|_| corrupt("a string that is not UTF-8"))?;
                put(data, &mut nd, &b[1..])?;
            }
            TAG_MPZ => {
                let neg = *b.get(1).ok_or_else(|| corrupt("a bignum"))?;
                if neg > 1 || (b.len() - 2) % 8 != 0 {
                    return Err(corrupt("a bignum's sign or limbs"));
                }
                put(data, &mut nd, &b[1..])?;
            }
            TAG_THUNK => {}
            t => return Err(corrupt(format!("an object of tag {t}"))),
        }
        if code != 0 && tag > TAG_MAX_CTOR {
            return Err(corrupt("a formula on an object that is not a constructor"));
        }
        tags[j] = tag;
        kid_at[j] = (kid_base + nk as u64) as u32;
        data_at[j] = (data_base + nd as u64) as u32;
        codes.push(code);
        place(
            &mut fen,
            &mut slot_obj,
            &mut slot_new,
            &mut slot_old,
            &mut now,
            id as u32,
        );
    }
    dec.done()?;
    if left != 0 || nk != kids.len() || nd != data.len() {
        return Err(corrupt("more references than children"));
    }
    Ok((codes, big))
}

/// Decodes a whole value store ([`Decoder`]), then checks that every column is used up.
pub fn decode(enc: &Encoded) -> Result<Decoded> {
    Decoder::new(enc)?.finish()
}

impl ObjGraph for Decoded {
    type Id = u32;
    fn node(&self, id: u32) -> slean_olean::Result<Node<'_, u32>> {
        node_in(self.flat(), id as usize, id)
    }
}

/// The node of object `i` of `flat` (value `id`, for errors).
fn node_in(flat: Flat<'_>, i: usize, id: u32) -> slean_olean::Result<Node<'_, u32>> {
    {
        let tag = *flat
            .tags
            .get(i)
            .ok_or_else(|| slean_olean::Error::Corrupt(format!("value {id} out of range")))?;
        let kids = || flat.kids(i).map(unpack).collect::<Vec<_>>();
        let data = flat.data(i);
        Ok(match tag {
            0..=TAG_MAX_CTOR => Node::Ctor {
                tag,
                fields: kids(),
                scalars: data,
            },
            TAG_ARRAY => Node::Array(kids()),
            TAG_SCALAR_ARRAY => Node::ScalarArray(data[0], &data[1..]),
            TAG_STRING => Node::String(
                data,
                std::str::from_utf8(data).map_or(0, |s| s.chars().count() as u64),
            ),
            TAG_MPZ => Node::Mpz(
                data[0] != 0,
                data[1..]
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .map(|c| u64::from_le_bytes(*c))
                    .collect(),
            ),
            _ => Node::Thunk(unpack(flat.kids(i).next().ok_or_else(|| {
                slean_olean::Error::Corrupt("a thunk without its value".into())
            })?)),
        })
    }
}

impl Decoded {
    /// The files of module `m`'s chains, compacted from the store, each with its suffix: the
    /// bytes of its `.olean` (`.olean.server`, `.olean.private`), then of its `.ir.sig` and `.ir`.
    pub fn module_files(&self, m: usize) -> Result<Vec<(&'static str, Vec<u8>)>> {
        let mp = self
            .modules
            .get(m)
            .ok_or_else(|| corrupt("no such module"))?;
        files_of(self, mp)
    }
}

/// The files of module `mp`'s chains, compacted from `g`, each with its suffix.
fn files_of(g: &impl ObjGraph<Id = u32>, mp: &ModuleParts) -> Result<Vec<(&'static str, Vec<u8>)>> {
    {
        let mut out = Vec::new();
        for ch in &mp.chains {
            let suffixes: &[&'static str] = if ch.ir { &IR_SUFFIXES } else { &DATA_SUFFIXES };
            // v4.37's `OLEAN_VERSION` is 4; v4.33-v4.36 plain parts are version 2 (spec 036 FR4).
            let version = if ch.lean_version.starts_with("4.37") {
                4
            } else {
                2
            };
            let mut c = Compactor::new(ch.base_addr);
            // The store's objects are deduplicated whole: equal bytes are one object already.
            c.max_shared = true;
            for (&r, &s) in ch.roots.iter().zip(suffixes) {
                let bytes = c
                    .write_part(g, r, &ch.lean_version, &ch.githash, ch.flags, version)
                    .map_err(|e| corrupt(e.to_string()))?;
                out.push((s, bytes));
            }
        }
        Ok(out)
    }
}

impl Decoded {
    /// Writes every module's files under `dir` (`A/B/C.olean` for module `A.B.C`, and so on): a
    /// directory to put on `LEAN_PATH` in place of the files the store was made from.
    pub fn hydrate(&self, dir: &std::path::Path) -> Result<usize> {
        use rayon::prelude::*;
        // Modules compact independently (each from the shared, read-only graph): in parallel,
        // each written as soon as it is compacted.
        let counts: Vec<usize> = (0..self.modules.len())
            .into_par_iter()
            .map(|i| self.write_module(i, dir))
            .collect::<Result<_>>()?;
        Ok(counts.iter().sum())
    }

    /// Writes module `i`'s files under `dir` (`A/B/C.olean` for module `A.B.C`, and so on), each
    /// under a temporary name first and renamed into place, so that a reader never sees a partial
    /// file. The objects its chains need must be decoded. Returns how many files it wrote.
    pub fn write_module(&self, i: usize, dir: &std::path::Path) -> Result<usize> {
        let mp = self
            .modules
            .get(i)
            .ok_or_else(|| corrupt("no such module"))?;
        if mp
            .name
            .split('.')
            .any(|c| c.is_empty() || c == ".." || c.contains('/'))
        {
            return Err(corrupt(format!("a module name: {}", mp.name)));
        }
        let stem = dir.join(mp.name.replace('.', "/"));
        if let Some(p) = stem.parent() {
            std::fs::create_dir_all(p).map_err(|e| Error::Io(p.to_path_buf(), e))?;
        }
        let files = self.module_files(i)?;
        for (suffix, bytes) in &files {
            let mut path = stem.clone().into_os_string();
            path.push(suffix);
            let path = std::path::PathBuf::from(path);
            let mut tmp = path.clone().into_os_string();
            tmp.push(format!(".tmp.{}", std::process::id()));
            let tmp = std::path::PathBuf::from(tmp);
            std::fs::write(&tmp, bytes).map_err(|e| Error::Io(tmp.clone(), e))?;
            std::fs::rename(&tmp, &path).map_err(|e| Error::Io(path.clone(), e))?;
            announce_written(&path);
        }
        Ok(files.len())
    }
}

/// Called with each module file hydration writes, once it is in place: slean's driver records it
/// as validated (spec 017 FR22), the compactor's output being well formed by construction, so that
/// the next process reading it does not walk it. Set once at startup.
static WRITTEN_HOOK: OnceLock<fn(&std::path::Path)> = OnceLock::new();

/// Sets the hook called with each module file hydration writes ([`Decoded::write_module`]).
pub fn set_written_hook(hook: fn(&std::path::Path)) {
    let _ = WRITTEN_HOOK.set(hook);
}

/// Announces a module file written from a store elsewhere than [`Decoded::write_module`] (spec 038
/// FR1's region cache), as that does, once it is in place: recorded as validated (spec 017 FR22:
/// the compactor's own output, whatever process wrote it, an installer's included), and the
/// written-file hook called with it.
pub fn announce_written(path: &std::path::Path) {
    slean_olean::valid_cache::note_written(path);
    if let Some(hook) = WRITTEN_HOOK.get() {
        hook(path);
    }
}

impl Decoder<'_> {
    /// Writes module `i`'s files under `dir` ([`Decoded::write_module`]), decoding first as far as
    /// the module needs (a prefix of the store).
    pub fn hydrate_module(&mut self, i: usize, dir: &std::path::Path) -> Result<usize> {
        let end = self
            .d
            .modules
            .get(i)
            .ok_or_else(|| corrupt("no such module"))?
            .end as usize;
        self.advance_to(end)?;
        self.d.write_module(i, dir)
    }
}

/// The value store `db` carries (spec 018 FR13), if it has one.
pub fn of_db(db: &crate::Db) -> Result<Option<Encoded>> {
    of_sections(|id| Ok(db.section_bytes(id).map(<[u8]>::to_vec)))
}

/// spec 018 FR14: the value store of a database file's bytes (a whole database, or a store on its
/// own as [`to_file`] writes one), if it has one.
pub fn of_file(b: &[u8]) -> Result<Option<Encoded>> {
    let h = crate::format::parse_header(b)?;
    of_sections(|id| {
        let Some(i) = h.sections.iter().position(|s| s.0 == id) else {
            return Ok(None);
        };
        let (r, c) = (h.sections[i].1.clone(), h.codecs[i]);
        let stored = b.get(r).ok_or_else(|| corrupt("a section past the file"))?;
        if c == crate::format::codec::RAW {
            Ok(Some(stored.to_vec()))
        } else {
            Ok(Some(
                crate::format::decode_section(id, c, stored)?
                    .as_bytes()
                    .to_vec(),
            ))
        }
    })
}

/// spec 018 FR14: the value store of the database file at `path` (mapped; a whole database or a store
/// on its own), if it has one.
pub fn of_path(path: &std::path::Path) -> Result<Option<Encoded>> {
    of_file(crate::map_file(path)?.as_ref())
}

/// spec 038 FR2: the content id of the store file at `path` and each of its modules' own content
/// ids ([`module_id`]: a module's own `.slean` gives its module's), read from its module table
/// alone; `None` for a file without a value store.
pub fn ids_of_path(path: &std::path::Path) -> Result<Option<([u8; 16], Vec<(String, [u8; 16])>)>> {
    let m = crate::map_file(path)?;
    let Some((id, enc)) = table_of_file(m.as_ref())? else {
        return Ok(None);
    };
    let modules = module_table(&enc)?.modules;
    Ok(Some((
        id,
        modules.into_iter().map(|m| (m.name, m.id)).collect(),
    )))
}

/// The content id and module table (with its counts, segment and base: no columns) of the value
/// store of a database file's bytes, read from its module table and base sections alone.
fn table_of_file(b: &[u8]) -> Result<Option<([u8; 16], Encoded)>> {
    use crate::format::sec;
    let h = crate::format::parse_header(b)?;
    let raw = |id: u32| -> Result<Option<Vec<u8>>> {
        let Some(i) = h.sections.iter().position(|s| s.0 == id) else {
            return Ok(None);
        };
        let (r, c) = (h.sections[i].1.clone(), h.codecs[i]);
        let stored = b.get(r).ok_or_else(|| corrupt("a section past the file"))?;
        if c == crate::format::codec::RAW {
            Ok(Some(stored.to_vec()))
        } else {
            Ok(Some(
                crate::format::decode_section(id, c, stored)?
                    .as_bytes()
                    .to_vec(),
            ))
        }
    };
    let Some(m) = raw(sec::VALUES_MODULES)? else {
        return Ok(None);
    };
    if m.len() < 24 {
        return Err(corrupt(
            "a module table without its count, content id and segment",
        ));
    }
    let base = match raw(sec::VALUES_BASE)?.as_deref() {
        None => None,
        Some(x) if x.len() == 20 => Some(Base {
            id: x[..16].try_into().unwrap(),
            count: u32::from_le_bytes(x[16..].try_into().unwrap()),
        }),
        Some(_) => return Err(corrupt("a base section of the wrong size")),
    };
    let table = Encoded {
        count: u32::from_le_bytes(m[..4].try_into().unwrap()),
        base,
        segment: u32::from_le_bytes(m[20..24].try_into().unwrap()).max(1),
        modules: m[24..].to_vec(),
        ..Encoded::default()
    };
    Ok(Some((m[4..20].try_into().unwrap(), table)))
}

/// The value store's sections a shipped store keeps under zstd (spec 018 FR10): its lens and bodies
/// (zstd at level 19: 3.8 and 9.2 MB for the Lean core's 47 and 146 MB); its references are coded
/// block by block ([`refcode::compress`]), and its module table stays raw.
pub const ZSTD_SECTIONS: [u32; 2] = [
    crate::format::sec::VALUES_LENS,
    crate::format::sec::VALUES_BODIES,
];

/// How a store file's sections are stored (spec 038): `Distribute` for a store that is shipped (the
/// columns and the references under zstd at level 19, [`to_file`]'s), `Local` for a file written and
/// read on one machine (`lean`'s own `.slean`: every section raw, nothing to undo when it is read).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Distribute,
    Local,
}

/// [`to_file_with`] under [`Profile::Distribute`].
pub fn to_file(enc: Encoded) -> Result<Vec<u8>> {
    to_file_with(enc, Profile::Distribute)
}

/// The bytes of a store file holding `enc` alone, its sections stored as `profile` says.
pub fn to_file_with(enc: Encoded, profile: Profile) -> Result<Vec<u8>> {
    use crate::format::{codec, sec};
    let modules = module_table(&enc)?.modules;
    let (v, g) = modules
        .first()
        .and_then(|m| m.chains.first())
        .map_or((String::new(), String::new()), |c| {
            (c.lean_version.clone(), c.githash.clone())
        });
    let coded: Vec<(u32, u32, Vec<u8>)> = enc
        .into_sections()
        .into_iter()
        .map(|(id, b)| {
            Ok(if profile == Profile::Local {
                (id, codec::RAW, b)
            } else if id == sec::VALUES_REFS {
                // Each segment's block under zstd on its own, so that segments decode in parallel.
                (
                    id,
                    codec::RAW,
                    refcode::compress(&b, crate::format::ZSTD_LEVEL)?,
                )
            } else if ZSTD_SECTIONS.contains(&id) {
                (
                    id,
                    codec::ZSTD,
                    crate::format::encode_section(codec::ZSTD, &b),
                )
            } else {
                // The module table raw: every process importing from the store reads it when it
                // opens the store; the other small sections alike.
                (id, codec::RAW, b)
            })
        })
        .collect::<Result<_>>()?;
    let stored: Vec<(u32, u32, &[u8])> = coded.iter().map(|(i, c, b)| (*i, *c, &b[..])).collect();
    Ok(match profile {
        // Read, never mapped: packed.
        Profile::Local => crate::format::assemble_packed(&v, &g, &stored),
        Profile::Distribute => crate::format::assemble_coded(&v, &g, &stored),
    })
}

/// The value store of a database's sections (`section` gives one by id, if present).
fn of_sections(section: impl Fn(u32) -> Result<Option<Vec<u8>>>) -> Result<Option<Encoded>> {
    use crate::format::sec;
    let Some(m) = section(sec::VALUES_MODULES)? else {
        return Ok(None);
    };
    // spec 018 FR10: a store of another layout (an older slean's: none recorded) is refused.
    let layout = section(sec::VALUES_LAYOUT)?
        .and_then(|b| <[u8; 4]>::try_from(&b[..]).ok())
        .map(u32::from_le_bytes);
    if layout != Some(LAYOUT) {
        return Err(Error::Unsupported(format!(
            "a value store of layout {} (another slean wrote it); this slean reads layout {LAYOUT}: \
             install it again",
            layout.map_or("3 or before".to_string(), |l| l.to_string())
        )));
    }
    let col = |id| section(id)?.ok_or_else(|| corrupt("a column missing"));
    if m.len() < 24 {
        return Err(corrupt(
            "a module table without its count, content id and segment",
        ));
    }
    let count = u32::from_le_bytes(m[..4].try_into().unwrap());
    let segment = u32::from_le_bytes(m[20..24].try_into().unwrap());
    if segment == 0 {
        return Err(corrupt("a segment of no objects"));
    }
    let base = match section(sec::VALUES_BASE)?.as_deref() {
        None => None,
        Some(b) if b.len() == 20 => Some(Base {
            id: b[..16].try_into().unwrap(),
            count: u32::from_le_bytes(b[16..].try_into().unwrap()),
        }),
        Some(_) => return Err(corrupt("a base section of the wrong size")),
    };
    Ok(Some(Encoded {
        count,
        base,
        segment,
        recorded_id: Some(m[4..20].try_into().unwrap()),
        modules: m[24..].to_vec(),
        lens: col(sec::VALUES_LENS)?,
        bodies: col(sec::VALUES_BODIES)?,
        refs: col(sec::VALUES_REFS)?,
        proof_cache: section(sec::VALUES_PROOF_CACHE)?.unwrap_or_default(),
        part_hashes: section(sec::VALUES_PART_HASHES)?.unwrap_or_default(),
    }))
}

impl Encoded {
    /// The store as database sections (spec 018 FR13).
    pub fn into_sections(self) -> Vec<(u32, Vec<u8>)> {
        use crate::format::sec;
        let mut m = self.count.to_le_bytes().to_vec();
        m.extend_from_slice(&self.content_id_bytes());
        m.extend_from_slice(&self.segment.to_le_bytes());
        m.extend_from_slice(&self.modules);
        let mut out = vec![
            (sec::VALUES_MODULES, m),
            (sec::VALUES_LENS, self.lens),
            (sec::VALUES_BODIES, self.bodies),
            (sec::VALUES_REFS, self.refs),
        ];
        if let Some(b) = self.base {
            let mut s = b.id.to_vec();
            s.extend_from_slice(&b.count.to_le_bytes());
            out.push((sec::VALUES_BASE, s));
        }
        if !self.proof_cache.is_empty() {
            out.push((sec::VALUES_PROOF_CACHE, self.proof_cache));
        }
        if !self.part_hashes.is_empty() {
            out.push((sec::VALUES_PART_HASHES, self.part_hashes));
        }
        out.push((sec::VALUES_LAYOUT, LAYOUT.to_le_bytes().to_vec()));
        out
    }

    /// A hash of the store's content (its columns and module table), in hexadecimal: the name of
    /// its hydrated copy (and of its CDN object).
    pub fn content_id(&self) -> String {
        hex(&self.content_id_bytes())
    }

    /// [`Encoded::content_id`]'s 16 bytes: the one its file records, else [`Self::computed_content_id`].
    pub fn content_id_bytes(&self) -> [u8; 16] {
        self.recorded_id
            .unwrap_or_else(|| self.computed_content_id())
    }

    /// The content id of its sections, its references as written uncompressed (a store's id is the
    /// same raw and shipped).
    pub fn computed_content_id(&self) -> [u8; 16] {
        let raw = refcode::raw(&self.refs).ok().flatten();
        let refs: &[u8] = raw.as_deref().unwrap_or(&self.refs);
        let mut h = blake3::Hasher::new();
        h.update(&self.count.to_le_bytes());
        h.update(&self.segment.to_le_bytes());
        // A delta store's base is part of its content (a plain store's id is unchanged).
        if let Some(b) = &self.base {
            h.update(b"base");
            h.update(&b.id);
            h.update(&b.count.to_le_bytes());
        }
        for c in [&self.modules[..], &self.lens[..], &self.bodies[..], refs] {
            h.update(&(c.len() as u64).to_le_bytes());
            h.update(c);
        }
        h.finalize().as_bytes()[..16].try_into().unwrap()
    }
}

fn hex(b: &[u8]) -> String {
    crate::native::hex(b)
}

/// The content id a database's value store was stored with ([`Encoded::content_id`]), read from
/// its module table section alone.
pub fn stored_id(db: &crate::Db) -> Option<[u8; 16]> {
    let m = db.section_bytes(crate::format::sec::VALUES_MODULES)?;
    m.get(4..20).map(|b| b.try_into().unwrap())
}

/// Where hydrated stores are kept: `SLEAN_HYDRATED_CACHE`, else `$XDG_CACHE_HOME/slean/hydrated`
/// (`~/.cache/slean/hydrated`); `SLEAN_HYDRATED_CACHE=0` keeps none.
fn hydrated_root() -> Option<std::path::PathBuf> {
    match std::env::var_os("SLEAN_HYDRATED_CACHE") {
        Some(v) if v == "0" || v.is_empty() => None,
        Some(v) => Some(std::path::PathBuf::from(v)),
        None => {
            let base = std::env::var_os("XDG_CACHE_HOME")
                .filter(|v| !v.is_empty())
                .map(std::path::PathBuf::from)
                .or_else(|| {
                    std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join(".cache"))
                })?;
            Some(base.join("slean").join("hydrated"))
        }
    }
}

/// The marker a complete hydrated directory holds.
const COMPLETE: &str = ".slean-hydrated";

/// Hydrates `db`'s value store into `dir` (spec 018 FR13) unless `dir` already holds a complete
/// copy: decoded, re-compacted and written under a temporary name next to it, then renamed into
/// place, so that a reader never sees a partial copy. Returns whether `db` has a value store.
pub fn hydrate_into(db: &crate::Db, dir: &std::path::Path) -> Result<bool> {
    if dir.join(COMPLETE).is_file() {
        return Ok(true);
    }
    let Some(enc) = of_db(db)? else {
        return Ok(false);
    };
    if stored_id(db) != Some(enc.computed_content_id()) {
        return Err(corrupt("its content does not match its content id"));
    }
    let parent = dir.parent().unwrap_or(std::path::Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| Error::Io(parent.to_path_buf(), e))?;
    let tmp = parent.join(format!(
        "{}.tmp.{}",
        dir.file_name().and_then(|n| n.to_str()).unwrap_or("store"),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let dec = decode(&enc)?;
    drop(enc);
    dec.hydrate(&tmp)?;
    let marker = tmp.join(COMPLETE);
    std::fs::write(&marker, b"").map_err(|e| Error::Io(marker.clone(), e))?;
    if std::fs::rename(&tmp, dir).is_err() {
        // Another process put its copy in place first: keep that one.
        let _ = std::fs::remove_dir_all(&tmp);
        if !dir.join(COMPLETE).is_file() {
            return Err(corrupt(format!(
                "{}: could not be put in place",
                dir.display()
            )));
        }
    }
    Ok(true)
}

/// The hydrated directory of `db`'s value store (spec 018 FR13): under the cache root, named by the
/// store's content id ([`Encoded::content_id`], stored with it), so that the same store reached by
/// any path, copied or downloaded again, is hydrated once.
pub fn hydrated_dir(db: &crate::Db) -> Option<std::path::PathBuf> {
    Some(hydrated_root()?.join(hex(&stored_id(db)?)))
}

/// The store `SLEAN_DB` names, as [`hydrated_from_env`] found it: the database's path and the
/// directory its module files are hydrated into.
static LAZY_DIR: OnceLock<Option<(std::path::PathBuf, std::path::PathBuf)>> = OnceLock::new();

/// The decoder of that store, made when the first of its module files is asked for, and kept for
/// the next ones (each needs a longer prefix of the store, decoded once).
static LAZY: Mutex<Option<Decoder<'static>>> = Mutex::new(None);

/// spec 018 FR13: the directory the module files of the value store of the database `SLEAN_DB`
/// names are hydrated into, for the module search path. Unless a complete copy is kept there,
/// nothing is decoded now: the store's package directories are made (so that the search path
/// resolves the store's modules to it), and each module's files are written when it is first
/// imported ([`hydrate_missing`]). `None` when `SLEAN_DB` is unset, `SLEAN_DB_HYDRATE=0`, or the database
/// carries no value store; a database that cannot be read is reported on stderr and skipped.
pub fn hydrated_from_env() -> Option<std::path::PathBuf> {
    LAZY_DIR
        .get_or_init(lazy_init)
        .as_ref()
        .map(|(_, d)| d.clone())
}

fn lazy_init() -> Option<(std::path::PathBuf, std::path::PathBuf)> {
    let path = std::path::PathBuf::from(std::env::var_os("SLEAN_DB").filter(|p| !p.is_empty())?);
    if std::env::var_os("SLEAN_DB_HYDRATE").is_some_and(|v| v == "0") {
        return None;
    }
    let report = |e: Error| {
        eprintln!(
            "slean: SLEAN_DB={}: {e}; its module files are not hydrated",
            path.display()
        );
    };
    // A whole database or a store on its own (spec 018 FR14), read from its module table alone.
    let read = crate::map_file(&path).and_then(|b| table_of_file(b.as_ref()));
    let (id, table) = match read {
        Ok(Some(t)) => t,
        Ok(None) => return None,
        Err(e) => {
            report(e);
            return None;
        }
    };
    let dir = hydrated_root()?.join(hex(&id));
    if !dir.join(COMPLETE).is_file() {
        // The package directories, from the module table alone.
        let modules = match module_table(&table) {
            Ok(t) => t.modules,
            Err(e) => {
                report(e);
                return None;
            }
        };
        let mut roots: Vec<&str> = modules
            .iter()
            .filter_map(|m| m.name.split('.').next())
            .collect();
        roots.sort_unstable();
        roots.dedup();
        for r in roots {
            if r.is_empty() || r == ".." || r.contains('/') {
                continue;
            }
            if let Err(e) = std::fs::create_dir_all(dir.join(r)) {
                report(Error::Io(dir.join(r), e));
                return None;
            }
        }
    }
    Some((path, dir))
}

/// Whether this process has a lazily hydrated store ([`hydrated_from_env`] found one).
pub fn lazy_active() -> bool {
    matches!(LAZY_DIR.get(), Some(Some(_)))
}

/// The module a file under the hydrated directory belongs to (`A/B/C.olean.server` is module
/// `A.B.C`'s).
fn module_of(rel: &std::path::Path) -> Option<String> {
    let s = rel.to_str()?;
    let stem = DATA_SUFFIXES
        .iter()
        .chain(IR_SUFFIXES.iter())
        .filter_map(|suf| s.strip_suffix(suf))
        .min_by_key(|t| t.len())?;
    Some(stem.replace('/', "."))
}

/// spec 018 FR13: writes the files of the module whose file `path` is, when `path` lies under the
/// directory [`hydrated_from_env`] gave and the store has that module: the store decoded as far as
/// the module needs (once per process, each module continuing where the last stopped). Whether it
/// wrote them.
pub fn hydrate_missing(path: &std::path::Path) -> bool {
    let Some(Some((db_path, dir))) = LAZY_DIR.get() else {
        return false;
    };
    let Some(name) = path.strip_prefix(dir).ok().and_then(module_of) else {
        return false;
    };
    let mut lazy = LAZY.lock().unwrap_or_else(|e| e.into_inner());
    if lazy.is_none() {
        let opened = (|| {
            // Not checked against its content id here (a gigabyte hashed by every process): the
            // fetcher checks the whole file (spec 037), [`hydrate_into`] the store, and each file
            // written is validated when read (spec 017 FR22).
            let enc = of_path(db_path)?.ok_or_else(|| corrupt("no value store"))?;
            // Kept for the life of the process: the decoder reads it as it goes.
            let enc: &'static Encoded = Box::leak(Box::new(enc));
            match enc.base {
                None => Decoder::new(enc),
                // A delta store (spec 018 FR14) over the store `SLEAN_DB_BASE` names, decoded
                // whole (its objects are the ones the delta's modules reach first).
                Some(b) => {
                    let bp = std::env::var_os("SLEAN_DB_BASE")
                        .filter(|p| !p.is_empty())
                        .ok_or_else(|| {
                            corrupt("a delta store, and no SLEAN_DB_BASE for its base")
                        })?;
                    let base = of_path(std::path::Path::new(&bp))?
                        .ok_or_else(|| corrupt("SLEAN_DB_BASE has no value store"))?;
                    if base.content_id_bytes() != b.id {
                        return Err(corrupt("SLEAN_DB_BASE is not the delta store's base"));
                    }
                    Decoder::with_base(enc, decode(&base)?, b.id)
                }
            }
        })();
        match opened {
            Ok(d) => *lazy = Some(d),
            Err(e) => {
                eprintln!(
                    "slean: SLEAN_DB={}: {e}; its module files are not hydrated",
                    db_path.display()
                );
                return false;
            }
        }
    }
    let dec = lazy.as_mut().unwrap();
    let Some(i) = dec.module(&name) else {
        return false;
    };
    match dec.hydrate_module(i, dir) {
        Ok(_) => true,
        Err(e) => {
            eprintln!("slean: SLEAN_DB={}: module {name}: {e}", db_path.display());
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 018 FR13: a module's search-path entry and its package's name: a Lake package's
    /// (`.lake/packages/<pkg>`), the workspace's (its directory), none for the toolchain's library.
    #[test]
    fn entries_name_their_packages() {
        let name = |s: &str| s.split('.').map(str::to_owned).collect::<Vec<_>>();
        let p = std::path::Path::new(
            "/w/proj/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Data/List.olean",
        );
        assert_eq!(
            entry_of(p, &name("Batteries.Data.List")),
            (
                "/w/proj/.lake/packages/batteries/.lake/build/lib/lean".to_owned(),
                "batteries".to_owned()
            )
        );
        let p = std::path::Path::new("/w/proj/.lake/build/lib/lean/Proj/Main.olean");
        assert_eq!(entry_of(p, &name("Proj.Main")).1, "proj");
        let p = std::path::Path::new("/t/lib/lean/Init/Prelude.olean");
        assert_eq!(
            entry_of(p, &name("Init.Prelude")),
            ("/t/lib/lean".to_owned(), String::new())
        );
    }
}

/// spec 038 FR1: a store read in memory, module by module (a directory's `.store.slean`, a CDN
/// store, the toolchain's core store): decoded as far as each module asked for needs, once per
/// process, each module continuing where the last stopped; a delta store over its base, which
/// `find_base` names by content id.
pub struct StoreReader {
    path: std::path::PathBuf,
    /// The store's content id (its module table's).
    id: [u8; 16],
    find_base: Box<dyn Fn([u8; 16]) -> Option<std::path::PathBuf> + Send + Sync>,
    /// The module table, read when the store is opened (its module names and ids: all a process
    /// whose modules are in the region cache already needs).
    modules: Vec<ModuleParts>,
    by_name: FxHashMap<String, usize>,
    /// The store decoded segment by segment ([`Lazy`]), made the first time a module's files are
    /// asked for (the columns read then, not when the store is opened).
    lazy: Mutex<Option<std::sync::Arc<Lazy>>>,
}

impl StoreReader {
    /// Opens the store file at `path`: its module table only (mapped, that section decoded). Its
    /// columns are read and decoded when a module's files are first asked for (a delta's base
    /// then decoded whole). Not checked against its content id here: a fetched store is checked by
    /// the fetcher (spec 037), and each region read from it is validated (spec 017 FR22).
    pub fn open(
        path: &std::path::Path,
        find_base: impl Fn([u8; 16]) -> Option<std::path::PathBuf> + Send + Sync + 'static,
    ) -> Result<StoreReader> {
        let m = crate::map_file(path)?;
        let (id, table) = table_of_file(m.as_ref())?.ok_or_else(|| corrupt("no value store"))?;
        let modules = module_table(&table)?.modules;
        let by_name = modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.clone(), i))
            .collect();
        Ok(StoreReader {
            path: path.to_path_buf(),
            id,
            find_base: Box::new(find_base),
            modules,
            by_name,
            lazy: Mutex::new(None),
        })
    }

    /// The store decoded segment by segment, made on first use (its columns read then), its shared
    /// table decoded.
    fn lazy(&self) -> Result<std::sync::Arc<Lazy>> {
        let mut d = self.lazy.lock().unwrap_or_else(|e| e.into_inner());
        if d.is_none() {
            let enc = of_path(&self.path)?.ok_or_else(|| corrupt("no value store"))?;
            let enc = std::sync::Arc::new(enc);
            let lazy = match enc.base {
                None => Lazy::new(enc, None)?,
                Some(b) => {
                    let bp = (self.find_base)(b.id).ok_or_else(|| {
                        corrupt(format!(
                            "a delta store whose base {} is not on the search path",
                            hex(&b.id)
                        ))
                    })?;
                    let base =
                        of_path(&bp)?.ok_or_else(|| corrupt("the base has no value store"))?;
                    if base.content_id_bytes() != b.id {
                        return Err(corrupt("the base found is not the delta store's"));
                    }
                    let base = Lazy::new(std::sync::Arc::new(base), None)?;
                    Lazy::new(enc, Some(std::sync::Arc::new(base)))?
                }
            };
            lazy.decode_shared()?;
            *d = Some(std::sync::Arc::new(lazy));
        }
        Ok(d.clone().expect("made"))
    }

    /// The store's content id.
    pub fn content_id(&self) -> [u8; 16] {
        self.id
    }

    /// The module `name`'s own content id ([`module_id`]), if the store holds it.
    pub fn id_of(&self, name: &str) -> Option<[u8; 16]> {
        self.by_name.get(name).map(|&i| self.modules[i].id)
    }

    /// Whether the store holds the module `name` (dotted).
    pub fn has(&self, name: &str) -> bool {
        self.by_name.contains_key(name)
    }

    /// The modules' names, in store order.
    pub fn names(&self) -> Vec<String> {
        self.modules.iter().map(|m| m.name.clone()).collect()
    }

    /// Calls `f` with the name, own content id and part files of module `name` and of every other
    /// module whose own objects are in its segment, except those `skip` declines, the modules'
    /// files built in parallel, then drops the segment (spec 038 DEC-2: a store's modules written
    /// to the region cache a segment at a time, rather than as each is asked for; layout 4: a
    /// segment holds the modules' own objects, the rest is the shared table). Nothing when the
    /// store does not hold `name`.
    pub fn for_each_ready(
        &self,
        name: &str,
        skip: impl Fn(&[u8; 16]) -> bool + Sync,
        f: impl Fn(&str, [u8; 16], Vec<(&'static str, Vec<u8>)>) -> Result<()> + Sync,
    ) -> Result<()> {
        let Some(&i) = self.by_name.get(name) else {
            return Ok(());
        };
        let lazy = self.lazy()?;
        // A delta store's unchanged module: from its base, as the base fills it.
        if lazy.is_base_module(i) {
            let base = lazy
                .base()
                .ok_or_else(|| corrupt("a base module without a base"))?;
            let bi = base
                .index_of(name)
                .ok_or_else(|| corrupt("a base module its base does not hold"))?;
            return fill_ahead(base, bi, &skip, &f);
        }
        fill_ahead(&lazy, i, &skip, &f)
    }

    /// [`Self::for_each_ready`] for every module of the store, a segment at a time (what a store's
    /// installer fills the region cache with), the decoded store dropped at the end.
    pub fn for_each_module(
        &self,
        skip: impl Fn(&[u8; 16]) -> bool + Sync,
        f: impl Fn(&str, [u8; 16], Vec<(&'static str, Vec<u8>)>) -> Result<()> + Sync,
    ) -> Result<()> {
        let lazy = self.lazy()?;
        let ks: Vec<usize> = (0..lazy.segments()).collect();
        fill_segments(&lazy, &ks, &skip, &f)?;
        // A delta store's unchanged modules: from its base, a segment at a time.
        if let Some(base) = lazy.base() {
            let listed: rustc_hash::FxHashSet<[u8; 16]> = (0..lazy.modules().len())
                .filter(|&i| lazy.is_base_module(i))
                .map(|i| lazy.modules()[i].id)
                .collect();
            let skip_base = |id: &[u8; 16]| !listed.contains(id) || skip(id);
            let bks: Vec<usize> = (0..base.segments()).collect();
            fill_segments(base, &bks, &skip_base, &f)?;
            let brest: Vec<usize> = (0..base.modules().len())
                .filter(|&bi| base.own_segment(bi).is_none())
                .collect();
            fill_modules(base, &brest, &skip_base, &f)?;
        }
        let rest: Vec<usize> = (0..lazy.modules().len())
            .filter(|&i| lazy.own_segment(i).is_none() && !lazy.is_base_module(i))
            .collect();
        fill_modules(&lazy, &rest, &skip, &f)?;
        *self.lazy.lock().unwrap_or_else(|e| e.into_inner()) = None;
        Ok(())
    }

    /// The part files of the module `name` (`(suffix, bytes)` per part), decoding the segment
    /// holding its own objects; `None` when the store does not hold it.
    pub fn module_files(&self, name: &str) -> Result<Option<Vec<(&'static str, Vec<u8>)>>> {
        let Some(&i) = self.by_name.get(name) else {
            return Ok(None);
        };
        Ok(Some(self.lazy()?.module_files(i)?))
    }
}

/// Module `i` of `lazy` and those after it: its segment and the next ones (the modules after it are
/// asked for next), but those whose modules are all written already.
fn fill_ahead(
    lazy: &Lazy,
    i: usize,
    skip: &(impl Fn(&[u8; 16]) -> bool + Sync),
    f: &(impl Fn(&str, [u8; 16], Vec<(&'static str, Vec<u8>)>) -> Result<()> + Sync),
) -> Result<()> {
    match lazy.own_segment(i) {
        Some(k) => {
            let ks: Vec<usize> = (k..lazy.segments())
                .filter(|&s| {
                    s == k
                        || lazy
                            .held_by(s)
                            .iter()
                            .any(|&m| !skip(&lazy.modules()[m].id))
                })
                .take(READ_AHEAD)
                .collect();
            fill_segments(lazy, &ks, skip, f)
        }
        None => fill_modules(lazy, &[i], skip, f),
    }
}

/// How many segments from a module's a process filling the region cache for it takes with it (the
/// modules after it are asked for next): filled at most [`fill_threads`] segments at a time.
const READ_AHEAD: usize = 16;

/// The files of the modules whose own objects segments `ks` hold, given to `f` but for those
/// `skip` declines: on the fill pool, each thread takes a segment, decodes it, builds its modules'
/// files one after another and drops it, so that at most [`fill_threads`] segments are held at
/// once besides the shared table, and decoding and building overlap.
fn fill_segments(
    lazy: &Lazy,
    ks: &[usize],
    skip: &(impl Fn(&[u8; 16]) -> bool + Sync),
    f: &(impl Fn(&str, [u8; 16], Vec<(&'static str, Vec<u8>)>) -> Result<()> + Sync),
) -> Result<()> {
    use rayon::prelude::*;
    let mods = lazy.modules();
    run_on(fill_pool(), || {
        ks.par_iter().with_max_len(1).try_for_each(|&k| {
            let todo: Vec<usize> = lazy
                .held_by(k)
                .iter()
                .copied()
                .filter(|&i| !skip(&mods[i].id))
                .collect();
            if todo.is_empty() {
                return Ok(());
            }
            let r = lazy.decode_segment(k).and_then(|()| {
                todo.iter()
                    .try_for_each(|&i| f(&mods[i].name, mods[i].id, lazy.module_files(i)?))
            });
            lazy.release(k);
            r
        })
    })
}

/// The files of modules `ms` of `lazy`, given to `f` but for those `skip` declines, built in
/// parallel on the fill pool (at most [`fill_threads`] at once: each holds its regions and its
/// compactor's tables until written).
fn fill_modules(
    lazy: &Lazy,
    ms: &[usize],
    skip: &(impl Fn(&[u8; 16]) -> bool + Sync),
    f: &(impl Fn(&str, [u8; 16], Vec<(&'static str, Vec<u8>)>) -> Result<()> + Sync),
) -> Result<()> {
    use rayon::prelude::*;
    let mods = lazy.modules();
    let todo: Vec<usize> = ms.iter().copied().filter(|&i| !skip(&mods[i].id)).collect();
    if todo.is_empty() {
        return Ok(());
    }
    run_on(fill_pool(), || {
        todo.par_iter()
            .try_for_each(|&i| f(&mods[i].name, mods[i].id, lazy.module_files(i)?))
    })
}

/// The content id of the store file at `path`, read from its module table alone.
pub fn store_id_of_path(path: &std::path::Path) -> Result<Option<[u8; 16]>> {
    let m = crate::map_file(path)?;
    Ok(table_of_file(m.as_ref())?.map(|(id, _)| id))
}

/// How many segments of a store decode at once (`SLEAN_DECODE_THREADS`, else the cores, at most
/// 16): each holds its reference decoder's state while it decodes, so the count bounds the
/// memory decoding takes beyond the decoded store itself.
pub fn decode_threads() -> usize {
    std::env::var("SLEAN_DECODE_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .filter(|&n: &usize| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get())
                .min(16)
        })
}

/// The thread pool segments decode on ([`decode_threads`] threads).
/// Runs `f` on `pool` and waits for it, never from a worker of another rayon pool: there `install`
/// lets the waiting worker take up its own pool's other jobs, one of which may want what the
/// caller holds (perf-daemon: a lake build job decoding a store, its decoder locked, took up
/// another that asked the same store for a module: lake deadlocked). From such a worker, `f` is
/// handed to `pool` from a thread of its own, which the worker joins.
fn run_on<R: Send>(pool: &rayon::ThreadPool, f: impl FnOnce() -> R + Send) -> R {
    if rayon::current_thread_index().is_some() && pool.current_thread_index().is_none() {
        std::thread::scope(|s| match s.spawn(|| pool.install(f)).join() {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        })
    } else {
        pool.install(f)
    }
}

fn decode_pool() -> &'static rayon::ThreadPool {
    static P: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(decode_threads())
            .thread_name(|i| format!("slean-decode-{i}"))
            .build()
            .expect("a thread pool")
    })
}

/// How many modules' files a store fills the region cache with at once (`SLEAN_FILL_THREADS`,
/// else the cores, at most 8): each holds its regions and its compactor's tables until written.
pub fn fill_threads() -> usize {
    std::env::var("SLEAN_FILL_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .filter(|&n: &usize| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get())
                .min(8)
        })
}

/// The thread pool modules' files are built on when filling the region cache.
fn fill_pool() -> &'static rayon::ThreadPool {
    static P: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(fill_threads())
            .thread_name(|i| format!("slean-fill-{i}"))
            .build()
            .expect("a thread pool")
    })
}

/// Lake's hash of a file's bytes (`computeBinFileHash`, `Hash.ofByteArray`: MurmurHash64A, seed 11,
/// mixed into `Hash.nil`, 1723).
pub fn lake_hash(bytes: &[u8]) -> u64 {
    slean_term::hash::lean_mix_hash(1723, slean_term::hash::murmur64a(bytes, 11))
}

/// The parts' suffixes as [`crate::format::sec::VALUES_PART_HASHES`] numbers them.
const PART_SUFFIXES: [&str; 5] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir.sig",
    ".ir",
];

/// Each module's part hashes from a [`crate::format::sec::VALUES_PART_HASHES`] section, in module
/// table order.
fn parse_part_hashes(b: &[u8]) -> Result<Vec<Vec<(&'static str, u64)>>> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < b.len() {
        let n = b[pos] as usize;
        pos += 1;
        let mut m = Vec::with_capacity(n);
        for _ in 0..n {
            let e = b
                .get(pos..pos + 9)
                .ok_or_else(|| corrupt("a part hash past its section"))?;
            let s = *PART_SUFFIXES
                .get(e[0] as usize)
                .ok_or_else(|| corrupt("a part hash of no part"))?;
            m.push((s, u64::from_le_bytes(e[1..9].try_into().unwrap())));
            pos += 9;
        }
        out.push(m);
    }
    Ok(out)
}

/// The Lake hashes of the parts of each module the store file at `path` holds (dotted name, then
/// `(suffix, hash)` per part), read from its tables alone (nothing decoded); `None` when the store
/// records none (written before they were).
pub fn part_hashes_of_path(
    path: &std::path::Path,
) -> Result<Option<Vec<(String, Vec<(&'static str, u64)>)>>> {
    let m = crate::map_file(path)?;
    let h = crate::format::parse_header(m.as_ref())?;
    let Some(i) = h
        .sections
        .iter()
        .position(|s| s.0 == crate::format::sec::VALUES_PART_HASHES)
    else {
        return Ok(None);
    };
    let section = m
        .as_ref()
        .get(h.sections[i].1.clone())
        .ok_or_else(|| corrupt("a section past the file"))?;
    let (_, table) = table_of_file(m.as_ref())?.ok_or_else(|| corrupt("no value store"))?;
    let modules = module_table(&table)?.modules;
    let hashes = parse_part_hashes(section)?;
    if hashes.len() != modules.len() {
        return Err(corrupt("part hashes for another module table"));
    }
    Ok(Some(
        modules.into_iter().map(|m| m.name).zip(hashes).collect(),
    ))
}
