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
use slean_olean::closure::ClosureModule;
use slean_olean::image::{
    Obj, TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_SCALAR_ARRAY, TAG_STRING, TAG_THUNK,
};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_olean::{Image, Ptr};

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

impl Cursor<'_> {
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
    fn take(&mut self, n: usize) -> Result<&[u8]> {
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

/// A distinct object of the store, its children as value ids.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueNode {
    Ctor {
        tag: u8,
        fields: Vec<Child<u32>>,
        scalars: Vec<u8>,
    },
    Array(Vec<Child<u32>>),
    ScalarArray(u8, Vec<u8>),
    String(Vec<u8>),
    Mpz(bool, Vec<u64>),
    Thunk(Child<u32>),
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

/// The decoded nodes for [`derive`].
struct NodeObjects<'a>(&'a [ValueNode]);

impl Objects for NodeObjects<'_> {
    type Id = u32;
    fn word0(&self, c: Child<u32>) -> Option<u64> {
        let Child::Obj(i) = c else { return None };
        match self.0.get(i as usize)? {
            ValueNode::Ctor { scalars, .. } if scalars.len() >= 8 => {
                Some(u64::from_le_bytes(scalars[..8].try_into().unwrap()))
            }
            _ => None,
        }
    }
    fn string(&self, c: Child<u32>) -> Option<&[u8]> {
        let Child::Obj(i) = c else { return None };
        match self.0.get(i as usize)? {
            ValueNode::String(b) => Some(b),
            _ => None,
        }
    }
    fn nat_low(&self, c: Child<u32>) -> Option<u64> {
        match c {
            Child::Scalar(s) => Some(s >> 1),
            Child::Obj(i) => match self.0.get(i as usize)? {
                ValueNode::Mpz(_, l) => Some(l.first().copied().unwrap_or(0)),
                _ => None,
            },
        }
    }
    fn ctor(&self, c: Child<u32>) -> Option<(u8, Vec<Child<u32>>)> {
        let Child::Obj(i) = c else { return None };
        match self.0.get(i as usize)? {
            ValueNode::Ctor { tag, fields, .. } => Some((*tag, fields.clone())),
            _ => None,
        }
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

/// A module in the store: its name and its chains (its data, then its IR if it has one).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleParts {
    pub name: String,
    pub chains: Vec<Chain>,
}

/// An encoded value store: its columns and module table.
#[derive(Clone, Debug, Default)]
pub struct Encoded {
    pub count: u32,
    pub lens: Vec<u8>,
    pub bodies: Vec<u8>,
    pub refs: Vec<u8>,
    pub modules: Vec<u8>,
}

/// A Fenwick tree over time slots, for the move-to-front ranks.
struct Fenwick(Vec<i32>);

impl Fenwick {
    fn add(&mut self, i: usize, v: i32) {
        let mut i = i + 1;
        while i < self.0.len() {
            self.0[i] += v;
            i += i.isolate_lowest_one();
        }
    }
    /// The number of active slots among `0..i`.
    fn sum(&self, mut i: usize) -> i64 {
        let mut s = 0i64;
        while i > 0 {
            s += i64::from(self.0[i]);
            i -= i.isolate_lowest_one();
        }
        s
    }
    /// The slot holding the `k`-th active slot (1-based).
    fn find(&self, mut k: i64) -> Option<usize> {
        let n = self.0.len() - 1;
        let mut pos = 0usize;
        let mut step = n.next_power_of_two();
        while step > 0 {
            let next = pos + step;
            if next <= n && i64::from(self.0[next]) < k {
                pos = next;
                k -= i64::from(self.0[next]);
            }
            step >>= 1;
        }
        (pos < n).then_some(pos)
    }
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    put_var(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

fn put_child(out: &mut Vec<u8>, c: Child<u32>) {
    match c {
        Child::Scalar(v) => put_var(out, v),
        Child::Obj(i) => put_var(out, u64::from(i) << 1),
    }
}

/// Encodes every part of `closure`'s modules (in its order: imports first).
pub fn encode(closure: &[ClosureModule]) -> Result<Encoded> {
    encode_traced(closure, None)
}

/// [`encode`], noting where each value was first found (its module's index in `closure`, its
/// chain: 0 the data, 1 the IR; its address) in `trace`.
pub fn encode_traced(
    closure: &[ClosureModule],
    mut trace: Option<&mut Vec<(u32, u8, u64)>>,
) -> Result<Encoded> {
    let mut enc = Encoded::default();
    // The value id of each object address, and of each distinct object's content.
    let mut canon: FxHashMap<u64, u32> = FxHashMap::default();
    let mut table: FxHashMap<Vec<u8>, u32> = FxHashMap::default();
    // Every reference in order: (from, Some(to)) or the boxed scalar (from, None, v).
    let mut refs: Vec<(u32, Option<u32>, u64)> = Vec::new();
    // Each reference's context for the references column's codec: the referencing object's tag
    // and the field's index.
    let mut ctxs: Vec<RefCtx> = Vec::new();
    let mut key = Vec::new();
    let mut body = Vec::new();
    let mut kids: Vec<Child<u32>> = Vec::new();
    for (mi, m) in closure.iter().enumerate() {
        let ir = ir_chain(&m.path)?;
        let mut chains: Vec<(&Image, &[&str])> = vec![(&m.image, &DATA_SUFFIXES[..])];
        if let Some(ir) = &ir {
            chains.push((ir, &IR_SUFFIXES[..]));
        }
        put_str(&mut enc.modules, &m.name.join("."));
        put_var(&mut enc.modules, chains.len() as u64);
        for (ci, (img, suffixes)) in chains.into_iter().enumerate() {
            // A chain's pointers stay inside it: the table of addresses starts over with each
            // chain (and stays the size of one).
            canon.clear();
            let objs = ImageObjects(img);
            let parts = img.parts();
            if parts.len() > suffixes.len() {
                return Err(corrupt(format!("{}: too many parts", m.path.display())));
            }
            let h = parts
                .first()
                .ok_or_else(|| corrupt("a chain without parts"))?
                .header();
            let mut roots = Vec::with_capacity(parts.len());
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
                    kids.clear();
                    for c in children {
                        kids.push(match c {
                            Child::Scalar(v) => Child::Scalar(v),
                            Child::Obj(p) => {
                                Child::Obj(*canon.get(&p.0).ok_or_else(|| {
                                    corrupt(format!("{p:?}: not an earlier object"))
                                })?)
                            }
                        });
                    }
                    key.clear();
                    key.extend_from_slice(&body);
                    key.push(code);
                    for &c in &kids {
                        put_child(&mut key, c);
                    }
                    // A bignum is never shared by Lean's compactor: each one stays its own
                    // object.
                    if o.tag() == TAG_MPZ {
                        key.extend_from_slice(&addr.to_le_bytes());
                    }
                    let id = match table.get(&key) {
                        Some(&id) => id,
                        None => {
                            let id = enc.count;
                            enc.count = enc
                                .count
                                .checked_add(1)
                                .ok_or_else(|| corrupt("too many objects"))?;
                            put_var(&mut enc.lens, (body.len() as u64) << 5 | u64::from(code));
                            enc.bodies.extend_from_slice(&body);
                            for (fi, &c) in kids.iter().enumerate() {
                                ctxs.push(RefCtx {
                                    tag: o.tag(),
                                    field: fi.min(255) as u8,
                                });
                                refs.push(match c {
                                    Child::Scalar(v) => (id, None, v),
                                    Child::Obj(t) => (id, Some(t), 0),
                                });
                            }
                            table.insert(key.clone(), id);
                            if let Some(t) = trace.as_deref_mut() {
                                t.push((mi as u32, ci as u8, addr));
                            }
                            id
                        }
                    };
                    canon.insert(addr, id);
                    addr += size as u64;
                }
                let root = part.root();
                roots.push(if root.is_scalar() {
                    Child::Scalar(root.0)
                } else {
                    Child::Obj(
                        *canon
                            .get(&root.0)
                            .ok_or_else(|| corrupt("a root outside its part"))?,
                    )
                });
            }
            enc.modules.push(u8::from(ci == 1));
            enc.modules.extend_from_slice(&h.base_addr.to_le_bytes());
            put_str(&mut enc.modules, &h.lean_version);
            put_str(&mut enc.modules, &h.githash);
            enc.modules.push(h.flags);
            put_var(&mut enc.modules, roots.len() as u64);
            for &r in &roots {
                put_child(&mut enc.modules, r);
            }
        }
    }
    // The references, by recency.
    let objects = refs.iter().filter(|r| r.1.is_some()).count();
    let mut fen = Fenwick(vec![0; enc.count as usize + objects + 2]);
    let mut last = vec![0usize; enc.count as usize];
    let mut now = 0usize;
    let mut k = 0;
    let mut out: Vec<Ref> = Vec::with_capacity(refs.len());
    for id in 0..enc.count {
        while k < refs.len() && refs[k].0 == id {
            match refs[k] {
                (_, None, v) => out.push(Ref::Scalar(v)),
                (_, Some(t), _) => {
                    let lt = last[t as usize];
                    let rank = fen.sum(now) - fen.sum(lt + 1);
                    out.push(Ref::Rank(rank as u64));
                    fen.add(lt, -1);
                    fen.add(now, 1);
                    last[t as usize] = now;
                    now += 1;
                }
            }
            k += 1;
        }
        fen.add(now, 1);
        last[id as usize] = now;
        now += 1;
    }
    enc.refs = refcode::encode(&ctxs, &out);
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

/// A decoded value store.
#[derive(Clone, Debug, Default)]
pub struct Decoded {
    pub nodes: Vec<ValueNode>,
    pub modules: Vec<ModuleParts>,
}

/// Decodes a value store: every object rebuilt (its derived field and its children replayed),
/// then the module table. A malformed store is refused.
pub fn decode(enc: &Encoded) -> Result<Decoded> {
    let n = enc.count as usize;
    let mut nodes: Vec<ValueNode> = Vec::with_capacity(n.min(enc.lens.len()));
    let mut lens = Cursor {
        b: &enc.lens,
        pos: 0,
    };
    let mut bodies = Cursor {
        b: &enc.bodies,
        pos: 0,
    };
    // The references, decoded with their contexts (which the other columns give).
    let total = refcode::count(&enc.refs)?;
    let ctxs = contexts(enc, total)?;
    let decoded = refcode::decode(&enc.refs, &ctxs)?;
    drop(ctxs);
    let ranks = decoded.iter().filter(|r| matches!(r, Ref::Rank(_))).count();
    let mut refs = decoded.into_iter();
    // One time slot per object and per object reference.
    let mut fen = Fenwick(vec![0; n + ranks + 2]);
    let mut slot_obj: Vec<u32> = vec![0; n + ranks + 1];
    let mut last = vec![0usize; n];
    let mut now = 0usize;
    for id in 0..n as u32 {
        let lc = lens.var()?;
        let (len, code) = ((lc >> 5) as usize, (lc & 31) as u8);
        let b = bodies.take(len)?;
        let tag = *b.first().ok_or_else(|| corrupt("an empty body"))?;
        let mut child = |refs: &mut std::vec::IntoIter<Ref>,
                         fen: &mut Fenwick,
                         now: &mut usize|
         -> Result<Child<u32>> {
            let rank = match refs.next().ok_or_else(|| corrupt("too few references"))? {
                Ref::Scalar(v) => return Ok(Child::Scalar(v)),
                Ref::Rank(r) => {
                    i64::try_from(r).map_err(|_| corrupt("a reference out of range"))?
                }
            };
            let active = fen.sum(*now);
            let slot = fen
                .find(active - rank)
                .filter(|_| rank < active)
                .ok_or_else(|| corrupt("a reference out of range"))?;
            let t = slot_obj[slot];
            fen.add(slot, -1);
            fen.add(*now, 1);
            slot_obj[*now] = t;
            last[t as usize] = *now;
            *now += 1;
            Ok(Child::Obj(t))
        };
        let node = match tag {
            0..=TAG_MAX_CTOR => {
                let nf = *b
                    .get(1)
                    .ok_or_else(|| corrupt("a constructor without its field count"))?
                    as usize;
                let mut fields = Vec::with_capacity(nf);
                for _ in 0..nf {
                    fields.push(child(&mut refs, &mut fen, &mut now)?);
                }
                let mut scalars = Vec::with_capacity(b.len() - 2 + 8);
                if code != 0 {
                    let w = derive(&NodeObjects(&nodes), code, &fields)
                        .ok_or_else(|| corrupt("a derived field that does not derive"))?;
                    scalars.extend_from_slice(&w.to_le_bytes());
                }
                scalars.extend_from_slice(&b[2..]);
                ValueNode::Ctor {
                    tag,
                    fields,
                    scalars,
                }
            }
            TAG_ARRAY => {
                let mut c = Cursor { b: &b[1..], pos: 0 };
                let len = c.var()? as usize;
                if len > total {
                    return Err(corrupt("an array longer than the references"));
                }
                let mut items = Vec::with_capacity(len);
                for _ in 0..len {
                    items.push(child(&mut refs, &mut fen, &mut now)?);
                }
                ValueNode::Array(items)
            }
            TAG_SCALAR_ARRAY => {
                let elem = *b.get(1).ok_or_else(|| corrupt("a scalar array"))?;
                let mut c = Cursor { b: &b[2..], pos: 0 };
                let len = c.var()? as usize;
                ValueNode::ScalarArray(elem, c.take(len)?.to_vec())
            }
            TAG_STRING => {
                std::str::from_utf8(&b[1..]).map_err(|_| corrupt("a string that is not UTF-8"))?;
                ValueNode::String(b[1..].to_vec())
            }
            TAG_MPZ => {
                let neg = *b.get(1).ok_or_else(|| corrupt("a bignum"))? != 0;
                let (chunks, rest) = b[2..].as_chunks::<8>();
                if !rest.is_empty() {
                    return Err(corrupt("a bignum's limbs"));
                }
                let limbs = chunks.iter().map(|c| u64::from_le_bytes(*c)).collect();
                ValueNode::Mpz(neg, limbs)
            }
            TAG_THUNK => ValueNode::Thunk(child(&mut refs, &mut fen, &mut now)?),
            t => return Err(corrupt(format!("an object of tag {t}"))),
        };
        nodes.push(node);
        fen.add(now, 1);
        slot_obj[now] = id;
        last[id as usize] = now;
        now += 1;
    }
    let mut m = Cursor {
        b: &enc.modules,
        pos: 0,
    };
    let mut modules = Vec::new();
    let string = |m: &mut Cursor| -> Result<String> {
        let len = m.var()? as usize;
        String::from_utf8(m.take(len)?.to_vec()).map_err(|_| corrupt("a module table string"))
    };
    while m.pos < m.b.len() {
        let name = string(&mut m)?;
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
                    let i = u32::try_from(v >> 1).ok().filter(|&i| (i as usize) < n);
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
        modules.push(ModuleParts { name, chains });
    }
    let _ = last;
    Ok(Decoded { nodes, modules })
}

/// Every reference's context (the referencing object's tag and the field's index), read from the
/// `lens` and `bodies` columns alone: an object's children are its fields (a constructor), its
/// elements (an array) or its value (a thunk). More contexts than the references column's `total`
/// references is refused before they are built.
fn contexts(enc: &Encoded, total: usize) -> Result<Vec<RefCtx>> {
    let mut ctxs = Vec::with_capacity(total);
    let mut lens = Cursor {
        b: &enc.lens,
        pos: 0,
    };
    let mut bodies = Cursor {
        b: &enc.bodies,
        pos: 0,
    };
    for _ in 0..enc.count {
        let len = (lens.var()? >> 5) as usize;
        let b = bodies.take(len)?;
        let tag = *b.first().ok_or_else(|| corrupt("an empty body"))?;
        let kids = match tag {
            0..=TAG_MAX_CTOR => u64::from(
                *b.get(1)
                    .ok_or_else(|| corrupt("a constructor without its field count"))?,
            ),
            TAG_ARRAY => Cursor { b: &b[1..], pos: 0 }.var()?,
            TAG_THUNK => 1,
            _ => 0,
        };
        if kids > (total - ctxs.len()) as u64 {
            return Err(corrupt("more children than references"));
        }
        for i in 0..kids {
            ctxs.push(RefCtx {
                tag,
                field: i.min(255) as u8,
            });
        }
    }
    if ctxs.len() != total {
        return Err(corrupt("fewer children than references"));
    }
    Ok(ctxs)
}

impl ObjGraph for Decoded {
    type Id = u32;
    fn node(&self, id: u32) -> slean_olean::Result<Node<'_, u32>> {
        let n = self
            .nodes
            .get(id as usize)
            .ok_or_else(|| slean_olean::Error::Corrupt(format!("value {id} out of range")))?;
        Ok(match n {
            ValueNode::Ctor {
                tag,
                fields,
                scalars,
            } => Node::Ctor {
                tag: *tag,
                fields: fields.clone(),
                scalars,
            },
            ValueNode::Array(f) => Node::Array(f.clone()),
            ValueNode::ScalarArray(e, d) => Node::ScalarArray(*e, d),
            ValueNode::String(b) => Node::String(
                b,
                std::str::from_utf8(b).map_or(0, |s| s.chars().count() as u64),
            ),
            ValueNode::Mpz(neg, l) => Node::Mpz(*neg, l.clone()),
            ValueNode::Thunk(c) => Node::Thunk(*c),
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
        let mut out = Vec::new();
        for ch in &mp.chains {
            let suffixes: &[&'static str] = if ch.ir { &IR_SUFFIXES } else { &DATA_SUFFIXES };
            let mut c = Compactor::new(ch.base_addr);
            for (&r, &s) in ch.roots.iter().zip(suffixes) {
                let bytes = c
                    .write_part(self, r, &ch.lean_version, &ch.githash, ch.flags)
                    .map_err(|e| corrupt(e.to_string()))?;
                out.push((s, bytes));
            }
        }
        Ok(out)
    }

    /// Writes every module's files under `dir` (`A/B/C.olean` for module `A.B.C`, and so on): a
    /// directory to put on `LEAN_PATH` in place of the files the store was made from.
    pub fn hydrate(&self, dir: &std::path::Path) -> Result<usize> {
        let mut written = 0;
        for (i, mp) in self.modules.iter().enumerate() {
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
            for (suffix, bytes) in self.module_files(i)? {
                let mut path = stem.clone().into_os_string();
                path.push(suffix);
                let path = std::path::PathBuf::from(path);
                std::fs::write(&path, &bytes).map_err(|e| Error::Io(path.clone(), e))?;
                written += 1;
            }
        }
        Ok(written)
    }
}

/// The value store `db` carries (spec 018 FR13), if it has one.
pub fn of_db(db: &crate::Db) -> Result<Option<Encoded>> {
    use crate::format::sec;
    let Some(m) = db.section_bytes(sec::VALUES_MODULES) else {
        return Ok(None);
    };
    let col = |id| {
        db.section_bytes(id)
            .map(<[u8]>::to_vec)
            .ok_or_else(|| corrupt("a column missing"))
    };
    let count = u32::from_le_bytes(
        m.get(..4)
            .ok_or_else(|| corrupt("a module table without its count"))?
            .try_into()
            .unwrap(),
    );
    Ok(Some(Encoded {
        count,
        modules: m[4..].to_vec(),
        lens: col(sec::VALUES_LENS)?,
        bodies: col(sec::VALUES_BODIES)?,
        refs: col(sec::VALUES_REFS)?,
    }))
}

impl Encoded {
    /// The store as database sections (spec 018 FR13).
    pub fn into_sections(self) -> Vec<(u32, Vec<u8>)> {
        use crate::format::sec;
        let mut m = self.count.to_le_bytes().to_vec();
        m.extend_from_slice(&self.modules);
        vec![
            (sec::VALUES_MODULES, m),
            (sec::VALUES_LENS, self.lens),
            (sec::VALUES_BODIES, self.bodies),
            (sec::VALUES_REFS, self.refs),
        ]
    }

    /// A hash of the store's content (its columns and module table), naming its hydrated copy.
    pub fn content_id(&self) -> String {
        let mut h = blake3::Hasher::new();
        h.update(&self.count.to_le_bytes());
        for c in [&self.modules, &self.lens, &self.bodies, &self.refs] {
            h.update(&(c.len() as u64).to_le_bytes());
            h.update(c);
        }
        h.finalize().as_bytes()[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }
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

/// The hydrated directory of the database file `path` (spec 018 FR13): under the cache root,
/// named by the file's identity (device, inode, size, modification and change times) and the
/// format, so that checking for it costs two `stat`s and a replaced database is hydrated anew.
pub fn hydrated_dir(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let id = slean_olean::archive::FileId::of_path(path.as_os_str().as_encoded_bytes())?;
    let mut h = blake3::Hasher::new();
    for w in [
        id.dev,
        id.ino,
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
        u64::from(crate::format::VERSION),
    ] {
        h.update(&w.to_le_bytes());
    }
    let hex: String = h.finalize().as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    Some(hydrated_root()?.join(hex))
}

/// The hydrated directory of the database `SLEAN_DB` names, for the module search path (spec 018
/// FR13), hydrated first if no complete copy is kept: `None` when `SLEAN_DB` is unset,
/// `SLEAN_DB_HYDRATE=0`, or the database carries no value store. A database that cannot be read or
/// hydrated is reported on stderr and skipped.
pub fn hydrated_from_env() -> Option<std::path::PathBuf> {
    let path = std::env::var_os("SLEAN_DB").filter(|p| !p.is_empty())?;
    if std::env::var_os("SLEAN_DB_HYDRATE").is_some_and(|v| v == "0") {
        return None;
    }
    let path = std::path::PathBuf::from(path);
    let dir = hydrated_dir(&path)?;
    if dir.join(COMPLETE).is_file() {
        return Some(dir);
    }
    match crate::Db::open(&path).and_then(|db| hydrate_into(&db, &dir)) {
        Ok(true) => Some(dir),
        Ok(false) => None,
        Err(e) => {
            eprintln!(
                "slean: SLEAN_DB={}: {e}; its module files are not hydrated",
                path.display()
            );
            None
        }
    }
}
