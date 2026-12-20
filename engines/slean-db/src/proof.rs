//! Proof blobs: a theorem's value as the nodes it adds on top of the database's term store.
//!
//! A proof is decoded into a [`slean_term::Local`] overlay on the mapped store: objects
//! already in the store keep their ids, new ones get local ids. The blob lists the new
//! objects in post-order (children first), so decoding is one sequential pass that interns
//! each record into the consumer's overlay.
//!
//! Records: a tag byte, then varint fields. An object reference is `id << 1` for an object of
//! the store and `distance << 1 | 1` for a record of the blob, `distance` counted back from the
//! record that holds the reference (1: the record just before it); the trailer's reference to the
//! root counts back from the end. A record's children mostly come right before it, so most
//! references to records take one byte (Mathlib: 230 MB of absolute indices became 142 MB).

use crate::error::{Error, Result};
use rustc_hash::FxHashMap;
use slean_term::{
    BinderInfo, DataValue, ExprId, ExprView, FVarId, KVMap, LevelId, LevelView, LevelsId, MDataId,
    NameId, NameView, NatId, NatValue, Preresolved, SourceInfo, StrId, Substring, SyntaxId,
    SyntaxNode, TermCounts, Terms, TermsMut,
};

const T_STR: u8 = 0;
const T_NAME_STR: u8 = 1;
const T_NAME_NUM: u8 = 2;
const T_SUCC: u8 = 3;
const T_MAX: u8 = 4;
const T_IMAX: u8 = 5;
const T_PARAM: u8 = 6;
const T_LMVAR: u8 = 7;
const T_LEVELS: u8 = 8;
const T_NAT: u8 = 9;
const T_MDATA: u8 = 10;
const T_SYNTAX: u8 = 11;
const T_BYTES: u8 = 12;
const T_BVAR: u8 = 16;
const T_FVAR: u8 = 17;
const T_MVAR: u8 = 18;
const T_SORT: u8 = 19;
const T_CONST: u8 = 20;
const T_APP: u8 = 21;
const T_LAM: u8 = 22;
const T_PI: u8 = 23;
const T_LET: u8 = 24;
const T_NAT_SMALL: u8 = 25;
const T_NAT_BIG: u8 = 26;
const T_STR_LIT: u8 = 27;
const T_MDATA_E: u8 = 28;
const T_PROJ: u8 = 29;
const T_BYTES_LIT: u8 = 30;

const LOCAL: u32 = slean_term::LOCAL_BIT;

fn var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push((v as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Str(u32),
    Name(u32),
    Level(u32),
    Levels(u32),
    Nat(u32),
    MData(u32),
    Syntax(u32),
    Bytes(u32),
    Expr(u32),
}

/// A field of a record: a reference, in its absolute form (`id << 1` for a store object,
/// `index << 1 | 1` for the `index`-th record of the blob), written relative to the record; or a
/// plain number.
#[derive(Clone, Copy)]
enum F {
    R(u64),
    N(u64),
}

/// Encodes the local objects reachable from a root.
struct Enc<'a, T: Terms> {
    t: &'a T,
    out: Vec<u8>,
    done: FxHashMap<Key, u32>,
    count: u32,
}

impl<T: Terms> Enc<'_, T> {
    fn record(&mut self, key: Key) -> u64 {
        let i = self.count;
        self.count += 1;
        self.done.insert(key, i);
        u64::from(i) << 1 | 1
    }

    /// A reference field of the record about to be recorded (index `self.count`): a record of
    /// the blob as its distance back from it.
    fn put_ref(&mut self, r: u64) {
        let r = if r & 1 == 1 {
            (u64::from(self.count) - (r >> 1)) << 1 | 1
        } else {
            r
        };
        var(&mut self.out, r);
    }

    /// The tag and fields of the record about to be recorded.
    fn put(&mut self, tag: u8, fields: &[F]) {
        self.out.push(tag);
        for &f in fields {
            match f {
                F::R(r) => self.put_ref(r),
                F::N(n) => var(&mut self.out, n),
            }
        }
    }

    /// The reference to a store or blob object, encoding it first if it is local and new.
    fn str(&mut self, s: StrId) -> u64 {
        if s.0 & LOCAL == 0 {
            return u64::from(s.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Str(s.0)) {
            return u64::from(i) << 1 | 1;
        }
        let b = self.t.str(s).as_bytes().to_vec();
        self.out.push(T_STR);
        var(&mut self.out, b.len() as u64);
        self.out.extend_from_slice(&b);
        self.record(Key::Str(s.0))
    }

    fn bytes(&mut self, b_id: slean_term::BytesId) -> u64 {
        if b_id.0 & LOCAL == 0 {
            return u64::from(b_id.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Bytes(b_id.0)) {
            return u64::from(i) << 1 | 1;
        }
        let b = self.t.bytes(b_id).to_vec();
        self.out.push(T_BYTES);
        var(&mut self.out, b.len() as u64);
        self.out.extend_from_slice(&b);
        self.record(Key::Bytes(b_id.0))
    }

    fn name(&mut self, n: NameId) -> u64 {
        if n.0 & LOCAL == 0 {
            return u64::from(n.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Name(n.0)) {
            return u64::from(i) << 1 | 1;
        }
        match self.t.name_view(n) {
            NameView::Anonymous => u64::from(NameId::ANONYMOUS.0) << 1,
            NameView::Str(p, s) => {
                let (p, s) = (self.name(p), self.str(s));
                self.put(T_NAME_STR, &[F::R(p), F::R(s)]);
                self.record(Key::Name(n.0))
            }
            NameView::Num(p, v) => {
                let p = self.name(p);
                self.put(T_NAME_NUM, &[F::R(p), F::N(v)]);
                self.record(Key::Name(n.0))
            }
        }
    }

    fn level(&mut self, l: LevelId) -> u64 {
        if l.0 & LOCAL == 0 {
            return u64::from(l.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Level(l.0)) {
            return u64::from(i) << 1 | 1;
        }
        match self.t.level_view(l) {
            LevelView::Zero => u64::from(LevelId::ZERO.0) << 1,
            LevelView::Succ(a) => {
                let a = self.level(a);
                self.put(T_SUCC, &[F::R(a)]);
                self.record(Key::Level(l.0))
            }
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                let tag = if matches!(self.t.level_view(l), LevelView::Max(..)) {
                    T_MAX
                } else {
                    T_IMAX
                };
                let (a, b) = (self.level(a), self.level(b));
                self.put(tag, &[F::R(a), F::R(b)]);
                self.record(Key::Level(l.0))
            }
            LevelView::Param(x) | LevelView::MVar(x) => {
                let tag = if matches!(self.t.level_view(l), LevelView::Param(..)) {
                    T_PARAM
                } else {
                    T_LMVAR
                };
                let x = self.name(x);
                self.put(tag, &[F::R(x)]);
                self.record(Key::Level(l.0))
            }
        }
    }

    fn levels(&mut self, ls: LevelsId) -> u64 {
        if ls.0 & LOCAL == 0 {
            return u64::from(ls.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Levels(ls.0)) {
            return u64::from(i) << 1 | 1;
        }
        let items: Vec<LevelId> = self.t.levels(ls).to_vec();
        let mut fields = vec![F::N(items.len() as u64)];
        for l in items {
            fields.push(F::R(self.level(l)));
        }
        self.put(T_LEVELS, &fields);
        self.record(Key::Levels(ls.0))
    }

    fn nat(&mut self, n: NatId) -> u64 {
        if n.0 & LOCAL == 0 {
            return u64::from(n.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Nat(n.0)) {
            return u64::from(i) << 1 | 1;
        }
        let limbs: Vec<u64> = self.t.nat(n).iter_u64_digits().collect();
        self.out.push(T_NAT);
        var(&mut self.out, limbs.len() as u64);
        for l in limbs {
            self.out.extend_from_slice(&l.to_le_bytes());
        }
        self.record(Key::Nat(n.0))
    }

    fn nat_value(&mut self, v: NatValue, fields: &mut Vec<F>) {
        match v {
            NatValue::Small(x) => {
                fields.push(F::N(0));
                fields.push(F::N(x));
            }
            NatValue::Big(id) => {
                let r = self.nat(id);
                fields.push(F::N(1));
                fields.push(F::R(r));
            }
        }
    }

    fn mdata(&mut self, m: MDataId) -> u64 {
        if m.0 & LOCAL == 0 {
            return u64::from(m.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::MData(m.0)) {
            return u64::from(i) << 1 | 1;
        }
        let kvs = self.t.mdata(m).0.clone();
        let mut fields = vec![F::N(kvs.len() as u64)];
        for (k, v) in kvs {
            fields.push(F::R(self.name(k)));
            match v {
                DataValue::String(s) => {
                    fields.push(F::N(0));
                    fields.push(F::R(self.str(s)));
                }
                DataValue::Bool(b) => {
                    fields.push(F::N(1));
                    fields.push(F::N(u64::from(b)));
                }
                DataValue::Name(n) => {
                    fields.push(F::N(2));
                    fields.push(F::R(self.name(n)));
                }
                DataValue::Nat(n) => {
                    fields.push(F::N(3));
                    self.nat_value(n, &mut fields);
                }
                DataValue::Int { neg, mag } => {
                    fields.push(F::N(4));
                    fields.push(F::N(u64::from(neg)));
                    self.nat_value(mag, &mut fields);
                }
                DataValue::Syntax(s) => {
                    fields.push(F::N(5));
                    fields.push(F::R(self.syntax(s, 0)));
                }
            }
        }
        self.put(T_MDATA, &fields);
        self.record(Key::MData(m.0))
    }

    fn substring(&mut self, s: Substring, fields: &mut Vec<F>) {
        fields.push(F::R(self.str(s.str)));
        fields.push(F::N(s.start));
        fields.push(F::N(s.stop));
    }

    fn source_info(&mut self, i: SourceInfo, fields: &mut Vec<F>) {
        match i {
            SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                fields.push(F::N(0));
                self.substring(leading, fields);
                fields.push(F::N(pos));
                self.substring(trailing, fields);
                fields.push(F::N(end_pos));
            }
            SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => {
                fields.extend([
                    F::N(1),
                    F::N(pos),
                    F::N(end_pos),
                    F::N(u64::from(canonical)),
                ]);
            }
            SourceInfo::None => fields.push(F::N(2)),
        }
    }

    fn syntax(&mut self, s: SyntaxId, depth: usize) -> u64 {
        if s.0 & LOCAL == 0 {
            return u64::from(s.0) << 1;
        }
        if let Some(&i) = self.done.get(&Key::Syntax(s.0)) {
            return u64::from(i) << 1 | 1;
        }
        assert!(depth < 100_000, "syntax nested too deeply");
        let node = self.t.syntax(s).clone();
        let mut fields = Vec::new();
        match node {
            SyntaxNode::Missing => fields.push(F::N(0)),
            SyntaxNode::Node { info, kind, args } => {
                fields.push(F::N(1));
                self.source_info(info, &mut fields);
                fields.push(F::R(self.name(kind)));
                fields.push(F::N(args.len() as u64));
                for a in args {
                    fields.push(F::R(self.syntax(a, depth + 1)));
                }
            }
            SyntaxNode::Atom { info, val } => {
                fields.push(F::N(2));
                self.source_info(info, &mut fields);
                fields.push(F::R(self.str(val)));
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                fields.push(F::N(3));
                self.source_info(info, &mut fields);
                self.substring(raw_val, &mut fields);
                fields.push(F::R(self.name(val)));
                fields.push(F::N(preresolved.len() as u64));
                for p in preresolved {
                    match p {
                        Preresolved::Namespace(n) => {
                            fields.push(F::N(0));
                            fields.push(F::R(self.name(n)));
                        }
                        Preresolved::Decl(n, fs) => {
                            fields.push(F::N(1));
                            fields.push(F::R(self.name(n)));
                            fields.push(F::N(fs.len() as u64));
                            for f in fs {
                                fields.push(F::R(self.str(f)));
                            }
                        }
                    }
                }
            }
        }
        self.put(T_SYNTAX, &fields);
        self.record(Key::Syntax(s.0))
    }

    /// Encode the local expressions reachable from `root` (iterative: proofs are deep).
    fn expr(&mut self, root: ExprId) -> u64 {
        if root.0 & LOCAL == 0 {
            return u64::from(root.0) << 1;
        }
        let mut stack = vec![(root, false)];
        while let Some(&(e, expanded)) = stack.last() {
            if self.done.contains_key(&Key::Expr(e.0)) {
                stack.pop();
                continue;
            }
            let v = self.t.expr_view(e);
            if !expanded {
                stack.last_mut().unwrap().1 = true;
                let kids: [Option<ExprId>; 3] = match v {
                    ExprView::App(f, a) => [Some(f), Some(a), None],
                    ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                        [Some(t), Some(b), None]
                    }
                    ExprView::Let(_, t, x, b, _) => [Some(t), Some(x), Some(b)],
                    ExprView::MData(_, b) | ExprView::Proj(_, _, b) => [Some(b), None, None],
                    _ => [None, None, None],
                };
                for k in kids.into_iter().flatten().rev() {
                    if k.0 & LOCAL != 0 && !self.done.contains_key(&Key::Expr(k.0)) {
                        stack.push((k, false));
                    }
                }
                continue;
            }
            stack.pop();
            let r = |s: &Self, k: ExprId| -> F {
                F::R(if k.0 & LOCAL == 0 {
                    u64::from(k.0) << 1
                } else {
                    u64::from(s.done[&Key::Expr(k.0)]) << 1 | 1
                })
            };
            let (tag, fields): (u8, Vec<F>) = match v {
                ExprView::BVar(i) => (T_BVAR, vec![F::N(u64::from(i))]),
                ExprView::FVar(f) => (T_FVAR, vec![F::R(self.name(NameId(f.0)))]),
                ExprView::MVar(n) => (T_MVAR, vec![F::R(self.name(n))]),
                ExprView::Sort(l) => (T_SORT, vec![F::R(self.level(l))]),
                ExprView::Const(n, ls) => {
                    let n = self.name(n);
                    (T_CONST, vec![F::R(n), F::R(self.levels(ls))])
                }
                ExprView::App(f, a) => (T_APP, vec![r(self, f), r(self, a)]),
                ExprView::Lam(n, t, b, bi) | ExprView::Pi(n, t, b, bi) => {
                    let tag = if matches!(v, ExprView::Lam(..)) {
                        T_LAM
                    } else {
                        T_PI
                    };
                    let n = self.name(n);
                    (tag, vec![F::R(n), r(self, t), r(self, b), F::N(bi as u64)])
                }
                ExprView::Let(n, t, x, b, nd) => {
                    let n = self.name(n);
                    (
                        T_LET,
                        vec![
                            F::R(n),
                            r(self, t),
                            r(self, x),
                            r(self, b),
                            F::N(u64::from(nd)),
                        ],
                    )
                }
                ExprView::NatSmall(x) => (T_NAT_SMALL, vec![F::N(x)]),
                ExprView::NatBig(n) => (T_NAT_BIG, vec![F::R(self.nat(n))]),
                ExprView::Str(s) => (T_STR_LIT, vec![F::R(self.str(s))]),
                ExprView::ByteArray(b) => (T_BYTES_LIT, vec![F::R(self.bytes(b))]),
                ExprView::MData(m, b) => {
                    let m = self.mdata(m);
                    (T_MDATA_E, vec![F::R(m), r(self, b)])
                }
                ExprView::Proj(s, i, b) => {
                    let s = self.name(s);
                    (T_PROJ, vec![F::R(s), F::N(u64::from(i)), r(self, b)])
                }
            };
            self.put(tag, &fields);
            self.record(Key::Expr(e.0));
        }
        u64::from(self.done[&Key::Expr(root.0)]) << 1 | 1
    }
}

/// Encode the expression `root` of `t` (typically a `Local` overlay on the database's store)
/// as a blob of its local objects. Its last record is the root, unless the root is a store
/// object, in which case the blob is the single reference.
pub fn encode<T: Terms>(t: &T, root: ExprId) -> Vec<u8> {
    let mut e = Enc {
        t,
        out: Vec::new(),
        done: FxHashMap::default(),
        count: 0,
    };
    let r = e.expr(root);
    // Trailer: the root reference (a record counted back from the end).
    e.out.push(0xff);
    e.put_ref(r);
    e.out
}

struct Dec<'a> {
    b: &'a [u8],
    pos: usize,
}

impl Dec<'_> {
    fn byte(&mut self) -> Result<u8> {
        let v = *self
            .b
            .get(self.pos)
            .ok_or_else(|| Error::Corrupt("truncated proof blob".into()))?;
        self.pos += 1;
        Ok(v)
    }
    fn var(&mut self) -> Result<u64> {
        let mut v = 0u64;
        let mut shift = 0;
        loop {
            let b = self.byte()?;
            if shift >= 64 {
                return Err(Error::Corrupt("varint overflow in proof blob".into()));
            }
            v |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(v);
            }
            shift += 7;
        }
    }
}

/// The object a reference names: a store id, or the record `distance` back from the record being
/// read (`objs.len()` records read so far).
/// The kinds of the objects a proof blob builds and refers to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum K {
    Str,
    Name,
    Level,
    Levels,
    Nat,
    MData,
    Syntax,
    Bytes,
    Expr,
}

/// A reference `r` to an object of kind `k`: an object of the base store (`base` its counts), or
/// one of the blob's earlier records. spec 003 FR14, FR18: an id past the base store's objects of
/// its kind, or a record of another kind, is refused before the overlay reads it (a damaged blob
/// made the overlay index past its tables).
fn resolve(r: u64, objs: &[(u32, K)], k: K, base: &TermCounts) -> Result<u32> {
    let bad = || Error::Corrupt("bad reference in proof blob".into());
    if r & 1 == 0 {
        let id = u32::try_from(r >> 1).map_err(|_| bad())?;
        let n = match k {
            K::Str => base.strs,
            K::Name => base.names,
            K::Level => base.levels,
            K::Levels => base.level_lists,
            K::Nat => base.nats,
            K::MData => base.mdatas,
            K::Syntax => base.syntaxes,
            K::Bytes => base.bytes,
            K::Expr => base.exprs,
        };
        if id >= n {
            return Err(bad());
        }
        Ok(id)
    } else {
        let d = usize::try_from(r >> 1).map_err(|_| bad())?;
        if d == 0 || d > objs.len() {
            return Err(bad());
        }
        match objs[objs.len() - d] {
            (id, kind) if kind == k => Ok(id),
            _ => Err(bad()),
        }
    }
}

/// Decode a proof blob into `t` (an overlay on a store whose counts are `base`), returning the root
/// expression.
pub fn decode<T: TermsMut>(blob: &[u8], t: &mut T, base: &TermCounts) -> Result<ExprId> {
    let mut d = Dec { b: blob, pos: 0 };
    let mut objs: Vec<(u32, K)> = Vec::new();
    let bad = || Error::Corrupt("bad index in proof blob".into());
    loop {
        let tag = d.byte()?;
        // A reference to a store object or to an earlier record.
        let get = |d: &mut Dec<'_>, objs: &Vec<(u32, K)>, k: K| -> Result<u32> {
            resolve(d.var()?, objs, k, base)
        };
        let id = match tag {
            0xff => {
                let root = get(&mut d, &objs, K::Expr)?;
                return Ok(ExprId(root));
            }
            T_STR => {
                let n = d.var()? as usize;
                let s =
                    d.b.get(d.pos..d.pos + n)
                        .ok_or_else(|| Error::Corrupt("truncated string in proof blob".into()))?;
                d.pos += n;
                let s = std::str::from_utf8(s)
                    .map_err(|_| Error::Corrupt("string is not UTF-8".into()))?;
                t.intern_str(s).0
            }
            T_BYTES => {
                let n = usize::try_from(d.var()?).map_err(|_| bad())?;
                let end = d.pos.checked_add(n).ok_or_else(bad)?;
                let b =
                    d.b.get(d.pos..end)
                        .ok_or_else(|| Error::Corrupt("truncated bytes in proof blob".into()))?;
                d.pos = end;
                t.intern_bytes(b).0
            }
            T_NAME_STR => {
                let p = NameId(get(&mut d, &objs, K::Name)?);
                let s = StrId(get(&mut d, &objs, K::Str)?);
                t.intern_name(NameView::Str(p, s)).0
            }
            T_NAME_NUM => {
                let p = NameId(get(&mut d, &objs, K::Name)?);
                let v = d.var()?;
                t.mk_name_num(p, v).0
            }
            T_SUCC => {
                let a = LevelId(get(&mut d, &objs, K::Level)?);
                t.mk_succ(a).0
            }
            T_MAX | T_IMAX => {
                let a = LevelId(get(&mut d, &objs, K::Level)?);
                let b = LevelId(get(&mut d, &objs, K::Level)?);
                if tag == T_MAX {
                    t.mk_max(a, b).0
                } else {
                    t.mk_imax(a, b).0
                }
            }
            T_PARAM | T_LMVAR => {
                let n = NameId(get(&mut d, &objs, K::Name)?);
                if tag == T_PARAM {
                    t.mk_param(n).0
                } else {
                    t.mk_level_mvar(n).0
                }
            }
            T_LEVELS => {
                let n = d.var()? as usize;
                let mut ls = Vec::with_capacity(n.min(1 << 16));
                for _ in 0..n {
                    ls.push(LevelId(get(&mut d, &objs, K::Level)?));
                }
                t.intern_levels(&ls).0
            }
            T_NAT => {
                let n = d.var()? as usize;
                let mut limbs = Vec::with_capacity(n.min(1 << 20));
                for _ in 0..n {
                    let s =
                        d.b.get(d.pos..d.pos + 8)
                            .ok_or_else(|| Error::Corrupt("truncated nat in proof blob".into()))?;
                    d.pos += 8;
                    limbs.push(u64::from_le_bytes(s.try_into().unwrap()));
                }
                t.intern_big_nat(slean_term::nat_from_limbs(&limbs)).0
            }
            T_MDATA => {
                let n = d.var()? as usize;
                let mut kvs = Vec::with_capacity(n.min(1 << 16));
                for _ in 0..n {
                    let k = NameId(get(&mut d, &objs, K::Name)?);
                    let nat_value = |d: &mut Dec<'_>, objs: &Vec<(u32, K)>| -> Result<NatValue> {
                        Ok(match d.var()? {
                            0 => NatValue::Small(d.var()?),
                            _ => NatValue::Big(NatId(resolve(d.var()?, objs, K::Nat, base)?)),
                        })
                    };
                    let v = match d.var()? {
                        0 => DataValue::String(StrId(get(&mut d, &objs, K::Str)?)),
                        1 => DataValue::Bool(d.var()? != 0),
                        2 => DataValue::Name(NameId(get(&mut d, &objs, K::Name)?)),
                        3 => DataValue::Nat(nat_value(&mut d, &objs)?),
                        4 => {
                            let neg = d.var()? != 0;
                            DataValue::Int {
                                neg,
                                mag: nat_value(&mut d, &objs)?,
                            }
                        }
                        5 => DataValue::Syntax(SyntaxId(get(&mut d, &objs, K::Syntax)?)),
                        _ => return Err(Error::Corrupt("data value tag in proof blob".into())),
                    };
                    kvs.push((k, v));
                }
                t.intern_mdata(KVMap(kvs)).0
            }
            T_SYNTAX => {
                let substring = |d: &mut Dec<'_>, objs: &Vec<(u32, K)>| -> Result<Substring> {
                    let s = resolve(d.var()?, objs, K::Str, base)?;
                    Ok(Substring {
                        str: StrId(s),
                        start: d.var()?,
                        stop: d.var()?,
                    })
                };
                let info = |d: &mut Dec<'_>, objs: &Vec<(u32, K)>| -> Result<SourceInfo> {
                    Ok(match d.var()? {
                        0 => {
                            let leading = substring(d, objs)?;
                            let pos = d.var()?;
                            let trailing = substring(d, objs)?;
                            SourceInfo::Original {
                                leading,
                                pos,
                                trailing,
                                end_pos: d.var()?,
                            }
                        }
                        1 => {
                            let pos = d.var()?;
                            let end_pos = d.var()?;
                            SourceInfo::Synthetic {
                                pos,
                                end_pos,
                                canonical: d.var()? != 0,
                            }
                        }
                        _ => SourceInfo::None,
                    })
                };
                let node = match d.var()? {
                    0 => SyntaxNode::Missing,
                    1 => {
                        let i = info(&mut d, &objs)?;
                        let kind = NameId(get(&mut d, &objs, K::Name)?);
                        let n = d.var()? as usize;
                        let mut args = Vec::with_capacity(n.min(1 << 16));
                        for _ in 0..n {
                            args.push(SyntaxId(get(&mut d, &objs, K::Syntax)?));
                        }
                        SyntaxNode::Node {
                            info: i,
                            kind,
                            args,
                        }
                    }
                    2 => {
                        let i = info(&mut d, &objs)?;
                        SyntaxNode::Atom {
                            info: i,
                            val: StrId(get(&mut d, &objs, K::Str)?),
                        }
                    }
                    _ => {
                        let i = info(&mut d, &objs)?;
                        let raw_val = substring(&mut d, &objs)?;
                        let val = NameId(get(&mut d, &objs, K::Name)?);
                        let n = d.var()? as usize;
                        let mut pre = Vec::with_capacity(n.min(1 << 16));
                        for _ in 0..n {
                            pre.push(if d.var()? == 0 {
                                Preresolved::Namespace(NameId(get(&mut d, &objs, K::Name)?))
                            } else {
                                let x = NameId(get(&mut d, &objs, K::Name)?);
                                let m = d.var()? as usize;
                                let mut fs = Vec::with_capacity(m.min(1 << 16));
                                for _ in 0..m {
                                    fs.push(StrId(get(&mut d, &objs, K::Str)?));
                                }
                                Preresolved::Decl(x, fs)
                            });
                        }
                        SyntaxNode::Ident {
                            info: i,
                            raw_val,
                            val,
                            preresolved: pre,
                        }
                    }
                };
                t.intern_syntax(node).0
            }
            T_BVAR => {
                let i = u32::try_from(d.var()?).map_err(|_| bad())?;
                t.mk_bvar(i).0
            }
            T_FVAR => {
                let n = get(&mut d, &objs, K::Name)?;
                t.mk_fvar(FVarId(n)).0
            }
            T_MVAR => {
                let n = NameId(get(&mut d, &objs, K::Name)?);
                t.mk_mvar(n).0
            }
            T_SORT => {
                let l = LevelId(get(&mut d, &objs, K::Level)?);
                t.mk_sort(l).0
            }
            T_CONST => {
                let n = NameId(get(&mut d, &objs, K::Name)?);
                let ls = LevelsId(get(&mut d, &objs, K::Levels)?);
                t.mk_const(n, ls).0
            }
            T_APP => {
                let f = ExprId(get(&mut d, &objs, K::Expr)?);
                let a = ExprId(get(&mut d, &objs, K::Expr)?);
                t.mk_app(f, a).0
            }
            T_LAM | T_PI => {
                let n = NameId(get(&mut d, &objs, K::Name)?);
                let ty = ExprId(get(&mut d, &objs, K::Expr)?);
                let b = ExprId(get(&mut d, &objs, K::Expr)?);
                let bi = BinderInfo::from_bits(d.var()? as u8);
                if tag == T_LAM {
                    t.mk_lam(n, ty, b, bi).0
                } else {
                    t.mk_pi(n, ty, b, bi).0
                }
            }
            T_LET => {
                let n = NameId(get(&mut d, &objs, K::Name)?);
                let ty = ExprId(get(&mut d, &objs, K::Expr)?);
                let v = ExprId(get(&mut d, &objs, K::Expr)?);
                let b = ExprId(get(&mut d, &objs, K::Expr)?);
                let nd = d.var()? != 0;
                t.mk_let(n, ty, v, b, nd).0
            }
            T_NAT_SMALL => {
                let v = d.var()?;
                t.mk_nat_small(v).0
            }
            T_NAT_BIG => {
                let n = NatId(get(&mut d, &objs, K::Nat)?);
                t.intern_expr(ExprView::NatBig(n)).0
            }
            T_STR_LIT => {
                let s = StrId(get(&mut d, &objs, K::Str)?);
                t.intern_expr(ExprView::Str(s)).0
            }
            T_BYTES_LIT => {
                let b = slean_term::BytesId(get(&mut d, &objs, K::Bytes)?);
                t.intern_expr(ExprView::ByteArray(b)).0
            }
            T_MDATA_E => {
                let m = MDataId(get(&mut d, &objs, K::MData)?);
                let b = ExprId(get(&mut d, &objs, K::Expr)?);
                t.mk_mdata(m, b).0
            }
            T_PROJ => {
                let s = NameId(get(&mut d, &objs, K::Name)?);
                let i = u32::try_from(d.var()?).map_err(|_| bad())?;
                let b = ExprId(get(&mut d, &objs, K::Expr)?);
                t.mk_proj(s, i, b).0
            }
            _ => return Err(Error::Corrupt(format!("proof blob tag {tag}"))),
        };
        let kind = match tag {
            T_STR => K::Str,
            T_NAME_STR | T_NAME_NUM => K::Name,
            T_SUCC | T_MAX | T_IMAX | T_PARAM | T_LMVAR => K::Level,
            T_LEVELS => K::Levels,
            T_NAT => K::Nat,
            T_MDATA => K::MData,
            T_SYNTAX => K::Syntax,
            T_BYTES => K::Bytes,
            _ => K::Expr,
        };
        objs.push((id, kind));
    }
}
