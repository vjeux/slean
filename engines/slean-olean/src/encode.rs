//! Encoding `slean-term` values as Lean objects, for writing .olean files: names, levels,
//! expressions (with their computed `data` fields), metadata, syntax and declarations, laid
//! out exactly as Lean v4.36.0 lays them out (see [`crate::decode`] for the layouts).
//!
//! Computed fields are ports of lean4 `src/Lean/Expr.lean` (`Expr.data`), `src/Lean/Level.lean`
//! (`Level.data`), `src/kernel/expr.cpp` (`lean_expr_mk_data`, `lean_expr_mk_app_data`) and
//! `src/kernel/level.cpp` (`lean_level_mk_data`).

use crate::decode::{ConstantInfo, DefinitionSafety, QuotKind, ReducibilityHints};
use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr};
use crate::writer::{Child, Node, ObjGraph};
use rustc_hash::FxHashMap;
use slean_term::hash::{
    lean_byte_array_hash, lean_mix_hash as mix_hash, lean_string_hash, lean_uint32_mix_hash,
};

/// `mixHash32` of two `Expr.Data` words' (or other 64-bit values') low 32 bits (v4.37+).
fn mix32(h: u64, k: u64) -> u32 {
    lean_uint32_mix_hash(h as u32, k as u32)
}
use slean_term::{
    BytesId, DataValue, ExprId, ExprView, LevelId, LevelView, MDataId, NameId, NameView, NatValue,
    Preresolved, SourceInfo, StrId, Substring, SyntaxId, SyntaxNode, Terms,
};

/// A node id in a graph mixing objects of an existing image with newly encoded ones.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Hid {
    Src(Ptr),
    Enc(u32),
}

pub enum EncNode {
    Ctor {
        tag: u8,
        fields: Vec<Child<Hid>>,
        scalars: Vec<u8>,
    },
    Array(Vec<Child<Hid>>),
    String(Box<str>),
    Bytes(Vec<u8>),
    Mpz(bool, Vec<u64>),
}

/// `lean_expr_mk_data`.
pub fn expr_mk_data(
    h: u64,
    loose_bvar_range: u64,
    approx_depth: u32,
    has_fvar: bool,
    has_expr_mvar: bool,
    has_level_mvar: bool,
    has_level_param: bool,
) -> Result<u64> {
    let depth = approx_depth.min(255) as u64;
    if loose_bvar_range > 1_048_575 {
        return Err(corrupt("too many bound variables"));
    }
    Ok((h as u32) as u64
        + (depth << 32)
        + ((has_fvar as u64) << 40)
        + ((has_expr_mvar as u64) << 41)
        + ((has_level_mvar as u64) << 42)
        + ((has_level_param as u64) << 43)
        + (loose_bvar_range << 44))
}

/// `lean_expr_mk_app_data` (src/kernel/expr.cpp) up to v4.36: the 64-bit `hash` of the two data
/// words, truncated.
pub fn expr_mk_app_data(f: u64, a: u64) -> u64 {
    expr_mk_app_data_with(f, a, false)
}

/// `lean_expr_mk_app_data`, with v4.37's hash (`lean_uint32_mix_hash` of the two data words'
/// hashes) when `v4_37`.
pub fn expr_mk_app_data_with(f: u64, a: u64, v4_37: bool) -> u64 {
    let depth = (((f >> 32) & 255).max((a >> 32) & 255) + 1).min(255);
    let range = (f >> 44).max(a >> 44);
    let h = if v4_37 {
        mix32(f, a) as u64
    } else {
        mix_hash(f, a) as u32 as u64
    };
    ((f | a) & (15 << 40)) | h | (depth << 32) | (range << 44)
}

/// `lean_level_mk_data`.
pub fn level_mk_data(h: u64, depth: u64, has_mvar: bool, has_param: bool) -> Result<u64> {
    if depth > 16_777_215 {
        return Err(corrupt("universe level depth is too big"));
    }
    Ok((h as u32) as u64 + ((has_mvar as u64) << 32) + ((has_param as u64) << 33) + (depth << 40))
}

fn d_hash(d: u64) -> u64 {
    d as u32 as u64
}
fn d_depth(d: u64) -> u32 {
    ((d >> 32) & 255) as u32
}
fn d_range(d: u64) -> u64 {
    d >> 44
}
fn d_flag(d: u64, bit: u32) -> bool {
    (d >> bit) & 1 == 1
}
fn l_depth(d: u64) -> u64 {
    d >> 40
}

/// Scalar area bytes: `bytes` padded with zeros so that the object size is a multiple of 8.
fn pad(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    bytes
}

pub struct Encoder<'t, T: Terms> {
    pub t: &'t T,
    pub nodes: Vec<EncNode>,
    names: FxHashMap<NameId, Child<Hid>>,
    strs: FxHashMap<StrId, Child<Hid>>,
    bytes: FxHashMap<BytesId, Child<Hid>>,
    levels: FxHashMap<LevelId, (Child<Hid>, u64)>,
    exprs: FxHashMap<ExprId, (Child<Hid>, u64)>,
    mdatas: FxHashMap<MDataId, Child<Hid>>,
    syntaxes: FxHashMap<SyntaxId, Child<Hid>>,
    /// Compute `Expr.data` hashes as v4.37+ does (its `mixHash32` combinations, written in
    /// `.olean` format 4/5) instead of as earlier releases do.
    pub expr_hash_v4_37: bool,
    /// Encode bignums as v5 scalar arrays (`Init.Data.Nat.BigRuntime`, `.olean` format 5)
    /// rather than `TAG_MPZ`.
    pub bignum_sarray: bool,
}

impl<'t, T: Terms> Encoder<'t, T> {
    pub fn new(t: &'t T) -> Self {
        Encoder {
            t,
            nodes: Vec::new(),
            names: FxHashMap::default(),
            strs: FxHashMap::default(),
            bytes: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            mdatas: FxHashMap::default(),
            syntaxes: FxHashMap::default(),
            expr_hash_v4_37: true,
            bignum_sarray: true,
        }
    }

    fn push(&mut self, n: EncNode) -> Child<Hid> {
        self.nodes.push(n);
        Child::Obj(Hid::Enc(self.nodes.len() as u32 - 1))
    }

    pub fn ctor(&mut self, tag: u8, fields: Vec<Child<Hid>>, scalars: Vec<u8>) -> Child<Hid> {
        self.push(EncNode::Ctor {
            tag,
            fields,
            scalars: pad(scalars),
        })
    }

    pub fn string(&mut self, s: &str) -> Child<Hid> {
        self.push(EncNode::String(s.into()))
    }

    pub fn str_id(&mut self, s: StrId) -> Child<Hid> {
        if let Some(&c) = self.strs.get(&s) {
            return c;
        }
        let c = self.string(self.t.str(s));
        self.strs.insert(s, c);
        c
    }

    pub fn bytes_id(&mut self, b: BytesId) -> Child<Hid> {
        if let Some(&c) = self.bytes.get(&b) {
            return c;
        }
        let c = self.push(EncNode::Bytes(self.t.bytes(b).to_vec()));
        self.bytes.insert(b, c);
        c
    }

    fn push_bignum(&mut self, neg: bool, limbs: Vec<u64>) -> Child<Hid> {
        if self.bignum_sarray {
            let mut out = Vec::with_capacity(limbs.len() * 8 + usize::from(neg));
            for l in limbs {
                out.extend_from_slice(&l.to_le_bytes());
            }
            if neg {
                out.push(1);
            }
            self.push(EncNode::Bytes(out))
        } else {
            self.push(EncNode::Mpz(neg, limbs))
        }
    }

    /// A `Nat`: boxed below 2^63, else a bignum.
    pub fn nat_small(&mut self, n: u64) -> Child<Hid> {
        if n < 1 << 63 {
            Child::Scalar(n << 1 | 1)
        } else {
            self.push_bignum(false, vec![n])
        }
    }

    pub fn nat_value(&mut self, n: NatValue) -> Child<Hid> {
        match n {
            NatValue::Small(v) => self.nat_small(v),
            NatValue::Big(id) => {
                let limbs = self.t.nat(id).iter_u64_digits().collect();
                self.push_bignum(false, limbs)
            }
        }
    }

    /// An `Int` (`lean_int64_to_int` / `lean_big_*`): boxed when it fits in 32 bits.
    pub fn int(&mut self, neg: bool, mag: NatValue) -> Child<Hid> {
        if let NatValue::Small(m) = mag {
            let v = if neg { -(m as i128) } else { m as i128 };
            if v >= i32::MIN as i128 && v <= i32::MAX as i128 {
                let x = (v as i32) as i64 as u64;
                return Child::Scalar(x.wrapping_shl(1) | 1);
            }
        }
        let limbs: Vec<u64> = match mag {
            NatValue::Small(m) => vec![m],
            NatValue::Big(id) => self.t.nat(id).iter_u64_digits().collect(),
        };
        self.push_bignum(neg, limbs)
    }

    pub fn list(&mut self, items: Vec<Child<Hid>>) -> Child<Hid> {
        let mut l = Child::Scalar(1);
        for x in items.into_iter().rev() {
            l = self.ctor(1, vec![x, l], vec![]);
        }
        l
    }

    pub fn array(&mut self, items: Vec<Child<Hid>>) -> Child<Hid> {
        self.push(EncNode::Array(items))
    }

    pub fn name(&mut self, n: NameId) -> Child<Hid> {
        if let Some(&c) = self.names.get(&n) {
            return c;
        }
        let c = match self.t.name_view(n) {
            NameView::Anonymous => Child::Scalar(1),
            NameView::Str(p, s) => {
                let p = self.name(p);
                let s = self.str_id(s);
                let h = self.t.name_hash(n);
                self.ctor(1, vec![p, s], h.to_le_bytes().to_vec())
            }
            NameView::Num(p, v) => {
                let p = self.name(p);
                let v = self.nat_small(v);
                let h = self.t.name_hash(n);
                self.ctor(2, vec![p, v], h.to_le_bytes().to_vec())
            }
        };
        self.names.insert(n, c);
        c
    }

    pub fn names(&mut self, ns: &[NameId]) -> Child<Hid> {
        let items = ns.iter().map(|n| self.name(*n)).collect();
        self.list(items)
    }

    /// A level and its `data`.
    pub fn level(&mut self, l: LevelId) -> Result<(Child<Hid>, u64)> {
        if let Some(&c) = self.levels.get(&l) {
            return Ok(c);
        }
        let r = match self.t.level_view(l) {
            LevelView::Zero => {
                // A nullary constructor stays a boxed scalar; its computed field is computed on
                // access (`Level.data .zero`).
                (Child::Scalar(1), level_mk_data(2221, 0, false, false)?)
            }
            LevelView::Succ(u) => {
                let (cu, du) = self.level(u)?;
                let d = level_mk_data(
                    mix_hash(2243, d_hash(du)),
                    l_depth(du) + 1,
                    d_flag(du, 32),
                    d_flag(du, 33),
                )?;
                (self.ctor(1, vec![cu], d.to_le_bytes().to_vec()), d)
            }
            LevelView::Max(u, v) | LevelView::IMax(u, v) => {
                let is_max = matches!(self.t.level_view(l), LevelView::Max(..));
                let (cu, du) = self.level(u)?;
                let (cv, dv) = self.level(v)?;
                let seed = if is_max { 2251 } else { 2267 };
                let d = level_mk_data(
                    mix_hash(seed, mix_hash(d_hash(du), d_hash(dv))),
                    l_depth(du).max(l_depth(dv)) + 1,
                    d_flag(du, 32) || d_flag(dv, 32),
                    d_flag(du, 33) || d_flag(dv, 33),
                )?;
                let tag = if is_max { 2 } else { 3 };
                (self.ctor(tag, vec![cu, cv], d.to_le_bytes().to_vec()), d)
            }
            LevelView::Param(n) => {
                let cn = self.name(n);
                let d = level_mk_data(mix_hash(2239, self.t.name_hash(n)), 0, false, true)?;
                (self.ctor(4, vec![cn], d.to_le_bytes().to_vec()), d)
            }
            LevelView::MVar(n) => {
                let cn = self.name(n);
                // `hash (mvarId : LMVarId)` is the derived `mixHash 0 (hash name)`.
                let h = mix_hash(2237, mix_hash(0, self.t.name_hash(n)));
                let d = level_mk_data(h, 0, true, false)?;
                (self.ctor(5, vec![cn], d.to_le_bytes().to_vec()), d)
            }
        };
        self.levels.insert(l, r);
        Ok(r)
    }

    /// An expression and its `data` (iterative: terms can be very deep).
    pub fn expr(&mut self, e: ExprId) -> Result<(Child<Hid>, u64)> {
        if let Some(&r) = self.exprs.get(&e) {
            return Ok(r);
        }
        let mut stack = vec![(e, false)];
        while let Some(&(x, expanded)) = stack.last() {
            if self.exprs.contains_key(&x) {
                stack.pop();
                continue;
            }
            let v = self.t.expr_view(x);
            if !expanded {
                stack.last_mut().unwrap().1 = true;
                let kids: Vec<ExprId> = match v {
                    ExprView::App(f, a) => vec![f, a],
                    ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => vec![t, b],
                    ExprView::Let(_, t, val, b, _) => vec![t, val, b],
                    ExprView::MData(_, b) | ExprView::Proj(_, _, b) => vec![b],
                    _ => vec![],
                };
                for k in kids.into_iter().rev() {
                    if !self.exprs.contains_key(&k) {
                        stack.push((k, false));
                    }
                }
                continue;
            }
            stack.pop();
            let r = self.expr_node(v)?;
            self.exprs.insert(x, r);
        }
        Ok(self.exprs[&e])
    }

    fn expr_node(&mut self, v: ExprView) -> Result<(Child<Hid>, u64)> {
        let v4_37 = self.expr_hash_v4_37;
        let kid = |s: &Self, k: ExprId| s.exprs[&k];
        let data_only = |d: u64| d.to_le_bytes().to_vec();
        let with_byte = |d: u64, b: u8| {
            let mut v = d.to_le_bytes().to_vec();
            v.push(b);
            v
        };
        Ok(match v {
            ExprView::BVar(i) => {
                let ci = self.nat_small(i as u64);
                let d = expr_mk_data(
                    mix_hash(7, i as u64),
                    i as u64 + 1,
                    0,
                    false,
                    false,
                    false,
                    false,
                )?;
                (self.ctor(0, vec![ci], data_only(d)), d)
            }
            ExprView::FVar(f) => {
                let n = NameId(f.0);
                let cn = self.name(n);
                let h = mix_hash(13, mix_hash(0, self.t.name_hash(n)));
                let d = expr_mk_data(h, 0, 0, true, false, false, false)?;
                (self.ctor(1, vec![cn], data_only(d)), d)
            }
            ExprView::MVar(n) => {
                let cn = self.name(n);
                let h = mix_hash(17, mix_hash(0, self.t.name_hash(n)));
                let d = expr_mk_data(h, 0, 0, false, true, false, false)?;
                (self.ctor(2, vec![cn], data_only(d)), d)
            }
            ExprView::Sort(l) => {
                let (cl, dl) = self.level(l)?;
                let d = expr_mk_data(
                    mix_hash(11, d_hash(dl)),
                    0,
                    0,
                    false,
                    false,
                    d_flag(dl, 32),
                    d_flag(dl, 33),
                )?;
                (self.ctor(3, vec![cl], data_only(d)), d)
            }
            ExprView::Const(n, ls) => {
                let cn = self.name(n);
                let mut items = Vec::new();
                let (mut lh, mut mv, mut pa) = (7u64, false, false);
                for &l in self.t.levels(ls).to_vec().iter() {
                    let (cl, dl) = self.level(l)?;
                    items.push(cl);
                    lh = mix_hash(lh, d_hash(dl));
                    mv |= d_flag(dl, 32);
                    pa |= d_flag(dl, 33);
                }
                let cls = self.list(items);
                let h = mix_hash(5, mix_hash(self.t.name_hash(n), lh));
                let d = expr_mk_data(h, 0, 0, false, false, mv, pa)?;
                (self.ctor(4, vec![cn, cls], data_only(d)), d)
            }
            ExprView::App(f, a) => {
                let ((cf, df), (ca, da)) = (kid(self, f), kid(self, a));
                let d = expr_mk_app_data_with(df, da, v4_37);
                (self.ctor(5, vec![cf, ca], data_only(d)), d)
            }
            ExprView::Lam(n, t, b, bi) | ExprView::Pi(n, t, b, bi) => {
                let lam = matches!(v, ExprView::Lam(..));
                let cn = self.name(n);
                let ((ct, dt), (cb, db)) = (kid(self, t), kid(self, b));
                let dep = d_depth(dt).max(d_depth(db)) + 1;
                let h = if v4_37 {
                    // `mixHash32 (mixHash32 29 t.data.hash) b.data.hash`, 31 for `forallE`
                    mix32(mix32(if lam { 29 } else { 31 }, dt) as u64, db) as u64
                } else {
                    mix_hash(dep as u64, mix_hash(d_hash(dt), d_hash(db)))
                };
                let d = expr_mk_data(
                    h,
                    d_range(dt).max(d_range(db).saturating_sub(1)),
                    dep,
                    d_flag(dt, 40) || d_flag(db, 40),
                    d_flag(dt, 41) || d_flag(db, 41),
                    d_flag(dt, 42) || d_flag(db, 42),
                    d_flag(dt, 43) || d_flag(db, 43),
                )?;
                let tag = if lam { 6 } else { 7 };
                (self.ctor(tag, vec![cn, ct, cb], with_byte(d, bi as u8)), d)
            }
            ExprView::Let(n, t, val, b, nd) => {
                let cn = self.name(n);
                let ((ct, dt), (cv, dv), (cb, db)) = (kid(self, t), kid(self, val), kid(self, b));
                let dep = d_depth(dt).max(d_depth(dv)).max(d_depth(db)) + 1;
                let h = if v4_37 {
                    // `mixHash32 (mixHash32 (mixHash32 (if nondep then 41 else 37) t) v) b`
                    let seed = if nd { 41 } else { 37 };
                    mix32(mix32(mix32(seed, dt) as u64, dv) as u64, db) as u64
                } else {
                    mix_hash(
                        dep as u64,
                        mix_hash(d_hash(dt), mix_hash(d_hash(dv), d_hash(db))),
                    )
                };
                let d = expr_mk_data(
                    h,
                    d_range(dt)
                        .max(d_range(dv))
                        .max(d_range(db).saturating_sub(1)),
                    dep,
                    d_flag(dt, 40) || d_flag(dv, 40) || d_flag(db, 40),
                    d_flag(dt, 41) || d_flag(dv, 41) || d_flag(db, 41),
                    d_flag(dt, 42) || d_flag(dv, 42) || d_flag(db, 42),
                    d_flag(dt, 43) || d_flag(dv, 43) || d_flag(db, 43),
                )?;
                (
                    self.ctor(8, vec![cn, ct, cv, cb], with_byte(d, nd as u8)),
                    d,
                )
            }
            ExprView::NatSmall(_) | ExprView::NatBig(_) => {
                let (cn, h) = match v {
                    ExprView::NatSmall(x) => (self.nat_small(x), x),
                    ExprView::NatBig(id) => {
                        let digits: Vec<u64> = self.t.nat(id).iter_u64_digits().collect();
                        let h = if v4_37 {
                            // v4.37's `Literal.natHash` (`lean_nat_big_hash`, src/runtime/mpz.cpp
                            // `hash_digits`): the first 64-bit digit, mixed with each further
                            // one (`mixHash`), trailing zero digits ignored.
                            let n = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
                            digits[..n].iter().copied().reduce(mix_hash).unwrap_or(0)
                        } else {
                            // `hash n = UInt64.ofNat n`: the low 64 bits.
                            digits.first().copied().unwrap_or(0)
                        };
                        (self.nat_value(NatValue::Big(id)), h)
                    }
                    _ => unreachable!(),
                };
                let lit = self.ctor(0, vec![cn], vec![]);
                let d = expr_mk_data(mix_hash(3, h), 0, 0, false, false, false, false)?;
                (self.ctor(9, vec![lit], data_only(d)), d)
            }
            ExprView::Str(s) => {
                let h = lean_string_hash(self.t.str(s));
                let cs = self.str_id(s);
                let lit = self.ctor(1, vec![cs], vec![]);
                let d = expr_mk_data(mix_hash(3, h), 0, 0, false, false, false, false)?;
                (self.ctor(9, vec![lit], data_only(d)), d)
            }
            ExprView::ByteArray(b) => {
                let h = lean_byte_array_hash(self.t.bytes(b));
                let cb = self.bytes_id(b);
                let lit = self.ctor(2, vec![cb], vec![]);
                let d = expr_mk_data(mix_hash(3, h), 0, 0, false, false, false, false)?;
                (self.ctor(9, vec![lit], data_only(d)), d)
            }
            ExprView::MData(m, b) => {
                let cm = self.mdata(m)?;
                let (cb, db) = kid(self, b);
                let dep = d_depth(db) + 1;
                let h = if v4_37 {
                    // `mixHash32 19 e.data.hash`
                    mix32(19, db) as u64
                } else {
                    mix_hash(dep as u64, d_hash(db))
                };
                let d = expr_mk_data(
                    h,
                    d_range(db),
                    dep,
                    d_flag(db, 40),
                    d_flag(db, 41),
                    d_flag(db, 42),
                    d_flag(db, 43),
                )?;
                (self.ctor(10, vec![cm, cb], data_only(d)), d)
            }
            ExprView::Proj(s, i, b) => {
                let cs = self.name(s);
                let ci = self.nat_small(i as u64);
                let (cb, db) = kid(self, b);
                let dep = d_depth(db) + 1;
                let h = if v4_37 {
                    // `mixHash32 (mixHash 23 <| mixHash (hash s) (hash i)).toUInt32 e.data.hash`
                    mix32(mix_hash(23, mix_hash(self.t.name_hash(s), i as u64)), db) as u64
                } else {
                    mix_hash(
                        dep as u64,
                        mix_hash(self.t.name_hash(s), mix_hash(i as u64, d_hash(db))),
                    )
                };
                let d = expr_mk_data(
                    h,
                    d_range(db),
                    dep,
                    d_flag(db, 40),
                    d_flag(db, 41),
                    d_flag(db, 42),
                    d_flag(db, 43),
                )?;
                (self.ctor(11, vec![cs, ci, cb], data_only(d)), d)
            }
        })
    }

    pub fn mdata(&mut self, m: MDataId) -> Result<Child<Hid>> {
        if let Some(&c) = self.mdatas.get(&m) {
            return Ok(c);
        }
        let kvs = self.t.mdata(m).0.clone();
        let mut items = Vec::with_capacity(kvs.len());
        for (k, v) in kvs {
            let ck = self.name(k);
            let cv = match v {
                DataValue::String(s) => {
                    let cs = self.str_id(s);
                    self.ctor(0, vec![cs], vec![])
                }
                DataValue::Bool(b) => self.ctor(1, vec![], vec![b as u8]),
                DataValue::Name(n) => {
                    let cn = self.name(n);
                    self.ctor(2, vec![cn], vec![])
                }
                DataValue::Nat(n) => {
                    let cn = self.nat_value(n);
                    self.ctor(3, vec![cn], vec![])
                }
                DataValue::Int { neg, mag } => {
                    let ci = self.int(neg, mag);
                    self.ctor(4, vec![ci], vec![])
                }
                DataValue::Syntax(s) => {
                    let cs = self.syntax(s);
                    self.ctor(5, vec![cs], vec![])
                }
            };
            items.push(self.ctor(0, vec![ck, cv], vec![]));
        }
        let c = self.list(items);
        self.mdatas.insert(m, c);
        Ok(c)
    }

    fn substring(&mut self, s: Substring) -> Child<Hid> {
        let cs = self.str_id(s.str);
        let (a, b) = (self.nat_small(s.start), self.nat_small(s.stop));
        self.ctor(0, vec![cs, a, b], vec![])
    }

    fn source_info(&mut self, i: SourceInfo) -> Child<Hid> {
        match i {
            SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                let l = self.substring(leading);
                let p = self.nat_small(pos);
                let t = self.substring(trailing);
                let e = self.nat_small(end_pos);
                self.ctor(0, vec![l, p, t, e], vec![])
            }
            SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => {
                let p = self.nat_small(pos);
                let e = self.nat_small(end_pos);
                self.ctor(1, vec![p, e], vec![canonical as u8])
            }
            SourceInfo::None => Child::Scalar(2 << 1 | 1),
        }
    }

    pub fn syntax(&mut self, s: SyntaxId) -> Child<Hid> {
        if let Some(&c) = self.syntaxes.get(&s) {
            return c;
        }
        let c = match self.t.syntax(s).clone() {
            SyntaxNode::Missing => Child::Scalar(1),
            SyntaxNode::Node { info, kind, args } => {
                let ci = self.source_info(info);
                let ck = self.name(kind);
                let items = args.iter().map(|a| self.syntax(*a)).collect();
                let ca = self.array(items);
                self.ctor(1, vec![ci, ck, ca], vec![])
            }
            SyntaxNode::Atom { info, val } => {
                let ci = self.source_info(info);
                let cv = self.str_id(val);
                self.ctor(2, vec![ci, cv], vec![])
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let ci = self.source_info(info);
                let cr = self.substring(raw_val);
                let cv = self.name(val);
                let mut items = Vec::new();
                for p in preresolved {
                    items.push(match p {
                        Preresolved::Namespace(n) => {
                            let cn = self.name(n);
                            self.ctor(0, vec![cn], vec![])
                        }
                        Preresolved::Decl(n, fields) => {
                            let cn = self.name(n);
                            let fs = fields.iter().map(|f| self.str_id(*f)).collect();
                            let cf = self.list(fs);
                            self.ctor(1, vec![cn, cf], vec![])
                        }
                    });
                }
                let cp = self.list(items);
                self.ctor(3, vec![ci, cr, cv, cp], vec![])
            }
        };
        self.syntaxes.insert(s, c);
        c
    }

    fn constant_val(
        &mut self,
        cv: &crate::decode::ConstantVal<NameId, ExprId>,
    ) -> Result<Child<Hid>> {
        let n = self.name(cv.name);
        let lps = self.names(&cv.level_params);
        let (t, _) = self.expr(cv.ty)?;
        Ok(self.ctor(0, vec![n, lps, t], vec![]))
    }

    /// A `ConstantInfo`.
    pub fn constant(&mut self, ci: &ConstantInfo<NameId, ExprId>) -> Result<Child<Hid>> {
        let (tag, val) = match ci {
            ConstantInfo::Axiom { cv, is_unsafe } => {
                let c = self.constant_val(cv)?;
                (0, self.ctor(0, vec![c], vec![*is_unsafe as u8]))
            }
            ConstantInfo::Defn {
                cv,
                value,
                hints,
                safety,
                all,
            } => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let h = match hints {
                    ReducibilityHints::Opaque => Child::Scalar(1),
                    ReducibilityHints::Abbrev => Child::Scalar(3),
                    ReducibilityHints::Regular(x) => self.ctor(2, vec![], x.to_le_bytes().to_vec()),
                };
                let a = self.names(all);
                let s = match safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                };
                (1, self.ctor(0, vec![c, v, h, a], vec![s]))
            }
            ConstantInfo::Thm { cv, value, all } => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all);
                (2, self.ctor(0, vec![c, v, a], vec![]))
            }
            ConstantInfo::Opaque {
                cv,
                value,
                is_unsafe,
                all,
            } => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all);
                (3, self.ctor(0, vec![c, v, a], vec![*is_unsafe as u8]))
            }
            ConstantInfo::Quot { cv, kind } => {
                let c = self.constant_val(cv)?;
                let k = match kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                };
                (4, self.ctor(0, vec![c], vec![k]))
            }
            ConstantInfo::Induct {
                cv,
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_impredicative,
                is_k,
                has_projections,
                has_eta,
                has_large_elim,
            } => {
                let c = self.constant_val(cv)?;
                let np = self.nat_small(*num_params);
                let ni = self.nat_small(*num_indices);
                let a = self.names(all);
                let cs = self.names(ctors);
                let nn = self.nat_small(*num_nested);
                (
                    5,
                    self.ctor(
                        0,
                        vec![c, np, ni, a, cs, nn],
                        vec![
                            *is_rec as u8,
                            *is_unsafe as u8,
                            *is_impredicative as u8,
                            *is_k as u8,
                            *has_projections as u8,
                            *has_eta as u8,
                            *has_large_elim as u8,
                        ],
                    ),
                )
            }
            ConstantInfo::Ctor {
                cv,
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            } => {
                let c = self.constant_val(cv)?;
                let i = self.name(*induct);
                let ci = self.nat_small(*cidx);
                let np = self.nat_small(*num_params);
                let nf = self.nat_small(*num_fields);
                (
                    6,
                    self.ctor(0, vec![c, i, ci, np, nf], vec![*is_unsafe as u8]),
                )
            }
            ConstantInfo::Rec {
                cv,
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            } => {
                let c = self.constant_val(cv)?;
                let a = self.names(all);
                let np = self.nat_small(*num_params);
                let ni = self.nat_small(*num_indices);
                let nmo = self.nat_small(*num_motives);
                let nmi = self.nat_small(*num_minors);
                let mut rs = Vec::new();
                for r in rules {
                    let rc = self.name(r.ctor);
                    let rn = self.nat_small(r.nfields);
                    let (rr, _) = self.expr(r.rhs)?;
                    rs.push(self.ctor(0, vec![rc, rn, rr], vec![]));
                }
                let rl = self.list(rs);
                (
                    7,
                    self.ctor(
                        0,
                        vec![c, a, np, ni, nmo, nmi, rl],
                        vec![*k as u8, *is_unsafe as u8],
                    ),
                )
            }
        };
        Ok(self.ctor(tag, vec![val], vec![]))
    }
}

/// An image plus encoded nodes, as one graph for the compactor.
pub struct HybridGraph<'a, T: Terms> {
    pub src: crate::writer::ImageGraph<'a>,
    pub enc: &'a Encoder<'a, T>,
}

impl<'a, T: Terms> HybridGraph<'a, T> {
    pub fn new(img: &'a Image, enc: &'a Encoder<'a, T>) -> Self {
        HybridGraph {
            src: crate::writer::ImageGraph { img },
            enc,
        }
    }
}

impl<T: Terms> ObjGraph for HybridGraph<'_, T> {
    type Id = Hid;
    fn node(&self, id: Hid) -> Result<Node<'_, Hid>> {
        let lift = |c: Child<Ptr>| match c {
            Child::Scalar(w) => Child::Scalar(w),
            Child::Obj(p) => Child::Obj(Hid::Src(p)),
        };
        match id {
            Hid::Src(p) => {
                let n = self.src.node(p)?;
                Ok(match n {
                    Node::Ctor {
                        tag,
                        fields,
                        scalars,
                    } => Node::Ctor {
                        tag,
                        fields: fields.into_iter().map(lift).collect(),
                        scalars,
                    },
                    Node::Array(cs) => Node::Array(cs.into_iter().map(lift).collect()),
                    Node::ScalarArray(e, d) => Node::ScalarArray(e, d),
                    Node::String(b, n) => Node::String(b, n),
                    Node::Mpz(s, l) => Node::Mpz(s, l),
                    Node::Thunk(c) => Node::Thunk(lift(c)),
                    Node::LazyThunk(c) => Node::LazyThunk(lift(c)),
                    Node::Task(c) => Node::Task(lift(c)),
                    Node::Ref(c) => Node::Ref(lift(c)),
                    Node::Promise(c) => Node::Promise(lift(c)),
                    Node::Closure { fun, arity, fixed } => Node::Closure {
                        fun,
                        arity,
                        fixed: fixed.into_iter().map(lift).collect(),
                    },
                })
            }
            Hid::Enc(i) => Ok(match &self.enc.nodes[i as usize] {
                EncNode::Ctor {
                    tag,
                    fields,
                    scalars,
                } => Node::Ctor {
                    tag: *tag,
                    fields: fields.clone(),
                    scalars,
                },
                EncNode::Array(cs) => Node::Array(cs.clone()),
                EncNode::String(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
                EncNode::Bytes(b) => Node::ScalarArray(1, b.as_slice()),
                EncNode::Mpz(neg, limbs) => Node::Mpz(*neg, limbs.clone()),
            }),
        }
    }
}

/// Typed round trip of a module chain: decode every part's constants into `slean-term`,
/// encode them back to Lean objects (recomputing every computed field) and re-compact the
/// chain with the rest of each `ModuleData` (imports, names, extension entries) taken from the
/// original objects. Returns the parts' bytes, which must equal the original files when the
/// decoding loses nothing and the encoding is Lean's.
pub fn roundtrip_constants(img: &Image) -> Result<Vec<Vec<u8>>> {
    use crate::decode::Decoder;
    use crate::module::ModuleData;
    use crate::term::TermsSink;
    use crate::writer::Compactor;

    let store = slean_term::Store::new();
    let mut b = store.builder();
    let mut parts = Vec::new();
    {
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(img, &mut sink);
        for part in img.parts() {
            let md = ModuleData::read(img, part.root())?;
            let mut cis = Vec::with_capacity(md.constants.len());
            for &c in &md.constants {
                cis.push(dec.constant(c)?);
            }
            parts.push((part.root(), cis));
        }
    }
    let first = img.parts().first().ok_or_else(|| corrupt("empty chain"))?;
    let h = first.header();
    let mut enc = Encoder::new(&b);
    // `.olean` format 4/5 use v4.37+'s `Expr` hashes; format 5 encodes bignums as scalar arrays.
    enc.expr_hash_v4_37 = h.version >= 4;
    enc.bignum_sarray = h.version >= 5;
    let mut roots = Vec::new();
    for (root, cis) in &parts {
        let md = ModuleData::read(img, *root)?;
        let mut items = Vec::with_capacity(cis.len());
        for ci in cis {
            items.push(enc.constant(ci)?);
        }
        // Each original constant's encoding, for the v4.37 prefix tree's values.
        let by_ptr: FxHashMap<Ptr, Child<Hid>> = md
            .constants
            .iter()
            .copied()
            .zip(items.iter().copied())
            .collect();
        let consts = enc.array(items);
        let o = img.obj(*root)?;
        let src = |i: usize| -> Result<Child<Hid>> {
            let p = o.field(i)?;
            Ok(if p.is_scalar() {
                Child::Scalar(p.0)
            } else {
                Child::Obj(Hid::Src(p))
            })
        };
        let mut fields = vec![src(0)?, src(1)?, consts, src(3)?, src(4)?];
        if let Some((trie, extra_trie)) = md.const_tries {
            // v4.37's `constTrie? : Option (ConstTrie ConstantInfo)` holds the same constant
            // objects as `constants`; `extraConstTrie?`'s values are `Unit`s.
            let mut memo = FxHashMap::default();
            fields.push(reencode_trie_option(
                img, &mut enc, trie, &by_ptr, &mut memo,
            )?);
            let _ = extra_trie;
            fields.push(src(6)?);
        }
        roots.push(enc.ctor(o.tag(), fields, o.scalars().to_vec()));
    }
    let mut c = Compactor::new(h.base_addr);
    // Hash-consed terms do not know which bignums were distinct heap objects; see
    // `writer::recompact_with`.
    c.share_mpz = true;
    let g = HybridGraph::new(img, &enc);
    let mut out = Vec::new();
    for root in roots {
        out.push(c.write_part(&g, root, &h.lean_version, &h.githash, h.flags, h.version)?);
    }
    Ok(out)
}

/// Debugging aid: the first difference between an original object graph and an encoded one,
/// walking both in parallel.
pub fn first_mismatch<T: Terms>(
    img: &Image,
    enc: &Encoder<'_, T>,
    src: Ptr,
    new: Child<Hid>,
) -> Option<String> {
    let g = HybridGraph::new(img, enc);
    let mut seen = rustc_hash::FxHashSet::default();
    let mut stack = vec![(Child::Obj(Hid::Src(src)), new, String::new())];
    while let Some((a, b, path)) = stack.pop() {
        let (a, b) = match (a, b) {
            (Child::Scalar(x), Child::Scalar(y)) => {
                if x != y {
                    return Some(format!("{path}: scalar {x:#x} vs {y:#x}"));
                }
                continue;
            }
            (Child::Obj(x), Child::Obj(y)) => (x, y),
            (x, y) => return Some(format!("{path}: {x:?} vs {y:?}")),
        };
        if !seen.insert((a, b)) {
            continue;
        }
        let (na, nb) = match (g.node(a), g.node(b)) {
            (Ok(x), Ok(y)) => (x, y),
            (x, y) => {
                return Some(format!(
                    "{path}: unreadable {:?} {:?}",
                    x.is_ok(),
                    y.is_ok()
                ));
            }
        };
        match (na, nb) {
            (
                Node::Ctor {
                    tag: t1,
                    fields: f1,
                    scalars: s1,
                },
                Node::Ctor {
                    tag: t2,
                    fields: f2,
                    scalars: s2,
                },
            ) => {
                if t1 != t2 || f1.len() != f2.len() || s1 != s2 {
                    return Some(format!(
                        "{path}: ctor tag {t1}/{} fields/scalars {s1:?} vs tag {t2}/{} fields/scalars {s2:?}",
                        f1.len(),
                        f2.len()
                    ));
                }
                for (i, (x, y)) in f1.into_iter().zip(f2).enumerate() {
                    stack.push((x, y, format!("{path}.{t1}:{i}")));
                }
            }
            (Node::Array(x), Node::Array(y)) => {
                if x.len() != y.len() {
                    return Some(format!("{path}: array len {} vs {}", x.len(), y.len()));
                }
                for (i, (p, q)) in x.into_iter().zip(y).enumerate() {
                    stack.push((p, q, format!("{path}[{i}]")));
                }
            }
            (Node::String(x, n1), Node::String(y, n2)) => {
                if x != y || n1 != n2 {
                    return Some(format!(
                        "{path}: string {:?} vs {:?}",
                        String::from_utf8_lossy(x),
                        String::from_utf8_lossy(y)
                    ));
                }
            }
            (Node::Mpz(s1, l1), Node::Mpz(s2, l2)) => {
                if s1 != s2 || l1 != l2 {
                    return Some(format!("{path}: mpz differs"));
                }
            }
            (_, _) => return Some(format!("{path}: different object kinds")),
        }
    }
    None
}

/// v4.37's `constTrie? : Option (ConstTrie ConstantInfo)` re-encoded with each node's value
/// replaced by its constant's encoding in `vals`, so that the tree shares the encoded constants
/// as the original shares the `constants` array's (lean4 src/Lean/ConstTrie.lean).
fn reencode_trie_option<T: Terms>(
    img: &Image,
    enc: &mut Encoder<'_, T>,
    p: Ptr,
    vals: &FxHashMap<Ptr, Child<Hid>>,
    memo: &mut FxHashMap<Ptr, Child<Hid>>,
) -> Result<Child<Hid>> {
    if p.is_scalar() {
        // `none`
        return Ok(Child::Scalar(p.0));
    }
    let o = img.obj(p)?;
    let t = reencode_trie(img, enc, o.field(0)?, vals, memo)?;
    Ok(enc.ctor(1, vec![t], o.scalars().to_vec()))
}

/// A `ConstTrie ConstantInfo` node (`leaf key val` is constructor 0, `inner key children` 1,
/// `node key val children` 2), re-encoded as [`reencode_trie_option`] says, each original node
/// once.
fn reencode_trie<T: Terms>(
    img: &Image,
    enc: &mut Encoder<'_, T>,
    p: Ptr,
    vals: &FxHashMap<Ptr, Child<Hid>>,
    memo: &mut FxHashMap<Ptr, Child<Hid>>,
) -> Result<Child<Hid>> {
    if let Some(&c) = memo.get(&p) {
        return Ok(c);
    }
    let o = img.obj(p)?;
    let src = |q: Ptr| {
        if q.is_scalar() {
            Child::Scalar(q.0)
        } else {
            Child::Obj(Hid::Src(q))
        }
    };
    let (val, children) = match o.tag() {
        0 => (Some(o.field(1)?), None),
        1 => (None, Some(o.field(1)?)),
        2 => (Some(o.field(1)?), Some(o.field(2)?)),
        t => return Err(corrupt(format!("ConstTrie constructor {t} at {p:?}"))),
    };
    let mut fields = vec![src(o.field(0)?)];
    if let Some(v) = val {
        fields.push(vals.get(&v).copied().unwrap_or_else(|| src(v)));
    }
    if let Some(children) = children {
        let mut kids = Vec::new();
        for c in img.array(children)? {
            kids.push(reencode_trie(img, enc, c, vals, memo)?);
        }
        fields.push(enc.array(kids));
    }
    let r = enc.ctor(o.tag(), fields, o.scalars().to_vec());
    memo.insert(p, r);
    Ok(r)
}
