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
use slean_term::hash::{lean_mix_hash as mix_hash, lean_string_hash, lean_uint32_mix_hash};

/// `mixHash32` of two `Expr.Data` words' (or other 64-bit values') low 32 bits (v4.37).
fn mix32(h: u64, k: u64) -> u32 {
    lean_uint32_mix_hash(h as u32, k as u32)
}
use slean_term::{
    DataValue, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameView,
    NatId, NatValue, Preresolved, SourceInfo, StrId, Substring, SyntaxId, SyntaxNode, Terms,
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

/// Where the objects of terms and constants go, and where those of the terms they refer to are. How each is
/// laid out is said once, in the methods given here ([`Objects::expr_object`], ...): [`Encoder`] keeps
/// nodes for the compactor, slean-pack's mapped library writes bytes at addresses it knows.
pub trait Objects {
    /// An object, or a boxed scalar.
    type Obj: Copy;

    /// The scalar whose word is `w` (`n << 1 | 1`).
    fn boxed(&self, w: u64) -> Self::Obj;
    /// A constructor's object; `scalars` padded with zeros to a multiple of 8 bytes.
    fn ctor(&mut self, tag: u8, fields: &[Self::Obj], scalars: &[u8]) -> Result<Self::Obj>;
    fn array(&mut self, items: &[Self::Obj]) -> Result<Self::Obj>;
    fn mpz(&mut self, neg: bool, limbs: &[u64]) -> Result<Self::Obj>;

    /// The string `s`.
    fn str_id(&mut self, s: StrId) -> Result<Self::Obj>;
    fn name(&mut self, n: NameId) -> Result<Self::Obj>;
    /// `Name.hash` of `n`.
    fn name_hash(&self, n: NameId) -> Result<u64>;
    /// A level and its `data`.
    fn level(&mut self, l: LevelId) -> Result<(Self::Obj, u64)>;
    /// A list of levels, and what the `data` of a constant with them takes from them.
    fn levels(&mut self, ls: LevelsId) -> Result<(Self::Obj, LevelsData)>;
    /// An expression and its `data`.
    fn expr(&mut self, e: ExprId) -> Result<(Self::Obj, u64)>;
    fn mdata(&mut self, m: MDataId) -> Result<Self::Obj>;
    fn syntax(&mut self, s: SyntaxId) -> Result<Self::Obj>;
    /// The 64-bit digits of the big natural `n`, the lowest first.
    fn digits(&self, n: NatId) -> Result<Vec<u64>>;
    /// `String.hash` of the string `s`.
    fn str_hash(&self, s: StrId) -> Result<u64>;
    /// Whether `Expr.data`'s hashes are v4.37's (its `mixHash32` combinations, written in `.olean`
    /// format 4) and not earlier releases'.
    fn expr_hash_v4_37(&self) -> bool {
        false
    }

    /// A `Nat`: boxed below 2^63, else a bignum.
    fn nat_small(&mut self, n: u64) -> Result<Self::Obj> {
        if n < 1 << 63 {
            Ok(self.boxed(n << 1 | 1))
        } else {
            self.mpz(false, &[n])
        }
    }

    /// The big natural `n` (at least 2^64).
    fn nat_big(&mut self, n: NatId) -> Result<Self::Obj> {
        let limbs = self.digits(n)?;
        self.mpz(false, &limbs)
    }

    fn nat_value(&mut self, n: NatValue) -> Result<Self::Obj> {
        match n {
            NatValue::Small(v) => self.nat_small(v),
            NatValue::Big(id) => self.nat_big(id),
        }
    }

    /// An `Int` (`lean_int64_to_int` / `lean_big_*`): boxed when it fits in 32 bits.
    fn int(&mut self, neg: bool, mag: NatValue) -> Result<Self::Obj> {
        if let NatValue::Small(m) = mag {
            let v = if neg { -(m as i128) } else { m as i128 };
            if v >= i32::MIN as i128 && v <= i32::MAX as i128 {
                let x = (v as i32) as i64 as u64;
                return Ok(self.boxed(x.wrapping_shl(1) | 1));
            }
        }
        let limbs: Vec<u64> = match mag {
            NatValue::Small(m) => vec![m],
            NatValue::Big(id) => self.digits(id)?,
        };
        self.mpz(neg, &limbs)
    }

    fn list(&mut self, items: &[Self::Obj]) -> Result<Self::Obj> {
        let mut l = self.boxed(1);
        for &x in items.iter().rev() {
            l = self.ctor(1, &[x, l], &[])?;
        }
        Ok(l)
    }

    fn names(&mut self, ns: &[NameId]) -> Result<Self::Obj> {
        let items: Vec<_> = ns.iter().map(|n| self.name(*n)).collect::<Result<_>>()?;
        self.list(&items)
    }

    /// The object of a name with the view `v` and the hash `h`.
    fn name_object(&mut self, v: NameView, h: u64) -> Result<Self::Obj> {
        match v {
            NameView::Anonymous => Ok(self.boxed(1)),
            NameView::Str(p, s) => {
                let fields = [self.name(p)?, self.str_id(s)?];
                self.ctor(1, &fields, &h.to_le_bytes())
            }
            NameView::Num(p, v) => {
                let fields = [self.name(p)?, self.nat_small(v)?];
                self.ctor(2, &fields, &h.to_le_bytes())
            }
        }
    }

    /// The object of a level with the view `v`, and its `data`.
    fn level_object(&mut self, v: LevelView) -> Result<(Self::Obj, u64)> {
        Ok(match v {
            LevelView::Zero => {
                // A nullary constructor stays a boxed scalar; its computed field is computed on
                // access (`Level.data .zero`).
                (self.boxed(1), level_mk_data(2221, 0, false, false)?)
            }
            LevelView::Succ(u) => {
                let (cu, du) = self.level(u)?;
                let d = level_mk_data(
                    mix_hash(2243, d_hash(du)),
                    l_depth(du) + 1,
                    d_flag(du, 32),
                    d_flag(du, 33),
                )?;
                (self.ctor(1, &[cu], &d.to_le_bytes())?, d)
            }
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                let is_max = matches!(v, LevelView::Max(..));
                let (cu, du) = self.level(a)?;
                let (cv, dv) = self.level(b)?;
                let seed = if is_max { 2251 } else { 2267 };
                let d = level_mk_data(
                    mix_hash(seed, mix_hash(d_hash(du), d_hash(dv))),
                    l_depth(du).max(l_depth(dv)) + 1,
                    d_flag(du, 32) || d_flag(dv, 32),
                    d_flag(du, 33) || d_flag(dv, 33),
                )?;
                let tag = if is_max { 2 } else { 3 };
                (self.ctor(tag, &[cu, cv], &d.to_le_bytes())?, d)
            }
            LevelView::Param(n) => {
                let cn = self.name(n)?;
                let d = level_mk_data(mix_hash(2239, self.name_hash(n)?), 0, false, true)?;
                (self.ctor(4, &[cn], &d.to_le_bytes())?, d)
            }
            LevelView::MVar(n) => {
                let cn = self.name(n)?;
                // `hash (mvarId : LMVarId)` is the derived `mixHash 0 (hash name)`.
                let h = mix_hash(2237, mix_hash(0, self.name_hash(n)?));
                let d = level_mk_data(h, 0, true, false)?;
                (self.ctor(5, &[cn], &d.to_le_bytes())?, d)
            }
        })
    }

    /// The object of the list of the levels `ls`, and its [`LevelsData`].
    fn levels_object(&mut self, ls: &[LevelId]) -> Result<(Self::Obj, LevelsData)> {
        let mut items = Vec::with_capacity(ls.len());
        let mut d = LevelsData {
            hash: 7,
            mvar: false,
            param: false,
        };
        for &l in ls {
            let (cl, dl) = self.level(l)?;
            items.push(cl);
            d.hash = mix_hash(d.hash, d_hash(dl));
            d.mvar |= d_flag(dl, 32);
            d.param |= d_flag(dl, 33);
        }
        Ok((self.list(&items)?, d))
    }

    /// The object of an expression with the view `v`, and its `data`.
    fn expr_object(&mut self, v: ExprView) -> Result<(Self::Obj, u64)> {
        let v4_37 = self.expr_hash_v4_37();
        let with_byte = |d: u64, b: u8| {
            let mut v = [0u8; 9];
            v[..8].copy_from_slice(&d.to_le_bytes());
            v[8] = b;
            v
        };
        Ok(match v {
            ExprView::BVar(i) => {
                let ci = self.nat_small(i as u64)?;
                let d = expr_mk_data(
                    mix_hash(7, i as u64),
                    i as u64 + 1,
                    0,
                    false,
                    false,
                    false,
                    false,
                )?;
                (self.ctor(0, &[ci], &d.to_le_bytes())?, d)
            }
            ExprView::FVar(f) => {
                let n = NameId(f.0);
                let cn = self.name(n)?;
                let h = mix_hash(13, mix_hash(0, self.name_hash(n)?));
                let d = expr_mk_data(h, 0, 0, true, false, false, false)?;
                (self.ctor(1, &[cn], &d.to_le_bytes())?, d)
            }
            ExprView::MVar(n) => {
                let cn = self.name(n)?;
                let h = mix_hash(17, mix_hash(0, self.name_hash(n)?));
                let d = expr_mk_data(h, 0, 0, false, true, false, false)?;
                (self.ctor(2, &[cn], &d.to_le_bytes())?, d)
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
                (self.ctor(3, &[cl], &d.to_le_bytes())?, d)
            }
            ExprView::Const(n, ls) => {
                let cn = self.name(n)?;
                let (cls, l) = self.levels(ls)?;
                let h = mix_hash(5, mix_hash(self.name_hash(n)?, l.hash));
                let d = expr_mk_data(h, 0, 0, false, false, l.mvar, l.param)?;
                (self.ctor(4, &[cn, cls], &d.to_le_bytes())?, d)
            }
            ExprView::App(f, a) => {
                let ((cf, df), (ca, da)) = (self.expr(f)?, self.expr(a)?);
                let d = expr_mk_app_data_with(df, da, v4_37);
                (self.ctor(5, &[cf, ca], &d.to_le_bytes())?, d)
            }
            ExprView::Lam(n, t, b, bi) | ExprView::Pi(n, t, b, bi) => {
                let lam = matches!(v, ExprView::Lam(..));
                let cn = self.name(n)?;
                let ((ct, dt), (cb, db)) = (self.expr(t)?, self.expr(b)?);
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
                (self.ctor(tag, &[cn, ct, cb], &with_byte(d, bi as u8))?, d)
            }
            ExprView::Let(n, t, val, b, nd) => {
                let cn = self.name(n)?;
                let ((ct, dt), (cv, dv), (cb, db)) =
                    (self.expr(t)?, self.expr(val)?, self.expr(b)?);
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
                (self.ctor(8, &[cn, ct, cv, cb], &with_byte(d, nd as u8))?, d)
            }
            ExprView::NatSmall(_) | ExprView::NatBig(_) => {
                let (cn, h) = match v {
                    ExprView::NatSmall(x) => (self.nat_small(x)?, x),
                    ExprView::NatBig(id) => {
                        let digits = self.digits(id)?;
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
                        (self.nat_big(id)?, h)
                    }
                    _ => unreachable!(),
                };
                let lit = self.ctor(0, &[cn], &[])?;
                let d = expr_mk_data(mix_hash(3, h), 0, 0, false, false, false, false)?;
                (self.ctor(9, &[lit], &d.to_le_bytes())?, d)
            }
            ExprView::Str(s) => {
                let h = self.str_hash(s)?;
                let cs = self.str_id(s)?;
                let lit = self.ctor(1, &[cs], &[])?;
                let d = expr_mk_data(mix_hash(3, h), 0, 0, false, false, false, false)?;
                (self.ctor(9, &[lit], &d.to_le_bytes())?, d)
            }
            ExprView::MData(m, b) => {
                let cm = self.mdata(m)?;
                let (cb, db) = self.expr(b)?;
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
                (self.ctor(10, &[cm, cb], &d.to_le_bytes())?, d)
            }
            ExprView::Proj(s, i, b) => {
                let cs = self.name(s)?;
                let ci = self.nat_small(i as u64)?;
                let (cb, db) = self.expr(b)?;
                let dep = d_depth(db) + 1;
                let h = if v4_37 {
                    // `mixHash32 (mixHash 23 <| mixHash (hash s) (hash i)).toUInt32 e.data.hash`
                    mix32(mix_hash(23, mix_hash(self.name_hash(s)?, i as u64)), db) as u64
                } else {
                    mix_hash(
                        dep as u64,
                        mix_hash(self.name_hash(s)?, mix_hash(i as u64, d_hash(db))),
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
                (self.ctor(11, &[cs, ci, cb], &d.to_le_bytes())?, d)
            }
        })
    }

    /// The object of the metadata map `m`: `KVMap`'s list of entries.
    fn mdata_object(&mut self, m: &KVMap) -> Result<Self::Obj> {
        let mut items = Vec::with_capacity(m.0.len());
        for (k, v) in &m.0 {
            let ck = self.name(*k)?;
            let cv = match v {
                DataValue::String(s) => {
                    let cs = self.str_id(*s)?;
                    self.ctor(0, &[cs], &[])
                }
                DataValue::Bool(b) => self.ctor(1, &[], &[*b as u8]),
                DataValue::Name(n) => {
                    let cn = self.name(*n)?;
                    self.ctor(2, &[cn], &[])
                }
                DataValue::Nat(n) => {
                    let cn = self.nat_value(*n)?;
                    self.ctor(3, &[cn], &[])
                }
                DataValue::Int { neg, mag } => {
                    let ci = self.int(*neg, *mag)?;
                    self.ctor(4, &[ci], &[])
                }
                DataValue::Syntax(s) => {
                    let cs = self.syntax(*s)?;
                    self.ctor(5, &[cs], &[])
                }
            }?;
            items.push(self.ctor(0, &[ck, cv], &[])?);
        }
        self.list(&items)
    }

    fn substring(&mut self, s: Substring) -> Result<Self::Obj> {
        let fields = [
            self.str_id(s.str)?,
            self.nat_small(s.start)?,
            self.nat_small(s.stop)?,
        ];
        self.ctor(0, &fields, &[])
    }

    fn source_info(&mut self, i: SourceInfo) -> Result<Self::Obj> {
        match i {
            SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                let l = self.substring(leading)?;
                let p = self.nat_small(pos)?;
                let t = self.substring(trailing)?;
                let e = self.nat_small(end_pos)?;
                self.ctor(0, &[l, p, t, e], &[])
            }
            SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            } => {
                let p = self.nat_small(pos)?;
                let e = self.nat_small(end_pos)?;
                self.ctor(1, &[p, e], &[canonical as u8])
            }
            SourceInfo::None => Ok(self.boxed(2 << 1 | 1)),
        }
    }

    /// The object of the syntax tree `s`.
    fn syntax_object(&mut self, s: &SyntaxNode) -> Result<Self::Obj> {
        match s {
            SyntaxNode::Missing => Ok(self.boxed(1)),
            SyntaxNode::Node { info, kind, args } => {
                let ci = self.source_info(*info)?;
                let ck = self.name(*kind)?;
                let mut items = Vec::with_capacity(args.len());
                for a in args {
                    items.push(self.syntax(*a)?);
                }
                let ca = self.array(&items)?;
                self.ctor(1, &[ci, ck, ca], &[])
            }
            SyntaxNode::Atom { info, val } => {
                let ci = self.source_info(*info)?;
                let cv = self.str_id(*val)?;
                self.ctor(2, &[ci, cv], &[])
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let ci = self.source_info(*info)?;
                let cr = self.substring(*raw_val)?;
                let cv = self.name(*val)?;
                let mut items = Vec::with_capacity(preresolved.len());
                for p in preresolved {
                    items.push(match p {
                        Preresolved::Namespace(n) => {
                            let cn = self.name(*n)?;
                            self.ctor(0, &[cn], &[])?
                        }
                        Preresolved::Decl(n, fields) => {
                            let cn = self.name(*n)?;
                            let fs: Vec<_> = fields
                                .iter()
                                .map(|f| self.str_id(*f))
                                .collect::<Result<_>>()?;
                            let cf = self.list(&fs)?;
                            self.ctor(1, &[cn, cf], &[])?
                        }
                    });
                }
                let cp = self.list(&items)?;
                self.ctor(3, &[ci, cr, cv, cp], &[])
            }
        }
    }

    fn constant_val(
        &mut self,
        cv: &crate::decode::ConstantVal<NameId, ExprId>,
    ) -> Result<Self::Obj> {
        let n = self.name(cv.name)?;
        let lps = self.names(&cv.level_params)?;
        let (t, _) = self.expr(cv.ty)?;
        self.ctor(0, &[n, lps, t], &[])
    }

    /// A `ConstantInfo`.
    fn constant(&mut self, ci: &ConstantInfo<NameId, ExprId>) -> Result<Self::Obj> {
        let (tag, val) = match ci {
            ConstantInfo::Axiom { cv, is_unsafe } => {
                let c = self.constant_val(cv)?;
                (0, self.ctor(0, &[c], &[*is_unsafe as u8])?)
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
                    ReducibilityHints::Opaque => self.boxed(1),
                    ReducibilityHints::Abbrev => self.boxed(3),
                    ReducibilityHints::Regular(x) => self.ctor(2, &[], &x.to_le_bytes())?,
                };
                let a = self.names(all)?;
                let s = match safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                };
                (1, self.ctor(0, &[c, v, h, a], &[s])?)
            }
            ConstantInfo::Thm { cv, value, all } => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (2, self.ctor(0, &[c, v, a], &[])?)
            }
            ConstantInfo::Opaque {
                cv,
                value,
                is_unsafe,
                all,
            } => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (3, self.ctor(0, &[c, v, a], &[*is_unsafe as u8])?)
            }
            ConstantInfo::Quot { cv, kind } => {
                let c = self.constant_val(cv)?;
                let k = match kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                };
                (4, self.ctor(0, &[c], &[k])?)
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
                is_reflexive,
            } => {
                let c = self.constant_val(cv)?;
                let np = self.nat_small(*num_params)?;
                let ni = self.nat_small(*num_indices)?;
                let a = self.names(all)?;
                let cs = self.names(ctors)?;
                let nn = self.nat_small(*num_nested)?;
                let flags = [*is_rec as u8, *is_unsafe as u8, *is_reflexive as u8];
                (5, self.ctor(0, &[c, np, ni, a, cs, nn], &flags)?)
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
                let i = self.name(*induct)?;
                let ci = self.nat_small(*cidx)?;
                let np = self.nat_small(*num_params)?;
                let nf = self.nat_small(*num_fields)?;
                (6, self.ctor(0, &[c, i, ci, np, nf], &[*is_unsafe as u8])?)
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
                let a = self.names(all)?;
                let np = self.nat_small(*num_params)?;
                let ni = self.nat_small(*num_indices)?;
                let nmo = self.nat_small(*num_motives)?;
                let nmi = self.nat_small(*num_minors)?;
                let mut rs = Vec::with_capacity(rules.len());
                for r in rules {
                    let rc = self.name(r.ctor)?;
                    let rn = self.nat_small(r.nfields)?;
                    let (rr, _) = self.expr(r.rhs)?;
                    rs.push(self.ctor(0, &[rc, rn, rr], &[])?);
                }
                let rl = self.list(&rs)?;
                let flags = [*k as u8, *is_unsafe as u8];
                (7, self.ctor(0, &[c, a, np, ni, nmo, nmi, rl], &flags)?)
            }
        };
        self.ctor(tag, &[val], &[])
    }
}

/// What the `data` of a constant takes from its levels: the hash of the list (`mixHash` from 7 on), and
/// whether one has a metavariable, or a parameter.
#[derive(Clone, Copy, Debug)]
pub struct LevelsData {
    pub hash: u64,
    pub mvar: bool,
    pub param: bool,
}

pub struct Encoder<'t, T: Terms> {
    pub t: &'t T,
    pub nodes: Vec<EncNode>,
    names: FxHashMap<NameId, Child<Hid>>,
    strs: FxHashMap<StrId, Child<Hid>>,
    levels: FxHashMap<LevelId, (Child<Hid>, u64)>,
    exprs: FxHashMap<ExprId, (Child<Hid>, u64)>,
    mdatas: FxHashMap<MDataId, Child<Hid>>,
    syntaxes: FxHashMap<SyntaxId, Child<Hid>>,
    /// [`Objects::expr_hash_v4_37`].
    pub expr_hash_v4_37: bool,
}

impl<'t, T: Terms> Encoder<'t, T> {
    pub fn new(t: &'t T) -> Self {
        Encoder {
            t,
            nodes: Vec::new(),
            names: FxHashMap::default(),
            strs: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            mdatas: FxHashMap::default(),
            syntaxes: FxHashMap::default(),
            expr_hash_v4_37: false,
        }
    }

    fn push(&mut self, n: EncNode) -> Child<Hid> {
        self.nodes.push(n);
        Child::Obj(Hid::Enc(self.nodes.len() as u32 - 1))
    }
}

/// Each term's objects once, made when it is first asked for.
impl<T: Terms> Objects for Encoder<'_, T> {
    type Obj = Child<Hid>;

    fn boxed(&self, w: u64) -> Child<Hid> {
        Child::Scalar(w)
    }

    fn ctor(&mut self, tag: u8, fields: &[Child<Hid>], scalars: &[u8]) -> Result<Child<Hid>> {
        Ok(self.push(EncNode::Ctor {
            tag,
            fields: fields.to_vec(),
            scalars: pad(scalars.to_vec()),
        }))
    }

    fn array(&mut self, items: &[Child<Hid>]) -> Result<Child<Hid>> {
        Ok(self.push(EncNode::Array(items.to_vec())))
    }

    fn mpz(&mut self, neg: bool, limbs: &[u64]) -> Result<Child<Hid>> {
        Ok(self.push(EncNode::Mpz(neg, limbs.to_vec())))
    }

    fn str_id(&mut self, s: StrId) -> Result<Child<Hid>> {
        if let Some(&c) = self.strs.get(&s) {
            return Ok(c);
        }
        let c = self.push(EncNode::String(self.t.str(s).into()));
        self.strs.insert(s, c);
        Ok(c)
    }

    fn name(&mut self, n: NameId) -> Result<Child<Hid>> {
        if let Some(&c) = self.names.get(&n) {
            return Ok(c);
        }
        let c = self.name_object(self.t.name_view(n), self.t.name_hash(n))?;
        self.names.insert(n, c);
        Ok(c)
    }

    fn name_hash(&self, n: NameId) -> Result<u64> {
        Ok(self.t.name_hash(n))
    }

    fn level(&mut self, l: LevelId) -> Result<(Child<Hid>, u64)> {
        if let Some(&c) = self.levels.get(&l) {
            return Ok(c);
        }
        let r = self.level_object(self.t.level_view(l))?;
        self.levels.insert(l, r);
        Ok(r)
    }

    fn levels(&mut self, ls: LevelsId) -> Result<(Child<Hid>, LevelsData)> {
        self.levels_object(self.t.levels(ls))
    }

    /// (Iterative: terms can be very deep.)
    fn expr(&mut self, e: ExprId) -> Result<(Child<Hid>, u64)> {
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
            let r = self.expr_object(v)?;
            self.exprs.insert(x, r);
        }
        Ok(self.exprs[&e])
    }

    fn mdata(&mut self, m: MDataId) -> Result<Child<Hid>> {
        if let Some(&c) = self.mdatas.get(&m) {
            return Ok(c);
        }
        let c = self.mdata_object(self.t.mdata(m))?;
        self.mdatas.insert(m, c);
        Ok(c)
    }

    fn syntax(&mut self, s: SyntaxId) -> Result<Child<Hid>> {
        if let Some(&c) = self.syntaxes.get(&s) {
            return Ok(c);
        }
        let c = self.syntax_object(self.t.syntax(s))?;
        self.syntaxes.insert(s, c);
        Ok(c)
    }

    fn digits(&self, n: NatId) -> Result<Vec<u64>> {
        Ok(self.t.nat(n).iter_u64_digits().collect())
    }

    fn str_hash(&self, s: StrId) -> Result<u64> {
        Ok(lean_string_hash(self.t.str(s)))
    }

    fn expr_hash_v4_37(&self) -> bool {
        self.expr_hash_v4_37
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
    // `.olean` format 4 is v4.37's, with its `Expr` hashes.
    enc.expr_hash_v4_37 = h.version == 4;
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
        let consts = enc.array(&items)?;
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
        roots.push(enc.ctor(o.tag(), &fields, o.scalars())?);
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
    enc.ctor(1, &[t], o.scalars())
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
        fields.push(enc.array(&kids)?);
    }
    let r = enc.ctor(o.tag(), &fields, o.scalars())?;
    memo.insert(p, r);
    Ok(r)
}
