//! Encoding `slean-term` values as Lean objects, for writing .olean files: names, levels,
//! expressions (with their computed `data` fields), metadata, syntax and declarations, laid
//! out exactly as Lean v4.36.0 lays them out (see [`crate::decode`] for the layouts).

use crate::decode::ConstantInfo;
use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr};
use crate::writer::{Child, Node, ObjGraph};
use slean_base::hash::table::FxHashMap;
use slean_base::names::{self, Part};
use slean_base::term_data::{self, Levels};
use slean_term::decl::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal, QuotVal,
    RecursorVal, ReducibilityHints, TheoremVal,
};
use slean_term::hash::lean_string_hash;
use slean_term::{
    DataValue, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameNumber,
    NameView, NatId, NatValue, Preresolved, SourceInfo, StrId, Substring, SyntaxId, SyntaxNode,
    Terms,
};

/// Terms by their ids, as [`Encoder`] reads them: a store's, or a pack's rows (slean-pack's `TermTables`), each checked as it's read.
pub trait TermRows {
    fn read_str(&self, s: StrId) -> Result<&str>;
    fn read_name(&self, n: NameId) -> Result<NameView>;
    fn read_level(&self, l: LevelId) -> Result<LevelView>;
    fn read_levels(&self, ls: LevelsId) -> Result<Vec<LevelId>>;
    /// The big natural `n` in 64-bit limbs, the lowest first, the last one not zero.
    fn read_nat(&self, n: NatId) -> Result<Vec<u64>>;
    fn read_mdata(&self, m: MDataId) -> Result<KVMap>;
    fn read_syntax(&self, s: SyntaxId) -> Result<SyntaxNode>;
    fn read_expr(&self, e: ExprId) -> Result<ExprView>;
}

impl<T: Terms> TermRows for T {
    fn read_str(&self, s: StrId) -> Result<&str> {
        Ok(self.str(s))
    }
    fn read_name(&self, n: NameId) -> Result<NameView> {
        Ok(self.name_view(n))
    }
    fn read_level(&self, l: LevelId) -> Result<LevelView> {
        Ok(self.level_view(l))
    }
    fn read_levels(&self, ls: LevelsId) -> Result<Vec<LevelId>> {
        Ok(self.levels(ls).to_vec())
    }
    fn read_nat(&self, n: NatId) -> Result<Vec<u64>> {
        Ok(self.nat(n).limbs().to_vec())
    }
    fn read_mdata(&self, m: MDataId) -> Result<KVMap> {
        Ok(self.mdata(m).clone())
    }
    fn read_syntax(&self, s: SyntaxId) -> Result<SyntaxNode> {
        Ok(self.syntax(s).clone())
    }
    fn read_expr(&self, e: ExprId) -> Result<ExprView> {
        Ok(self.expr_view(e))
    }
}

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

/// Scalar area bytes: `bytes` padded with zeros so that the object size is a multiple of 8.
fn pad(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    bytes
}

pub struct Encoder<'t, T: TermRows> {
    pub t: &'t T,
    pub nodes: Vec<EncNode>,
    /// Each name with Lean's `Name.hash` of it.
    names: FxHashMap<NameId, (Child<Hid>, u64)>,
    strs: FxHashMap<StrId, Child<Hid>>,
    levels: FxHashMap<LevelId, (Child<Hid>, u64)>,
    exprs: FxHashMap<ExprId, (Child<Hid>, u64)>,
    mdatas: FxHashMap<MDataId, Child<Hid>>,
    syntaxes: FxHashMap<SyntaxId, Child<Hid>>,
}

impl<'t, T: TermRows> Encoder<'t, T> {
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

    /// The number with these `digits`, `below_zero` or not.
    #[cfg(test)]
    pub fn big(&mut self, below_zero: bool, digits: Vec<u64>) -> Child<Hid> {
        self.push(EncNode::Mpz(below_zero, digits))
    }

    pub fn str_id(&mut self, s: StrId) -> Result<Child<Hid>> {
        if let Some(&c) = self.strs.get(&s) {
            return Ok(c);
        }
        let c = self.string(self.t.read_str(s)?);
        self.strs.insert(s, c);
        Ok(c)
    }

    /// A `Nat`: boxed below 2^63, else a bignum.
    pub fn nat_small(&mut self, n: u64) -> Child<Hid> {
        if n < 1 << 63 {
            Child::Scalar(n << 1 | 1)
        } else {
            self.push(EncNode::Mpz(false, vec![n]))
        }
    }

    pub fn nat_value(&mut self, n: NatValue) -> Result<Child<Hid>> {
        Ok(match n {
            NatValue::Small(v) => self.nat_small(v),
            NatValue::Big(id) => {
                let limbs = self.t.read_nat(id)?;
                self.push(EncNode::Mpz(false, limbs))
            }
        })
    }

    /// An `Int` (`lean_int64_to_int` / `lean_big_*`): boxed when it fits in 32 bits.
    pub fn int(&mut self, neg: bool, mag: NatValue) -> Result<Child<Hid>> {
        if let NatValue::Small(m) = mag {
            let v = if neg { -(m as i128) } else { m as i128 };
            if v >= i32::MIN as i128 && v <= i32::MAX as i128 {
                // (`lean_box((unsigned)((int)n))`: of one below 0 the box has 32 bits, not 64)
                let x = u64::from(v as i32 as u32);
                return Ok(Child::Scalar(x << 1 | 1));
            }
        }
        let limbs: Vec<u64> = match mag {
            NatValue::Small(m) => vec![m],
            NatValue::Big(id) => self.t.read_nat(id)?,
        };
        Ok(self.push(EncNode::Mpz(neg, limbs)))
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

    pub fn name(&mut self, n: NameId) -> Result<Child<Hid>> {
        Ok(self.hashed_name(n)?.0)
    }

    /// A name and its `Name.hash`. (Its parts one after the other, and not by recursion: it has any number of them.)
    fn hashed_name(&mut self, n: NameId) -> Result<(Child<Hid>, u64)> {
        // What the name has after a part that's encoded, the last part first.
        let (mut rest, mut at) = (Vec::new(), n);
        let mut so_far = loop {
            if let Some(&known) = self.names.get(&at) {
                break known;
            }
            let view = self.t.read_name(at)?;
            let (NameView::Str(prefix, _) | NameView::Num(prefix, _)) = view else {
                break (Child::Scalar(1), names::ANONYMOUS_HASH);
            };
            rest.push((at, view));
            at = prefix;
        };
        for (id, view) in rest.into_iter().rev() {
            let (tag, last, part) = match view {
                NameView::Anonymous => continue,
                NameView::Str(_, s) => (1, self.str_id(s)?, Part::Str(self.t.read_str(s)?)),
                NameView::Num(_, NameNumber::Small(v)) => (2, self.nat_small(v), Part::Num(v)),
                NameView::Num(_, v @ NameNumber::Big(digits)) => {
                    let digits = self.t.read_str(digits)?;
                    let limbs = EncNode::Mpz(false, v.limbs(|_| digits));
                    (2, self.push(limbs), Part::Big(digits))
                }
            };
            let h = names::hash(so_far.1, part);
            let fields = vec![so_far.0, last];
            so_far = (self.ctor(tag, fields, h.to_le_bytes().to_vec()), h);
            self.names.insert(id, so_far);
        }
        Ok(so_far)
    }

    pub fn names(&mut self, ns: &[NameId]) -> Result<Child<Hid>> {
        let items = ns.iter().map(|n| self.name(*n)).collect::<Result<_>>()?;
        Ok(self.list(items))
    }

    /// A level and its `data`.
    pub fn level(&mut self, l: LevelId) -> Result<(Child<Hid>, u64)> {
        if let Some(&c) = self.levels.get(&l) {
            return Ok(c);
        }
        let view = self.t.read_level(l)?;
        let (tag, fields, d) = match view {
            // A nullary constructor stays a boxed scalar; its computed field is computed on
            // access (`Level.data .zero`).
            LevelView::Zero => {
                let r = (Child::Scalar(1), term_data::LEVEL_ZERO);
                self.levels.insert(l, r);
                return Ok(r);
            }
            LevelView::Succ(u) => {
                let (cu, du) = self.level(u)?;
                (1, vec![cu], term_data::level_succ(du)?)
            }
            LevelView::Max(u, v) => {
                let ((cu, du), (cv, dv)) = (self.level(u)?, self.level(v)?);
                (2, vec![cu, cv], term_data::level_max(du, dv)?)
            }
            LevelView::IMax(u, v) => {
                let ((cu, du), (cv, dv)) = (self.level(u)?, self.level(v)?);
                (3, vec![cu, cv], term_data::level_imax(du, dv)?)
            }
            LevelView::Param(n) => {
                let (n, h) = self.hashed_name(n)?;
                (4, vec![n], term_data::level_param(h))
            }
            LevelView::MVar(n) => {
                let (n, h) = self.hashed_name(n)?;
                (5, vec![n], term_data::level_mvar(h))
            }
        };
        let r = (self.ctor(tag, fields, d.to_le_bytes().to_vec()), d);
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
            let v = self.t.read_expr(x)?;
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
        let kid = |s: &Self, k: ExprId| s.exprs[&k];
        // (the constructor's tag and fields, its data, and its scalar byte)
        let (tag, fields, d, byte) = match v {
            ExprView::BVar(i) => {
                let i = u64::from(i);
                let d = term_data::expr_bvar(i)?;
                (0, vec![self.nat_small(i)], d, None)
            }
            ExprView::FVar(f) => {
                let (n, h) = self.hashed_name(NameId(f.0))?;
                (1, vec![n], term_data::expr_fvar(h), None)
            }
            ExprView::MVar(n) => {
                let (n, h) = self.hashed_name(n)?;
                (2, vec![n], term_data::expr_mvar(h), None)
            }
            ExprView::Sort(l) => {
                let (cl, dl) = self.level(l)?;
                (3, vec![cl], term_data::expr_sort(dl), None)
            }
            ExprView::Const(n, ls) => {
                let (cn, h) = self.hashed_name(n)?;
                let (mut items, mut data) = (Vec::new(), Levels::NONE);
                for l in self.t.read_levels(ls)? {
                    let (cl, dl) = self.level(l)?;
                    items.push(cl);
                    data = data.and(dl);
                }
                let d = term_data::expr_const(h, data);
                (4, vec![cn, self.list(items)], d, None)
            }
            ExprView::App(f, a) => {
                let ((cf, df), (ca, da)) = (kid(self, f), kid(self, a));
                (5, vec![cf, ca], term_data::expr_app(df, da), None)
            }
            ExprView::Lam(n, t, b, bi) => {
                let cn = self.name(n)?;
                let ((ct, dt), (cb, db)) = (kid(self, t), kid(self, b));
                let d = term_data::expr_lam(dt, db);
                (6, vec![cn, ct, cb], d, Some(bi as u8))
            }
            ExprView::Pi(n, t, b, bi) => {
                let cn = self.name(n)?;
                let ((ct, dt), (cb, db)) = (kid(self, t), kid(self, b));
                let d = term_data::expr_forall(dt, db);
                (7, vec![cn, ct, cb], d, Some(bi as u8))
            }
            ExprView::Let(n, t, val, b, nd) => {
                let cn = self.name(n)?;
                let ((ct, dt), (cv, dv), (cb, db)) = (kid(self, t), kid(self, val), kid(self, b));
                let d = term_data::expr_let(dt, dv, db, nd);
                (8, vec![cn, ct, cv, cb], d, Some(nd as u8))
            }
            ExprView::Nat(NatValue::Small(x)) => {
                let cn = self.nat_small(x);
                let d = term_data::expr_lit(term_data::nat_literal(&[x]));
                (9, vec![self.ctor(0, vec![cn], vec![])], d, None)
            }
            ExprView::Nat(NatValue::Big(id)) => {
                let limbs = self.t.read_nat(id)?;
                let d = term_data::expr_lit(term_data::nat_literal(&limbs));
                let cn = self.push(EncNode::Mpz(false, limbs));
                (9, vec![self.ctor(0, vec![cn], vec![])], d, None)
            }
            ExprView::Str(s) => {
                let d = term_data::expr_lit(lean_string_hash(self.t.read_str(s)?));
                let cs = self.str_id(s)?;
                (9, vec![self.ctor(1, vec![cs], vec![])], d, None)
            }
            ExprView::MData(m, b) => {
                let cm = self.mdata(m)?;
                let (cb, db) = kid(self, b);
                (10, vec![cm, cb], term_data::expr_mdata(db), None)
            }
            ExprView::Proj(s, i, b) => {
                let ((cs, h), i) = (self.hashed_name(s)?, u64::from(i));
                let ci = self.nat_small(i);
                let (cb, db) = kid(self, b);
                let d = term_data::expr_proj(h, i, db);
                (11, vec![cs, ci, cb], d, None)
            }
        };
        let mut scalars = d.to_le_bytes().to_vec();
        scalars.extend(byte);
        Ok((self.ctor(tag, fields, scalars), d))
    }

    pub fn mdata(&mut self, m: MDataId) -> Result<Child<Hid>> {
        if let Some(&c) = self.mdatas.get(&m) {
            return Ok(c);
        }
        let KVMap(kvs) = self.t.read_mdata(m)?;
        let mut items = Vec::with_capacity(kvs.len());
        for (k, v) in kvs {
            let ck = self.name(k)?;
            let cv = match v {
                DataValue::String(s) => {
                    let cs = self.str_id(s)?;
                    self.ctor(0, vec![cs], vec![])
                }
                DataValue::Bool(b) => self.ctor(1, vec![], vec![b as u8]),
                DataValue::Name(n) => {
                    let cn = self.name(n)?;
                    self.ctor(2, vec![cn], vec![])
                }
                DataValue::Nat(n) => {
                    let cn = self.nat_value(n)?;
                    self.ctor(3, vec![cn], vec![])
                }
                DataValue::Int { neg, mag } => {
                    let ci = self.int(neg, mag)?;
                    self.ctor(4, vec![ci], vec![])
                }
                DataValue::Syntax(s) => {
                    let cs = self.syntax(s)?;
                    self.ctor(5, vec![cs], vec![])
                }
                DataValue::Kept(..) => {
                    return Err(corrupt("metadata that only its reader has"));
                }
            };
            items.push(self.ctor(0, vec![ck, cv], vec![]));
        }
        let c = self.list(items);
        self.mdatas.insert(m, c);
        Ok(c)
    }

    fn substring(&mut self, s: Substring) -> Result<Child<Hid>> {
        let cs = self.str_id(s.str)?;
        let (a, b) = (self.nat_small(s.start), self.nat_small(s.stop));
        Ok(self.ctor(0, vec![cs, a, b], vec![]))
    }

    fn source_info(&mut self, i: SourceInfo) -> Result<Child<Hid>> {
        Ok(match i {
            SourceInfo::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => {
                let l = self.substring(leading)?;
                let p = self.nat_small(pos);
                let t = self.substring(trailing)?;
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
        })
    }

    pub fn syntax(&mut self, s: SyntaxId) -> Result<Child<Hid>> {
        if let Some(&c) = self.syntaxes.get(&s) {
            return Ok(c);
        }
        let c = match self.t.read_syntax(s)? {
            SyntaxNode::Missing => Child::Scalar(1),
            SyntaxNode::Node { info, kind, args } => {
                let ci = self.source_info(info)?;
                let ck = self.name(kind)?;
                let items = args
                    .iter()
                    .map(|a| self.syntax(*a))
                    .collect::<Result<_>>()?;
                let ca = self.array(items);
                self.ctor(1, vec![ci, ck, ca], vec![])
            }
            SyntaxNode::Atom { info, val } => {
                let ci = self.source_info(info)?;
                let cv = self.str_id(val)?;
                self.ctor(2, vec![ci, cv], vec![])
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let ci = self.source_info(info)?;
                let cr = self.substring(raw_val)?;
                let cv = self.name(val)?;
                let mut items = Vec::new();
                for p in preresolved {
                    items.push(match p {
                        Preresolved::Namespace(n) => {
                            let cn = self.name(n)?;
                            self.ctor(0, vec![cn], vec![])
                        }
                        Preresolved::Decl(n, fields) => {
                            let cn = self.name(n)?;
                            let fs = fields.iter().map(|f| self.str_id(*f));
                            let fs = fs.collect::<Result<_>>()?;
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
        Ok(c)
    }

    fn constant_val(&mut self, cv: &ConstantVal) -> Result<Child<Hid>> {
        let n = self.name(cv.name)?;
        let lps = self.names(&cv.level_params)?;
        let (t, _) = self.expr(cv.ty)?;
        Ok(self.ctor(0, vec![n, lps, t], vec![]))
    }

    /// A `ConstantInfo`.
    pub fn constant(&mut self, ci: &ConstantInfo<NameId, ExprId>) -> Result<Child<Hid>> {
        let (tag, val) = match ci {
            ConstantInfo::Axiom(AxiomVal {
                cval: cv,
                is_unsafe,
            }) => {
                let c = self.constant_val(cv)?;
                (0, self.ctor(0, vec![c], vec![*is_unsafe as u8]))
            }
            ConstantInfo::Defn(DefinitionVal {
                cval: cv,
                value,
                hints,
                safety,
                all,
            }) => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let h = match hints {
                    ReducibilityHints::Opaque => Child::Scalar(1),
                    ReducibilityHints::Abbrev => Child::Scalar(3),
                    ReducibilityHints::Regular(x) => self.ctor(2, vec![], x.to_le_bytes().to_vec()),
                };
                let a = self.names(all)?;
                (1, self.ctor(0, vec![c, v, h, a], vec![*safety as u8]))
            }
            ConstantInfo::Thm(TheoremVal {
                cval: cv,
                value,
                all,
            }) => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (2, self.ctor(0, vec![c, v, a], vec![]))
            }
            ConstantInfo::Opaque(OpaqueVal {
                cval: cv,
                value,
                is_unsafe,
                all,
            }) => {
                let c = self.constant_val(cv)?;
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (3, self.ctor(0, vec![c, v, a], vec![*is_unsafe as u8]))
            }
            ConstantInfo::Quot(QuotVal { cval: cv, kind }) => {
                let c = self.constant_val(cv)?;
                (4, self.ctor(0, vec![c], vec![*kind as u8]))
            }
            ConstantInfo::Induct(InductiveVal {
                cval: cv,
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
            }) => {
                let c = self.constant_val(cv)?;
                let np = self.nat_small(*num_params);
                let ni = self.nat_small(*num_indices);
                let a = self.names(all)?;
                let cs = self.names(ctors)?;
                let nn = self.nat_small(*num_nested);
                (
                    5,
                    self.ctor(
                        0,
                        vec![c, np, ni, a, cs, nn],
                        vec![*is_rec as u8, *is_unsafe as u8, *is_reflexive as u8],
                    ),
                )
            }
            ConstantInfo::Ctor(ConstructorVal {
                cval: cv,
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            }) => {
                let c = self.constant_val(cv)?;
                let i = self.name(*induct)?;
                let ci = self.nat_small(*cidx);
                let np = self.nat_small(*num_params);
                let nf = self.nat_small(*num_fields);
                (
                    6,
                    self.ctor(0, vec![c, i, ci, np, nf], vec![*is_unsafe as u8]),
                )
            }
            ConstantInfo::Rec(RecursorVal {
                cval: cv,
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            }) => {
                let c = self.constant_val(cv)?;
                let a = self.names(all)?;
                let np = self.nat_small(*num_params);
                let ni = self.nat_small(*num_indices);
                let nmo = self.nat_small(*num_motives);
                let nmi = self.nat_small(*num_minors);
                let mut rs = Vec::new();
                for r in rules {
                    let rc = self.name(r.ctor)?;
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
pub struct HybridGraph<'a, T: TermRows> {
    pub src: crate::writer::ImageGraph<'a>,
    pub enc: &'a Encoder<'a, T>,
}

impl<'a, T: TermRows> HybridGraph<'a, T> {
    pub fn new(img: &'a Image, enc: &'a Encoder<'a, T>) -> Self {
        HybridGraph {
            src: crate::writer::ImageGraph { img },
            enc,
        }
    }
}

impl<T: TermRows> ObjGraph for HybridGraph<'_, T> {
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
pub fn first_mismatch<T: TermRows>(
    img: &Image,
    enc: &Encoder<'_, T>,
    src: Ptr,
    new: Child<Hid>,
) -> Option<String> {
    let g = HybridGraph::new(img, enc);
    let mut seen = slean_base::hash::table::FxHashSet::default();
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
fn reencode_trie_option<T: TermRows>(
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
fn reencode_trie<T: TermRows>(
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
#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::{Store, TermsMut as _};

    /// spec 017 FR57: an integer is what Lean makes of it, a box of its 32 bits where it has room there (`lean_int64_to_int`), else an object: Lean compares two boxes as they are.
    #[test]
    fn an_integer_below_zero_is_boxed_as_leans() {
        let store = Store::new();
        let b = store.builder();
        let mut enc = Encoder::new(&b);
        let mut of = |v: i64| enc.int(v < 0, NatValue::Small(v.unsigned_abs())).unwrap();
        let boxed = |bits: u64| Child::Scalar(bits << 1 | 1);
        for (v, bits) in [
            (0, 0),
            (5, 5),
            (-1, 0xFFFF_FFFF),
            (-70_000, 0xFFFE_EE90),
            (i64::from(i32::MAX), 0x7FFF_FFFF),
            (i64::from(i32::MIN), 0x8000_0000),
        ] {
            assert_eq!(of(v), boxed(bits), "{v}");
        }
        for v in [i64::from(i32::MAX) + 1, i64::from(i32::MIN) - 1, i64::MIN] {
            assert!(matches!(of(v), Child::Obj(_)), "{v}");
        }
    }

    /// spec 017 FR50: a name has any number of parts, whatever stack the thread has: 100,000 of them on 128 KiB, each an object with the hash
    /// that the store says (slean-term's own way to it), above the part before it.
    #[test]
    fn a_long_name_takes_no_stack() {
        const PARTS: usize = 100_000;
        let store = Store::new();
        let mut b = store.builder();
        let mut names = vec![NameId::ANONYMOUS];
        for i in 0..PARTS as u64 {
            let above = names[names.len() - 1];
            names.push(b.intern_name(NameView::Num(above, NameNumber::Small(i))));
        }
        let encoded = |b: &slean_term::Builder<'_>| {
            let mut enc = Encoder::new(b);
            let top = enc.name(names[PARTS]).unwrap();
            assert_eq!(top, Child::Obj(Hid::Enc(PARTS as u32 - 1)));
            enc.nodes
        };
        let nodes = slean_base::sync::scope(|s| {
            let small = slean_base::thread::Builder::new().stack_size(128 << 10);
            small
                .spawn_scoped(s, || encoded(&b))
                .unwrap()
                .join()
                .unwrap()
        });
        assert_eq!(nodes.len(), PARTS);
        for (i, node) in nodes.iter().enumerate() {
            let EncNode::Ctor {
                tag: 2,
                fields,
                scalars,
            } = node
            else {
                panic!("part {i}");
            };
            let above = match i {
                0 => Child::Scalar(1),
                _ => Child::Obj(Hid::Enc(i as u32 - 1)),
            };
            assert_eq!(fields[..], [above, Child::Scalar((i as u64) << 1 | 1)]);
            assert_eq!(scalars[..], b.name_hash(names[i + 1]).to_le_bytes());
        }
    }
}
