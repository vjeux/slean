//! Encoding `slean-term` values as Lean objects, for writing .olean files: names, levels,
//! expressions (with their computed `data` fields), metadata, syntax and declarations, laid
//! out exactly as Lean v4.36.0 lays them out (see [`crate::decode`] for the layouts), and each written
//! where Lean's compactor comes to it: after all that it holds, whose first field comes first.

use crate::decode::ConstantInfo;
use crate::error::{Result, corrupt};
use crate::writer::{Compactor, Says};
use slean_base::hash::table::FxHashMap;
use slean_base::names;
use slean_base::term_data::{self, Levels};
use slean_term::decl::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal, QuotVal,
    RecursorVal, ReducibilityHints, TheoremVal,
};
use slean_term::{
    ByNumber, DataValue, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId,
    NameNumber, NameView, NatId, NatValue, Preresolved, SourceInfo, StrId, Substring, SyntaxId,
    SyntaxNode, Terms,
};
use std::hash::Hash;

/// Terms by their ids, as [`Encoder`] reads them: a store's, or a pack's rows (slean-pack's `TermTables`), each checked as it's read.
pub trait TermRows {
    fn read_str(&self, s: StrId) -> Result<&str>;
    /// Lean's `String.hash` of it.
    fn read_str_hash(&self, s: StrId) -> Result<u64>;
    fn read_name(&self, n: NameId) -> Result<NameView>;
    /// Lean's `Name.hash` of it.
    fn read_name_hash(&self, n: NameId) -> Result<u64>;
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
    fn read_str_hash(&self, s: StrId) -> Result<u64> {
        Ok(self.str_hash(s))
    }
    fn read_name(&self, n: NameId) -> Result<NameView> {
        Ok(self.name_view(n))
    }
    fn read_name_hash(&self, n: NameId) -> Result<u64> {
        Ok(self.name_hash(n))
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

/// The word of `n`, a number below 2^63, of an object without a field, and of the empty list (0).
const fn boxed(n: u64) -> u64 {
    n << 1 | 1
}

/// Terms written into a chain's files, each once: its word is found by its number. (0 is no word: a boxed number's is odd, and an object lies behind its file's header.)
pub struct Encoder<'t, T: TermRows, Id> {
    pub t: &'t T,
    pub to: Compactor<Id>,
    /// Each name with Lean's `Name.hash` of it, each level and each expression with its `data`.
    names: ByNumber<(u64, u64)>,
    strs: ByNumber<u64>,
    levels: ByNumber<(u64, u64)>,
    /// The levels of a constant.
    lists: ByNumber<Option<(u64, Levels)>>,
    exprs: ByNumber<(u64, u64)>,
    /// Each big natural with the hash that Lean gives it.
    nats: ByNumber<(u64, u64)>,
    mdatas: ByNumber<u64>,
    syntaxes: ByNumber<u64>,
    /// Lists of names: a block's constants have the same one, which is as long as the block.
    of_names: FxHashMap<Box<[NameId]>, u64>,
}

/// What's known by the number `n`.
fn known(all: &ByNumber<(u64, u64)>, n: u32) -> Option<(u64, u64)> {
    all.get(n).copied().filter(|its| its.0 != 0)
}

fn word(all: &ByNumber<u64>, n: u32) -> Option<u64> {
    all.get(n).copied().filter(|word| *word != 0)
}

/// An expression that has others in it, while they're written.
struct Open {
    id: ExprId,
    view: ExprView,
    /// The word of what it holds before them: a name, or metadata.
    first: u64,
    /// Those that are written, with their `data`.
    kids: [(u64, u64); 3],
    done: usize,
}

/// The `i`-th expression in `view`.
fn kid(view: &ExprView, i: usize) -> Option<ExprId> {
    let of = |all: &[ExprId]| all.get(i).copied();
    match *view {
        ExprView::App(f, a) => of(&[f, a]),
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => of(&[t, b]),
        ExprView::Let(_, t, v, b, _) => of(&[t, v, b]),
        ExprView::MData(_, b) | ExprView::Proj(_, _, b) => of(&[b]),
        _ => None,
    }
}

impl<'t, T: TermRows, Id: Copy + Eq + Hash + Send + Sync> Encoder<'t, T, Id> {
    /// None of `t`'s terms is in `to` yet.
    pub fn new(t: &'t T, to: Compactor<Id>) -> Self {
        Encoder {
            t,
            to,
            names: ByNumber::default(),
            strs: ByNumber::default(),
            levels: ByNumber::default(),
            lists: ByNumber::default(),
            exprs: ByNumber::default(),
            nats: ByNumber::default(),
            mdatas: ByNumber::default(),
            syntaxes: ByNumber::default(),
            of_names: FxHashMap::default(),
        }
    }

    /// A constructor's object, its scalars in whole words. (No term has more of these than two.)
    #[inline]
    pub fn ctor(&mut self, tag: u8, words: &[u64], scalars: &[u8]) -> Result<u64> {
        let mut whole = [0; 16];
        whole[..scalars.len()].copy_from_slice(scalars);
        let scalars = &whole[..scalars.len().next_multiple_of(8)];
        self.to.add(Says::Ctor { tag, scalars }, words)
    }

    pub fn string(&mut self, s: &str) -> Result<u64> {
        let says = Says::Text(s.as_bytes(), s.chars().count() as u64);
        self.to.add(says, &[])
    }

    pub fn array(&mut self, words: &[u64]) -> Result<u64> {
        self.to.add(Says::Array, words)
    }

    pub fn str_id(&mut self, s: StrId) -> Result<u64> {
        if let Some(there) = word(&self.strs, s.0) {
            return Ok(there);
        }
        let its = self.string(self.t.read_str(s)?)?;
        *self.strs.entry(s.0) = its;
        Ok(its)
    }

    /// A `Nat`: boxed below 2^63, else a bignum.
    pub fn nat_small(&mut self, n: u64) -> Result<u64> {
        match n < 1 << 63 {
            true => Ok(boxed(n)),
            false => self.big(false, &[n]),
        }
    }

    fn big(&mut self, below_zero: bool, limbs: &[u64]) -> Result<u64> {
        self.to.add(Says::Big(below_zero, limbs), &[])
    }

    pub fn nat_value(&mut self, n: NatValue) -> Result<u64> {
        Ok(match n {
            NatValue::Small(v) => self.nat_small(v)?,
            NatValue::Big(id) => self.big_nat(id)?.0,
        })
    }

    /// A big natural and its hash as a literal.
    fn big_nat(&mut self, n: NatId) -> Result<(u64, u64)> {
        if let Some(there) = known(&self.nats, n.0) {
            return Ok(there);
        }
        let limbs = self.t.read_nat(n)?;
        let its = (self.big(false, &limbs)?, term_data::nat_literal(&limbs));
        *self.nats.entry(n.0) = its;
        Ok(its)
    }

    /// An `Int` (`lean_int64_to_int` / `lean_big_*`): boxed when it fits in 32 bits.
    pub fn int(&mut self, neg: bool, mag: NatValue) -> Result<u64> {
        if let NatValue::Small(m) = mag {
            let v = if neg { -(m as i128) } else { m as i128 };
            if v >= i32::MIN as i128 && v <= i32::MAX as i128 {
                // (`lean_box((unsigned)((int)n))`: of one below 0 the box has 32 bits, not 64)
                return Ok(boxed(u64::from(v as i32 as u32)));
            }
        }
        let limbs: Vec<u64> = match mag {
            NatValue::Small(m) => vec![m],
            NatValue::Big(id) => self.t.read_nat(id)?,
        };
        self.big(neg, &limbs)
    }

    /// The list of `items`: its cells come after all of these, the last one first.
    pub fn list(&mut self, items: &[u64]) -> Result<u64> {
        let cell = |l, x: &u64| self.ctor(1, &[*x, l], &[]);
        items.iter().rev().try_fold(boxed(0), cell)
    }

    pub fn name(&mut self, n: NameId) -> Result<u64> {
        Ok(self.hashed_name(n)?.0)
    }

    /// A name and its `Name.hash`. (Its parts one after the other, and not by recursion: it has any number of them.)
    fn hashed_name(&mut self, n: NameId) -> Result<(u64, u64)> {
        // What the name has after a part that's written, the last part first.
        let (mut rest, mut at) = (Vec::new(), n);
        let mut so_far = loop {
            if let Some(known) = known(&self.names, at.0) {
                break known;
            }
            let view = self.t.read_name(at)?;
            let (NameView::Str(prefix, _) | NameView::Num(prefix, _)) = view else {
                break (boxed(0), names::ANONYMOUS_HASH);
            };
            rest.push((at, view));
            at = prefix;
        };
        for (id, view) in rest.into_iter().rev() {
            let (tag, last) = match view {
                NameView::Anonymous => continue,
                NameView::Str(_, s) => (1, self.str_id(s)?),
                NameView::Num(_, NameNumber::Small(v)) => (2, self.nat_small(v)?),
                NameView::Num(_, v @ NameNumber::Big(digits)) => {
                    let digits = self.t.read_str(digits)?;
                    let limbs = v.limbs(|_| digits);
                    (2, self.big(false, &limbs)?)
                }
            };
            let h = self.t.read_name_hash(id)?;
            so_far = (self.ctor(tag, &[so_far.0, last], &h.to_le_bytes())?, h);
            *self.names.entry(id.0) = so_far;
        }
        Ok(so_far)
    }

    pub fn names(&mut self, ns: &[NameId]) -> Result<u64> {
        if ns.is_empty() {
            return Ok(boxed(0));
        }
        if let Some(there) = self.of_names.get(ns) {
            return Ok(*there);
        }
        let items = ns.iter().map(|n| self.name(*n));
        let items = items.collect::<Result<Vec<_>>>()?;
        let list = self.list(&items)?;
        self.of_names.insert(ns.into(), list);
        Ok(list)
    }

    /// A level and its `data`. (Not by recursion: it's as deep as it likes.)
    pub fn level(&mut self, l: LevelId) -> Result<(u64, u64)> {
        if let Some(there) = known(&self.levels, l.0) {
            return Ok(there);
        }
        let mut open = vec![(l, self.t.read_level(l)?)];
        while let Some((at, view)) = open.last().copied() {
            // (what's left of the levels in it, the first one first)
            let next = |u: LevelId| known(&self.levels, u.0).is_none().then_some(u);
            let left = match view {
                LevelView::Succ(u) => next(u),
                LevelView::Max(u, v) | LevelView::IMax(u, v) => next(u).or_else(|| next(v)),
                _ => None,
            };
            if let Some(u) = left {
                open.push((u, self.t.read_level(u)?));
                continue;
            }
            open.pop();
            *self.levels.entry(at.0) = self.level_of(view)?;
        }
        Ok(known(&self.levels, l.0).expect("written"))
    }

    /// The level `view`, those in it being there.
    fn level_of(&mut self, view: LevelView) -> Result<(u64, u64)> {
        let part = |s: &Self, u: LevelId| known(&s.levels, u.0).expect("written");
        let (tag, fields, n, d) = match view {
            // A nullary constructor stays a boxed scalar; its computed field is computed on
            // access (`Level.data .zero`).
            LevelView::Zero => return Ok((boxed(0), term_data::LEVEL_ZERO)),
            LevelView::Succ(u) => {
                let (u, du) = part(self, u);
                (1, [u, 0], 1, term_data::level_succ(du)?)
            }
            LevelView::Max(u, v) => {
                let ((u, du), (v, dv)) = (part(self, u), part(self, v));
                (2, [u, v], 2, term_data::level_max(du, dv)?)
            }
            LevelView::IMax(u, v) => {
                let ((u, du), (v, dv)) = (part(self, u), part(self, v));
                (3, [u, v], 2, term_data::level_imax(du, dv)?)
            }
            LevelView::Param(n) => {
                let (n, h) = self.hashed_name(n)?;
                (4, [n, 0], 1, term_data::level_param(h))
            }
            LevelView::MVar(n) => {
                let (n, h) = self.hashed_name(n)?;
                (5, [n, 0], 1, term_data::level_mvar(h))
            }
        };
        Ok((self.ctor(tag, &fields[..n], &d.to_le_bytes())?, d))
    }

    /// The list of a constant's levels, and what they bring into its `data`.
    fn levels(&mut self, ls: LevelsId) -> Result<(u64, Levels)> {
        if let Some(there) = self.lists.get(ls.0).copied().flatten() {
            return Ok(there);
        }
        let (mut items, mut data) = (Vec::new(), Levels::NONE);
        for l in self.t.read_levels(ls)? {
            let (l, d) = self.level(l)?;
            items.push(l);
            data = data.and(d);
        }
        let its = (self.list(&items)?, data);
        *self.lists.entry(ls.0) = Some(its);
        Ok(its)
    }

    /// An expression and its `data` (iterative: terms can be very deep).
    pub fn expr(&mut self, e: ExprId) -> Result<(u64, u64)> {
        let mut open: Vec<Open> = Vec::new();
        let mut next = e;
        loop {
            let mut made = known(&self.exprs, next.0);
            if made.is_none() {
                let view = self.t.read_expr(next)?;
                match kid(&view, 0) {
                    None => {
                        let its = self.leaf(view)?;
                        *self.exprs.entry(next.0) = its;
                        made = Some(its);
                    }
                    Some(_) => {
                        // (what comes before the expressions in it)
                        let first = match view {
                            ExprView::Lam(n, ..)
                            | ExprView::Pi(n, ..)
                            | ExprView::Let(n, ..)
                            | ExprView::Proj(n, ..) => self.name(n)?,
                            ExprView::MData(m, _) => self.mdata(m)?,
                            _ => 0,
                        };
                        let (id, kids) = (next, [(0, 0); 3]);
                        open.push(Open {
                            id,
                            view,
                            first,
                            kids,
                            done: 0,
                        });
                    }
                }
            }
            next = loop {
                let Some(at) = open.last_mut() else {
                    return Ok(made.expect("the one that was asked for"));
                };
                if let Some(its) = made.take() {
                    at.kids[at.done] = its;
                    at.done += 1;
                }
                if let Some(next) = kid(&at.view, at.done) {
                    break next;
                }
                let at = open.pop().expect("the last one");
                let its = self.above(&at)?;
                *self.exprs.entry(at.id.0) = its;
                made = Some(its);
            };
        }
    }

    /// The expression `view`, in which there's no other one.
    fn leaf(&mut self, view: ExprView) -> Result<(u64, u64)> {
        let (tag, fields, n, d) = match view {
            ExprView::BVar(i) => {
                let i = u64::from(i);
                (0, [boxed(i), 0], 1, term_data::expr_bvar(i)?)
            }
            ExprView::FVar(f) => {
                let (n, h) = self.hashed_name(NameId(f.0))?;
                (1, [n, 0], 1, term_data::expr_fvar(h))
            }
            ExprView::MVar(n) => {
                let (n, h) = self.hashed_name(n)?;
                (2, [n, 0], 1, term_data::expr_mvar(h))
            }
            ExprView::Sort(l) => {
                let (l, d) = self.level(l)?;
                (3, [l, 0], 1, term_data::expr_sort(d))
            }
            ExprView::Const(n, ls) => {
                let (n, h) = self.hashed_name(n)?;
                let (ls, data) = self.levels(ls)?;
                (4, [n, ls], 2, term_data::expr_const(h, data))
            }
            ExprView::Nat(x) => {
                let (its, hash) = match x {
                    NatValue::Small(x) => (self.nat_small(x)?, term_data::nat_literal(&[x])),
                    NatValue::Big(id) => self.big_nat(id)?,
                };
                let literal = self.ctor(0, &[its], &[])?;
                (9, [literal, 0], 1, term_data::expr_lit(hash))
            }
            ExprView::Str(s) => {
                let d = term_data::expr_lit(self.t.read_str_hash(s)?);
                let text = self.str_id(s)?;
                (9, [self.ctor(1, &[text], &[])?, 0], 1, d)
            }
            _ => unreachable!("an expression with others in it"),
        };
        Ok((self.ctor(tag, &fields[..n], &d.to_le_bytes())?, d))
    }

    /// The expression `at`, all that it holds being there.
    fn above(&mut self, at: &Open) -> Result<(u64, u64)> {
        let (first, [(a, da), (b, db), (c, dc)]) = (at.first, at.kids);
        // (the constructor's tag, fields and data, and its scalar byte)
        let (tag, fields, n, d, byte) = match at.view {
            ExprView::App(..) => (5, [a, b, 0, 0], 2, term_data::expr_app(da, db), None),
            ExprView::Lam(.., bi) => (
                6,
                [first, a, b, 0],
                3,
                term_data::expr_lam(da, db),
                Some(bi as u8),
            ),
            ExprView::Pi(.., bi) => (
                7,
                [first, a, b, 0],
                3,
                term_data::expr_forall(da, db),
                Some(bi as u8),
            ),
            ExprView::Let(.., have) => {
                let d = term_data::expr_let(da, db, dc, have);
                (8, [first, a, b, c], 4, d, Some(have as u8))
            }
            ExprView::MData(..) => (10, [first, a, 0, 0], 2, term_data::expr_mdata(da), None),
            ExprView::Proj(s, i, _) => {
                let (h, i) = (self.hashed_name(s)?.1, u64::from(i));
                let d = term_data::expr_proj(h, i, da);
                (11, [first, boxed(i), a, 0], 3, d, None)
            }
            _ => unreachable!("an expression without others in it"),
        };
        let mut scalars = [0; 9];
        scalars[..8].copy_from_slice(&d.to_le_bytes());
        scalars[8] = byte.unwrap_or(0);
        let scalars = &scalars[..8 + usize::from(byte.is_some())];
        Ok((self.ctor(tag, &fields[..n], scalars)?, d))
    }

    pub fn mdata(&mut self, m: MDataId) -> Result<u64> {
        if let Some(there) = word(&self.mdatas, m.0) {
            return Ok(there);
        }
        let KVMap(kvs) = self.t.read_mdata(m)?;
        let mut items = Vec::with_capacity(kvs.len());
        for (k, v) in kvs {
            let k = self.name(k)?;
            let (tag, its) = match v {
                DataValue::Bool(b) => {
                    let v = self.ctor(1, &[], &[b as u8])?;
                    items.push(self.ctor(0, &[k, v], &[])?);
                    continue;
                }
                DataValue::String(s) => (0, self.str_id(s)?),
                DataValue::Name(n) => (2, self.name(n)?),
                DataValue::Nat(n) => (3, self.nat_value(n)?),
                DataValue::Int { neg, mag } => (4, self.int(neg, mag)?),
                DataValue::Syntax(s) => (5, self.syntax(s)?),
                DataValue::Kept(..) => {
                    return Err(corrupt("metadata that only its reader has"));
                }
            };
            let v = self.ctor(tag, &[its], &[])?;
            items.push(self.ctor(0, &[k, v], &[])?);
        }
        let its = self.list(&items)?;
        *self.mdatas.entry(m.0) = its;
        Ok(its)
    }

    fn substring(&mut self, s: Substring) -> Result<u64> {
        let text = self.str_id(s.str)?;
        let (from, to) = (self.nat_small(s.start)?, self.nat_small(s.stop)?);
        self.ctor(0, &[text, from, to], &[])
    }

    fn source_info(&mut self, i: SourceInfo) -> Result<u64> {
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
                let (p, e) = (self.nat_small(pos)?, self.nat_small(end_pos)?);
                self.ctor(1, &[p, e], &[canonical as u8])
            }
            SourceInfo::None => Ok(boxed(2)),
        }
    }

    /// The object of the syntax `s`. (Not by recursion: it's as deep as it likes.)
    pub fn syntax(&mut self, s: SyntaxId) -> Result<u64> {
        /// A node while its arguments are written: its own number, the words of what comes before them, they, and the words of those that are there.
        struct Node {
            id: SyntaxId,
            before: [u64; 2],
            args: Vec<SyntaxId>,
            done: Vec<u64>,
        }
        let mut open: Vec<Node> = Vec::new();
        let mut next = s;
        loop {
            let mut made = word(&self.syntaxes, next.0);
            if made.is_none() {
                match self.t.read_syntax(next)? {
                    SyntaxNode::Node { info, kind, args } => {
                        let before = [self.source_info(info)?, self.name(kind)?];
                        let done = Vec::with_capacity(args.len());
                        open.push(Node {
                            id: next,
                            before,
                            args,
                            done,
                        });
                    }
                    leaf => {
                        let its = self.syntax_leaf(leaf)?;
                        *self.syntaxes.entry(next.0) = its;
                        made = Some(its);
                    }
                }
            }
            next = loop {
                let Some(at) = open.last_mut() else {
                    return Ok(made.expect("the one that was asked for"));
                };
                at.done.extend(made.take());
                if let Some(arg) = at.args.get(at.done.len()) {
                    break *arg;
                }
                let Node {
                    id,
                    before: [info, kind],
                    done,
                    ..
                } = open.pop().expect("the last one");
                let args = self.array(&done)?;
                let its = self.ctor(1, &[info, kind, args], &[])?;
                *self.syntaxes.entry(id.0) = its;
                made = Some(its);
            };
        }
    }

    /// The object of a syntax without arguments.
    fn syntax_leaf(&mut self, node: SyntaxNode) -> Result<u64> {
        match node {
            SyntaxNode::Missing => Ok(boxed(0)),
            SyntaxNode::Node { .. } => unreachable!("a syntax with arguments"),
            SyntaxNode::Atom { info, val } => {
                let its = [self.source_info(info)?, self.str_id(val)?];
                self.ctor(2, &its, &[])
            }
            SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => {
                let (info, raw) = (self.source_info(info)?, self.substring(raw_val)?);
                let val = self.name(val)?;
                let mut items = Vec::new();
                for p in preresolved {
                    items.push(match p {
                        Preresolved::Namespace(n) => {
                            let n = self.name(n)?;
                            self.ctor(0, &[n], &[])?
                        }
                        Preresolved::Decl(n, fields) => {
                            let n = self.name(n)?;
                            let fields = fields.iter().map(|f| self.str_id(*f));
                            let fields = fields.collect::<Result<Vec<_>>>()?;
                            let fields = self.list(&fields)?;
                            self.ctor(1, &[n, fields], &[])?
                        }
                    });
                }
                let items = self.list(&items)?;
                self.ctor(3, &[info, raw, val, items], &[])
            }
        }
    }

    fn constant_val(&mut self, cv: &ConstantVal) -> Result<u64> {
        let (n, params) = (self.name(cv.name)?, self.names(&cv.level_params)?);
        let (ty, _) = self.expr(cv.ty)?;
        self.ctor(0, &[n, params, ty], &[])
    }

    /// A `ConstantInfo`.
    pub fn constant(&mut self, ci: &ConstantInfo<NameId, ExprId>) -> Result<u64> {
        let c = self.constant_val(ci.cval())?;
        let (tag, val) = match ci {
            ConstantInfo::Axiom(AxiomVal { is_unsafe, .. }) => {
                (0, self.ctor(0, &[c], &[*is_unsafe as u8])?)
            }
            ConstantInfo::Defn(DefinitionVal {
                value,
                hints,
                safety,
                all,
                ..
            }) => {
                let (v, _) = self.expr(*value)?;
                let h = match hints {
                    ReducibilityHints::Opaque => boxed(0),
                    ReducibilityHints::Abbrev => boxed(1),
                    ReducibilityHints::Regular(x) => self.ctor(2, &[], &x.to_le_bytes())?,
                };
                let a = self.names(all)?;
                (1, self.ctor(0, &[c, v, h, a], &[*safety as u8])?)
            }
            ConstantInfo::Thm(TheoremVal { value, all, .. }) => {
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (2, self.ctor(0, &[c, v, a], &[])?)
            }
            ConstantInfo::Opaque(OpaqueVal {
                value,
                is_unsafe,
                all,
                ..
            }) => {
                let (v, _) = self.expr(*value)?;
                let a = self.names(all)?;
                (3, self.ctor(0, &[c, v, a], &[*is_unsafe as u8])?)
            }
            ConstantInfo::Quot(QuotVal { kind, .. }) => (4, self.ctor(0, &[c], &[*kind as u8])?),
            ConstantInfo::Induct(InductiveVal {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
                ..
            }) => {
                let (np, ni) = (self.nat_small(*num_params)?, self.nat_small(*num_indices)?);
                let (a, cs) = (self.names(all)?, self.names(ctors)?);
                let nn = self.nat_small(*num_nested)?;
                let flags = [*is_rec, *is_unsafe, *is_reflexive].map(u8::from);
                (5, self.ctor(0, &[c, np, ni, a, cs, nn], &flags)?)
            }
            ConstantInfo::Ctor(ConstructorVal {
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
                ..
            }) => {
                let (i, ci) = (self.name(*induct)?, self.nat_small(*cidx)?);
                let (np, nf) = (self.nat_small(*num_params)?, self.nat_small(*num_fields)?);
                (6, self.ctor(0, &[c, i, ci, np, nf], &[*is_unsafe as u8])?)
            }
            ConstantInfo::Rec(RecursorVal {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
                ..
            }) => {
                let a = self.names(all)?;
                let (np, ni) = (self.nat_small(*num_params)?, self.nat_small(*num_indices)?);
                let (nmo, nmi) = (self.nat_small(*num_motives)?, self.nat_small(*num_minors)?);
                let mut rs = Vec::new();
                for r in rules {
                    let (rc, rn) = (self.name(r.ctor)?, self.nat_small(r.nfields)?);
                    let (rr, _) = self.expr(r.rhs)?;
                    rs.push(self.ctor(0, &[rc, rn, rr], &[])?);
                }
                let rl = self.list(&rs)?;
                let flags = [*k, *is_unsafe].map(u8::from);
                (7, self.ctor(0, &[c, a, np, ni, nmo, nmi, rl], &flags)?)
            }
        };
        self.ctor(tag, &[val], &[])
    }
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
        let mut enc = Encoder::new(&b, Compactor::<()>::new(0));
        let mut of = |v: i64| enc.int(v < 0, NatValue::Small(v.unsigned_abs())).unwrap();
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
            assert!(of(v) & 1 == 0, "{v}: an object");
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
        const BASE: u64 = 0x1000_0000;
        let encoded = |b: &slean_term::Builder<'_>| {
            let mut enc = Encoder::new(b, Compactor::<()>::new(BASE));
            let top = enc.name(names[PARTS]).unwrap();
            assert_eq!(top, BASE + 32 * (PARTS as u64 - 1));
            enc.to.data().to_vec()
        };
        let made = slean_base::sync::scope(|s| {
            let small = slean_base::thread::Builder::new().stack_size(128 << 10);
            small
                .spawn_scoped(s, || encoded(&b))
                .unwrap()
                .join()
                .unwrap()
        });
        // (each four words: the object's head, the part before it, its number, and the hash)
        let (parts, []) = made.as_chunks::<32>() else {
            panic!("{} bytes", made.len());
        };
        assert_eq!(parts.len(), PARTS);
        for (i, part) in (0..).zip(parts) {
            let above = if i == 0 { 1 } else { BASE + 32 * (i - 1) };
            let hash = names::hash(b.name_hash(names[i as usize]), names::Part::Num(i));
            assert_eq!((part[6], part[7]), (2, 2), "part {i}");
            assert_eq!(
                part[8..],
                [above, i << 1 | 1, hash].map(u64::to_le_bytes).concat()[..]
            );
        }
    }
}
