//! A small hash-consed term store implementing [`TermSink`], used by the olean tools and
//! tests until `slean-term` provides the shared one. Identical names, levels, expressions and
//! metadata get identical ids.

use crate::decode::{BinderInfo, DataValue, TermSink};
use crate::image::Nat;
use rustc_hash::FxHashMap;
use std::fmt::Write as _;
use std::hash::Hash;

pub type NameId = u32;
pub type LevelId = u32;
pub type LevelsId = u32;
pub type ExprId = u32;
pub type MDataId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NameNode {
    Anon,
    Str(NameId, Box<str>),
    Num(NameId, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
    MVar(NameId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprNode {
    BVar(Nat),
    FVar(NameId),
    MVar(NameId),
    Sort(LevelId),
    Const(NameId, LevelsId),
    App(ExprId, ExprId),
    Lam(NameId, BinderInfo, ExprId, ExprId),
    Forall(NameId, BinderInfo, ExprId, ExprId),
    Let(NameId, ExprId, ExprId, ExprId, bool),
    LitNat(Nat),
    LitStr(Box<str>),
    MData(MDataId, ExprId),
    Proj(NameId, Nat, ExprId),
}

pub struct Interner<T> {
    items: Vec<T>,
    map: FxHashMap<T, u32>,
}

impl<T: Clone + Eq + Hash> Default for Interner<T> {
    fn default() -> Self {
        Interner {
            items: Vec::new(),
            map: FxHashMap::default(),
        }
    }
}

impl<T: Clone + Eq + Hash> Interner<T> {
    pub fn intern(&mut self, t: T) -> u32 {
        if let Some(&i) = self.map.get(&t) {
            return i;
        }
        let i = self.items.len() as u32;
        self.items.push(t.clone());
        self.map.insert(t, i);
        i
    }

    pub fn get(&self, i: u32) -> &T {
        &self.items[i as usize]
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

#[derive(Default)]
pub struct Store {
    pub names: Interner<NameNode>,
    pub levels: Interner<LevelNode>,
    pub level_lists: Interner<Box<[LevelId]>>,
    pub exprs: Interner<ExprNode>,
    pub mdatas: Interner<Vec<(NameId, DataValue<NameId>)>>,
}

impl Store {
    pub fn new() -> Store {
        let mut s = Store::default();
        s.names.intern(NameNode::Anon);
        s.levels.intern(LevelNode::Zero);
        s
    }

    pub fn name_string(&self, n: NameId) -> String {
        let mut comps = Vec::new();
        let mut cur = n;
        loop {
            match self.names.get(cur) {
                NameNode::Anon => break,
                NameNode::Str(p, s) => {
                    comps.push(s.to_string());
                    cur = *p;
                }
                NameNode::Num(p, k) => {
                    comps.push(k.to_string());
                    cur = *p;
                }
            }
        }
        if comps.is_empty() {
            return "[anonymous]".into();
        }
        comps.reverse();
        comps.join(".")
    }

    pub fn level_string(&self, l: LevelId) -> String {
        let mut s = String::new();
        self.fmt_level(l, &mut s);
        s
    }

    fn fmt_level(&self, l: LevelId, out: &mut String) {
        // Count successors to print `u+2` / `3`.
        let mut k = 0;
        let mut cur = l;
        while let LevelNode::Succ(x) = self.levels.get(cur) {
            k += 1;
            cur = *x;
        }
        match self.levels.get(cur) {
            LevelNode::Zero => {
                let _ = write!(out, "{k}");
                return;
            }
            LevelNode::Param(n) | LevelNode::MVar(n) => out.push_str(&self.name_string(*n)),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                let kw = if matches!(self.levels.get(cur), LevelNode::Max(..)) {
                    "max"
                } else {
                    "imax"
                };
                let _ = write!(out, "({kw} ");
                self.fmt_level(*a, out);
                out.push(' ');
                self.fmt_level(*b, out);
                out.push(')');
            }
            LevelNode::Succ(_) => unreachable!(),
        }
        if k > 0 {
            let _ = write!(out, "+{k}");
        }
    }

    /// A compact, unambiguous rendering of an expression (de Bruijn indices shown as `#i`),
    /// truncated after `budget` nodes.
    pub fn expr_string(&self, e: ExprId, budget: usize) -> String {
        let mut out = String::new();
        let mut left = budget;
        self.fmt_expr(e, &mut out, &mut left);
        out
    }

    fn fmt_expr(&self, e: ExprId, out: &mut String, left: &mut usize) {
        if *left == 0 {
            out.push('…');
            return;
        }
        *left -= 1;
        match self.exprs.get(e) {
            ExprNode::BVar(i) => {
                let _ = write!(out, "#{i}");
            }
            ExprNode::FVar(n) => {
                let _ = write!(out, "(fvar {})", self.name_string(*n));
            }
            ExprNode::MVar(n) => {
                let _ = write!(out, "?{}", self.name_string(*n));
            }
            ExprNode::Sort(l) => {
                let _ = write!(out, "Sort {}", self.level_string(*l));
            }
            ExprNode::Const(n, ls) => {
                out.push_str(&self.name_string(*n));
                let ls = self.level_lists.get(*ls);
                if !ls.is_empty() {
                    out.push_str(".{");
                    for (i, l) in ls.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        self.fmt_level(*l, out);
                    }
                    out.push('}');
                }
            }
            ExprNode::App(f, a) => {
                out.push('(');
                self.fmt_expr(*f, out, left);
                out.push(' ');
                self.fmt_expr(*a, out, left);
                out.push(')');
            }
            ExprNode::Lam(n, bi, t, b) | ExprNode::Forall(n, bi, t, b) => {
                let kw = if matches!(self.exprs.get(e), ExprNode::Lam(..)) {
                    "fun"
                } else {
                    "∀"
                };
                let (l, r) = match bi {
                    BinderInfo::Default => ("(", ")"),
                    BinderInfo::Implicit => ("{", "}"),
                    BinderInfo::StrictImplicit => ("⦃", "⦄"),
                    BinderInfo::InstImplicit => ("[", "]"),
                };
                let _ = write!(out, "({kw} {l}{} : ", self.name_string(*n));
                self.fmt_expr(*t, out, left);
                let _ = write!(out, "{r}, ");
                self.fmt_expr(*b, out, left);
                out.push(')');
            }
            ExprNode::Let(n, t, v, b, nd) => {
                let _ = write!(
                    out,
                    "(let{} {} : ",
                    if *nd { "_nondep" } else { "" },
                    self.name_string(*n)
                );
                self.fmt_expr(*t, out, left);
                out.push_str(" := ");
                self.fmt_expr(*v, out, left);
                out.push_str("; ");
                self.fmt_expr(*b, out, left);
                out.push(')');
            }
            ExprNode::LitNat(n) => {
                let _ = write!(out, "{n}");
            }
            ExprNode::LitStr(s) => {
                let _ = write!(out, "{s:?}");
            }
            ExprNode::MData(m, x) => {
                out.push_str("(mdata [");
                for (i, (k, v)) in self.mdatas.get(*m).iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "{} := ", self.name_string(*k));
                    match v {
                        DataValue::Str(s) => {
                            let _ = write!(out, "{s:?}");
                        }
                        DataValue::Bool(b) => {
                            let _ = write!(out, "{b}");
                        }
                        DataValue::Name(n) => {
                            let _ = write!(out, "`{}", self.name_string(*n));
                        }
                        DataValue::Nat(n) => {
                            let _ = write!(out, "{n}");
                        }
                        DataValue::Int(n) => {
                            let _ = write!(out, "{n}");
                        }
                        DataValue::Syntax(_) => out.push_str("<syntax>"),
                    }
                }
                out.push_str("] ");
                self.fmt_expr(*x, out, left);
                out.push(')');
            }
            ExprNode::Proj(n, i, x) => {
                out.push('(');
                self.fmt_expr(*x, out, left);
                let _ = write!(out, ").{}.{i}", self.name_string(*n));
            }
        }
    }
}

impl TermSink for Store {
    type Name = NameId;
    type Level = LevelId;
    type Levels = LevelsId;
    type Expr = ExprId;
    type MData = MDataId;

    fn name_anon(&mut self) -> NameId {
        0
    }
    fn name_str(&mut self, pre: NameId, s: &str) -> NameId {
        self.names.intern(NameNode::Str(pre, s.into()))
    }
    fn name_num(&mut self, pre: NameId, n: u64) -> NameId {
        self.names.intern(NameNode::Num(pre, n))
    }
    fn level_zero(&mut self) -> LevelId {
        0
    }
    fn level_succ(&mut self, l: LevelId) -> LevelId {
        self.levels.intern(LevelNode::Succ(l))
    }
    fn level_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.levels.intern(LevelNode::Max(a, b))
    }
    fn level_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.levels.intern(LevelNode::IMax(a, b))
    }
    fn level_param(&mut self, n: NameId) -> LevelId {
        self.levels.intern(LevelNode::Param(n))
    }
    fn level_mvar(&mut self, n: NameId) -> LevelId {
        self.levels.intern(LevelNode::MVar(n))
    }
    fn levels(&mut self, ls: &[LevelId]) -> LevelsId {
        self.level_lists.intern(ls.into())
    }
    fn expr_bvar(&mut self, idx: &Nat) -> ExprId {
        self.exprs.intern(ExprNode::BVar(idx.clone()))
    }
    fn expr_fvar(&mut self, id: NameId) -> ExprId {
        self.exprs.intern(ExprNode::FVar(id))
    }
    fn expr_mvar(&mut self, id: NameId) -> ExprId {
        self.exprs.intern(ExprNode::MVar(id))
    }
    fn expr_sort(&mut self, l: LevelId) -> ExprId {
        self.exprs.intern(ExprNode::Sort(l))
    }
    fn expr_const(&mut self, n: NameId, ls: LevelsId) -> ExprId {
        self.exprs.intern(ExprNode::Const(n, ls))
    }
    fn expr_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.exprs.intern(ExprNode::App(f, a))
    }
    fn expr_lam(&mut self, n: NameId, bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.exprs.intern(ExprNode::Lam(n, bi, ty, body))
    }
    fn expr_forall(&mut self, n: NameId, bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.exprs.intern(ExprNode::Forall(n, bi, ty, body))
    }
    fn expr_let(&mut self, n: NameId, ty: ExprId, val: ExprId, body: ExprId, nd: bool) -> ExprId {
        self.exprs.intern(ExprNode::Let(n, ty, val, body, nd))
    }
    fn expr_lit_nat(&mut self, n: &Nat) -> ExprId {
        self.exprs.intern(ExprNode::LitNat(n.clone()))
    }
    fn expr_lit_str(&mut self, s: &str) -> ExprId {
        self.exprs.intern(ExprNode::LitStr(s.into()))
    }
    fn expr_mdata(&mut self, m: MDataId, e: ExprId) -> ExprId {
        self.exprs.intern(ExprNode::MData(m, e))
    }
    fn expr_proj(&mut self, s: NameId, idx: &Nat, e: ExprId) -> ExprId {
        self.exprs.intern(ExprNode::Proj(s, idx.clone(), e))
    }
    fn mdata(&mut self, kvs: Vec<(NameId, DataValue<NameId>)>) -> MDataId {
        self.mdatas.intern(kvs)
    }
}
