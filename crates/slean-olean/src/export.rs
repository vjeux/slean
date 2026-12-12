//! `slean export`: the lean4export NDJSON of declarations read from `.olean` files, as the
//! toolchain's `leanexport` writes it (port of lean4 `src/LeanExport/Basic.lean` and
//! `src/LeanExport.lean`, v4.36.0), byte for byte.
//!
//! What has to be reproduced exactly:
//! - the environment `importModules` builds: modules in `importModulesCore` order, constants
//!   by name with `finalizeImport`'s duplicate rule;
//! - without explicit constants, the order of `env.constants.toList`: the stage-1 `Std.HashMap`
//!   sized for every private constant (buckets by `scrambleHash`, newest entry first in a bucket)
//!   folded into a list by consing, i.e. buckets from last to first, oldest entry first;
//! - the numbering: names, levels and expressions get an index when first printed, children
//!   first, and expressions are shared up to `Expr.eqv` (binder names and binder infos are
//!   ignored, so an expression keeps the binders of its first occurrence);
//! - the traversal: dependencies in `Expr.getUsedConstants` order, inductive blocks with their
//!   constructors and recursors (recursors in `NameSet` order, by `Name.quickCmp`), quotients as
//!   a package after `Eq`, the dependencies of literals (`Nat`, `Char.ofNat`, `String.ofList`);
//! - JSON: object keys sorted, Lean's string escapes.

use crate::closure::{ModName, SearchPath, open_closure};
use crate::decode::{
    ConstantInfo, Decoder, DefinitionSafety, QuotKind, RecursorRule, ReducibilityHints,
};
use crate::error::{Error, Result, corrupt};
use crate::term::TermsSink;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::{
    BinderInfo, ExprId, ExprView, Frozen, LevelId, LevelView, Local, NameId, NameView, Store,
    Terms, TermsMut,
};
use std::cmp::Ordering;
use std::io::Write;

type CI = ConstantInfo<NameId, ExprId>;

/// Command-line options of `leanexport`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// `--export-unsafe`: also export unsafe constants.
    pub export_unsafe: bool,
    /// `--ignore-missing`: skip constants that are not in the environment.
    pub ignore_missing: bool,
}

/// The environment of `importModules modules`, as `finalizeImport` builds its constant map.
pub struct ExportEnv {
    pub store: Frozen,
    pub constants: FxHashMap<NameId, CI>,
    /// `env.constants.toList` order.
    pub order: Vec<NameId>,
    pub githash: String,
}

fn quick_cmp_aux(t: &impl Terms, mut a: NameId, mut b: NameId) -> Ordering {
    loop {
        match (t.name_view(a), t.name_view(b)) {
            (NameView::Anonymous, NameView::Anonymous) => return Ordering::Equal,
            (NameView::Anonymous, _) => return Ordering::Less,
            (_, NameView::Anonymous) => return Ordering::Greater,
            (NameView::Num(p, v), NameView::Num(q, w)) => match v.cmp(&w) {
                Ordering::Equal => (a, b) = (p, q),
                o => return o,
            },
            (NameView::Num(..), NameView::Str(..)) => return Ordering::Less,
            (NameView::Str(..), NameView::Num(..)) => return Ordering::Greater,
            (NameView::Str(p, s), NameView::Str(q, r)) => {
                match t.str(s).as_bytes().cmp(t.str(r).as_bytes()) {
                    Ordering::Equal => (a, b) = (p, q),
                    o => return o,
                }
            }
        }
    }
}

/// `Name.quickCmp`.
fn name_quick_cmp(t: &impl Terms, a: NameId, b: NameId) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    match t.name(a).hash().cmp(&t.name(b).hash()) {
        Ordering::Equal => quick_cmp_aux(t, a, b),
        o => o,
    }
}

/// `Name.isInternal`: a component starts with `_`.
fn is_internal(t: &impl Terms, mut n: NameId) -> bool {
    loop {
        match t.name_view(n) {
            NameView::Anonymous => return false,
            NameView::Str(p, s) => {
                if t.str(s).starts_with('_') {
                    return true;
                }
                n = p;
            }
            NameView::Num(p, _) => n = p,
        }
    }
}

/// `Std.DHashMap.Internal.scrambleHash`.
fn scramble_hash(h: u64) -> u64 {
    let fold = h ^ (h >> 32);
    fold ^ (fold >> 16)
}

/// Exact `Expr.eqv` classes: expressions with binder names erased and binder infos set to
/// `default` (and, as `removeMData` does, metadata removed and `let` marked dependent),
/// interned in an overlay so that equal classes have equal ids.
struct Classes<'a> {
    local: Local<'a>,
    memo: FxHashMap<u32, ExprId>,
}

impl Classes<'_> {
    fn class(&mut self, t: &Frozen, e: ExprId) -> ExprId {
        if let Some(&c) = self.memo.get(&e.0) {
            return c;
        }
        let c = match t.expr_view(e) {
            ExprView::MData(_, b) => self.class(t, b),
            ExprView::App(f, a) => {
                let (f, a) = (self.class(t, f), self.class(t, a));
                self.local.mk_app(f, a)
            }
            ExprView::Lam(_, d, b, _) => {
                let (d, b) = (self.class(t, d), self.class(t, b));
                self.local
                    .mk_lam(NameId::ANONYMOUS, d, b, BinderInfo::Default)
            }
            ExprView::Pi(_, d, b, _) => {
                let (d, b) = (self.class(t, d), self.class(t, b));
                self.local
                    .mk_pi(NameId::ANONYMOUS, d, b, BinderInfo::Default)
            }
            ExprView::Let(_, ty, v, b, _) => {
                let (ty, v, b) = (self.class(t, ty), self.class(t, v), self.class(t, b));
                self.local.mk_let(NameId::ANONYMOUS, ty, v, b, false)
            }
            ExprView::Proj(s, i, b) => {
                let b = self.class(t, b);
                self.local.mk_proj(s, i, b)
            }
            // Leaves are their own class.
            _ => e,
        };
        self.memo.insert(e.0, c);
        c
    }
}

/// `subsumesInfo` (lean4 `src/Lean/Environment.lean`), with `Expr.eqv` through `classes`.
fn subsumes(
    t: &Frozen,
    classes: &mut Classes<'_>,
    map: &FxHashMap<NameId, CI>,
    c1: &CI,
    c2: &CI,
) -> bool {
    let (a, b) = (c1.cv(), c2.cv());
    if a.name != b.name
        || classes.class(t, a.ty) != classes.class(t, b.ty)
        || a.level_params != b.level_params
    {
        return false;
    }
    match (c1, c2) {
        (ConstantInfo::Thm { all: a1, .. }, ConstantInfo::Thm { all: a2, .. }) => a1 == a2,
        (ConstantInfo::Thm { all, .. }, ConstantInfo::Axiom { cv, is_unsafe }) => {
            all.as_slice() == [cv.name] && !is_unsafe
        }
        (ConstantInfo::Axiom { is_unsafe: u1, .. }, ConstantInfo::Axiom { is_unsafe: u2, .. }) => {
            u1 == u2 && is_prop_cheap(t, map, a.ty)
        }
        _ => false,
    }
}

/// `subsumesInfo.isPropCheap`.
fn is_prop_cheap(t: &Frozen, map: &FxHashMap<NameId, CI>, ty: ExprId) -> bool {
    let mut ty = ty;
    while let ExprView::Pi(_, _, body, _) = t.expr_view(ty) {
        ty = body;
    }
    let f = t.app_head(ty);
    let nargs = t.app_num_args(ty);
    let ExprView::Const(n, _) = t.expr_view(f) else {
        return false;
    };
    let Some(decl) = map.get(&n) else {
        return false;
    };
    let mut p = decl.cv().ty;
    for _ in 0..nargs {
        match t.expr_view(p) {
            ExprView::Pi(_, _, body, _) => p = body,
            _ => return false,
        }
    }
    matches!(t.expr_view(p), ExprView::Sort(l) if t.level_view(l) == LevelView::Zero)
}

/// Load the environment of `importModules modules`.
pub fn load(search: &SearchPath, modules: &[ModName]) -> Result<ExportEnv> {
    let closure = open_closure(search, modules)?;
    let githash = closure
        .first()
        .map(|m| m.image.parts()[0].header().githash.clone())
        .unwrap_or_default();
    let store = Store::new();
    let decoded: Vec<Vec<(NameId, CI)>> = closure
        .par_iter()
        .map_init(
            || store.builder(),
            |b, m| -> Result<Vec<(NameId, CI)>> {
                let mut sink = TermsSink(b);
                let mut dec = Decoder::new(&m.image, &mut sink);
                let mut v = Vec::with_capacity(m.data.constants.len());
                for (&n, &c) in m.data.const_names.iter().zip(&m.data.constants) {
                    let name = dec.name(n).map_err(|e| e.in_file(&m.path))?;
                    let ci = dec.constant(c).map_err(|e| e.in_file(&m.path))?;
                    v.push((name, ci));
                }
                Ok(v)
            },
        )
        .collect::<Result<_>>()?;
    let store = store.freeze();
    let capacity: usize = decoded.iter().map(|v| v.len()).sum();
    let nbuckets = (capacity * 4 / 3).next_power_of_two();
    let mut buckets: Vec<Vec<NameId>> = vec![Vec::new(); nbuckets];
    let mut constants: FxHashMap<NameId, CI> = FxHashMap::default();
    let mut classes = Classes {
        local: store.local(),
        memo: FxHashMap::default(),
    };
    for (mi, v) in decoded.into_iter().enumerate() {
        for (name, ci) in v {
            match constants.get(&name) {
                None => {
                    let h = store.name(name).hash();
                    buckets[(scramble_hash(h) as usize) & (nbuckets - 1)].push(name);
                    constants.insert(name, ci);
                }
                Some(prev) => {
                    if subsumes(&store, &mut classes, &constants, &ci, prev) {
                        constants.insert(name, ci);
                    } else if !subsumes(&store, &mut classes, &constants, prev, &ci) {
                        return Err(Error::Corrupt(format!(
                            "import failed, environment already contains '{}' (repeated in {})",
                            store.name_to_string(name),
                            crate::closure::mod_name_string(&closure[mi].name)
                        )));
                    }
                }
            }
        }
    }
    drop(classes);
    let order = buckets.into_iter().rev().flatten().collect();
    Ok(ExportEnv {
        store,
        constants,
        order,
        githash,
    })
}

/// A JSON value (objects keep their keys sorted when written, as Lean's `Json` does).
enum J {
    Num(u64),
    Bool(bool),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(&'static str, J)>),
}

/// `Json.escape` into `out`.
fn escape(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
}

fn write_json(j: &J, out: &mut String) {
    match j {
        J::Num(n) => out.push_str(&n.to_string()),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Str(s) => {
            out.push('"');
            escape(s, out);
            out.push('"');
        }
        J::Arr(v) => {
            out.push('[');
            for (i, x) in v.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_json(x, out);
            }
            out.push(']');
        }
        J::Obj(kvs) => {
            let mut idx: Vec<usize> = (0..kvs.len()).collect();
            idx.sort_by(|&a, &b| kvs[a].0.cmp(kvs[b].0));
            out.push('{');
            for (i, &k) in idx.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('"');
                escape(kvs[k].0, out);
                out.push_str("\":");
                write_json(&kvs[k].1, out);
            }
            out.push('}');
        }
    }
}

struct Exporter<'a, W: Write> {
    t: &'a Frozen,
    env: &'a FxHashMap<NameId, CI>,
    classes: Classes<'a>,
    opts: Options,
    names: FxHashMap<NameId, u64>,
    levels: FxHashMap<LevelId, u64>,
    exprs: FxHashMap<ExprId, u64>,
    visited: FxHashSet<NameId>,
    recursors: FxHashMap<NameId, Vec<NameId>>,
    out: W,
    line: String,
    nat: Option<NameId>,
    char_of_nat: Option<NameId>,
    string_of_list: Option<NameId>,
    eq: Option<NameId>,
    quot: [Option<NameId>; 4],
}

fn bi_str(bi: BinderInfo) -> &'static str {
    match bi {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    }
}

impl<W: Write> Exporter<'_, W> {
    fn emit(&mut self, j: J) -> Result<()> {
        self.line.clear();
        write_json(&j, &mut self.line);
        self.line.push('\n');
        self.out
            .write_all(self.line.as_bytes())
            .map_err(|e| Error::Io("stdout".into(), e))
    }

    fn name(&mut self, n: NameId) -> Result<u64> {
        if n == NameId::ANONYMOUS {
            return Ok(0);
        }
        if let Some(&i) = self.names.get(&n) {
            return Ok(i);
        }
        let j = match self.t.name_view(n) {
            NameView::Str(p, s) => {
                let pre = self.name(p)?;
                (
                    "str",
                    J::Obj(vec![
                        ("pre", J::Num(pre)),
                        ("str", J::Str(self.t.str(s).to_string())),
                    ]),
                )
            }
            NameView::Num(p, v) => {
                let pre = self.name(p)?;
                ("num", J::Obj(vec![("pre", J::Num(pre)), ("i", J::Num(v))]))
            }
            NameView::Anonymous => unreachable!(),
        };
        let idx = self.names.len() as u64 + 1;
        self.emit(J::Obj(vec![j, ("in", J::Num(idx))]))?;
        self.names.insert(n, idx);
        Ok(idx)
    }

    fn level(&mut self, l: LevelId) -> Result<u64> {
        if l == LevelId::ZERO {
            return Ok(0);
        }
        if let Some(&i) = self.levels.get(&l) {
            return Ok(i);
        }
        let j = match self.t.level_view(l) {
            LevelView::Succ(a) => ("succ", J::Num(self.level(a)?)),
            LevelView::Max(a, b) => {
                let a = self.level(a)?;
                ("max", J::Arr(vec![J::Num(a), J::Num(self.level(b)?)]))
            }
            LevelView::IMax(a, b) => {
                let a = self.level(a)?;
                ("imax", J::Arr(vec![J::Num(a), J::Num(self.level(b)?)]))
            }
            LevelView::Param(n) => ("param", J::Num(self.name(n)?)),
            LevelView::MVar(_) | LevelView::Zero => {
                return Err(corrupt("cannot export a universe metavariable"));
            }
        };
        let idx = self.levels.len() as u64 + 1;
        self.emit(J::Obj(vec![j, ("il", J::Num(idx))]))?;
        self.levels.insert(l, idx);
        Ok(idx)
    }

    /// `dumpUparams`: the names, then the levels `param n`.
    fn uparams(&mut self, ps: &[NameId]) -> Result<J> {
        let mut v = Vec::with_capacity(ps.len());
        for &p in ps {
            v.push(J::Num(self.name(p)?));
        }
        // `Level.param n` objects already exist in the store whenever they are used; build them in
        // an overlay otherwise.
        for &p in ps {
            let l = self.classes.local.mk_param(p);
            if l.is_local() {
                // A parameter never used as a level in the store: give it its index all the same.
                self.local_param_level(p)?;
            } else {
                self.level(l)?;
            }
        }
        Ok(J::Arr(v))
    }

    fn local_param_level(&mut self, p: NameId) -> Result<()> {
        // Keyed by the overlay id (distinct from every store id).
        let l = self.classes.local.mk_param(p);
        if self.levels.contains_key(&l) {
            return Ok(());
        }
        let n = self.name(p)?;
        let idx = self.levels.len() as u64 + 1;
        self.emit(J::Obj(vec![("param", J::Num(n)), ("il", J::Num(idx))]))?;
        self.levels.insert(l, idx);
        Ok(())
    }

    fn names(&mut self, ns: &[NameId]) -> Result<J> {
        let mut v = Vec::with_capacity(ns.len());
        for &n in ns {
            v.push(J::Num(self.name(n)?));
        }
        Ok(J::Arr(v))
    }

    /// `dumpExpr` (metadata removed: `removeMData`, then `dumpExprAux`).
    fn expr(&mut self, e: ExprId) -> Result<u64> {
        let t = self.t;
        // `removeMData`: metadata is skipped wherever it occurs.
        let mut e = e;
        while let ExprView::MData(_, b) = t.expr_view(e) {
            e = b;
        }
        let class = self.classes.class(t, e);
        if let Some(&i) = self.exprs.get(&class) {
            return Ok(i);
        }
        let j = match t.expr_view(e) {
            ExprView::BVar(i) => ("bvar", J::Num(u64::from(i))),
            ExprView::NatSmall(_) | ExprView::NatBig(_) => {
                self.dep_if_new(self.nat)?;
                let s = match t.expr_view(e) {
                    ExprView::NatSmall(v) => v.to_string(),
                    ExprView::NatBig(n) => t.nat(n).to_string(),
                    _ => unreachable!(),
                };
                ("natVal", J::Str(s))
            }
            ExprView::Str(s) => {
                self.dep_if_new(self.char_of_nat)?;
                self.dep_if_new(self.string_of_list)?;
                ("strVal", J::Str(t.str(s).to_string()))
            }
            ExprView::Sort(l) => ("sort", J::Num(self.level(l)?)),
            ExprView::Const(n, ls) => {
                let name = self.name(n)?;
                let mut us = Vec::new();
                for &l in t.levels(ls) {
                    us.push(J::Num(self.level(l)?));
                }
                (
                    "const",
                    J::Obj(vec![("name", J::Num(name)), ("us", J::Arr(us))]),
                )
            }
            ExprView::App(f, a) => {
                let f = self.expr(f)?;
                let a = self.expr(a)?;
                ("app", J::Obj(vec![("fn", J::Num(f)), ("arg", J::Num(a))]))
            }
            ExprView::Lam(n, d, b, bi) | ExprView::Pi(n, d, b, bi) => {
                let key = if matches!(t.expr_view(e), ExprView::Lam(..)) {
                    "lam"
                } else {
                    "forallE"
                };
                let name = self.name(n)?;
                let d = self.expr(d)?;
                let b = self.expr(b)?;
                (
                    key,
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("type", J::Num(d)),
                        ("body", J::Num(b)),
                        ("binderInfo", J::Str(bi_str(bi).into())),
                    ]),
                )
            }
            ExprView::Let(n, ty, v, b, _) => {
                let name = self.name(n)?;
                let ty = self.expr(ty)?;
                let v = self.expr(v)?;
                let b = self.expr(b)?;
                (
                    "letE",
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("type", J::Num(ty)),
                        ("value", J::Num(v)),
                        ("body", J::Num(b)),
                        // `removeMData` normalizes `nonDep` to false.
                        ("nondep", J::Bool(false)),
                    ]),
                )
            }
            ExprView::Proj(s, i, b) => {
                let s = self.name(s)?;
                let b = self.expr(b)?;
                (
                    "proj",
                    J::Obj(vec![
                        ("typeName", J::Num(s)),
                        ("idx", J::Num(u64::from(i))),
                        ("struct", J::Num(b)),
                    ]),
                )
            }
            ExprView::FVar(_) | ExprView::MVar(_) => {
                return Err(corrupt("cannot export free variables or metavariables"));
            }
            ExprView::MData(..) => unreachable!(),
        };
        let idx = self.exprs.len() as u64;
        self.emit(J::Obj(vec![j, ("ie", J::Num(idx))]))?;
        self.exprs.insert(class, idx);
        Ok(idx)
    }

    fn dep_if_new(&mut self, c: Option<NameId>) -> Result<()> {
        if let Some(c) = c
            && !self.visited.contains(&c)
            && self.env.contains_key(&c)
        {
            self.constant(c)?;
        }
        Ok(())
    }

    /// `dumpDeps`: the constants of `e` in `getUsedConstants` order.
    fn deps(&mut self, e: ExprId) -> Result<()> {
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut consts: Vec<NameId> = Vec::new();
        let mut seen_consts: FxHashSet<NameId> = FxHashSet::default();
        let t = self.t;
        // Pre-order, children left to right: binder domain before body, function before
        // argument, a projection's structure name before its argument.
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e.0) {
                continue;
            }
            match t.expr_view(e) {
                ExprView::Pi(_, d, b, _) | ExprView::Lam(_, d, b, _) => {
                    stack.push(b);
                    stack.push(d);
                }
                ExprView::MData(_, b) => stack.push(b),
                ExprView::Let(_, ty, v, b, _) => {
                    stack.push(b);
                    stack.push(v);
                    stack.push(ty);
                }
                ExprView::App(f, a) => {
                    stack.push(a);
                    stack.push(f);
                }
                ExprView::Proj(s, _, b) => {
                    stack.push(b);
                    if seen_consts.insert(s) {
                        consts.push(s);
                    }
                }
                ExprView::Const(c, _) => {
                    if seen_consts.insert(c) {
                        consts.push(c);
                    }
                }
                _ => {}
            }
        }
        for c in consts {
            self.constant(c)?;
        }
        Ok(())
    }

    fn lookup(&self, c: NameId) -> Option<&CI> {
        self.env.get(&c)
    }

    fn is_unsafe(ci: &CI) -> bool {
        ci.is_unsafe()
    }

    /// `dumpConstant`.
    fn constant(&mut self, c: NameId) -> Result<()> {
        let Some(ci) = self.lookup(c).cloned() else {
            if self.opts.ignore_missing {
                return Ok(());
            }
            return Err(Error::Corrupt(format!(
                "Constant {} not found in environment.",
                self.t.name_to_string(c)
            )));
        };
        if (Self::is_unsafe(&ci) && !self.opts.export_unsafe) || self.visited.contains(&c) {
            return Ok(());
        }
        self.visited.insert(c);
        match &ci {
            ConstantInfo::Axiom { cv, is_unsafe } => {
                self.deps(cv.ty)?;
                let name = self.name(cv.name)?;
                let lps = self.uparams(&cv.level_params)?;
                let ty = self.expr(cv.ty)?;
                self.emit(J::Obj(vec![(
                    "axiom",
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("levelParams", lps),
                        ("type", J::Num(ty)),
                        ("isUnsafe", J::Bool(*is_unsafe)),
                    ]),
                )]))?;
            }
            ConstantInfo::Defn {
                cv,
                value,
                hints,
                safety,
                all,
            } => {
                self.deps(cv.ty)?;
                self.deps(*value)?;
                let name = self.name(cv.name)?;
                let lps = self.uparams(&cv.level_params)?;
                let ty = self.expr(cv.ty)?;
                let v = self.expr(*value)?;
                let hints = match hints {
                    ReducibilityHints::Opaque => J::Str("opaque".into()),
                    ReducibilityHints::Abbrev => J::Str("abbrev".into()),
                    ReducibilityHints::Regular(h) => {
                        J::Obj(vec![("regular", J::Num(u64::from(*h)))])
                    }
                };
                let safety = J::Str(
                    match safety {
                        DefinitionSafety::Unsafe => "unsafe",
                        DefinitionSafety::Safe => "safe",
                        DefinitionSafety::Partial => "partial",
                    }
                    .into(),
                );
                let all = self.names(all)?;
                self.emit(J::Obj(vec![(
                    "def",
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("levelParams", lps),
                        ("type", J::Num(ty)),
                        ("value", J::Num(v)),
                        ("hints", hints),
                        ("safety", safety),
                        ("all", all),
                    ]),
                )]))?;
            }
            ConstantInfo::Opaque {
                cv,
                value,
                is_unsafe,
                all,
            } => {
                self.deps(cv.ty)?;
                self.deps(*value)?;
                let name = self.name(cv.name)?;
                let lps = self.uparams(&cv.level_params)?;
                let ty = self.expr(cv.ty)?;
                let v = self.expr(*value)?;
                let all = self.names(all)?;
                self.emit(J::Obj(vec![(
                    "opaque",
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("levelParams", lps),
                        ("type", J::Num(ty)),
                        ("value", J::Num(v)),
                        ("all", all),
                        ("isUnsafe", J::Bool(*is_unsafe)),
                    ]),
                )]))?;
            }
            ConstantInfo::Thm { cv, value, all } => {
                self.deps(cv.ty)?;
                self.deps(*value)?;
                let name = self.name(cv.name)?;
                let lps = self.uparams(&cv.level_params)?;
                let ty = self.expr(cv.ty)?;
                let v = self.expr(*value)?;
                let all = self.names(all)?;
                self.emit(J::Obj(vec![(
                    "thm",
                    J::Obj(vec![
                        ("name", J::Num(name)),
                        ("levelParams", lps),
                        ("type", J::Num(ty)),
                        ("value", J::Num(v)),
                        ("all", all),
                    ]),
                )]))?;
            }
            ConstantInfo::Quot { .. } => {
                // The whole package, after `Eq`.
                if let Some(eq) = self.eq {
                    self.constant(eq)?;
                } else if !self.opts.ignore_missing {
                    return Err(corrupt("Constant Eq not found in environment."));
                }
                for q in self.quot {
                    let Some(q) = q else {
                        if self.opts.ignore_missing {
                            return Ok(());
                        }
                        return Err(corrupt("a quotient constant is not in the environment"));
                    };
                    let Some(ConstantInfo::Quot { cv, kind }) = self.lookup(q).cloned() else {
                        if self.opts.ignore_missing {
                            return Ok(());
                        }
                        return Err(corrupt("a quotient constant is not in the environment"));
                    };
                    self.visited.insert(q);
                    let name = self.name(cv.name)?;
                    let lps = self.uparams(&cv.level_params)?;
                    let ty = self.expr(cv.ty)?;
                    let kind = match kind {
                        QuotKind::Type => "type",
                        QuotKind::Ctor => "ctor",
                        QuotKind::Lift => "lift",
                        QuotKind::Ind => "ind",
                    };
                    self.emit(J::Obj(vec![(
                        "quot",
                        J::Obj(vec![
                            ("name", J::Num(name)),
                            ("levelParams", lps),
                            ("type", J::Num(ty)),
                            ("kind", J::Str(kind.into())),
                        ]),
                    )]))?;
                }
            }
            ConstantInfo::Induct {
                all: base_all,
                cv: base_cv,
                ..
            } => {
                self.inductive(base_cv.name, base_all)?;
            }
            ConstantInfo::Ctor { induct, .. } => self.constant(*induct)?,
            ConstantInfo::Rec { all, .. } => {
                for &i in all.clone().iter() {
                    self.constant(i)?;
                }
            }
        }
        Ok(())
    }

    fn inductive(&mut self, base: NameId, all: &[NameId]) -> Result<()> {
        let missing = |s: &Self, n: NameId| {
            Error::Corrupt(format!(
                "Constant {} not found in environment.",
                s.t.name_to_string(n)
            ))
        };
        let mut types: Vec<CI> = Vec::new();
        let mut ctors: Vec<CI> = Vec::new();
        let mut rec_names: Vec<NameId> = Vec::new();
        for &ind in all {
            let ci = self
                .lookup(ind)
                .cloned()
                .ok_or_else(|| missing(self, ind))?;
            let ConstantInfo::Induct { ctors: cs, cv, .. } = &ci else {
                return Err(corrupt("expected an inductive type"));
            };
            for &c in cs {
                let cc = self.lookup(c).cloned().ok_or_else(|| missing(self, c))?;
                if !matches!(cc, ConstantInfo::Ctor { .. }) {
                    return Err(corrupt("Expected a `ConstantInfo.ctorInfo`."));
                }
                ctors.push(cc);
            }
            self.visited.insert(ind);
            let ty = cv.ty;
            types.push(ci.clone());
            self.deps(ty)?;
            if let Some(rs) = self.recursors.get(&base) {
                for &r in rs {
                    if !rec_names.contains(&r) {
                        rec_names.push(r);
                    }
                }
            }
        }
        // `NameSet` order.
        let t = self.t;
        rec_names.sort_by(|&a, &b| name_quick_cmp(t, a, b));
        for c in &ctors {
            self.visited.insert(*c.name());
            self.deps(c.cv().ty)?;
        }
        let mut recs: Vec<CI> = Vec::new();
        for &r in &rec_names {
            let rc = self.lookup(r).cloned().ok_or_else(|| missing(self, r))?;
            if !matches!(rc, ConstantInfo::Rec { .. }) {
                return Err(corrupt("expected a `constantinfo.recinfo`."));
            }
            recs.push(rc);
        }
        for r in &recs {
            self.visited.insert(*r.name());
            self.deps(r.cv().ty)?;
        }
        for r in &recs {
            if let ConstantInfo::Rec { rules, .. } = r {
                for rule in rules {
                    self.deps(rule.rhs)?;
                }
            }
        }
        let mut types_j = Vec::new();
        for ty in &types {
            let ConstantInfo::Induct {
                cv,
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
            } = ty
            else {
                unreachable!()
            };
            let name = self.name(cv.name)?;
            let lps = self.uparams(&cv.level_params)?;
            let tyi = self.expr(cv.ty)?;
            let all = self.names(all)?;
            let cs = self.names(ctors)?;
            types_j.push(J::Obj(vec![
                ("name", J::Num(name)),
                ("levelParams", lps),
                ("type", J::Num(tyi)),
                ("numParams", J::Num(*num_params)),
                ("numIndices", J::Num(*num_indices)),
                ("all", all),
                ("ctors", cs),
                ("numNested", J::Num(*num_nested)),
                ("isRec", J::Bool(*is_rec)),
                ("isReflexive", J::Bool(*is_reflexive)),
                ("isUnsafe", J::Bool(*is_unsafe)),
            ]));
        }
        let mut ctors_j = Vec::new();
        for c in &ctors {
            let ConstantInfo::Ctor {
                cv,
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            } = c
            else {
                unreachable!()
            };
            let name = self.name(cv.name)?;
            let lps = self.uparams(&cv.level_params)?;
            let tyi = self.expr(cv.ty)?;
            let ind = self.name(*induct)?;
            ctors_j.push(J::Obj(vec![
                ("name", J::Num(name)),
                ("levelParams", lps),
                ("type", J::Num(tyi)),
                ("induct", J::Num(ind)),
                ("cidx", J::Num(*cidx)),
                ("numParams", J::Num(*num_params)),
                ("numFields", J::Num(*num_fields)),
                ("isUnsafe", J::Bool(*is_unsafe)),
            ]));
        }
        let mut recs_j = Vec::new();
        for r in &recs {
            let ConstantInfo::Rec {
                cv,
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            } = r
            else {
                unreachable!()
            };
            let name = self.name(cv.name)?;
            let lps = self.uparams(&cv.level_params)?;
            let tyi = self.expr(cv.ty)?;
            let all = self.names(all)?;
            let mut rules_j = Vec::new();
            for RecursorRule { ctor, nfields, rhs } in rules {
                let c = self.name(*ctor)?;
                let rhs = self.expr(*rhs)?;
                rules_j.push(J::Obj(vec![
                    ("ctor", J::Num(c)),
                    ("nfields", J::Num(*nfields)),
                    ("rhs", J::Num(rhs)),
                ]));
            }
            recs_j.push(J::Obj(vec![
                ("name", J::Num(name)),
                ("levelParams", lps),
                ("type", J::Num(tyi)),
                ("all", all),
                ("numParams", J::Num(*num_params)),
                ("numIndices", J::Num(*num_indices)),
                ("numMotives", J::Num(*num_motives)),
                ("numMinors", J::Num(*num_minors)),
                ("rules", J::Arr(rules_j)),
                ("k", J::Bool(*k)),
                ("isUnsafe", J::Bool(*is_unsafe)),
            ]));
        }
        self.emit(J::Obj(vec![(
            "inductive",
            J::Obj(vec![
                ("types", J::Arr(types_j)),
                ("ctors", J::Arr(ctors_j)),
                ("recs", J::Arr(recs_j)),
            ]),
        )]))
    }
}

/// Write the export of `constants` (every non-internal constant of the environment if `None`)
/// to `out`.
pub fn export(
    env: &ExportEnv,
    constants: Option<&[NameId]>,
    opts: Options,
    out: impl Write,
) -> Result<()> {
    let t = &env.store;
    let lookup = |s: &str| {
        let mut l = t.local();
        let n = l.mk_name_from_dotted(s);
        (!n.is_local() && env.constants.contains_key(&n)).then_some(n)
    };
    let mut recursors: FxHashMap<NameId, Vec<NameId>> = FxHashMap::default();
    for ci in env.constants.values() {
        if let ConstantInfo::Rec { cv, all, .. } = ci {
            for &i in all {
                recursors.entry(i).or_default().push(cv.name);
            }
        }
    }
    let mut ex = Exporter {
        t,
        env: &env.constants,
        classes: Classes {
            local: t.local(),
            memo: FxHashMap::default(),
        },
        opts,
        names: FxHashMap::default(),
        levels: FxHashMap::default(),
        exprs: FxHashMap::default(),
        visited: FxHashSet::default(),
        recursors,
        out,
        line: String::new(),
        nat: lookup("Nat"),
        char_of_nat: lookup("Char.ofNat"),
        string_of_list: lookup("String.ofList"),
        eq: lookup("Eq"),
        quot: [
            lookup("Quot"),
            lookup("Quot.mk"),
            lookup("Quot.lift"),
            lookup("Quot.ind"),
        ],
    };
    ex.emit(J::Obj(vec![(
        "meta",
        J::Obj(vec![
            (
                "exporter",
                J::Obj(vec![
                    ("name", J::Str("lean4export".into())),
                    ("version", J::Str("3.1.0".into())),
                ]),
            ),
            (
                "lean",
                J::Obj(vec![
                    ("version", J::Str("4.36.0".into())),
                    ("githash", J::Str(env.githash.clone())),
                ]),
            ),
            ("format", J::Obj(vec![("version", J::Str("3.1.0".into()))])),
        ]),
    )]))?;
    let all: Vec<NameId> = match constants {
        Some(cs) => cs.to_vec(),
        None => env
            .order
            .iter()
            .copied()
            .filter(|&n| !is_internal(t, n))
            .collect(),
    };
    for c in all {
        ex.constant(c)?;
    }
    ex.out.flush().map_err(|e| Error::Io("stdout".into(), e))
}
