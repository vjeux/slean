//! `slean export`: the lean4export NDJSON of declarations read from `.olean` files, as the
//! toolchain's `leanexport` writes it (port of lean4 `src/LeanExport/Basic.lean` and
//! `src/LeanExport.lean`, v4.37.0), byte for byte.
//!
//! What has to be reproduced exactly:
//! - the environment `importModules` builds: modules in `importModulesCore` order, constants
//!   by name with `finalizeImport`'s duplicate rule;
//! - without explicit constants, the order of `env.constants.toList` (`ConstMap.toList`, lean4
//!   src/Lean/ConstMap.lean): `ConstMap.fold` consed into a list, so the fold reversed. The fold
//!   walks `map₁`, the modules' prefix trees merged by `ImportedConsts.mergeModuleTreesLazy`
//!   (src/Lean/ConstTrie.lean), in pre-order (see [`ConstTries`]);
//! - the numbering: names, levels and expressions get an index when first printed, children
//!   first, and expressions are shared up to `Expr.eqv` (binder names and binder infos are
//!   ignored, so an expression keeps the binders of its first occurrence);
//! - the traversal: dependencies in `Expr.getUsedConstants` order, inductive blocks with their
//!   constructors and recursors (recursors in `NameSet` order, by `Name.quickCmp`), quotients as
//!   a package after `Eq`, the dependencies of literals (`Nat`, `Char.ofNat`, `String.ofList`);
//! - JSON: object keys sorted, Lean's string escapes (`crate::ndjson::write`, the format's one
//!   writer, spec 014 FR11).

use crate::closure::{ModName, SearchPath, open_closure};
use crate::decode::{
    ConstantInfo, Decoder, DefinitionSafety, QuotKind, RecursorRule, ReducibilityHints,
};
use crate::error::{Error, Result, corrupt};
use crate::image::{Image, Ptr};
use crate::module::ModuleData;
use crate::ndjson::write as w;
use crate::term::TermsSink;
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

/// A module's `constTrie? : Option (ConstTrie ConstantInfo)` (lean4 src/Lean/ConstTrie.lean,
/// v4.37), which `writeModule` sets: node `i`'s key, whether it holds a constant, and its
/// children, in the order stored (by key hash).
struct ModTrie {
    nodes: Vec<TrieNode>,
}

struct TrieNode {
    key: NameId,
    val: bool,
    children: Vec<u32>,
}

impl ModTrie {
    fn read<S: crate::decode::TermSink<Name = NameId>>(
        img: &Image,
        dec: &mut Decoder<'_, S>,
        data: &ModuleData,
    ) -> Result<ModTrie> {
        let some = match data.const_tries {
            Some((t, _)) if !t.is_scalar() => t,
            _ => return Err(corrupt("a module without its constTrie?")),
        };
        let mut trie = ModTrie { nodes: Vec::new() };
        trie.node(img, dec, img.obj(some)?.field(0)?)?;
        Ok(trie)
    }

    /// Decodes the node at `p` (`leaf key val` is constructor 0, `inner key children` 1, `node key
    /// val children` 2) and its subtree; returns its index.
    fn node<S: crate::decode::TermSink<Name = NameId>>(
        &mut self,
        img: &Image,
        dec: &mut Decoder<'_, S>,
        p: Ptr,
    ) -> Result<u32> {
        let o = img.obj(p)?;
        let (val, children) = match o.tag() {
            0 => (true, None),
            1 => (false, Some(o.field(1)?)),
            2 => (true, Some(o.field(2)?)),
            t => return Err(corrupt(format!("ConstTrie constructor {t} at {p:?}"))),
        };
        let key = dec.name(o.field(0)?)?;
        let i = self.nodes.len();
        self.nodes.push(TrieNode {
            key,
            val,
            children: Vec::new(),
        });
        if let Some(cs) = children {
            let mut kids = Vec::new();
            for c in img.array(cs)? {
                kids.push(self.node(img, dec, c)?);
            }
            self.nodes[i].children = kids;
        }
        Ok(i as u32)
    }
}

/// The modules' prefix trees, in module order, as `finalizeImport` merges them into `map₁`
/// (`ImportedConsts.mergeModuleTreesLazy`, lean4 src/Lean/ConstTrie.lean).
struct ConstTries<'a> {
    t: &'a Frozen,
    tries: &'a [ModTrie],
}

impl ConstTries<'_> {
    /// `map₁.foldl`'s order: `ImportedTree.foldlM` over the merged root.
    fn fold(&self) -> Vec<NameId> {
        let roots: Vec<(usize, u32)> = (0..self.tries.len()).map(|m| (m, 0)).collect();
        let mut out = Vec::new();
        self.merged(&roots, &mut out);
        out
    }

    fn node(&self, (m, i): (usize, u32)) -> &TrieNode {
        &self.tries[m].nodes[i as usize]
    }

    /// `ConstTrie.foldlM` over a subtree of one module (`.mod`): the node's constant, then its
    /// children's subtrees.
    fn module_subtree(&self, n: (usize, u32), out: &mut Vec<NameId>) {
        let node = self.node(n);
        if node.val {
            out.push(node.key);
        }
        for &c in &node.children {
            self.module_subtree((n.0, c), out);
        }
    }

    /// `mergeLazy` over the nodes of several modules for one prefix (`cands`, in module order),
    /// folded: one module's node is its own subtree; otherwise the entry (the name, if one of them
    /// declares it: `resolve` only picks which declaration), then `foldChildGroups`' children.
    fn merged(&self, cands: &[(usize, u32)], out: &mut Vec<NameId>) {
        if let [one] = cands {
            return self.module_subtree(*one, out);
        }
        if let Some(&n) = cands.iter().find(|&&n| self.node(n).val) {
            out.push(self.node(n).key);
        }
        // Every candidate's children sorted by (key hash, module index). Lean's `qsort` is not
        // stable, but the module index breaks every tie except two children of one module with
        // equal key hashes.
        let mut all: Vec<(u64, usize, u32)> = Vec::new();
        for &(m, i) in cands {
            for &c in &self.node((m, i)).children {
                all.push((self.t.name(self.node((m, c)).key).hash(), m, c));
            }
        }
        all.sort_by_key(|&(h, m, _)| (h, m));
        let mut idx = 0;
        while idx < all.len() {
            let h = all[idx].0;
            let end = idx + all[idx..].iter().take_while(|x| x.0 == h).count();
            if end - idx == 1 {
                self.module_subtree((all[idx].1, all[idx].2), out);
            } else {
                // `gather`: the run of equal hashes, partitioned by key (`lastPartEq` with each
                // group's first child) in order of first appearance; `flush`es the groups in order.
                let mut groups: Vec<Vec<(usize, u32)>> = Vec::new();
                for &(_, m, c) in &all[idx..end] {
                    let key = self.node((m, c)).key;
                    match groups
                        .iter()
                        .position(|g| self.last_part_eq(self.node(g[0]).key, key))
                    {
                        Some(gi) => groups[gi].push((m, c)),
                        None => groups.push(vec![(m, c)]),
                    }
                }
                for g in &groups {
                    self.merged(g, out);
                }
            }
            idx = end;
        }
    }

    /// `ConstTrie.lastPartEq`: the names' final components agree.
    fn last_part_eq(&self, a: NameId, b: NameId) -> bool {
        match (self.t.name_view(a), self.t.name_view(b)) {
            (NameView::Str(_, s), NameView::Str(_, r)) => self.t.str(s) == self.t.str(r),
            (NameView::Num(_, v), NameView::Num(_, w)) => v == w,
            (NameView::Anonymous, NameView::Anonymous) => true,
            _ => false,
        }
    }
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
<<<<<<< branch
    let decoded: Vec<(Vec<(NameId, CI)>, ModTrie)> = closure
        .par_iter()
        .map_init(
            || store.builder(),
            |b, m| -> Result<(Vec<(NameId, CI)>, ModTrie)> {
                let mut sink = TermsSink(b);
                let mut dec = Decoder::new(&m.image, &mut sink);
                let mut v = Vec::with_capacity(m.data.constants.len());
                for (&n, &c) in m.data.const_names.iter().zip(&m.data.constants) {
                    let name = dec.name(n).map_err(|e| e.in_file(&m.path))?;
                    let ci = dec.constant(c).map_err(|e| e.in_file(&m.path))?;
                    v.push((name, ci));
                }
                let trie =
                    ModTrie::read(&m.image, &mut dec, &m.data).map_err(|e| e.in_file(&m.path))?;
                Ok((v, trie))
            },
        )
        .collect::<Result<_>>()?;
||||||| base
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
=======
    // On the threads the process's budget lends as the decoding gains from them (spec 010 FR58),
    // not on rayon's global pool, which sized itself from the processors.
    let decoded: Vec<Vec<(NameId, CI)>> = slean_base::concurrency::par_map_init_with_mem(
        closure.len(),
        0,
        || store.builder(),
        |b, i| -> Result<Vec<(NameId, CI)>> {
            let m = &closure[i];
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
    .into_iter()
    .collect::<Result<_>>()?;
>>>>>>> main
    let store = store.freeze();
    let (decoded, tries): (Vec<_>, Vec<_>) = decoded.into_iter().unzip();
    let mut constants: FxHashMap<NameId, CI> = FxHashMap::default();
    let mut classes = Classes {
        local: store.local(),
        memo: FxHashMap::default(),
    };
    for (mi, v) in decoded.into_iter().enumerate() {
        for (name, ci) in v {
            match constants.get(&name) {
                None => {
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
    let mut order = ConstTries {
        t: &store,
        tries: &tries,
    }
    .fold();
    order.reverse();
    Ok(ExportEnv {
        store,
        constants,
        order,
        githash,
    })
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
    /// The line being written (`crate::ndjson::write`), kept to reuse its allocation.
    line: Vec<u8>,
    nat: Option<NameId>,
    char_of_nat: Option<NameId>,
    string_of_list: Option<NameId>,
    eq: Option<NameId>,
    quot: [Option<NameId>; 4],
}

/// The term store's binder info as `slean_ndjson`'s (both number them as Lean does).
fn ndjson_bi(bi: BinderInfo) -> crate::ndjson::BinderInfo {
    match bi {
        BinderInfo::Default => crate::ndjson::BinderInfo::Default,
        BinderInfo::Implicit => crate::ndjson::BinderInfo::Implicit,
        BinderInfo::StrictImplicit => crate::ndjson::BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit => crate::ndjson::BinderInfo::InstImplicit,
    }
}

/// A constant's `name`, `levelParams` and `type` indices.
struct Header {
    name: u64,
    level_params: Vec<u64>,
    ty: u64,
}

impl Header {
    fn cval(&self) -> w::Cval<'_> {
        w::Cval {
            name: self.name,
            level_params: &self.level_params,
            ty: self.ty,
        }
    }
}

impl<W: Write> Exporter<'_, W> {
    /// Writes the line `f` writes (lean4export's record, `crate::ndjson::write`) and its newline.
    fn emit(&mut self, f: impl FnOnce(&mut Vec<u8>)) -> Result<()> {
        self.line.clear();
        f(&mut self.line);
        self.line.push(b'\n');
        self.out
            .write_all(&self.line)
            .map_err(|e| Error::Io("stdout".into(), e))
    }

    fn name(&mut self, n: NameId) -> Result<u64> {
        if n == NameId::ANONYMOUS {
            return Ok(0);
        }
        if let Some(&i) = self.names.get(&n) {
            return Ok(i);
        }
        let t = self.t;
        let idx = match t.name_view(n) {
            NameView::Str(p, s) => {
                let pre = self.name(p)?;
                let idx = self.names.len() as u64 + 1;
                self.emit(|o| w::name_str(o, idx, pre, t.str(s)))?;
                idx
            }
            NameView::Num(p, v) => {
                let pre = self.name(p)?;
                let idx = self.names.len() as u64 + 1;
                self.emit(|o| w::name_num(o, idx, pre, w::Num::Small(v)))?;
                idx
            }
            NameView::Anonymous => unreachable!(),
        };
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
        enum L {
            Succ(u64),
            Max(bool, u64, u64),
            Param(u64),
        }
        let r = match self.t.level_view(l) {
            LevelView::Succ(a) => L::Succ(self.level(a)?),
            LevelView::Max(a, b) => {
                let a = self.level(a)?;
                L::Max(false, a, self.level(b)?)
            }
            LevelView::IMax(a, b) => {
                let a = self.level(a)?;
                L::Max(true, a, self.level(b)?)
            }
            LevelView::Param(n) => L::Param(self.name(n)?),
            LevelView::MVar(_) | LevelView::Zero => {
                return Err(corrupt("cannot export a universe metavariable"));
            }
        };
        let idx = self.levels.len() as u64 + 1;
        self.emit(|o| match r {
            L::Succ(a) => w::level_succ(o, idx, a),
            L::Max(imax, a, b) => w::level_max(o, idx, imax, a, b),
            L::Param(n) => w::level_param(o, idx, n),
        })?;
        self.levels.insert(l, idx);
        Ok(idx)
    }

    /// `dumpUparams`: the names, then the levels `param n`; the names' indices.
    fn uparams(&mut self, ps: &[NameId]) -> Result<Vec<u64>> {
        let mut v = Vec::with_capacity(ps.len());
        for &p in ps {
            v.push(self.name(p)?);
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
        Ok(v)
    }

    fn local_param_level(&mut self, p: NameId) -> Result<()> {
        // Keyed by the overlay id (distinct from every store id).
        let l = self.classes.local.mk_param(p);
        if self.levels.contains_key(&l) {
            return Ok(());
        }
        let n = self.name(p)?;
        let idx = self.levels.len() as u64 + 1;
        self.emit(|o| w::level_param(o, idx, n))?;
        self.levels.insert(l, idx);
        Ok(())
    }

    fn names(&mut self, ns: &[NameId]) -> Result<Vec<u64>> {
        let mut v = Vec::with_capacity(ns.len());
        for &n in ns {
            v.push(self.name(n)?);
        }
        Ok(v)
    }

    /// `name`, `levelParams` and `type`, in that order.
    fn header(&mut self, cv: &crate::decode::ConstantVal<NameId, ExprId>) -> Result<Header> {
        let name = self.name(cv.name)?;
        let level_params = self.uparams(&cv.level_params)?;
        let ty = self.expr(cv.ty)?;
        Ok(Header {
            name,
            level_params,
            ty,
        })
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
        /// The record's fields, its children already dumped.
        enum R<'s> {
            BVar(u64),
            NatSmall(u64),
            NatBig(String),
            Str(&'s str),
            Sort(u64),
            Const(u64, Vec<u64>),
            App(u64, u64),
            Binder(bool, u64, u64, u64, crate::ndjson::BinderInfo),
            Let(u64, u64, u64, u64),
            Proj(u64, u64, u64),
        }
        let r = match t.expr_view(e) {
            ExprView::BVar(i) => R::BVar(u64::from(i)),
            ExprView::NatSmall(_) | ExprView::NatBig(_) => {
                self.dep_if_new(self.nat)?;
                match t.expr_view(e) {
                    ExprView::NatSmall(v) => R::NatSmall(v),
                    ExprView::NatBig(n) => R::NatBig(t.nat(n).to_string()),
                    _ => unreachable!(),
                }
            }
            ExprView::Str(s) => {
                self.dep_if_new(self.char_of_nat)?;
                self.dep_if_new(self.string_of_list)?;
                R::Str(t.str(s))
            }
            ExprView::Sort(l) => R::Sort(self.level(l)?),
            ExprView::Const(n, ls) => {
                let name = self.name(n)?;
                let mut us = Vec::new();
                for &l in t.levels(ls) {
                    us.push(self.level(l)?);
                }
                R::Const(name, us)
            }
            ExprView::App(f, a) => {
                let f = self.expr(f)?;
                let a = self.expr(a)?;
                R::App(f, a)
            }
            ExprView::Lam(n, d, b, bi) | ExprView::Pi(n, d, b, bi) => {
                let lam = matches!(t.expr_view(e), ExprView::Lam(..));
                let name = self.name(n)?;
                let d = self.expr(d)?;
                let b = self.expr(b)?;
                R::Binder(lam, name, d, b, ndjson_bi(bi))
            }
            ExprView::Let(n, ty, v, b, _) => {
                let name = self.name(n)?;
                let ty = self.expr(ty)?;
                let v = self.expr(v)?;
                let b = self.expr(b)?;
                R::Let(name, ty, v, b)
            }
            ExprView::Proj(s, i, b) => {
                let s = self.name(s)?;
                let b = self.expr(b)?;
                R::Proj(s, u64::from(i), b)
            }
            ExprView::FVar(_) | ExprView::MVar(_) => {
                return Err(corrupt("cannot export free variables or metavariables"));
            }
            ExprView::MData(..) => unreachable!(),
        };
        let idx = self.exprs.len() as u64;
        self.emit(|o| match r {
            R::BVar(i) => w::expr_bvar(o, idx, w::Num::Small(i)),
            R::NatSmall(v) => w::expr_nat(o, idx, w::Num::Small(v)),
            R::NatBig(d) => w::expr_nat(o, idx, w::Num::Digits(&d)),
            R::Str(s) => w::expr_str(o, idx, s),
            R::Sort(l) => w::expr_sort(o, idx, l),
            R::Const(n, us) => w::expr_const(o, idx, n, &us),
            R::App(f, a) => w::expr_app(o, idx, f, a),
            R::Binder(true, n, d, b, bi) => w::expr_lam(o, idx, n, d, b, bi),
            R::Binder(false, n, d, b, bi) => w::expr_pi(o, idx, n, d, b, bi),
            // `removeMData` normalizes `nonDep` to false.
            R::Let(n, ty, v, b) => w::expr_let(o, idx, n, ty, v, b, false),
            R::Proj(s, i, b) => w::expr_proj(o, idx, s, w::Num::Small(i), b),
        })?;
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
                ExprView::Const(c, _) if seen_consts.insert(c) => consts.push(c),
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
                let h = self.header(cv)?;
                self.emit(|o| w::axiom(o, &h.cval(), *is_unsafe))?;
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
                let h = self.header(cv)?;
                let v = self.expr(*value)?;
                let hints = match hints {
                    ReducibilityHints::Opaque => crate::ndjson::ReducibilityHints::Opaque,
                    ReducibilityHints::Abbrev => crate::ndjson::ReducibilityHints::Abbrev,
                    ReducibilityHints::Regular(h) => crate::ndjson::ReducibilityHints::Regular(*h),
                };
                let safety = match safety {
                    DefinitionSafety::Unsafe => crate::ndjson::DefinitionSafety::Unsafe,
                    DefinitionSafety::Safe => crate::ndjson::DefinitionSafety::Safe,
                    DefinitionSafety::Partial => crate::ndjson::DefinitionSafety::Partial,
                };
                let all = self.names(all)?;
                self.emit(|o| w::def(o, &h.cval(), v, hints, safety, &all))?;
            }
            ConstantInfo::Opaque {
                cv,
                value,
                is_unsafe,
                all,
            } => {
                self.deps(cv.ty)?;
                self.deps(*value)?;
                let h = self.header(cv)?;
                let v = self.expr(*value)?;
                let all = self.names(all)?;
                self.emit(|o| w::opaque(o, &h.cval(), v, &all, *is_unsafe))?;
            }
            ConstantInfo::Thm { cv, value, all } => {
                self.deps(cv.ty)?;
                self.deps(*value)?;
                let h = self.header(cv)?;
                let v = self.expr(*value)?;
                let all = self.names(all)?;
                self.emit(|o| w::thm(o, &h.cval(), v, &all))?;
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
                    let h = self.header(&cv)?;
                    let kind = match kind {
                        QuotKind::Type => crate::ndjson::QuotKind::Type,
                        QuotKind::Ctor => crate::ndjson::QuotKind::Ctor,
                        QuotKind::Lift => crate::ndjson::QuotKind::Lift,
                        QuotKind::Ind => crate::ndjson::QuotKind::Ind,
                    };
                    self.emit(|o| w::quot(o, &h.cval(), kind))?;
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
        struct TypeF {
            h: Header,
            num_params: u64,
            num_indices: u64,
            all: Vec<u64>,
            ctors: Vec<u64>,
            num_nested: u64,
            is_rec: bool,
            is_reflexive: bool,
            is_unsafe: bool,
        }
        let mut types_f = Vec::new();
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
            let h = self.header(cv)?;
            let all = self.names(all)?;
            let cs = self.names(ctors)?;
            types_f.push(TypeF {
                h,
                num_params: *num_params,
                num_indices: *num_indices,
                all,
                ctors: cs,
                num_nested: *num_nested,
                is_rec: *is_rec,
                is_reflexive: *is_reflexive,
                is_unsafe: *is_unsafe,
            });
        }
        struct CtorF {
            h: Header,
            induct: u64,
            cidx: u64,
            num_params: u64,
            num_fields: u64,
            is_unsafe: bool,
        }
        let mut ctors_f = Vec::new();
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
            let h = self.header(cv)?;
            let ind = self.name(*induct)?;
            ctors_f.push(CtorF {
                h,
                induct: ind,
                cidx: *cidx,
                num_params: *num_params,
                num_fields: *num_fields,
                is_unsafe: *is_unsafe,
            });
        }
        struct RecF {
            h: Header,
            all: Vec<u64>,
            num_params: u64,
            num_indices: u64,
            num_motives: u64,
            num_minors: u64,
            rules: Vec<(u64, u64, u64)>,
            k: bool,
            is_unsafe: bool,
        }
        let mut recs_f = Vec::new();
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
            let h = self.header(cv)?;
            let all = self.names(all)?;
            let mut rules_f = Vec::new();
            for RecursorRule { ctor, nfields, rhs } in rules {
                let c = self.name(*ctor)?;
                let rhs = self.expr(*rhs)?;
                rules_f.push((c, *nfields, rhs));
            }
            recs_f.push(RecF {
                h,
                all,
                num_params: *num_params,
                num_indices: *num_indices,
                num_motives: *num_motives,
                num_minors: *num_minors,
                rules: rules_f,
                k: *k,
                is_unsafe: *is_unsafe,
            });
        }
        let types_w: Vec<w::Inductive<'_>> = types_f
            .iter()
            .map(|t| w::Inductive {
                cval: t.h.cval(),
                num_params: w::Num::Small(t.num_params),
                num_indices: w::Num::Small(t.num_indices),
                all: &t.all,
                ctors: &t.ctors,
                num_nested: w::Num::Small(t.num_nested),
                is_rec: t.is_rec,
                is_reflexive: t.is_reflexive,
                is_unsafe: t.is_unsafe,
            })
            .collect();
        let ctors_w: Vec<w::Ctor<'_>> = ctors_f
            .iter()
            .map(|c| w::Ctor {
                cval: c.h.cval(),
                induct: c.induct,
                cidx: w::Num::Small(c.cidx),
                num_params: w::Num::Small(c.num_params),
                num_fields: w::Num::Small(c.num_fields),
                is_unsafe: c.is_unsafe,
            })
            .collect();
        let rules_w: Vec<Vec<w::Rule<'_>>> = recs_f
            .iter()
            .map(|r| {
                r.rules
                    .iter()
                    .map(|&(ctor, nfields, rhs)| w::Rule {
                        ctor,
                        nfields: w::Num::Small(nfields),
                        rhs,
                    })
                    .collect()
            })
            .collect();
        let recs_w: Vec<w::Recursor<'_>> = recs_f
            .iter()
            .zip(&rules_w)
            .map(|(r, rules)| w::Recursor {
                cval: r.h.cval(),
                all: &r.all,
                num_params: w::Num::Small(r.num_params),
                num_indices: w::Num::Small(r.num_indices),
                num_motives: w::Num::Small(r.num_motives),
                num_minors: w::Num::Small(r.num_minors),
                rules,
                k: r.k,
                is_unsafe: r.is_unsafe,
            })
            .collect();
        self.emit(|o| w::inductive(o, &types_w, &ctors_w, &recs_w))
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
        line: Vec::new(),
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
    ex.emit(|o| w::meta(o, slean_base::lean_release::VERSION, &env.githash))?;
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
