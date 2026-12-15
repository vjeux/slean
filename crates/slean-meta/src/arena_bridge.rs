//! Step 3, Phase 3.0, P1 prototype (perf-meta; Space memory slean/step3-phase30-design.md): the
//! Obj <-> slean-term bridge at the Meta core's boundary, with no native algorithm, to price the
//! bridge before anything native is written. Off unless `SLEAN_PROTO_META_BRIDGE` is set (a
//! prototype switch, not landed).
//!
//! At each outermost `whnf` / `whnfCore` / `isExprDefEq` entry (entries nested in one of them are
//! inside the native core of the design and cross nothing), it
//! - decodes the inputs into a per-thread slean-term overlay, through an address-keyed memo whose
//!   objects it keeps alive (an address is never reused while it keys the memo);
//! - syncs the metavariable context's `eAssignment` against the root it bound last: the same root
//!   costs nothing; otherwise a structural diff walks only the subtrees whose pointers differ and
//!   decodes the changed assignments' values (removed ones are dropped).
//!
//! With `SLEAN_PROTO_META_BRIDGE=stats`, the counters go to standard error at exit.

use crate::basic::{MetaM, MetaOps};
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::NameApi as _;
use lean_types::lean::expr::Expr;
use lean_types::lean::expr::{ExprApi as _, LiteralApi as _};
use lean_types::lean::level::LevelApi as _;
use slean_core::rt::views::*;
use slean_leanobj::fx::FxHashMap;
use slean_term::{
    BinderInfo as TBinderInfo, DataValue, ExprId, ExprView as TExprView, FVarId, Frozen, KVMap,
    LevelId, LevelView as TLevelView, Local, NameId, NameView as TNameView, NatValue, Store, Terms,
    TermsMut,
};
use std::cell::{Cell, RefCell};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// The prototype's switches, from `SLEAN_PROTO_META_BRIDGE` (a comma-separated list; set at all:
/// on).
#[derive(Clone, Copy)]
struct Mode {
    on: bool,
    /// Print the counters.
    stats: bool,
    /// Decode only the inputs' heads (what a native core that decodes on demand pays at entry).
    lazy: bool,
    /// At the outermost exit, decode a whnf result (the native core's own term).
    result: bool,
    /// ... and encode it back to an object (what handing it back costs).
    encode: bool,
    /// ... and check the encoding equal to the result.
    verify: bool,
    /// Cross only for inputs whnf can reduce (an application, constant, projection, let,
    /// metadata, metavariable or free variable); the rest return at once on the object side.
    filter: bool,
}

fn mode() -> Mode {
    static MODE: OnceLock<Mode> = OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("SLEAN_PROTO_META_BRIDGE") {
        Ok(v) => Mode {
            on: true,
            stats: v.contains("stats"),
            lazy: v.contains("lazy"),
            result: v.contains("result") || v.contains("encode") || v.contains("verify"),
            encode: v.contains("encode") || v.contains("verify"),
            verify: v.contains("verify"),
            filter: v.contains("filter"),
        },
        Err(_) => Mode {
            on: false,
            stats: false,
            lazy: false,
            result: false,
            encode: false,
            verify: false,
            filter: false,
        },
    })
}

/// The empty base every thread's overlay sits on (the design's frozen import store).
fn base() -> &'static Frozen {
    static BASE: OnceLock<Frozen> = OnceLock::new();
    BASE.get_or_init(|| Store::new().freeze())
}

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static BRIDGE: RefCell<Option<Bridge>> = const { RefCell::new(None) };
}

/// The counters, summed over threads.
static STATS: [AtomicU64; 12] = [const { AtomicU64::new(0) }; 12];
const S_ENTRIES: usize = 0;
const S_NODES_NEW: usize = 1;
const S_NODES_HIT: usize = 2;
const S_MCTX_SAME: usize = 3;
const S_MCTX_CHANGED: usize = 4;
const S_ASSIGN_ADDED: usize = 5;
const S_ASSIGN_REMOVED: usize = 6;
const S_DIFF_NODES: usize = 7;
const S_NESTED: usize = 8;
const S_RESULTS: usize = 9;
const S_ENC_REUSED: usize = 10;
const S_ENC_BUILT: usize = 11;

fn bump(i: usize, n: u64) {
    if mode().stats {
        STATS[i].fetch_add(n, Ordering::Relaxed);
    }
}

/// Prints the counters (`SLEAN_PROTO_META_BRIDGE=stats`), once, at exit.
fn report() {
    let g = |i: usize| STATS[i].load(Ordering::Relaxed);
    eprintln!(
        "meta-bridge: entries={} nested={} nodes_new={} nodes_hit={} mctx_same={} mctx_changed={} assign_added={} assign_removed={} diff_nodes={} results={} enc_reused={} enc_built={}",
        g(S_ENTRIES),
        g(S_NESTED),
        g(S_NODES_NEW),
        g(S_NODES_HIT),
        g(S_MCTX_SAME),
        g(S_MCTX_CHANGED),
        g(S_ASSIGN_ADDED),
        g(S_ASSIGN_REMOVED),
        g(S_DIFF_NODES),
        g(S_RESULTS),
        g(S_ENC_REUSED),
        g(S_ENC_BUILT)
    );
}

/// Leaves the bridge's depth on drop; `outer` when this entry synced the bridge.
pub struct Entry {
    outer: bool,
}

impl Drop for Entry {
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get() - 1));
        if self.outer {
            BRIDGE.with(|b| {
                if let Some(b) = b.borrow_mut().as_mut()
                    && !b.call_objs.is_empty()
                {
                    // A hash table's clear costs its capacity: keep the table small.
                    if b.call_objs.capacity() > 4096 {
                        b.call_objs = FxHashMap::default();
                    } else {
                        b.call_objs.clear();
                    }
                }
            });
        }
    }
}

impl Entry {
    /// At the outermost entry's exit, with a whnf result: what a native core pays to hand it back.
    /// `result` decodes it (standing in for the core's own term), `encode` maps it back to an
    /// object through the reverse tables, building only nodes nothing decoded, and `verify` checks
    /// the encoding structurally equal to the result (it decodes to the same id).
    pub fn result(&self, r: &Expr) {
        let md = mode();
        if !self.outer || !md.result {
            return;
        }
        bump(S_RESULTS, 1);
        BRIDGE.with(|b| {
            let mut b = b.borrow_mut();
            let b = b.as_mut().expect("bound at entry");
            b.result_mode = true;
            let id = b.expr(r.obj());
            b.result_mode = false;
            if md.encode {
                let o = b.encode(id);
                if md.verify {
                    b.result_mode = true;
                    let back = b.expr(&o);
                    b.result_mode = false;
                    assert!(
                        back == id,
                        "meta-bridge: the encoding differs from the result"
                    );
                }
            }
            for (id, o) in std::mem::take(&mut b.pending_rev) {
                b.expr_objs.entry(id).or_insert(o);
            }
        });
    }
}

/// At a Meta core entry: syncs the bridge when it is the outermost one. `None` when the prototype
/// is off.
pub fn enter(m: &MetaM<'_>, inputs: &[&Expr]) -> Option<Entry> {
    let Mode {
        on,
        stats,
        lazy,
        filter,
        ..
    } = mode();
    if !on {
        return None;
    }
    if filter
        && inputs.len() == 1
        && !matches!(
            inputs[0].view(),
            ExprView::App { .. }
                | ExprView::Const { .. }
                | ExprView::Proj { .. }
                | ExprView::LetE { .. }
                | ExprView::Mdata { .. }
                | ExprView::Mvar { .. }
                | ExprView::Fvar { .. }
        )
    {
        return None;
    }
    let d = DEPTH.with(|d| {
        let v = d.get();
        d.set(v + 1);
        v
    });
    if d > 0 {
        bump(S_NESTED, 1);
        return Some(Entry { outer: false });
    }
    bump(S_ENTRIES, 1);
    BRIDGE.with(|b| {
        let mut b = b.borrow_mut();
        let b = b.get_or_insert_with(Bridge::new);
        for e in inputs {
            if lazy {
                b.head(e.obj());
            } else {
                b.expr(e.obj());
            }
        }
        m.with_mctx_ref(|mctx| b.sync_mctx(mctx.obj()));
        if stats && b.entries_since_report >= 100_000 {
            b.entries_since_report = 0;
            report();
        }
        b.entries_since_report += 1;
    });
    Some(Entry { outer: true })
}

/// One thread's overlay, memo and bound metavariable context.
struct Bridge {
    terms: Local<'static>,
    names: FxHashMap<usize, NameId>,
    levels: FxHashMap<usize, LevelId>,
    exprs: FxHashMap<usize, ExprId>,
    fvars: FxHashMap<NameId, u32>,
    /// The objects the memo keys by address, kept alive.
    keep: Vec<Obj>,
    /// The `eAssignment` root bound last, kept alive.
    e_root: Option<Obj>,
    /// The assignments: metavariable name -> value object (decoded when the core reads it).
    assigned: FxHashMap<NameId, Obj>,
    /// The reverse tables: the object each decoded id came from (shared nodes: kept for the
    /// thread; the rest: for the outermost call, whose inputs hold them).
    name_objs: FxHashMap<NameId, Obj>,
    level_objs: FxHashMap<LevelId, Obj>,
    expr_objs: FxHashMap<ExprId, Obj>,
    call_objs: FxHashMap<ExprId, Obj>,
    /// Each free variable index's name object.
    fvar_objs: Vec<Obj>,
    mdata_objs: FxHashMap<slean_term::MDataId, Obj>,
    /// Decoding a result: its new nodes do not enter the reverse tables until it is encoded.
    result_mode: bool,
    pending_rev: Vec<(ExprId, Obj)>,
    entries_since_report: u64,
}

impl Drop for Bridge {
    fn drop(&mut self) {
        if mode().stats {
            report();
        }
    }
}

impl Bridge {
    fn new() -> Self {
        Bridge {
            terms: base().local(),
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            fvars: FxHashMap::default(),
            keep: Vec::new(),
            e_root: None,
            assigned: FxHashMap::default(),
            name_objs: FxHashMap::default(),
            level_objs: FxHashMap::default(),
            expr_objs: FxHashMap::default(),
            call_objs: FxHashMap::default(),
            fvar_objs: Vec::new(),
            mdata_objs: FxHashMap::default(),
            result_mode: false,
            pending_rev: Vec::new(),
            entries_since_report: 0,
        }
    }

    fn retain(&mut self, o: &Obj) {
        if o.rc() != 0 {
            self.keep.push(o.clone());
        }
    }

    fn name(&mut self, n: &Obj) -> NameId {
        let n = <Name as lean_obj::Value>::cast_ref(n);
        if let Some(&id) = self.names.get(&n.obj().addr()) {
            return id;
        }
        let id = match n.view() {
            NameView::Anonymous => return NameId::ANONYMOUS,
            NameView::Str { pre, str: s } => {
                let p = self.name(pre.obj());
                let sid = self.terms.intern_str(s.as_str());
                self.terms.intern_name(TNameView::Str(p, sid))
            }
            NameView::Num { pre, i } => {
                let p = self.name(pre.obj());
                let v = i.to_u64().unwrap_or(u64::MAX);
                self.terms.intern_name(TNameView::Num(p, v))
            }
        };
        self.names.insert(n.obj().addr(), id);
        self.retain(n.obj());
        self.name_objs.entry(id).or_insert_with(|| n.obj().clone());
        id
    }

    fn level(&mut self, l: &Level) -> LevelId {
        if let Some(&id) = self.levels.get(&l.obj().addr()) {
            return id;
        }
        let v = match l.view() {
            LevelView::Zero => TLevelView::Zero,
            LevelView::Succ { a0 } => TLevelView::Succ(self.level(a0)),
            LevelView::Max { a0, a1 } => {
                let (a, b) = (self.level(a0), self.level(a1));
                TLevelView::Max(a, b)
            }
            LevelView::Imax { a0, a1 } => {
                let (a, b) = (self.level(a0), self.level(a1));
                TLevelView::IMax(a, b)
            }
            LevelView::Param { a0 } => TLevelView::Param(self.name(a0.obj())),
            LevelView::Mvar { a0 } => TLevelView::MVar(self.name(a0.obj())),
        };
        let id = self.terms.intern_level(v);
        self.levels.insert(l.obj().addr(), id);
        self.retain(l.obj());
        self.level_objs.entry(id).or_insert_with(|| l.obj().clone());
        id
    }

    /// A metadata map, identified by its object (enough to price the bridge: the encode side
    /// maps decoded terms back to their objects).
    fn mdata(&mut self, kv: &Obj) -> slean_term::MDataId {
        let m = self.terms.intern_mdata(KVMap(vec![(
            NameId::ANONYMOUS,
            DataValue::Nat(NatValue::Small(kv.addr() as u64)),
        )]));
        self.mdata_objs.entry(m).or_insert_with(|| kv.clone());
        m
    }

    /// Children first, with an explicit stack, as nbe_bridge's decoder.
    fn expr(&mut self, root: &Obj) -> ExprId {
        if let Some(&id) = self.exprs.get(&root.addr()) {
            bump(S_NODES_HIT, 1);
            return id;
        }
        let mut stack: Vec<(&Obj, bool)> = vec![(root, false)];
        let mut done: Vec<ExprId> = Vec::new();
        let mut new_nodes = 0u64;
        let mut hits = 0u64;
        while let Some((o, expanded)) = stack.pop() {
            let e = <Expr as lean_obj::Value>::cast_ref(o);
            if !expanded {
                if !o.is_likely_unshared()
                    && let Some(&id) = self.exprs.get(&o.addr())
                {
                    hits += 1;
                    done.push(id);
                    continue;
                }
                stack.push((o, true));
                match e.view() {
                    ExprView::App { r#fn, arg } => {
                        stack.push((arg.obj(), false));
                        stack.push((r#fn.obj(), false));
                    }
                    ExprView::Lam {
                        binder_type, body, ..
                    }
                    | ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push((body.obj(), false));
                        stack.push((binder_type.obj(), false));
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        stack.push((body.obj(), false));
                        stack.push((value.obj(), false));
                        stack.push((r#type.obj(), false));
                    }
                    ExprView::Mdata { expr, .. } => stack.push((expr.obj(), false)),
                    ExprView::Proj { r#struct, .. } => stack.push((r#struct.obj(), false)),
                    _ => {}
                }
                continue;
            }
            let pop = |done: &mut Vec<ExprId>, n: usize| -> [ExprId; 3] {
                let base = done.len() - n;
                let mut k = [ExprId::NONE; 3];
                k[..n].copy_from_slice(&done[base..]);
                done.truncate(base);
                k
            };
            let v = match e.view() {
                ExprView::Bvar { de_bruijn_index } => {
                    TExprView::BVar(de_bruijn_index.to_u64().unwrap_or(u64::MAX) as u32)
                }
                ExprView::Fvar { fvar_id } => {
                    let n = self.name(fvar_id.obj());
                    let next = self.fvars.len() as u32;
                    let k = *self.fvars.entry(n).or_insert(next);
                    if k == next {
                        self.fvar_objs.push(fvar_id.obj().clone());
                    }
                    TExprView::FVar(FVarId(k))
                }
                ExprView::Mvar { mvar_id } => TExprView::MVar(self.name(mvar_id.obj())),
                ExprView::Sort { u } => TExprView::Sort(self.level(u)),
                ExprView::Const { decl_name, us } => {
                    let n = self.name(decl_name.obj());
                    let ls: Vec<LevelId> = us.iter().map(|l| self.level(l)).collect();
                    TExprView::Const(n, self.terms.intern_levels(&ls))
                }
                ExprView::App { .. } => {
                    let k = pop(&mut done, 2);
                    TExprView::App(k[0], k[1])
                }
                ExprView::Lam {
                    binder_name,
                    binder_info,
                    ..
                }
                | ExprView::ForallE {
                    binder_name,
                    binder_info,
                    ..
                } => {
                    let k = pop(&mut done, 2);
                    let n = self.name(binder_name.obj());
                    let bi = match binder_info as u8 {
                        0 => TBinderInfo::Default,
                        1 => TBinderInfo::Implicit,
                        2 => TBinderInfo::StrictImplicit,
                        _ => TBinderInfo::InstImplicit,
                    };
                    if matches!(e.view(), ExprView::Lam { .. }) {
                        TExprView::Lam(n, k[0], k[1], bi)
                    } else {
                        TExprView::Pi(n, k[0], k[1], bi)
                    }
                }
                ExprView::LetE {
                    decl_name, nondep, ..
                } => {
                    let k = pop(&mut done, 3);
                    let n = self.name(decl_name.obj());
                    TExprView::Let(n, k[0], k[1], k[2], nondep)
                }
                ExprView::Lit { a0 } => match a0.view() {
                    lean_types::lean::expr::LiteralView::NatVal { val } => match val.to_u64() {
                        Some(v) => TExprView::NatSmall(v),
                        None => {
                            let limbs = val.limbs().expect("a big numeral's limbs");
                            let digits: Vec<u32> = limbs
                                .iter()
                                .flat_map(|l| [*l as u32, (*l >> 32) as u32])
                                .collect();
                            TExprView::NatBig(
                                self.terms.intern_big_nat(num_bigint::BigUint::new(digits)),
                            )
                        }
                    },
                    lean_types::lean::expr::LiteralView::StrVal { val } => {
                        TExprView::Str(self.terms.intern_str(val.as_str()))
                    }
                },
                ExprView::Mdata { data_0, .. } => {
                    let k = pop(&mut done, 1);
                    let m = self.mdata(data_0.obj());
                    TExprView::MData(m, k[0])
                }
                ExprView::Proj { type_name, idx, .. } => {
                    let k = pop(&mut done, 1);
                    let s = self.name(type_name.obj());
                    TExprView::Proj(s, idx.to_u64().unwrap_or(u64::MAX) as u32, k[0])
                }
            };
            let id = self.terms.intern_expr(v);
            if !o.is_likely_unshared() {
                self.exprs.insert(o.addr(), id);
                self.retain(o);
                if self.result_mode {
                    // A node first seen in a result: the native core made it, so its encoding
                    // builds it; it maps back only after that.
                    self.pending_rev.push((id, o.clone()));
                } else {
                    self.expr_objs.entry(id).or_insert_with(|| o.clone());
                }
            } else if mode().encode && !self.result_mode {
                self.call_objs.entry(id).or_insert_with(|| o.clone());
            }
            new_nodes += 1;
            done.push(id);
        }
        bump(S_NODES_NEW, new_nodes);
        bump(S_NODES_HIT, hits);
        done.pop().expect("the root's id")
    }

    fn name_obj(&mut self, n: NameId) -> Obj {
        if let Some(o) = self.name_objs.get(&n) {
            return o.clone();
        }
        let o = match self.terms.name_view(n) {
            TNameView::Anonymous => Name::anonymous().into_obj(),
            TNameView::Str(p, s) => {
                let p = Name::from_obj(self.name_obj(p));
                let s = lean_obj::LString::new(self.terms.str(s));
                Name::str(p, s).into_obj()
            }
            TNameView::Num(p, k) => {
                let p = Name::from_obj(self.name_obj(p));
                Name::num(p, lean_obj::Nat::from_u64(k)).into_obj()
            }
        };
        self.name_objs.insert(n, o.clone());
        o
    }

    fn level_obj(&mut self, l: LevelId) -> Level {
        if let Some(o) = self.level_objs.get(&l) {
            return Level::from_obj(o.clone());
        }
        let o = match self.terms.level_view(l) {
            TLevelView::Zero => Level::zero(),
            TLevelView::Succ(a) => Level::succ(self.level_obj(a)),
            TLevelView::Max(a, b) => {
                let (a, b) = (self.level_obj(a), self.level_obj(b));
                Level::max(a, b)
            }
            TLevelView::IMax(a, b) => {
                let (a, b) = (self.level_obj(a), self.level_obj(b));
                Level::imax(a, b)
            }
            TLevelView::Param(n) => Level::param(Name::from_obj(self.name_obj(n))),
            TLevelView::MVar(n) => Level::mvar(lean_types::lean::level::LevelMVarId::from_obj(
                self.name_obj(n),
            )),
        };
        self.level_objs.insert(l, o.obj().clone());
        o
    }

    /// The object for `id`: the one it was decoded from when there is one, else built from its
    /// node, children first (an explicit stack, as decoding).
    fn encode(&mut self, root: ExprId) -> Obj {
        if let Some(o) = self
            .expr_objs
            .get(&root)
            .or_else(|| self.call_objs.get(&root))
        {
            bump(S_ENC_REUSED, 1);
            return o.clone();
        }
        let mut stack: Vec<(ExprId, bool)> = vec![(root, false)];
        let mut done: Vec<Expr> = Vec::new();
        let (mut reused, mut built) = (0u64, 0u64);
        while let Some((id, expanded)) = stack.pop() {
            if !expanded {
                if let Some(o) = self.expr_objs.get(&id).or_else(|| self.call_objs.get(&id)) {
                    reused += 1;
                    done.push(Expr::from_obj(o.clone()));
                    continue;
                }
                stack.push((id, true));
                match self.terms.expr_view(id) {
                    TExprView::App(f, a) => {
                        stack.push((a, false));
                        stack.push((f, false));
                    }
                    TExprView::Lam(_, t, b, _) | TExprView::Pi(_, t, b, _) => {
                        stack.push((b, false));
                        stack.push((t, false));
                    }
                    TExprView::Let(_, t, v, b, _) => {
                        stack.push((b, false));
                        stack.push((v, false));
                        stack.push((t, false));
                    }
                    TExprView::MData(_, e) | TExprView::Proj(_, _, e) => stack.push((e, false)),
                    _ => {}
                }
                continue;
            }
            built += 1;
            let bi = |b: TBinderInfo| match b {
                TBinderInfo::Default => lean_types::lean::expr::BinderInfo::Default,
                TBinderInfo::Implicit => lean_types::lean::expr::BinderInfo::Implicit,
                TBinderInfo::StrictImplicit => lean_types::lean::expr::BinderInfo::StrictImplicit,
                TBinderInfo::InstImplicit => lean_types::lean::expr::BinderInfo::InstImplicit,
            };
            let e = match self.terms.expr_view(id) {
                TExprView::BVar(i) => Expr::bvar(lean_obj::Nat::from_u64(i as u64)),
                TExprView::FVar(FVarId(k)) => Expr::fvar(lean_types::lean::expr::FVarId::from_obj(
                    self.fvar_objs[k as usize].clone(),
                )),
                TExprView::MVar(n) => {
                    Expr::mvar(lean_types::lean::expr::MVarId::from_obj(self.name_obj(n)))
                }
                TExprView::Sort(l) => Expr::sort(self.level_obj(l)),
                TExprView::Const(n, ls) => {
                    let ls: Vec<LevelId> = self.terms.levels(ls).to_vec();
                    let us: Vec<Level> = ls.into_iter().map(|l| self.level_obj(l)).collect();
                    Expr::r#const(
                        Name::from_obj(self.name_obj(n)),
                        lean_types::List::from_vec(us),
                    )
                }
                TExprView::App(..) => {
                    let a = done.pop().expect("arg");
                    let f = done.pop().expect("fn");
                    Expr::app(f, a)
                }
                TExprView::Lam(n, _, _, b) | TExprView::Pi(n, _, _, b) => {
                    let body = done.pop().expect("body");
                    let ty = done.pop().expect("type");
                    let n = Name::from_obj(self.name_obj(n));
                    if matches!(self.terms.expr_view(id), TExprView::Lam(..)) {
                        Expr::lam(n, ty, body, bi(b))
                    } else {
                        Expr::forall_e(n, ty, body, bi(b))
                    }
                }
                TExprView::Let(n, _, _, _, nondep) => {
                    let body = done.pop().expect("body");
                    let v = done.pop().expect("value");
                    let ty = done.pop().expect("type");
                    Expr::let_e(Name::from_obj(self.name_obj(n)), ty, v, body, nondep)
                }
                TExprView::NatSmall(v) => Expr::lit(lean_types::lean::expr::Literal::nat_val(
                    lean_obj::Nat::from_u64(v),
                )),
                TExprView::NatBig(k) => {
                    let limbs = self.terms.nat(k).to_u64_digits();
                    Expr::lit(lean_types::lean::expr::Literal::nat_val(
                        lean_obj::Nat::from_limbs(&limbs),
                    ))
                }
                TExprView::Str(s) => Expr::lit(lean_types::lean::expr::Literal::str_val(
                    lean_obj::LString::new(self.terms.str(s)),
                )),
                TExprView::MData(m, _) => {
                    let e = done.pop().expect("expr");
                    let kv = self.mdata_objs[&m].clone();
                    Expr::mdata(lean_types::lean::data::kv_map::KVMap::from_obj(kv), e)
                }
                TExprView::Proj(s, i, _) => {
                    let e = done.pop().expect("struct");
                    Expr::proj(
                        Name::from_obj(self.name_obj(s)),
                        lean_obj::Nat::from_u64(i as u64),
                        e,
                    )
                }
            };
            self.call_objs.insert(id, e.obj().clone());
            done.push(e);
        }
        bump(S_ENC_REUSED, reused);
        bump(S_ENC_BUILT, built);
        done.pop().expect("the root's object").into_obj()
    }

    /// The head of `e`'s application spine, decoded alone (its constant, variable or kind), and
    /// the spine's length: what whnf reads first.
    fn head(&mut self, e: &Obj) -> usize {
        let mut o = e;
        let mut n = 0usize;
        loop {
            let x = <Expr as lean_obj::Value>::cast_ref(o);
            match x.view() {
                ExprView::App { r#fn, .. } => {
                    n += 1;
                    o = r#fn.obj();
                }
                ExprView::Const { decl_name, .. } => {
                    self.name(decl_name.obj());
                    return n;
                }
                ExprView::Fvar { fvar_id } => {
                    self.name(fvar_id.obj());
                    return n;
                }
                ExprView::Mvar { mvar_id } => {
                    self.name(mvar_id.obj());
                    return n;
                }
                _ => return n,
            }
        }
    }

    /// Syncs the decoded assignments with the metavariable context `mctx` (its `eAssignment` is
    /// field 8; a `PersistentHashMap` is its root node).
    fn sync_mctx(&mut self, mctx: &Obj) {
        let root = fld(mctx, 8);
        if self
            .e_root
            .as_ref()
            .is_some_and(|r| r.addr() == root.addr())
        {
            bump(S_MCTX_SAME, 1);
            return;
        }
        bump(S_MCTX_CHANGED, 1);
        let old = self.e_root.take();
        let mut added: Vec<(Obj, Obj)> = Vec::new();
        let mut removed: Vec<Obj> = Vec::new();
        let mut visited = 0u64;
        diff_node(old.as_ref(), root, &mut added, &mut removed, &mut visited);
        bump(S_DIFF_NODES, visited);
        bump(S_ASSIGN_ADDED, added.len() as u64);
        bump(S_ASSIGN_REMOVED, removed.len() as u64);
        for k in removed {
            let n = self.name(&k);
            self.assigned.remove(&n);
        }
        for (k, v) in added {
            let n = self.name(&k);
            self.assigned.insert(n, v);
        }
        self.e_root = Some(root.clone());
    }
}

/// The entries of a `PersistentHashMap` node that differ between `old` and `new`: walks only the
/// subtrees whose pointers differ (a pointer-equal subtree is skipped whole).
fn diff_node(
    old: Option<&Obj>,
    new: &Obj,
    added: &mut Vec<(Obj, Obj)>,
    removed: &mut Vec<Obj>,
    visited: &mut u64,
) {
    if old.is_some_and(|o| o.addr() == new.addr()) {
        return;
    }
    *visited += 1;
    match (old, node_kind(new)) {
        (Some(o), NodeKind::Entries) if node_kind(o) == NodeKind::Entries => {
            let (es_o, es_n) = (fld(o, 0), fld(new, 0));
            let (lo, ln) = (array_len(es_o), array_len(es_n));
            for i in 0..ln.max(lo) {
                let eo = (i < lo).then(|| array_get(es_o, i));
                let en = (i < ln).then(|| array_get(es_n, i));
                diff_entry(eo, en, added, removed, visited);
            }
        }
        _ => {
            if let Some(o) = old {
                all_keys(o, removed);
            }
            all_entries(new, added);
        }
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum NodeKind {
    Entries,
    Collision,
}

/// Field `i` of the constructor object `o`.
fn fld(o: &Obj, i: usize) -> &Obj {
    o.ctor()
        .unwrap_or_else(|| panic!("a constructor: {o:?}"))
        .field(i)
}

/// The constructor tag of `o`.
fn tag(o: &Obj) -> u8 {
    o.ctor().map(|c| c.tag()).unwrap_or(u8::MAX)
}

fn node_kind(n: &Obj) -> NodeKind {
    if tag(n) == 0 {
        NodeKind::Entries
    } else {
        NodeKind::Collision
    }
}

fn array_len(a: &Obj) -> usize {
    lean_obj::LArray::<Obj>::cast_ref(a).len()
}

fn array_get(a: &Obj, i: usize) -> &Obj {
    lean_obj::LArray::<Obj>::cast_ref(a)
        .get(i)
        .expect("in bounds")
}

/// `Entry.null` is boxed; `entry k v` has tag 0, `ref node` tag 1.
fn diff_entry(
    eo: Option<&Obj>,
    en: Option<&Obj>,
    added: &mut Vec<(Obj, Obj)>,
    removed: &mut Vec<Obj>,
    visited: &mut u64,
) {
    if let (Some(a), Some(b)) = (eo, en)
        && a.addr() == b.addr()
    {
        return;
    }
    let kind = |e: Option<&Obj>| -> u8 {
        match e {
            None => 2,
            Some(e) if e.is_scalar() => 2,
            Some(e) => tag(e),
        }
    };
    match (kind(eo), kind(en)) {
        (0, 0) => {
            let (o, n) = (eo.unwrap(), en.unwrap());
            if fld(o, 0).addr() != fld(n, 0).addr() {
                removed.push(fld(o, 0).clone());
            }
            if fld(o, 1).addr() != fld(n, 1).addr() || fld(o, 0).addr() != fld(n, 0).addr() {
                added.push((fld(n, 0).clone(), fld(n, 1).clone()));
            }
        }
        (1, 1) => diff_node(
            Some(fld(eo.unwrap(), 0)),
            fld(en.unwrap(), 0),
            added,
            removed,
            visited,
        ),
        (ko, kn) => {
            match ko {
                0 => removed.push(fld(eo.unwrap(), 0).clone()),
                1 => all_keys(fld(eo.unwrap(), 0), removed),
                _ => {}
            }
            match kn {
                0 => added.push((fld(en.unwrap(), 0).clone(), fld(en.unwrap(), 1).clone())),
                1 => all_entries(fld(en.unwrap(), 0), added),
                _ => {}
            }
        }
    }
}

fn all_entries(n: &Obj, out: &mut Vec<(Obj, Obj)>) {
    match node_kind(n) {
        NodeKind::Entries => {
            let es = fld(n, 0);
            for i in 0..array_len(es) {
                let e = array_get(es, i);
                if e.is_scalar() {
                    continue;
                }
                match tag(e) {
                    0 => out.push((fld(e, 0).clone(), fld(e, 1).clone())),
                    _ => all_entries(fld(e, 0), out),
                }
            }
        }
        NodeKind::Collision => {
            let (ks, vs) = (fld(n, 0), fld(n, 1));
            for i in 0..array_len(ks) {
                out.push((array_get(ks, i).clone(), array_get(vs, i).clone()));
            }
        }
    }
}

fn all_keys(n: &Obj, out: &mut Vec<Obj>) {
    let mut es = Vec::new();
    all_entries(n, &mut es);
    out.extend(es.into_iter().map(|(k, _)| k));
}
