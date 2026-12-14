//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use crate::obj::*;
use crate::replace::replace_keeping;
use lean_obj::{LArray, Nat, Value};

/// C++ `lean_expr_abstract_core`: the first `n` entries of `subst` (fvars or mvars, outermost
/// first) become loose bound variables.
pub fn abstract_core(e: &Expr, n: usize, subst: &[Expr]) -> Expr {
    if !e.has_fvar() && !e.has_mvar() {
        return e.clone();
    }
    if n > 0
        && OPEN_SUMMARY_SCOPES.load(std::sync::atomic::Ordering::Relaxed) > 0
        && e.has_fvar()
        && SUMMARY_SCOPES.with(|d| d.get()) > 0
        && subst[..n].iter().all(|v| v.kind() == ExprKind::FVar)
    {
        return abstract_fvars(e, &subst[..n]);
    }
    // The subterms the callback returns unchanged: no free or meta variable.
    let keep = |m: &Expr, _: u32| !m.has_fvar() && !m.has_mvar();
    replace_keeping(e, keep, |m, offset| {
        let mn = ExprNode::of(m);
        if !mn.has_fvar() && !mn.has_mvar() {
            return Some(m.clone()); // m contains no free/meta variables
        }
        let fv = mn.kind == ExprKind::FVar;
        let mv = mn.kind == ExprKind::MVar;
        if fv || mv {
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = &subst[i];
                let same = name_eq;
                if (fv && v.kind() == ExprKind::FVar && same(v.fvar_name(), m.fvar_name()))
                    || (mv && v.kind() == ExprKind::MVar && same(v.mvar_name(), m.mvar_name()))
                {
                    let idx = Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly instead of through lean-calls).

/// `Expr.abstractRange e n subst`: the first `n` entries of `subst` (all of them for a big `n`).
pub fn abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    let n = n.as_obj().unbox().map_or(s.len(), |n| n.min(s.len()));
    abstract_core(e, n, s)
}

/// `Expr.abstract e subst`.
pub fn abstract_(e: &Expr, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    abstract_core(e, s.len(), s)
}

// ----- Abstracting free variables with summaries of the subterms -----

/// Free-variable summaries (spec 027 FR10) of the subterms that large abstractions visited: each node, kept
/// alive so that its address names it, maps to a 64-bit Bloom filter of the free variables
/// occurring in it (bit `hash & 63` of each `fvar`). An abstraction of free variables returns a
/// subterm whose filter has none of their bits as it is: none of them occurs there. Lean's
/// `abstractRange` walks every subterm with a free variable. omega's `splitDisjunction` abstracts
/// each case's hypothesis out of its whole proof at every level of the case split. On lean-bench
/// core/Grind that is 105 M node visits, 0.4% of them in a subterm containing the variable and
/// 94% in a subterm an earlier abstraction had visited.
type Summaries = crate::fx::FxHashMap<usize, (Expr, u64)>;

thread_local! {
    static SUMMARIES: std::cell::RefCell<Summaries> = Default::default();
    /// How many [`with_fvar_summaries`] scopes are open on this thread.
    static SUMMARY_SCOPES: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// How many [`with_fvar_summaries`] scopes are open on all threads: the abstractions outside
/// them read only this.
static OPEN_SUMMARY_SCOPES: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// Runs `f` with [`Summaries`]: inside, an abstraction of free variables keeps the summaries of
/// the large terms it walks and skips the subterms they show free of its variables. For callers
/// that abstract variables out of the same large terms again and again (omega's case splits),
/// since keeping summaries costs a one-off abstraction a third more and keeps its subterms alive
/// (lean-bench core/RecursionMatch: +16% instructions, +430 MB). The summaries are dropped when
/// the outermost scope ends.
pub fn with_fvar_summaries<R>(f: impl FnOnce() -> R) -> R {
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            OPEN_SUMMARY_SCOPES.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
            let left = SUMMARY_SCOPES.with(|d| {
                let v = d.get() - 1;
                d.set(v);
                v
            });
            if left == 0 {
                let _ = SUMMARIES.try_with(|s| s.borrow_mut().clear());
            }
        }
    }
    SUMMARY_SCOPES.with(|d| d.set(d.get() + 1));
    OPEN_SUMMARY_SCOPES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let _scope = Scope;
    f()
}

/// An abstraction that visited fewer nodes keeps no summaries (a small term is cheap to walk
/// again, and its summaries would only take room).
const SUMMARY_MIN_VISITS: usize = 4096;
/// The summaries are dropped when keeping a new abstraction's would make them more than this.
const SUMMARY_CAPACITY: usize = 1 << 22;

#[inline(always)]
fn fvar_bit(e: &Expr) -> u64 {
    1u64 << (e.hash() & 63)
}

struct AbstractFVars<'a> {
    /// The free variables, outermost first.
    subst: &'a [Expr],
    /// Their Bloom bits.
    mask: u64,
    summaries: &'a mut Summaries,
    /// C++ `replace`'s cache: the results of shared nodes, by (address, offset).
    cache: crate::fx::FxHashMap<(usize, u32), (Expr, u64)>,
    /// How many nodes this abstraction walked.
    visited: usize,
}

impl AbstractFVars<'_> {
    /// The abstraction of `e` under `offset` binders and the summary of `e`.
    fn go(&mut self, e: &Expr, offset: u32) -> (Expr, u64) {
        if !e.has_fvar() {
            return (e.clone(), 0);
        }
        let addr = e.obj().addr();
        // a summarized node is kept alive by its summary: an unshared node has none
        let shared = !e.is_likely_unshared();
        if shared {
            if let Some(&(_, b)) = self.summaries.get(&addr)
                && b & self.mask == 0
            {
                return (e.clone(), b);
            }
            if let Some((r, b)) = self.cache.get(&(addr, offset)) {
                return (r.clone(), *b);
            }
        }
        let n = ExprNode::of(e);
        let (r, b) = match n.kind {
            ExprKind::FVar => {
                let b = fvar_bit(e);
                let mut r = None;
                if b & self.mask != 0 {
                    let k = self.subst.len();
                    let mut i = k;
                    while i > 0 {
                        i -= 1;
                        if name_eq(self.subst[i].fvar_name(), e.fvar_name()) {
                            let idx =
                                Nat::from_u64((offset as usize + k - i - 1) as u64).into_obj();
                            r = Some(mk_bvar(&idx));
                            break;
                        }
                    }
                }
                (r.unwrap_or_else(|| e.clone()), b)
            }
            ExprKind::MData => {
                let (x, b) = self.go(n.expr(1), offset);
                (update_node(e, &n, &[x]), b)
            }
            ExprKind::Proj => {
                let (x, b) = self.go(n.expr(2), offset);
                (update_node(e, &n, &[x]), b)
            }
            ExprKind::App => {
                let (f, bf) = self.go(n.expr(0), offset);
                let (a, ba) = self.go(n.expr(1), offset);
                (update_node(e, &n, &[f, a]), bf | ba)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let (d, bd) = self.go(n.expr(1), offset);
                let (body, bb) = self.go(n.expr(2), offset + 1);
                (update_node(e, &n, &[d, body]), bd | bb)
            }
            ExprKind::Let => {
                let (t, bt) = self.go(n.expr(1), offset);
                let (v, bv) = self.go(n.expr(2), offset);
                let (body, bb) = self.go(n.expr(3), offset + 1);
                (update_node(e, &n, &[t, v, body]), bt | bv | bb)
            }
            // no free variable below these
            ExprKind::Const | ExprKind::Sort | ExprKind::BVar | ExprKind::Lit | ExprKind::MVar => {
                (e.clone(), 0)
            }
        };
        if shared {
            self.cache.insert((addr, offset), (r.clone(), b));
        }
        self.visited += 1;
        if self.visited >= SUMMARY_MIN_VISITS {
            self.summaries.insert(addr, (e.clone(), b));
        }
        (r, b)
    }
}

/// `abstract_core` when every variable abstracted is a free variable: the same result, skipping
/// the subterms whose summary (see [`Summaries`]) shows none of them.
fn abstract_fvars(e: &Expr, subst: &[Expr]) -> Expr {
    let mask = subst.iter().fold(0, |m, v| m | fvar_bit(v));
    SUMMARIES.with(|s| {
        let mut summaries = s.borrow_mut();
        if summaries.len() > SUMMARY_CAPACITY {
            summaries.clear();
        }
        let mut a = AbstractFVars {
            subst,
            mask,
            summaries: &mut summaries,
            cache: Default::default(),
            visited: 0,
        };
        a.go(e, 0).0
    })
}
