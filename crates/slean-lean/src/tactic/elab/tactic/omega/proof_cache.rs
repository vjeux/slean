//! Sharing in `omega`'s proof terms. Within one `omega` run, each proof below is built once and
//! shared by every use:
//! - each justification's proof, per atoms term;
//! - each assumption's proof, per atoms term;
//! - the atoms' `Coeffs` term, per atoms state;
//! - each `toExpr` of an integer or a coefficient list.
//!
//! Lean's `omega` builds the same terms (spec 001 FR2: the same values) but rebuilds each per use.
//! `Justification.proof` expands a justification DAG as a tree, and every leaf of the case split
//! rebuilds its assumptions. `core/omega`'s `sub_abs_4` builds 15.8 million objects for 134,616
//! distinct ones. The passes that walk the result (`mkLambdaFVars` at each case split, the
//! auxiliary theorem's closure, the kernel) cache by object, so shared they walk each distinct
//! subterm once.
//!
//! A run's caches live on a per-thread stack ([`with_run`]). Outside a run (another caller of the
//! ported functions) nothing is cached. Every key keeps its objects alive, so no address is
//! reused while it is in a cache.

use lean_obj::{Int, Obj, Value};
use lean_types::init::omega::constraint::Constraint;
use lean_types::prelude::*;

/// `Lean.Omega.Coeffs`: a `List Int`.
type Coeffs = lean_types::List<Int>;
use lean_types::lean::expr::Expr;
use rustc_hash::FxHashMap;
use slean_leanobj::obj::ExprExt as _;
use std::cell::RefCell;

/// An integer as a cache key: its value.
#[derive(Clone, PartialEq, Eq, Hash)]
enum IntKey {
    Small(i64),
    Big(bool, Vec<u64>),
}

fn int_key(i: &Int) -> IntKey {
    match i.to_i64() {
        Some(v) => IntKey::Small(v),
        None => match i.parts() {
            Some((neg, limbs)) => IntKey::Big(neg, limbs.to_vec()),
            None => IntKey::Small(0),
        },
    }
}

fn coeffs_key(c: &Coeffs) -> Vec<IntKey> {
    c.iter().map(int_key).collect()
}

/// The address of an object, its identity while the object is alive.
fn addr(o: &Obj) -> usize {
    o.addr()
}

#[derive(Default)]
struct Run {
    /// Whether its case splits may be pruned ([`with_run`]).
    may_prune: bool,
    ints: FxHashMap<IntKey, Expr>,
    coeffs: FxHashMap<Vec<IntKey>, Expr>,
    constraints: FxHashMap<(Option<IntKey>, Option<IntKey>), Expr>,
    /// The proofs built in MetaM ([`memo`]).
    proofs: FxHashMap<Key, Entry>,
    /// By atoms state (kept alive here): its atoms' addresses ([`atoms_key`]).
    atoms_keys: FxHashMap<usize, (Obj, std::rc::Rc<[usize]>)>,
    /// The case splits' hypotheses in scope, outermost first ([`in_branch`]).
    branches: Vec<Expr>,
    /// For cached proofs and the terms [`lambda_branch`] built, and each of their subterms, by
    /// address (the term kept alive here): the deepest of the hypotheses in scope when it was
    /// recorded that it contains, as its index in `branches` (-1: none). A hypothesis pushed later
    /// can't occur in it, so [`lambda_branch`] skips it.
    depths: FxHashMap<usize, (Expr, i32)>,
    /// By address (the term kept alive here): whether the term holds a big natural number literal
    /// ([`holds_big_literal`]).
    big: FxHashMap<usize, (Expr, bool)>,
    /// The big number objects every build reaches as the same object: those of the local context
    /// and of the atoms, by address ([`note_preexisting`]).
    preexisting: FxHashMap<usize, Obj>,
    /// The terms [`note_preexisting`] walked, by address.
    noted: FxHashMap<usize, Expr>,
    /// The delayed proofs made in the run ([`register_proof`]), by address: the closure, the Rust
    /// function that builds it and its Lean arguments; or the proof it runs ([`register_alias`]).
    proof_closures: FxHashMap<usize, (Obj, ProofSource)>,
    /// Their content digests, by address (memo of [`proof_digest`]).
    proof_digests: FxHashMap<usize, u128>,
    /// The structural digests of the Lean values among those arguments (memoized by address: the
    /// values are kept alive in `kept`).
    values: Option<lean_obj::graph::Walk>,
    kept: FxHashMap<usize, Obj>,
}

/// What a delayed proof made in the run is.
enum ProofSource {
    Built(std::any::TypeId, Vec<Obj>),
    Runs(Obj),
}

thread_local! {
    static RUNS: RefCell<Vec<Run>> = const { RefCell::new(Vec::new()) };
}

/// Runs `f` as one `omega` run: the proofs it builds share their parts, and its case splits may be
/// pruned when `may_prune` (a theorem's value). A nested run has its own caches.
pub fn with_run<R>(may_prune: bool, f: impl FnOnce() -> R) -> R {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            RUNS.with(|r| {
                r.borrow_mut().pop();
            });
        }
    }
    RUNS.with(|r| {
        r.borrow_mut().push(Run {
            may_prune,
            ..Run::default()
        })
    });
    let _pop = Pop;
    f()
}

fn with_top<R>(f: impl FnOnce(&mut Run) -> R) -> Option<R> {
    RUNS.with(|r| r.borrow_mut().last_mut().map(f))
}

/// `SLEAN_TUNE=omega-fresh-big-literals=1`: a proof holding a natural number literal past the boxed
/// range is built afresh at each use, as Lean's `omega` builds it, so that the `.olean` holds as
/// many copies of its big number object as Lean's (Lean's compactor writes each big number object as
/// its own copy, see [`holds_big_literal`]) and is byte-identical to it (spec 017 FR1: the core
/// library built from source keeps the release's bytes). Unset, such a proof is shared like any
/// other (spec 001 DEC-8: an equivalent file; lean-bench's memcpy_extracted_2 takes 4.33 G
/// instructions instead of 10.30 G). Read once.
pub fn fresh_big_literals() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_config::tune::<u8>("omega-fresh-big-literals") == Some(1))
}

/// Whether the term of the integer `i` holds a big number object: `i` past `i64`, or with
/// [`fresh_big_literals`] `i64::MIN` too, whose term's natural number, 2^63, is past the boxed
/// range (`-9223372036854775808`: Int64's least value).
fn holds_big_number(i: &Int) -> bool {
    match i.to_i64() {
        None => true,
        Some(v) => v == i64::MIN && fresh_big_literals(),
    }
}

/// `build` once per value of `i` in the current run; with [`fresh_big_literals`], only when its
/// term holds no big number object ([`holds_big_number`]), which Lean builds afresh.
pub fn int_expr(i: &Int, build: impl FnOnce() -> Expr) -> Expr {
    if fresh_big_literals() && holds_big_number(i) {
        return build();
    }
    let k = int_key(i);
    if let Some(Some(e)) = with_top(|r| r.ints.get(&k).cloned()) {
        return e;
    }
    let e = build();
    with_top(|r| r.ints.insert(k, e.clone()));
    e
}

/// `build` once per value of `c` in the current run, when its integers fit an `i64`.
pub fn coeffs_expr(c: &Coeffs, build: impl FnOnce() -> Expr) -> Expr {
    if with_top(|_| ()).is_none() || c.iter().any(holds_big_number) {
        return build();
    }
    let k = coeffs_key(c);
    if let Some(Some(e)) = with_top(|r| r.coeffs.get(&k).cloned()) {
        return e;
    }
    let e = build();
    with_top(|r| r.coeffs.insert(k, e.clone()));
    e
}

/// `build` once per value of `s` in the current run, when its bounds fit an `i64`.
pub fn constraint_expr(s: &Constraint, build: impl FnOnce() -> Expr) -> Expr {
    use lean_types::init::omega::constraint::ConstraintApi;
    if with_top(|_| ()).is_none()
        || [s.lower_bound(), s.upper_bound()]
            .iter()
            .any(|b| b.get().is_some_and(holds_big_number))
    {
        return build();
    }
    let k = (
        s.lower_bound().get().map(int_key),
        s.upper_bound().get().map(int_key),
    );
    if let Some(Some(e)) = with_top(|r| r.constraints.get(&k).cloned()) {
        return e;
    }
    let e = build();
    with_top(|r| r.constraints.insert(k, e.clone()));
    e
}

/// A proof [`memo`] keeps, by the addresses of the objects it is the proof of (kept alive by its
/// entry).
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Key {
    /// `Justification.proof v assumptions j`, by `j` and `v`.
    Justification(usize, usize),
    /// An assumption's delayed proof, by the closure and `v`.
    Assumption(usize, usize),
    /// `atomsCoeffs`, by the atoms (the same atoms, recorded again in another state, give the same
    /// term, so the proofs over it stay cached).
    Atoms(Vec<usize>),
    /// A linear combination's delayed proof: by its content ([`proof_digest`]: the Rust function
    /// that builds it and its Lean arguments, by value) and the atoms ([`atoms_key`]).
    Proof(u128, std::rc::Rc<[usize]>),
}

impl Key {
    pub fn justification(j: &Obj, v: &Expr) -> Key {
        Key::Justification(addr(j), addr(v.as_obj()))
    }
    pub fn assumption(p: &Obj, v: &Expr) -> Key {
        Key::Assumption(addr(p), addr(v.as_obj()))
    }
    pub fn atoms(atoms: &[Expr]) -> Key {
        Key::Atoms(atoms.iter().map(|a| addr(a.as_obj())).collect())
    }
}

/// Whether the current run's case splits may be pruned (false outside a run).
pub fn may_prune() -> bool {
    with_top(|r| r.may_prune).unwrap_or(false)
}

/// Whether an `omega` run is caching proofs on this thread.
pub fn active() -> bool {
    with_top(|_| ()).is_some()
}

/// The addresses of the atoms of the atoms state `state` (`atoms` computes them), once per state;
/// `None` outside a run.
pub fn atoms_key(state: &Obj, atoms: impl FnOnce() -> Vec<usize>) -> Option<std::rc::Rc<[usize]>> {
    if let Some(Some(k)) = with_top(|r| r.atoms_keys.get(&addr(state)).map(|(_, k)| k.clone())) {
        return Some(k);
    }
    let k: std::rc::Rc<[usize]> = atoms().into();
    with_top(|r| {
        r.atoms_keys.insert(addr(state), (state.clone(), k.clone()));
        k
    })
}

/// What each build of a [`memo`] proof after the first draws from the name generator.
#[derive(Clone, Copy)]
enum Draws {
    /// Built once: the second build measures it.
    Unknown,
    /// This many fresh names.
    Again(u64),
    /// The build replaced the generator (another prefix): built every time.
    Always,
}

struct Entry {
    /// The objects the key's addresses are of.
    _keep: Vec<Obj>,
    term: Expr,
    draws: Draws,
}

/// The name generator of the monad the proofs are built in: Lean's builds draw fresh names
/// (`mkFreshId`, for the metavariables of `mkAppM` and instance synthesis), and the names drawn
/// later must be the reference's (spec 001 FR1, FR3: the fresh names are hashed, and a hash order
/// can show).
pub trait FreshNames {
    /// The generator's prefix and next index.
    fn fresh_state(&mut self) -> (Obj, u64);
    /// Draws `n` fresh names without using them.
    fn skip_fresh(&mut self, n: u64);
}

/// The proof `build` gives for `key`, built once per run and shared. Lean builds it at every use:
/// each later use draws from the name generator what Lean's build would. When the first build
/// drew names, the second is done (its term dropped) to measure what a later one draws, and every
/// later one skips that many names. A failure is not remembered. Outside a run, `build` is called.
pub fn memo<M: FreshNames, E>(
    m: &mut M,
    key: Key,
    keep: &[&Obj],
    mut build: impl FnMut(&mut M) -> Result<Expr, E>,
) -> Result<Expr, E> {
    enum Hit {
        NoRun,
        Miss,
        Measure(Expr),
        Again(Expr, u64),
        Always,
    }
    let hit = with_top(|r| match r.proofs.get(&key) {
        None => Hit::Miss,
        Some(e) => match e.draws {
            Draws::Unknown => Hit::Measure(e.term.clone()),
            Draws::Again(n) => Hit::Again(e.term.clone(), n),
            Draws::Always => Hit::Always,
        },
    })
    .unwrap_or(Hit::NoRun);
    match hit {
        Hit::NoRun | Hit::Always => build(m),
        Hit::Again(t, n) => {
            m.skip_fresh(n);
            Ok(t)
        }
        Hit::Measure(t) => {
            let (p0, i0) = m.fresh_state();
            build(m)?;
            let (p1, i1) = m.fresh_state();
            let draws = if slean_leanobj::obj::name_eq(&p0, &p1) && i1 >= i0 {
                Draws::Again(i1 - i0)
            } else {
                Draws::Always
            };
            with_top(|r| {
                if let Some(e) = r.proofs.get_mut(&key) {
                    e.draws = draws;
                }
            });
            Ok(t)
        }
        Hit::Miss => {
            let (p0, i0) = m.fresh_state();
            let t = build(m)?;
            let (p1, i1) = m.fresh_state();
            // Rebuilt at each use: a proof with metavariables (it may read differently once they are
            // assigned), and with [`fresh_big_literals`] one with a big literal (spec 017 FR1: the
            // .olean holds one copy of each big number object, not shared by structure, so Lean's fresh
            // one at each build shows). A build that drew no fresh name needs no second build to
            // measure it: Meta's caches only grow during the run, so a later build does a part of this
            // one's work.
            let fresh = fresh_big_literals();
            if fresh && matches!(key, Key::Atoms(_)) {
                // The atoms are kept in the state: each build reaches the same objects.
                note_preexisting(&t);
            }
            let big = fresh && with_top(|r| holds_big_literal(r, &t)).unwrap_or(true);
            let draws = if t.has_mvar() || big {
                Draws::Always
            } else if i1 == i0 && slean_leanobj::obj::name_eq(&p0, &p1) {
                Draws::Again(0)
            } else {
                Draws::Unknown
            };
            with_top(|r| {
                r.proofs.insert(
                    key,
                    Entry {
                        _keep: keep.iter().map(|o| (*o).clone()).collect(),
                        term: t.clone(),
                        draws,
                    },
                );
                record_depths(r, &t);
            });
            Ok(t)
        }
    }
}

/// Records the deepest case-split hypothesis in scope that `e` and each of its subterms with free
/// variables contains (its index in `branches`; -1: none), walking the subterms not recorded
/// before, children first.
fn record_depths(r: &mut Run, e: &Expr) -> i32 {
    use slean_leanobj::obj::{ExprExt, ExprKind, ExprNode, name_eq};
    let known = |r: &Run, x: &Expr| -> Option<i32> {
        if !ExprNode::of(x).has_fvar() {
            return Some(-1);
        }
        r.depths.get(&addr(x.as_obj())).map(|(_, d)| *d)
    };
    if let Some(d) = known(r, e) {
        return d;
    }
    // (term, its children pushed)
    let mut todo: Vec<(Expr, bool)> = vec![(e.clone(), false)];
    while let Some((x, expanded)) = todo.pop() {
        if known(r, &x).is_some() {
            continue;
        }
        let n = ExprNode::of(&x);
        let kids: Vec<&Expr> = match n.kind {
            ExprKind::App => vec![n.expr(0), n.expr(1)],
            ExprKind::Lambda | ExprKind::Pi => vec![n.expr(1), n.expr(2)],
            ExprKind::Let => vec![n.expr(1), n.expr(2), n.expr(3)],
            ExprKind::MData => vec![n.expr(1)],
            ExprKind::Proj => vec![n.expr(2)],
            _ => vec![],
        };
        if !expanded && kids.iter().any(|k| known(r, k).is_none()) {
            todo.push((x.clone(), true));
            for k in kids {
                if known(r, k).is_none() {
                    todo.push((k.clone(), false));
                }
            }
            continue;
        }
        let mut d = kids
            .iter()
            .map(|k| known(r, k).unwrap_or(-1))
            .max()
            .unwrap_or(-1);
        if n.kind == ExprKind::FVar
            && let Some(i) = r
                .branches
                .iter()
                .position(|h| name_eq(h.fvar_name(), x.fvar_name()))
        {
            d = d.max(i as i32);
        }
        r.depths.insert(addr(x.as_obj()), (x.clone(), d));
    }
    known(r, e).unwrap_or(-1)
}

/// The number object of `Literal.natVal n` (constructor 0) when `n` is one, not a boxed scalar.
fn big_number(lit: &Obj) -> Option<&Obj> {
    let l = lit.ctor()?;
    let v = l.fields().first()?;
    (l.tag() == 0 && !v.is_scalar()).then_some(v)
}

/// Records the big number objects `e` reaches as ones every build reaches as the same object (`e`
/// is of the local context, or the atoms term): a cached proof holding them is shared.
pub fn note_preexisting(e: &Expr) {
    use slean_leanobj::obj::{ExprKind, ExprNode};
    with_top(|r| {
        let mut todo = vec![e.clone()];
        while let Some(x) = todo.pop() {
            if r.noted.insert(addr(x.as_obj()), x.clone()).is_some() {
                continue;
            }
            let n = ExprNode::of(&x);
            match n.kind {
                ExprKind::App => todo.extend([n.expr(0).clone(), n.expr(1).clone()]),
                ExprKind::Lambda | ExprKind::Pi => {
                    todo.extend([n.expr(1).clone(), n.expr(2).clone()])
                }
                ExprKind::Let => {
                    todo.extend([n.expr(1).clone(), n.expr(2).clone(), n.expr(3).clone()])
                }
                ExprKind::MData => todo.push(n.expr(1).clone()),
                ExprKind::Proj => todo.push(n.expr(2).clone()),
                ExprKind::Lit => {
                    if let Some(v) = big_number(&n.fields[0]) {
                        r.preexisting.insert(addr(v), v.clone());
                    }
                }
                _ => {}
            }
        }
    });
}

/// Whether `e` holds a natural number literal past the boxed range (an `mpz` object): Lean's
/// .olean compactor shares every other object by its bytes, but writes each big number object
/// it reaches as its own copy (`insert_mpz`, src/runtime/compact.cpp), so which of them are one
/// object shows in the file. Each distinct subterm is walked once per run.
fn holds_big_literal(r: &mut Run, e: &Expr) -> bool {
    use slean_leanobj::obj::{ExprKind, ExprNode};
    let known = |r: &Run, x: &Expr| r.big.get(&addr(x.as_obj())).map(|(_, b)| *b);
    let mut todo: Vec<(Expr, bool)> = vec![(e.clone(), false)];
    while let Some((x, expanded)) = todo.pop() {
        if known(r, &x).is_some() {
            continue;
        }
        let n = ExprNode::of(&x);
        let kids: Vec<&Expr> = match n.kind {
            ExprKind::App => vec![n.expr(0), n.expr(1)],
            ExprKind::Lambda | ExprKind::Pi => vec![n.expr(1), n.expr(2)],
            ExprKind::Let => vec![n.expr(1), n.expr(2), n.expr(3)],
            ExprKind::MData => vec![n.expr(1)],
            ExprKind::Proj => vec![n.expr(2)],
            _ => vec![],
        };
        if !expanded && kids.iter().any(|k| known(r, k).is_none()) {
            todo.push((x.clone(), true));
            for k in kids {
                if known(r, k).is_none() {
                    todo.push((k.clone(), false));
                }
            }
            continue;
        }
        let big = if n.kind == ExprKind::Lit {
            big_number(&n.fields[0]).is_some_and(|v| !r.preexisting.contains_key(&addr(v)))
        } else {
            kids.iter().any(|k| known(r, k).unwrap_or(true))
        };
        r.big.insert(addr(x.as_obj()), (x.clone(), big));
    }
    known(r, e).unwrap_or(true)
}

/// Runs `f` in the case split's branch that assumes `h`.
pub fn in_branch<R>(h: &Expr, f: impl FnOnce() -> R) -> R {
    struct Pop(bool);
    impl Drop for Pop {
        fn drop(&mut self) {
            if self.0 {
                with_top(|r| r.branches.pop());
            }
        }
    }
    let pushed = with_top(|r| r.branches.push(h.clone())).is_some();
    let _pop = Pop(pushed);
    f()
}

/// `mkLambdaFVars #[h] e` for the hypothesis `h : ty` (named `n`) of the innermost branch, which
/// `e` (its proof of `False`) mentions: `.lam n ty.headBeta (e.abstract #[h]) .default`, as Lean\'s
/// `mkBinding` gives it for a local hypothesis and a term without metavariables. The parts of `e`
/// cached before `h` was assumed are not walked: they can't contain it. `None` outside a run, or
/// with metavariables (the caller then calls `mkLambdaFVars`).
pub fn lambda_branch(
    n: &lean_types::init::prelude::Name,
    ty: &Expr,
    h: &Expr,
    e: &Expr,
) -> Option<Expr> {
    use slean_leanobj::obj::{ExprExt, ExprKind, ExprNode, mk_bvar, name_eq};
    if e.has_mvar() || ty.has_mvar() {
        return None;
    }
    let (d, depths) = with_top(|r| {
        let d = r.branches.len() as i32 - 1;
        let top = r.branches.last().cloned();
        (d, top, std::mem::take(&mut r.depths))
    })
    .and_then(|(d, top, depths)| match top {
        Some(t) if name_eq(t.fvar_name(), h.fvar_name()) => Some((d, depths)),
        _ => {
            with_top(|r| r.depths = depths);
            None
        }
    })?;
    let keep = |m: &Expr, _: u32| {
        let mn = ExprNode::of(m);
        (!mn.has_fvar() && !mn.has_mvar())
            || depths.get(&addr(m.as_obj())).is_some_and(|(_, k)| *k < d)
    };
    let body = slean_leanobj::replace::replace_keeping(e, keep, |m, offset| {
        let mn = ExprNode::of(m);
        if !mn.has_fvar() && !mn.has_mvar() {
            return Some(m.clone());
        }
        if mn.kind == ExprKind::FVar && name_eq(h.fvar_name(), m.fvar_name()) {
            return Some(mk_bvar(&lean_obj::Nat::from_u64(offset as u64).into_obj()));
        }
        None
    });
    let ty = crate::data::vocab::expr2::head_beta(ty.clone());
    let lam = Expr::lam(
        n.clone(),
        ty,
        body,
        lean_types::lean::expr::BinderInfo::Default,
    );
    // Its new parts recorded, so that the outer branches skip what does not mention theirs.
    with_top(|r| {
        r.depths = depths;
        record_depths(r, &lam);
    });
    Some(lam)
}

/// Records `closure`, a delayed proof that runs the Rust function `site` over the Lean values
/// `caps` ([`proof_digest`] reads it when a proof holding it is keyed).
pub fn register_proof(closure: &Obj, site: std::any::TypeId, caps: &[Obj]) {
    with_top(|r| {
        r.proof_closures.insert(
            addr(closure),
            (closure.clone(), ProofSource::Built(site, caps.to_vec())),
        )
    });
}

/// Records `closure` as running the delayed proof `of` (its result is `of`'s).
pub fn register_alias(closure: &Obj, of: &Obj) {
    with_top(|r| {
        r.proof_closures.insert(
            addr(closure),
            (closure.clone(), ProofSource::Runs(of.clone())),
        )
    });
}

/// A 128-bit digest of `words` (two independent `mixHash` lanes).
fn digest_words(words: &[u128]) -> u128 {
    let (mut a, mut b) = (0x243f_6a88_85a3_08d3u64, 0x1319_8a2e_0370_7344u64);
    for &w in words {
        for half in [w as u64, (w >> 64) as u64] {
            a = slean_hash::mix_hash(a, half);
            b = slean_hash::mix_hash(b, half ^ 0x9e37_79b9_7f4a_7c15);
        }
    }
    (u128::from(a) << 64) | u128::from(b)
}

/// The content of a delayed proof that runs `site` over `caps`: the function, and each argument
/// by value (its structural digest; a delayed proof made in the run by its own content; anything
/// else, such as a big number, by identity). Two proofs with the same content build the same term
/// over the same atoms (spec 001 FR2), so they share one cache entry. `None` outside a run.
pub fn proof_digest(site: std::any::TypeId, caps: &[Obj]) -> Option<u128> {
    RUNS.with(|runs| {
        let mut runs = runs.borrow_mut();
        let r = runs.last_mut()?;
        Some(content_digest(r, site, caps, 0))
    })
}

fn content_digest(r: &mut Run, site: std::any::TypeId, caps: &[Obj], depth: usize) -> u128 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    site.hash(&mut h);
    let mut words = vec![u128::from(h.finish())];
    for c in caps {
        words.push(value_digest(r, c, depth));
    }
    digest_words(&words)
}

/// One argument's digest (tagged: 1 a delayed proof, 2 a value, 3 an identity).
fn value_digest(r: &mut Run, c: &Obj, depth: usize) -> u128 {
    let a = addr(c);
    if let Some(&d) = r.proof_digests.get(&a) {
        return digest_words(&[1, d]);
    }
    if depth < 64
        && let Some((_, src)) = r.proof_closures.get(&a)
    {
        let d = match src {
            ProofSource::Built(site, caps) => {
                let (site, caps) = (*site, caps.clone());
                content_digest(r, site, &caps, depth + 1)
            }
            ProofSource::Runs(of) => {
                let of = of.clone();
                let d = value_digest(r, &of, depth + 1);
                // Its own digest is the proof's.
                r.proof_digests.insert(a, d);
                return d;
            }
        };
        r.proof_digests.insert(a, d);
        return digest_words(&[1, d]);
    }
    let walk = r
        .values
        .get_or_insert_with(|| lean_obj::graph::Walk::new(usize::MAX).in_memory());
    r.kept.entry(a).or_insert_with(|| c.clone());
    match walk.fingerprint(c) {
        Some(d) => digest_words(&[2, d]),
        None => digest_words(&[3, a as u128]),
    }
}

/// Whether `e` mentions the innermost case split's hypothesis (one of its subterms recorded with
/// that depth); `None` outside a run.
pub fn mentions_top_branch(e: &Expr) -> Option<bool> {
    with_top(|r| {
        let d = r.branches.len() as i32 - 1;
        d >= 0 && record_depths(r, e) >= d
    })
}
