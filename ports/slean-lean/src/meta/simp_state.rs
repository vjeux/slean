//! The `Simp.State` a native run shares with the code it calls (spec 027 FR54).
//!
//! Lean's state, which `SimpM`'s code reads and writes, is the state. A run keeps here only what it did
//! since that state last had everything, hands it over before code of Lean's runs and where the run
//! ends ([`hand_over`]), and asks Lean's maps for what it does not find here. So a simproc or a
//! discharger finds the cache, the used theorems and the step count the run has reached, what it
//! writes there counts for the run, and a state kept over many calls costs a call what it looks up and
//! adds, not what the state holds.
//!
//! `congrCache` stays the engine's own ([`slean_meta_arena::simp::Simp`]): Lean's code finds what it
//! filed there itself, and computes again what the run did.

use super::foreign::{Reentry, decode_term, known_to_lean, open_names};
use super::*;
use lean_types::lean::meta::tactic::simp::types::UsedSimps;
use slean_meta_arena::simp::Res;
use slean_rt::containers::smap::SMapExt as _;
use std::rc::Rc;

type Cache = lean_types::lean::data::s_map::SMap<Expr, SimpResult>;

/// What a run did to its `Simp.State` since the last [`hand_over`].
#[derive(Default)]
pub(super) struct RunState {
    /// `cache`: the state's own, then one for each `withFreshCache` and `withPreservedCache` the
    /// engine is in, the innermost last.
    cache: Vec<Layer>,
    /// Lean's `cache` has no entry.
    lean_empty: bool,
    /// `dsimpCache` as the state has it.
    dsimp: DsimpLayer,
    /// The ones the running `dsimp`s took (`withInDSimpWithCache`), the innermost last.
    dsimps: Vec<DsimpLayer>,
    /// `usedTheorems`' new entries, in order.
    used: Vec<OriginRef>,
    /// The `discharge?'`s the engine is in, the innermost last.
    marks: Vec<UsedMark>,
    /// `numSteps`
    pub(super) num_steps: u64,
    /// Lean's terms for the run's.
    encoded: FxHashMap<ExprId, Expr>,
}

/// A cache of [`RunState::cache`].
#[derive(Default)]
struct Layer {
    /// `withFreshCache`'s: what is below is not seen.
    fresh: bool,
    /// The entries, by [`slean_meta_arena::simp::eqv_key`].
    found: FxHashMap<ExprId, Res>,
    /// The terms filed since the last hand-over, in order.
    order: Vec<ExprId>,
    /// The terms among them that name a metavariable Lean does not know: the run's end hands them
    /// over.
    later: Vec<ExprId>,
    /// Lean's cache where the layer starts, once Lean's state has the layer: what its end puts back.
    before: Option<Cache>,
}

/// A `dsimpCache`.
#[derive(Default)]
struct DsimpLayer {
    found: FxHashMap<ExprId, ExprId>,
    /// As [`Layer::order`].
    order: Vec<ExprId>,
    /// As [`Layer::later`].
    later: Vec<ExprId>,
    below: Below,
}

/// What a [`DsimpLayer`] adds to.
#[derive(Default)]
enum Below {
    /// Nothing.
    #[default]
    Nothing,
    /// The map in Lean's state.
    State,
    /// The map Lean's state had where the `dsimp` that took it started.
    Taken(Obj),
}

/// `discharge?'`'s `usedTheorems`, which it puts back when it fails.
struct UsedMark {
    /// How many of [`RunState::used`] there were.
    len: usize,
    /// Lean's, once Lean's state has those.
    before: Option<UsedSimps>,
}

impl RunState {
    /// A run of `sm`'s starts.
    pub(super) fn of(sm: &crate::simp::runtime::SimpM<'_>) -> RunState {
        use crate::simp::runtime::SimpOps as _;
        sm.with_simp_state(|s| RunState {
            cache: vec![Layer::default()],
            lean_empty: Cache::cast_ref(s.cache()).is_empty(),
            dsimp: DsimpLayer {
                below: Below::State,
                ..Default::default()
            },
            num_steps: steps(s),
            ..Default::default()
        })
    }

    /// `recordSimpTheorem o`'s `usedTheorems` entry.
    pub(super) fn record_used(&mut self, o: OriginRef) {
        self.used.push(o);
    }
}

fn steps(s: &lean_types::lean::meta::tactic::simp::types::State) -> u64 {
    s.num_steps().to_u64().unwrap_or(u64::MAX)
}

fn reentry(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Rc<Reentry> {
    seed(chk).reentry.clone().expect("a simp run's SimpM")
}

/// `modify fun s => { s with cache := f s.cache }`, the cache moved out of the state, so that `f`
/// updates it in place.
fn update_cache(re: &Reentry, f: impl FnOnce(Cache) -> Cache) {
    update_field(re, 0, |c| f(Cache::from_obj(c)).into_obj());
}

/// `modify fun s => { s with dsimpCache := f s.dsimpCache }`, likewise.
fn update_dsimp_cache(re: &Reentry, f: impl FnOnce(Obj) -> Obj) {
    update_field(re, 2, f);
}

fn update_field(re: &Reentry, i: usize, f: impl FnOnce(Obj) -> Obj) {
    re.simp_st.modify(|s| {
        let mut o = s.into_obj();
        let mut c = o.make_mut().expect("Simp.State: a constructor");
        let field = c.take(i);
        c.set(i, f(field));
        Value::from_obj(o)
    });
}

/// The names of the binders the engine is under, for [`decoded`]; [`encoded`] has them too from here
/// on.
fn binders(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> FxHashMap<NameId, ExprId> {
    let mut memo = std::mem::take(&mut seed(chk).state.encoded);
    let names = open_names(chk, &mut memo);
    seed(chk).state.encoded = memo;
    names
}

/// Lean's term for `e`.
fn encoded(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId) -> Option<Expr> {
    let mut memo = std::mem::take(&mut seed(chk).state.encoded);
    let x = encode(chk, e, &mut memo);
    seed(chk).state.encoded = memo;
    x
}

/// `x`, of Lean's state, as the engine's term.
fn decoded(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    re: &Reentry,
    names: &FxHashMap<NameId, ExprId>,
    x: &Expr,
) -> Option<ExprId> {
    use lean_types::lean::meta::basic::StateApi as _;
    let mctx = re.meta_st.get().mctx().clone();
    decode_term(chk, &mctx, names, x)
}

/// `cache.find? e`
pub(super) fn cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<Res> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    let k = slean_meta_arena::simp::eqv_key(chk, e);
    let st = &seed(chk).state;
    for l in st.cache.iter().rev() {
        if let Some(&r) = l.found.get(&k) {
            return Some(r);
        }
        if l.fresh {
            // Lean's state starts from nothing there too, once it has the layer.
            l.before.as_ref()?;
            break;
        }
    }
    if st.lean_empty {
        return None;
    }
    let re = reentry(chk);
    let names = binders(chk);
    let x = encoded(chk, e)?;
    let r = Cache::cast_ref(re.simp_st.get().cache()).find(&x)?.clone();
    let expr = decoded(chk, &re, &names, r.expr())?;
    let proof = match r.proof_q().get() {
        None => None,
        Some(p) => Some(decoded(chk, &re, &names, p)?),
    };
    Some(Res {
        expr,
        proof,
        cache: r.cache(),
    })
}

/// `cache.insert e r`
pub(super) fn cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, e: ExprId, r: Res) {
    let k = slean_meta_arena::simp::eqv_key(chk, e);
    let layer = seed(chk).state.cache.last_mut();
    let l = layer.expect("the state's own cache");
    if l.found.insert(k, r).is_none() {
        l.order.push(e);
    }
}

/// `withFreshCache` (`fresh`) or `withPreservedCache` starts.
pub(super) fn enter_cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, fresh: bool) {
    seed(chk).state.cache.push(Layer {
        fresh,
        ..Default::default()
    });
}

/// It ends: the cache is the one from before.
pub(super) fn leave_cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    let l = seed(chk).state.cache.pop().expect("a cache to leave");
    let Some(before) = l.before else { return };
    let re = reentry(chk);
    let mut empty = false;
    update_cache(&re, |c| {
        let c = if l.fresh { before } else { c.back_to(&before) };
        empty = c.is_empty();
        c
    });
    seed(chk).state.lean_empty = empty;
}

/// `withInDSimpWithCache` starts: the `dsimp` takes the state's cache, whose place an empty one takes.
pub(super) fn enter_dsimp(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    let st = &mut seed(chk).state;
    let taken = std::mem::take(&mut st.dsimp);
    st.dsimps.push(taken);
}

/// It ends: its cache goes into the state, unless an exception ended it (`done` is false).
pub(super) fn leave_dsimp(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, done: bool) {
    let st = &mut seed(chk).state;
    let l = st.dsimps.pop().expect("a dsimp to leave");
    if done {
        st.dsimp = l;
    }
}

/// The running `dsimp`'s entry for `e`.
pub(super) fn dsimp_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    let l = seed(chk).state.dsimps.last()?;
    if let Some(&r) = l.found.get(&e) {
        return Some(r);
    }
    let taken = match &l.below {
        Below::Nothing => return None,
        Below::State => None,
        Below::Taken(m) => Some(m.clone()),
    };
    let re = reentry(chk);
    let map = taken.unwrap_or_else(|| re.simp_st.get().dsimp_cache().clone());
    if slean_rt::containers::hash_map::raw::size(&map) == 0 {
        return None;
    }
    let names = binders(chk);
    let x = encoded(chk, e)?;
    let r = crate::simp::dsimp::dsimp_cache_find(&map, &x)?;
    let r = decoded(chk, &re, &names, &r)?;
    let l = seed(chk).state.dsimps.last_mut()?;
    l.found.insert(e, r);
    Some(r)
}

/// Files `r` there for `e`.
pub(super) fn dsimp_cache(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
) {
    if let Some(l) = seed(chk).state.dsimps.last_mut()
        && l.found.insert(e, r).is_none()
    {
        l.order.push(e);
    }
}

/// `discharge?'` starts: a failed one puts back the `usedTheorems` of now.
pub(super) fn mark_used(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    let st = &mut seed(chk).state;
    st.marks.push(UsedMark {
        len: st.used.len(),
        before: None,
    });
}

/// It ends; a `failed` one puts them back.
pub(super) fn unmark_used(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, failed: bool) {
    let st = &mut seed(chk).state;
    let mark = st.marks.pop().expect("a discharge?' to leave");
    if !failed {
        return;
    }
    match mark.before {
        None => st.used.truncate(mark.len),
        Some(before) => {
            st.used.clear();
            let re = reentry(chk);
            re.simp_st.modify(|s| s.with_used_theorems(before));
        }
    }
}

/// What a hand-over is for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum For {
    /// Code of Lean's the run calls.
    Call,
    /// The run's end, for whoever goes on with the state.
    End,
    /// The run's end where the caller keeps the used theorems and the diagnostics only.
    Stats,
}

/// Writes what the run did into Lean's state: its caches, the theorems it used, the diagnostics, its
/// step count.
pub(super) fn hand_over(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    to: For,
) -> crate::meta::imports::MetaResult<()> {
    let re = reentry(chk);
    if to != For::Stats {
        binders(chk);
        hand_over_cache(chk, &re, to);
        hand_over_dsimp(chk, &re, to);
    }
    let (used, diag) = records(chk);
    let st = &mut seed(chk).state;
    let (mut marks, num_steps) = (std::mem::take(&mut st.marks), st.num_steps);
    let depth = chk.rec_depth;
    let r = re.run(&re.meta_ctx, &re.simp_ctx, depth, |sm| {
        use crate::simp::runtime::SimpOps as _;
        let mut used = used.into_iter();
        let mut at = 0;
        for m in marks.iter_mut().filter(|m| m.before.is_none()) {
            for o in used.by_ref().take(m.len - at) {
                crate::simp::types::record_used_theorem(sm, o)?;
            }
            at = m.len;
            m.before = Some(sm.with_simp_state(|s| s.used_theorems().clone()));
        }
        apply_records(sm, used, diag, num_steps)
    });
    seed(chk).state.marks = marks;
    r
}

/// Takes up the state as code of Lean's left it.
pub(super) fn take_back(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) {
    let re = reentry(chk);
    let (num_steps, lean_empty) = {
        let s = re.simp_st.get();
        (steps(&s), Cache::cast_ref(s.cache()).is_empty())
    };
    let st = &mut seed(chk).state;
    st.num_steps = num_steps;
    st.lean_empty = lean_empty;
}

/// The terms the run's end writes into the caches, which the metavariables they name are declared
/// for ([`write_back`]).
pub(super) fn reach(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Vec<ExprId> {
    let st = &seed(chk).state;
    let mut out = Vec::new();
    let mut terms = Vec::new();
    for l in &st.cache {
        terms.extend(l.later.iter().chain(&l.order));
    }
    let dsimps = st.dsimp.later.iter().chain(&st.dsimp.order);
    out.extend(dsimps.flat_map(|e| [*e, st.dsimp.found[e]]));
    for e in terms {
        let k = slean_meta_arena::simp::eqv_key(chk, e);
        out.push(e);
        for l in &seed(chk).state.cache {
            if let Some(r) = l.found.get(&k) {
                out.push(r.expr);
                out.extend(r.proof);
            }
        }
    }
    let mut clean = rustc_hash::FxHashSet::default();
    out.retain(|&x| chk.st.expr(x).has_mvar() && !has_local_fvar(chk, x, &mut clean));
    out
}

fn hand_over_cache(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry, to: For) {
    let mut layers = std::mem::take(&mut seed(chk).state.cache);
    let mut lean_empty = seed(chk).state.lean_empty;
    let mut clean = rustc_hash::FxHashSet::default();
    for (i, l) in layers.iter_mut().enumerate() {
        if i > 0 && l.before.is_none() {
            update_cache(re, |c| {
                l.before = Some(c.clone());
                if l.fresh { Cache::empty() } else { c.switch() }
            });
            lean_empty |= l.fresh;
        }
        let mut terms = std::mem::take(&mut l.order);
        if to == For::End {
            terms.splice(0..0, std::mem::take(&mut l.later));
        }
        let mut new = Vec::with_capacity(terms.len());
        for e in terms {
            // An entry under a binder that ended is found by no later term.
            if to == For::End && has_local_fvar(chk, e, &mut clean) {
                continue;
            }
            let k = slean_meta_arena::simp::eqv_key(chk, e);
            let Some(&r) = l.found.get(&k) else { continue };
            let known = to == For::End
                || [Some(e), Some(r.expr), r.proof]
                    .into_iter()
                    .flatten()
                    .all(|x| known_to_lean(chk, re, x));
            if !known {
                l.later.push(e);
                continue;
            }
            let (Some(x), Some(expr)) = (encoded(chk, e), encoded(chk, r.expr)) else {
                continue;
            };
            let proof = match r.proof {
                None => None,
                Some(p) => match encoded(chk, p) {
                    Some(p) => Some(p),
                    None => continue,
                },
            };
            l.found.remove(&k);
            new.push((x, crate::simp::types::mk_result(expr, proof, r.cache)));
        }
        if !new.is_empty() {
            lean_empty = false;
            update_cache(re, |c| new.into_iter().fold(c, |c, (k, r)| c.insert(k, r)));
        }
    }
    let st = &mut seed(chk).state;
    st.cache = layers;
    st.lean_empty = lean_empty;
}

fn hand_over_dsimp(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, re: &Reentry, to: For) {
    let empty = || slean_rt::containers::hash_map::raw::empty(8);
    let st = &mut seed(chk).state;
    for l in &mut st.dsimps {
        if matches!(l.below, Below::State) {
            update_dsimp_cache(re, |m| {
                l.below = Below::Taken(m);
                empty()
            });
        }
    }
    let mut l = std::mem::take(&mut st.dsimp);
    match std::mem::replace(&mut l.below, Below::State) {
        Below::State => {}
        Below::Nothing => update_dsimp_cache(re, |_| empty()),
        Below::Taken(m) => update_dsimp_cache(re, |_| m),
    }
    let mut terms = std::mem::take(&mut l.order);
    if to == For::End {
        terms.splice(0..0, std::mem::take(&mut l.later));
    }
    // From here on the state's map has them, and what the code does to it counts.
    let found = std::mem::take(&mut l.found);
    let mut new = Vec::with_capacity(terms.len());
    for e in terms.into_iter().chain(std::mem::take(&mut l.later)) {
        let Some(&r) = found.get(&e) else { continue };
        if to != For::End && !(known_to_lean(chk, re, e) && known_to_lean(chk, re, r)) {
            l.later.push(e);
            l.found.insert(e, r);
        } else if let (Some(x), Some(y)) = (encoded(chk, e), encoded(chk, r)) {
            new.push((x, y));
        }
    }
    if !new.is_empty() {
        update_dsimp_cache(re, |m| {
            let insert = crate::simp::dsimp::dsimp_cache_insert;
            new.iter().fold(m, |m, (e, r)| insert(m, e, r))
        });
    }
    seed(chk).state.dsimp = l;
}

/// The theorems the run used and its diagnostics since the last hand-over, as Lean's.
fn records(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> (Vec<Origin>, Option<Box<Diag>>) {
    let used = std::mem::take(&mut seed(chk).state.used);
    let used = origins_of(chk, &used);
    let Some(d) = seed(chk).diag.as_mut().map(std::mem::take) else {
        return (used, None);
    };
    let bad_keys = {
        let thms = &seed(chk).thms;
        let thm = |t: &ThmRef| thms[t.0 as usize].clone();
        d.bad_keys.iter().map(thm).collect()
    };
    let unfolds = chk.unfolds.as_mut().map(std::mem::take);
    let unfolds = unfolds.unwrap_or_default();
    let instances = chk.ctx.diag_instances.take();
    let name = |n: NameId| chk.ctx.name_obj(&chk.st, n);
    let diag = Diag {
        bad_keys,
        congr: d.congr.iter().map(|&n| name(n)).collect(),
        unfolds: unfolds.into_iter().map(|(n, c)| (name(n), c)).collect(),
        instances: instances.into_iter().map(name).collect(),
        synth_pending_failures: chk.ctx.diag_synth_pending.take(),
        used: origins_of(chk, &d.used),
        tried: origins_of(chk, &d.tried),
    };
    (used, Some(Box::new(diag)))
}
