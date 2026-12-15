//! spec 027 FR12: a replay memo of `whnf` (`Lean/Meta/WHNF.lean`'s `whnfImp`) on terms with free
//! variables and no metavariables, which Lean's own whnf cache skips (`useWHNFCache`). Proofs that
//! reduce the same such terms again and again (Lean-workbook 37427 and 29433, through
//! `getStuckMVar?`'s `whnf` of major premises) spend most of their time redoing them.
//!
//! An entry is the call's result, how far it moved the name generator's counter, the heartbeats it
//! took and the whnf / inferType cache inserts it made (nested ones included). A hit moves the
//! counter as far, charges those heartbeats, makes those inserts again and returns the result (the
//! caller's own term when the call returned its term), so names, caches and so the module's bytes
//! are those of the real call. A call is recorded only when it returned normally and left
//! everything else as it found it: the core state but the name generator (same prefix), the
//! metavariable context, `zetaDeltaFVarIds`, `postponed`, the diagnostics, and every Meta cache but
//! those two, with no cache replaced wholesale.
//!
//! An entry is keyed by the term (structural equality), the Meta and core contexts (configuration,
//! `zetaDeltaSet`, local instances, `synthPendingDepth`, options) by object, all held
//! so that their addresses stay theirs, and dies at each new environment (an `addDecl`). The local
//! context is checked through the declarations the call could read: those of the term's free
//! variables, closed over their types and values, each the very object recorded, whatever else
//! the context holds. A hit needs `currRecDepth` at most the recorded one, so that it cannot skip
//! a `maxRecDepth` error.
//!
//! Only without a heartbeat limit (`maxHeartbeats` 0): a replayed count is the recorded call's,
//! which an allocation-counted rerun need not match, so with a limit the memo stays out of the
//! way of where it is hit. `SLEAN_TUNE=whnf-memo-limited=1` lets it run under a limit too, while
//! at least an eighth of the limit is left (off by default, for measurements). A term is recorded only once it was seen making at least
//! `whnf-memo-min-work` entries into `whnf` and `isExprDefEqAux` (`SLEAN_TUNE`, default 16): a cheaper call costs less
//! than its entry.
//! Entries per thread: two generations of `CAP / 2`, a hit in the old one moving to the young one.
//! `SLEAN_OFF=whnf-memo` turns it off; `SLEAN_LOG=whnf-memo` reports each thread's counts.

use crate::basic::MetaOps as _;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::{Nat, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
use lean_types::monad::MetaM;
use slean_leanobj::fx::FxHashMap as HashMap;
use std::cell::RefCell;

/// The most entries a thread keeps: two generations of `CAP / 2` (a hit in the old one moves the
/// entry to the young one; the old one is dropped when the young one fills), an approximate LRU.
const CAP: usize = 300_000;

/// The most entries one key keeps (the same term under different local declarations).
const PER_KEY: usize = 4;

/// The most cache inserts a recorded call may make (nested calls' included): past it, the call
/// and every call around it go unrecorded, so that the inserts of a large unification (millions,
/// each frame copying its callees') are not held.
const MAX_INSERTS: usize = 1024;

/// The fewest Meta core entries a call must make (its own included: [`tick`]) to be recorded
/// (`SLEAN_TUNE=whnf-memo-min-work`): a cheaper call costs less than recording it and checking
/// its entry. Entries, not heartbeats: the calls worth replaying (37427's) allocate little and
/// compute much; and not time, which a loaded machine would make decide differently.
fn min_cost() -> u64 {
    static MIN: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| slean_config::tune::<u64>("whnf-memo-min-work").unwrap_or(16))
}

thread_local! {
    /// The Meta core entries this thread made ([`tick`]).
    static WORK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Counts an entry of `whnf` or `isExprDefEqAux` (the two memos' own entries; hooks on hotter
/// functions cost more than they told, a thread-local access each): the memos' deterministic
/// measure of what a call costs.
fn tick() {
    WORK.with(|w| w.set(w.get().wrapping_add(1)));
}

fn work() -> u64 {
    WORK.with(|w| w.get())
}

/// The cost table's size (direct-mapped by `Expr.Data`).
const COST_SLOTS: usize = 1 << 16;

thread_local! {
    /// The Meta core entries each term (by `Expr.Data`, direct-mapped) made the last time it was
    /// reduced: a term first seen, or last seen cheap, is reduced with no bookkeeping beyond
    /// this, so that the memo costs nothing where it cannot pay (a call's bookkeeping holds its
    /// term, which also costs the term's in-place updates).
    static COSTS: RefCell<Vec<(u64, u32, u32)>> = RefCell::new(vec![(0, 0, 0); COST_SLOTS]);
}

fn cost_slot(data: u64) -> usize {
    ((data ^ (data >> 29) ^ (data >> 47)) as usize) & (COST_SLOTS - 1)
}

/// Whether `data`'s term is worth recording: this thread saw it [`MIN_SEEN`] times already, the
/// last one making at least [`min_cost`] entries. A term seen once or twice is reduced with no
/// bookkeeping (a term met twice is common, an entry for it is a loss: its recording holds the
/// term and walks its declarations).
fn worth(data: u64) -> bool {
    COSTS.with(|c| {
        let (d, cost, seen) = c.borrow()[cost_slot(data)];
        d == data && seen >= MIN_SEEN && u64::from(cost) >= min_cost()
    })
}

/// How many times a term is seen before it is recorded.
const MIN_SEEN: u32 = 2;

fn note_cost(data: u64, cost: u64) {
    COSTS.with(|c| {
        let mut c = c.borrow_mut();
        let slot = &mut c[cost_slot(data)];
        let seen = if slot.0 == data {
            slot.2.saturating_add(1)
        } else {
            1
        };
        *slot = (data, u32::try_from(cost).unwrap_or(u32::MAX), seen);
    });
}

thread_local! {
    /// `fvar_closure`'s sets and stack, kept between calls (a fresh set's growth cost more than
    /// the walk).
    static SCRATCH: RefCell<(
        slean_leanobj::fx::FxHashSet<usize>,
        slean_leanobj::fx::FxHashSet<usize>,
        Vec<Expr>,
    )> = RefCell::new(Default::default());
}

/// A recorded cache insert: the `Meta.Cache` field, its key and value.
#[derive(Clone)]
struct Insert {
    field: usize,
    key: Obj,
    value: Obj,
}

struct Entry {
    /// The term (compared with `Expr.equal`: binder names and infos too, as they reach results).
    e: Expr,
    /// The contexts' parts ([`context_parts`]), and the objects they name, held so that their
    /// addresses stay theirs.
    parts: [u64; 12],
    _held: Vec<Obj>,
    /// The local declarations the call could read: those of the term's free variables, closed
    /// over their types and values (`fvar_closure`), as (fvar id, declaration object). A hit needs
    /// the local context to map each id to that very object, whatever else it holds.
    decls: Vec<(Obj, Obj)>,
    /// `currRecDepth` when recorded: a hit needs a depth at most this, so that it cannot skip a
    /// `maxRecDepth` error the real call would raise.
    depth: u64,
    result: Expr,
    /// The result was the term itself (whnf left it as it was): a hit returns the caller's term,
    /// so that the callers' pointer-equality checks (`r == e`: nothing changed) still see it.
    result_is_input: bool,
    ngen: u64,
    heartbeats: u64,
    inserts: Vec<Insert>,
}

#[derive(Default)]
struct Stats {
    lookups: u64,
    hits: u64,
    stores: u64,
    not_ok: u64,
    impure: u64,
    /// Pure calls not recorded: cheaper than `min_cost`.
    cheap: u64,
    clears: u64,
}

#[derive(Default)]
struct Memo {
    env: usize,
    /// The young generation and the old one.
    map: HashMap<[u64; 2], Vec<Entry>>,
    old: HashMap<[u64; 2], Vec<Entry>>,
    /// Entries in `map`.
    young_len: usize,
    stats: Stats,
    last_dump: Option<std::time::Instant>,
}

/// The local declarations of `e`'s free variables, closed over their types and values, as (fvar
/// id, declaration object) pairs; `None` when a free variable is not in `lctx`.
fn fvar_closure(
    lctx: &lean_types::lean::local_context::LocalContext,
    e: &Expr,
) -> Option<Vec<(Obj, Obj)>> {
    use lean_types::lean::local_context::{LocalContextApi as _, LocalDeclView};
    use slean_core::rt::views::ExprView;
    let map = lctx.fvar_id_to_decl();
    let mut out: Vec<(Obj, Obj)> = Vec::new();
    let mut scratch = SCRATCH.with(|s| std::mem::take(&mut *s.borrow_mut()));
    let (seen_fv, seen_e, stack) = (&mut scratch.0, &mut scratch.1, &mut scratch.2);
    seen_fv.clear();
    seen_e.clear();
    stack.clear();
    stack.push(e.clone());
    let r = (|| {
        while let Some(x) = stack.pop() {
            if !x.has_fvar() || !seen_e.insert(x.as_obj().addr()) {
                continue;
            }
            match x.view() {
                ExprView::Fvar { fvar_id } => {
                    if !seen_fv.insert(fvar_id.as_obj().addr()) {
                        continue;
                    }
                    let d = map.find(fvar_id)?;
                    out.push((fvar_id.as_obj().clone(), d.as_obj().clone()));
                    match d.view() {
                        LocalDeclView::Cdecl { r#type, .. } => stack.push(r#type.clone()),
                        LocalDeclView::Ldecl { r#type, value, .. } => {
                            stack.push(r#type.clone());
                            stack.push(value.clone());
                        }
                    }
                }
                ExprView::App { r#fn, arg } => {
                    stack.push(r#fn.clone());
                    stack.push(arg.clone());
                }
                ExprView::Lam {
                    binder_type, body, ..
                }
                | ExprView::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push(binder_type.clone());
                    stack.push(body.clone());
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    stack.push(r#type.clone());
                    stack.push(value.clone());
                    stack.push(body.clone());
                }
                ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
                ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
                _ => {}
            }
        }
        Some(())
    })();
    stack.clear();
    if seen_e.capacity() > 1 << 16 {
        *seen_e = Default::default();
    }
    SCRATCH.with(|s| *s.borrow_mut() = scratch);
    r.map(|()| out)
}

/// Whether `lctx` maps each recorded fvar id to the recorded declaration object.
fn decls_match(lctx: &lean_types::lean::local_context::LocalContext, decls: &[(Obj, Obj)]) -> bool {
    use lean_types::lean::local_context::LocalContextApi as _;
    let map = lctx.fvar_id_to_decl();
    decls.iter().all(|(fv, d)| {
        map.find(<lean_types::lean::expr::FVarId as Value>::cast_ref(fv))
            .is_some_and(|x| x.as_obj().addr() == d.addr())
    })
}

thread_local! {
    static MEMO: RefCell<Memo> = RefCell::new(Memo::default());
    /// The inserts of the calls being recorded, innermost last.
    /// `None`: more than [`MAX_INSERTS`] (the call is not recorded, nor any call around it).
    static LOG: RefCell<Vec<Option<Vec<Insert>>>> = const { RefCell::new(Vec::new()) };
    /// Wholesale replacements of the Meta cache on this thread.
    static REPLACED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Whether the memo is on (unless `SLEAN_OFF=whnf-memo`).
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| !slean_config::off("whnf-memo"))
}

/// Records an insert into `Meta.Cache` field `field` for the calls being recorded.
pub fn log_insert(field: usize, key: &Obj, value: &Obj) {
    if !enabled() {
        return;
    }
    LOG.with(|l| {
        if let Some(top) = l.borrow_mut().last_mut() {
            match top {
                Some(v) if v.len() < MAX_INSERTS => v.push(Insert {
                    field,
                    key: key.clone(),
                    value: value.clone(),
                }),
                _ => *top = None,
            }
        }
    });
}

/// Notes a wholesale replacement of the Meta cache (a reset or a restore).
pub fn cache_replaced() {
    if enabled() {
        REPLACED.with(|r| r.set(r.get() + 1));
    }
}

/// The addresses of a constructor object's object fields.
fn fields(o: &Obj) -> Vec<usize> {
    o.ctor()
        .map(|c| (0..c.num_objs()).map(|i| c.field(i).addr()).collect())
        .unwrap_or_default()
}

/// What a call may change, before and after it.
#[derive(PartialEq, Eq)]
struct Snap {
    ngen_obj: usize,
    prefix: usize,
    idx: u64,
    core: Vec<usize>,
    meta: Vec<usize>,
    cache: Vec<usize>,
    replaced: u64,
}

fn snap(m: &MetaM<'_>) -> Snap {
    let (ngen_obj, prefix, idx, core) = m.inner().with_state(|s| {
        let ng = s.ngen();
        (
            ng.as_obj().addr(),
            ng.name_prefix().as_obj().addr(),
            ng.idx().to_u64().unwrap_or(u64::MAX),
            fields(s.as_obj()),
        )
    });
    let (meta, cache) = m.with_state(|s| {
        let o = s.as_obj();
        let cache = o
            .ctor()
            .filter(|c| c.num_objs() > 1)
            .map(|c| fields(c.field(1)))
            .unwrap_or_default();
        (fields(o), cache)
    });
    Snap {
        ngen_obj,
        prefix,
        idx,
        core,
        meta,
        cache,
        replaced: REPLACED.with(|r| r.get()),
    }
}

/// Whether a call that went from `a` to `b`, making `inserts`, changed nothing but the name
/// generator's counter and the whnf / inferType caches through `inserts`.
fn replayable(a: &Snap, b: &Snap, inserts: &[Insert]) -> bool {
    use crate::imports::{CACHE_INFER_TYPE, CACHE_WHNF};
    let ngen_field = a.core.iter().position(|&x| x == a.ngen_obj);
    let core_same = a.core.len() == b.core.len()
        && (0..a.core.len()).all(|i| a.core[i] == b.core[i] || Some(i) == ngen_field);
    let meta_same =
        a.meta.len() == b.meta.len() && (0..a.meta.len()).all(|i| i == 1 || a.meta[i] == b.meta[i]);
    let logged = |f: usize| inserts.iter().any(|i| i.field == f);
    let cache_same = a.cache.len() == b.cache.len()
        && (0..a.cache.len()).all(|i| {
            a.cache[i] == b.cache[i] || ((i == CACHE_WHNF || i == CACHE_INFER_TYPE) && logged(i))
        });
    a.prefix == b.prefix
        && b.idx >= a.idx
        && core_same
        && meta_same
        && cache_same
        && a.replaced == b.replaced
        && inserts
            .iter()
            .all(|i| i.field == CACHE_WHNF || i.field == CACHE_INFER_TYPE)
}

/// Whether the call runs without a heartbeat limit (`maxHeartbeats` 0), or, with
/// `SLEAN_TUNE=whnf-memo-limited=1` (off by default), with at least an eighth of its limit left:
/// below that, real work decides where the limit is hit.
fn unlimited(m: &MetaM<'_>) -> bool {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().ctx().to_cold();
    let max = cold.max_heartbeats().to_u64().unwrap_or(u64::MAX);
    if max == 0 {
        return true;
    }
    static LIMITED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*LIMITED.get_or_init(|| slean_config::tune::<u64>("whnf-memo-limited") == Some(1)) {
        return false;
    }
    let init = cold.init_heartbeats().to_u64().unwrap_or(0);
    let used = crate::exact_index::heartbeats().saturating_sub(init);
    max.saturating_sub(used) >= max / 8
}

/// Makes `ins` again (and records it for the calls being recorded).
fn replay_insert(m: &mut MetaM<'_>, ins: &Insert) {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::basic::ExprConfigCacheKey;
    let key = ExprConfigCacheKey::from_obj(ins.key.clone());
    let value = Expr::from_obj(ins.value.clone());
    crate::imports::modify_meta_cache_field(
        m,
        ins.field,
        |c: PersistentHashMap<ExprConfigCacheKey, Expr>| c.insert(key, value),
    );
    log_insert(ins.field, &ins.key, &ins.value);
}

/// What a `whnf` call reads of its contexts, as numbers, with the objects they name. Meta's: the
/// configuration's key, `zetaDeltaSet`, the local instances and `synthPendingDepth` by object, and its flags (`trackZetaDelta`, `univApprox`, `inTypeClassResolution`,
/// `cacheInferType`). Core's: its cold part (options, limits, file) by object, its option flags and
/// the two booleans. Not `ref` (only a normal return is recorded, and it logs nothing). The local
/// context and `currRecDepth` are checked apart (`Entry::decls`, `Entry::depth`).
fn context_parts(m: &MetaM<'_>) -> ([u64; 12], Vec<Obj>) {
    use lean_types::lean::core_m::ContextApi as _;
    let mc = m.context();
    let o = mc.as_obj();
    let mut held = Vec::with_capacity(6);
    let mut parts = [0u64; 12];
    parts[0] = mc.keyed_config().key();
    if let Some(c) = o.ctor().filter(|c| c.num_objs() > 5) {
        for i in 1..=5 {
            // Not the local context (field 2): the entry names the declarations it read. Nor
            // `defEqCtx?` (field 4): a unification makes one per question, and only postponing a
            // universe constraint reads it, which changes `postponed` and is never recorded.
            if i == 2 || i == 4 {
                continue;
            }
            parts[i] = c.field(i).addr() as u64;
            held.push(c.field(i).clone());
        }
    }
    parts[6] = u64::from(mc.track_zeta_delta())
        | u64::from(mc.univ_approx()) << 1
        | u64::from(mc.in_type_class_resolution()) << 2
        | u64::from(mc.cache_infer_type()) << 3;
    let cc = m.inner().ctx();
    // spec 036 FR2: `Core.Context.toCold` appeared in v4.35, and `optionFlags` / `isRecordingDeps`
    // in v4.36.
    slean_version::if_else_ge_4_35!({
        parts[7] = cc.to_cold().as_obj().addr() as u64;
        held.push(cc.to_cold().as_obj().clone());
    } else {
        parts[7] = cc.options().as_obj().addr() as u64;
        held.push(cc.options().as_obj().clone());
    });
    // Not `currRecDepth`: the entry records it, and a hit needs a depth at most that.
    slean_version::if_else_ge_4_36!({
        parts[9] = u64::from(cc.option_flags());
        parts[10] = u64::from(cc.suppress_elab_errors()) | u64::from(cc.is_recording_deps()) << 1;
    } else {
        // On v4.35, `options` lives inside `to_cold()` (already keyed in `parts[7]`); on <= v4.34,
        // `parts[7]` keys `cc.options()` directly.
        parts[9] = 0;
        parts[10] = u64::from(cc.suppress_elab_errors());
    });
    (parts, held)
}

/// A hash of [`context_parts`]' numbers.
fn hash_parts(parts: &[u64; 12]) -> u64 {
    use std::hash::{BuildHasher, Hash, Hasher};
    let mut h = slean_leanobj::fx::FxBuildHasher::default().build_hasher();
    parts.hash(&mut h);
    h.finish()
}

/// `whnf e` through the memo: `f` is the body.
pub fn whnf(
    m: &mut MetaM<'_>,
    e: Expr,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::imports::MetaResult<Expr>,
) -> crate::imports::MetaResult<Expr> {
    tick();
    if !enabled() || !e.has_fvar() || e.has_expr_mvar() || e.has_level_mvar() || !unlimited(m) {
        return f(m, e);
    }
    let custom = slean_version::if_else_ge_4_34!({
        m.context().custom_can_unfold_predicate_q().get().is_some()
    } else {
        m.context().can_unfold_q().get().is_some()
    });
    if custom {
        return f(m, e);
    }
    // A term first seen, or last seen cheap: reduce it, noting what it took.
    let data = e.data();
    if !worth(data) {
        let w0 = work();
        let r = f(m, e);
        note_cost(data, work().wrapping_sub(w0));
        return r;
    }
    let env = m.inner().with_state(|s| s.env().as_obj().addr());
    let (parts, held_ctx) = context_parts(m);
    let depth = {
        use lean_types::lean::core_m::ContextApi as _;
        m.inner()
            .ctx()
            .curr_rec_depth()
            .to_u64()
            .unwrap_or(u64::MAX)
    };
    let key = [e.data(), hash_parts(&parts)];
    // A hit.
    let found = MEMO.with(|memo| {
        let mut memo = memo.borrow_mut();
        let memo = &mut *memo;
        if memo.env != env {
            memo.map.clear();
            memo.old.clear();
            memo.young_len = 0;
            memo.env = env;
        }
        memo.stats.lookups += 1;
        let lctx = m.lctx();
        let fits = |en: &Entry| {
            en.parts == parts
                && depth <= en.depth
                && slean_leanobj::expr_eq::expr_equal(&en.e, &e)
                && decls_match(lctx, &en.decls)
        };
        let hit = |en: &Entry| {
            (
                if en.result_is_input {
                    e.clone()
                } else {
                    en.result.clone()
                },
                en.ngen,
                en.heartbeats,
                en.inserts.clone(),
            )
        };
        if let Some(en) = memo
            .map
            .get(&key)
            .and_then(|v| v.iter().find(|en| fits(en)))
        {
            return Some(hit(en));
        }
        // The old generation: a hit moves the entry to the young one.
        let pos = memo
            .old
            .get(&key)
            .and_then(|v| v.iter().position(|en| fits(en)))?;
        let v = memo.old.get_mut(&key).expect("found");
        let en = v.swap_remove(pos);
        if v.is_empty() {
            memo.old.remove(&key);
        }
        let r = hit(&en);
        memo.young_len += 1;
        memo.map.entry(key).or_default().push(en);
        Some(r)
    });
    if let Some((result, ngen, heartbeats, inserts)) = found {
        {
            m.inner_mut().state().update(|s| {
                let ng = s.ngen().clone();
                let idx = ng.idx().to_u64().unwrap_or(0).saturating_add(ngen);
                s.with_ngen(NameGenerator::mk(
                    ng.name_prefix().clone(),
                    Nat::from_u64(idx),
                ))
            });
            crate::exact_index::set_heartbeats(
                crate::exact_index::heartbeats().saturating_add(heartbeats),
            );
            for ins in &inserts {
                replay_insert(m, ins);
            }
            MEMO.with(|memo| memo.borrow_mut().stats.hits += 1);
            dump();
            return Ok(result);
        }
    }
    // A recorded call.
    let before = snap(m);
    let hb = crate::exact_index::heartbeats();
    let w0 = work();
    LOG.with(|l| l.borrow_mut().push(Some(Vec::new())));
    let held = e.clone();
    let r = f(m, e);
    let inserts = LOG.with(|l| {
        let mut l = l.borrow_mut();
        let mine = l.pop().flatten();
        if let Some(parent) = l.last_mut() {
            match (&mut *parent, &mine) {
                (Some(p), Some(v)) if p.len() + v.len() <= MAX_INSERTS => {
                    p.extend(v.iter().cloned())
                }
                _ => *parent = None,
            }
        }
        mine
    });
    match &r {
        Ok(result) => {
            let after = snap(m);
            let delta = crate::exact_index::heartbeats().saturating_sub(hb);
            let took = work().wrapping_sub(w0);
            note_cost(data, took);
            let pure = inserts
                .as_ref()
                .is_some_and(|ins| replayable(&before, &after, ins));
            let cheap = took < min_cost();
            if pure && cheap {
                MEMO.with(|memo| memo.borrow_mut().stats.cheap += 1);
            }
            let decls = if pure && !cheap {
                fvar_closure(m.lctx(), &held)
            } else {
                None
            };
            if let Some(decls) = decls {
                MEMO.with(|memo| {
                    let mut memo = memo.borrow_mut();
                    let memo = &mut *memo;
                    if memo.young_len >= CAP / 2 {
                        memo.old = std::mem::take(&mut memo.map);
                        memo.young_len = 0;
                        memo.stats.clears += 1;
                    }
                    memo.stats.stores += 1;
                    let v = memo.map.entry(key).or_default();
                    // The same problem recorded again (at another depth): keep the deepest.
                    if let Some(en) = v.iter_mut().find(|en| {
                        en.parts == parts
                            && en.decls.len() == decls.len()
                            && en
                                .decls
                                .iter()
                                .zip(&decls)
                                .all(|(a, b)| a.1.addr() == b.1.addr())
                            && slean_leanobj::expr_eq::expr_equal(&en.e, &held)
                    }) {
                        en.depth = en.depth.max(depth);
                        return;
                    }
                    if v.len() >= PER_KEY {
                        v.remove(0);
                        memo.young_len -= 1;
                    }
                    let result_is_input = result.as_obj().addr() == held.as_obj().addr();
                    v.push(Entry {
                        e: held,
                        parts,
                        _held: held_ctx,
                        decls,
                        depth,
                        result_is_input,
                        result: result.clone(),
                        ngen: after.idx - before.idx,
                        heartbeats: delta,
                        inserts: inserts.unwrap_or_default(),
                    });
                    memo.young_len += 1;
                });
            } else if !pure {
                MEMO.with(|memo| memo.borrow_mut().stats.impure += 1);
            }
        }
        Err(_) => MEMO.with(|memo| memo.borrow_mut().stats.not_ok += 1),
    }
    dump();
    r
}

/// Reports this thread's counts every 10 s (`SLEAN_LOG=whnf-memo`).
fn dump() {
    static TO: std::sync::OnceLock<Option<slean_config::LogTarget>> = std::sync::OnceLock::new();
    let Some(to) = TO.get_or_init(|| slean_config::log("whnf-memo")).as_ref() else {
        return;
    };
    MEMO.with(|memo| {
        let mut memo = memo.borrow_mut();
        let now = std::time::Instant::now();
        if memo
            .last_dump
            .is_some_and(|t| now.duration_since(t).as_secs() < 10)
        {
            return;
        }
        memo.last_dump = Some(now);
        let s = &memo.stats;
        let d = DEFEQ.with(|d| {
            let d = d.borrow();
            let t = &d.stats;
            format!(
                "isDefEq: {} lookups, {} hits, {} stores, {} not ok, {} impure, {} cheap, {} generations, {} young entries",
                t.lookups, t.hits, t.stores, t.not_ok, t.impure, t.cheap, t.clears, d.young_len
            )
        });
        to.write(&format!(
            "whnf-memo: thread {:?}: whnf: {} lookups, {} hits, {} stores, {} not ok, {} impure, {} cheap, {} generations, {} young entries; {}\n",
            std::thread::current().id(),
            s.lookups,
            s.hits,
            s.stores,
            s.not_ok,
            s.impure,
            s.cheap,
            s.clears,
            memo.young_len,
            d,
        ));
    });
}

// ---------------------------------------------------------------------------------------------
// spec 027 FR13: `isExprDefEqAux` of two terms with free variables and no metavariables.

/// A recorded `isExprDefEqAux t s`.
struct DefEqEntry {
    t: Expr,
    s: Expr,
    parts: [u64; 12],
    _held: Vec<Obj>,
    decls: Vec<(Obj, Obj)>,
    depth: u64,
    result: bool,
    ngen: u64,
    heartbeats: u64,
    inserts: Vec<Insert>,
}

#[derive(Default)]
struct DefEqMemo {
    env: usize,
    map: HashMap<[u64; 2], Vec<DefEqEntry>>,
    old: HashMap<[u64; 2], Vec<DefEqEntry>>,
    young_len: usize,
    stats: Stats,
}

thread_local! {
    static DEFEQ: RefCell<DefEqMemo> = RefCell::new(DefEqMemo::default());
}

/// [`replayable`] for a unification problem: its own caches (`defEqTrans`, `defEqPerm`) may have
/// changed too, and are not replayed: a later question they would have answered is asked again
/// and answered the same (spec 001's semantic equivalence: names it mints then may differ).
fn replayable_def_eq(a: &Snap, b: &Snap, inserts: &[Insert]) -> bool {
    use crate::imports::{CACHE_DEF_EQ_PERM, CACHE_DEF_EQ_TRANS, CACHE_INFER_TYPE, CACHE_WHNF};
    let ngen_field = a.core.iter().position(|&x| x == a.ngen_obj);
    let core_same = a.core.len() == b.core.len()
        && (0..a.core.len()).all(|i| a.core[i] == b.core[i] || Some(i) == ngen_field);
    let meta_same =
        a.meta.len() == b.meta.len() && (0..a.meta.len()).all(|i| i == 1 || a.meta[i] == b.meta[i]);
    let logged = |f: usize| inserts.iter().any(|i| i.field == f);
    let cache_same = a.cache.len() == b.cache.len()
        && (0..a.cache.len()).all(|i| {
            a.cache[i] == b.cache[i]
                || i == CACHE_DEF_EQ_TRANS
                || i == CACHE_DEF_EQ_PERM
                || ((i == CACHE_WHNF || i == CACHE_INFER_TYPE) && logged(i))
        });
    a.prefix == b.prefix
        && b.idx >= a.idx
        && core_same
        && meta_same
        && cache_same
        && a.replaced == b.replaced
        && inserts
            .iter()
            .all(|i| i.field == CACHE_WHNF || i.field == CACHE_INFER_TYPE)
}

/// The cost-table key of a pair (apart from single terms').
fn pair_data(t: &Expr, s: &Expr) -> u64 {
    t.data().rotate_left(17) ^ s.data().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5bd1_e995
}

/// `isExprDefEqAux t s` through the memo (spec 027 FR13): `f` is the body.
pub fn is_def_eq(
    m: &mut MetaM<'_>,
    t: Expr,
    s: Expr,
    f: impl FnOnce(&mut MetaM<'_>, Expr, Expr) -> crate::imports::MetaResult<bool>,
) -> crate::imports::MetaResult<bool> {
    tick();
    if !enabled()
        || !(t.has_fvar() || s.has_fvar())
        || t.has_expr_mvar()
        || t.has_level_mvar()
        || s.has_expr_mvar()
        || s.has_level_mvar()
        || !unlimited(m)
    {
        return f(m, t, s);
    }
    let custom = slean_version::if_else_ge_4_34!({
        m.context().custom_can_unfold_predicate_q().get().is_some()
    } else {
        m.context().can_unfold_q().get().is_some()
    });
    if custom {
        return f(m, t, s);
    }
    // A pair first seen, or last seen cheap: decide it, noting what it took.
    let data = pair_data(&t, &s);
    if !worth(data) {
        let w0 = work();
        let r = f(m, t, s);
        note_cost(data, work().wrapping_sub(w0));
        return r;
    }
    let env = m.inner().with_state(|st| st.env().as_obj().addr());
    let (parts, held_ctx) = context_parts(m);
    let depth = {
        use lean_types::lean::core_m::ContextApi as _;
        m.inner()
            .ctx()
            .curr_rec_depth()
            .to_u64()
            .unwrap_or(u64::MAX)
    };
    let key = [data, hash_parts(&parts)];
    let found = DEFEQ.with(|memo| {
        let mut memo = memo.borrow_mut();
        let memo = &mut *memo;
        if memo.env != env {
            memo.map.clear();
            memo.old.clear();
            memo.young_len = 0;
            memo.env = env;
        }
        memo.stats.lookups += 1;
        let lctx = m.lctx();
        let fits = |en: &DefEqEntry| {
            en.parts == parts
                && depth <= en.depth
                && slean_leanobj::expr_eq::expr_equal(&en.t, &t)
                && slean_leanobj::expr_eq::expr_equal(&en.s, &s)
                && decls_match(lctx, &en.decls)
        };
        let hit = |en: &DefEqEntry| (en.result, en.ngen, en.heartbeats, en.inserts.clone());
        if let Some(en) = memo
            .map
            .get(&key)
            .and_then(|v| v.iter().find(|en| fits(en)))
        {
            return Some(hit(en));
        }
        let pos = memo
            .old
            .get(&key)
            .and_then(|v| v.iter().position(|en| fits(en)))?;
        let v = memo.old.get_mut(&key).expect("found");
        let en = v.swap_remove(pos);
        if v.is_empty() {
            memo.old.remove(&key);
        }
        let r = hit(&en);
        memo.young_len += 1;
        memo.map.entry(key).or_default().push(en);
        Some(r)
    });
    if let Some((result, ngen, heartbeats, inserts)) = found {
        m.inner_mut().state().update(|st| {
            let ng = st.ngen().clone();
            let idx = ng.idx().to_u64().unwrap_or(0).saturating_add(ngen);
            st.with_ngen(NameGenerator::mk(
                ng.name_prefix().clone(),
                Nat::from_u64(idx),
            ))
        });
        crate::exact_index::set_heartbeats(
            crate::exact_index::heartbeats().saturating_add(heartbeats),
        );
        for ins in &inserts {
            replay_insert(m, ins);
        }
        DEFEQ.with(|memo| memo.borrow_mut().stats.hits += 1);
        dump();
        return Ok(result);
    }
    // A recorded call.
    let before = snap(m);
    let hb = crate::exact_index::heartbeats();
    let w0 = work();
    LOG.with(|l| l.borrow_mut().push(Some(Vec::new())));
    let (held_t, held_s) = (t.clone(), s.clone());
    let r = f(m, t, s);
    let inserts = LOG.with(|l| {
        let mut l = l.borrow_mut();
        let mine = l.pop().flatten();
        if let Some(parent) = l.last_mut() {
            match (&mut *parent, &mine) {
                (Some(p), Some(v)) if p.len() + v.len() <= MAX_INSERTS => {
                    p.extend(v.iter().cloned())
                }
                _ => *parent = None,
            }
        }
        mine
    });
    match &r {
        Ok(result) => {
            let after = snap(m);
            let delta = crate::exact_index::heartbeats().saturating_sub(hb);
            let took = work().wrapping_sub(w0);
            note_cost(data, took);
            let pure = inserts
                .as_ref()
                .is_some_and(|ins| replayable_def_eq(&before, &after, ins));
            let cheap = took < min_cost();
            if pure && cheap {
                DEFEQ.with(|memo| memo.borrow_mut().stats.cheap += 1);
            }
            let decls = if pure && !cheap {
                fvar_closure(m.lctx(), &held_t).and_then(|mut a| {
                    let b = fvar_closure(m.lctx(), &held_s)?;
                    for x in b {
                        if !a.iter().any(|y| y.1.addr() == x.1.addr()) {
                            a.push(x);
                        }
                    }
                    Some(a)
                })
            } else {
                None
            };
            if let Some(decls) = decls {
                let result = *result;
                DEFEQ.with(|memo| {
                    let mut memo = memo.borrow_mut();
                    let memo = &mut *memo;
                    if memo.young_len >= CAP / 2 {
                        memo.old = std::mem::take(&mut memo.map);
                        memo.young_len = 0;
                        memo.stats.clears += 1;
                    }
                    memo.stats.stores += 1;
                    let v = memo.map.entry(key).or_default();
                    if let Some(en) = v.iter_mut().find(|en| {
                        en.parts == parts
                            && en.decls.len() == decls.len()
                            && en
                                .decls
                                .iter()
                                .zip(&decls)
                                .all(|(a, b)| a.1.addr() == b.1.addr())
                            && slean_leanobj::expr_eq::expr_equal(&en.t, &held_t)
                            && slean_leanobj::expr_eq::expr_equal(&en.s, &held_s)
                    }) {
                        en.depth = en.depth.max(depth);
                        return;
                    }
                    if v.len() >= PER_KEY {
                        v.remove(0);
                        memo.young_len -= 1;
                    }
                    v.push(DefEqEntry {
                        t: held_t,
                        s: held_s,
                        parts,
                        _held: held_ctx,
                        decls,
                        depth,
                        result,
                        ngen: after.idx - before.idx,
                        heartbeats: delta,
                        inserts: inserts.unwrap_or_default(),
                    });
                    memo.young_len += 1;
                });
            } else if !pure {
                DEFEQ.with(|memo| memo.borrow_mut().stats.impure += 1);
            }
        }
        Err(_) => DEFEQ.with(|memo| memo.borrow_mut().stats.not_ok += 1),
    }
    dump();
    r
}
