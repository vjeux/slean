//! A replay memo of `whnf` on terms with free variables and no metavariables (the coordinator's
//! Step 3, Phase 3.0, under perf-meta's conditions; slean/step3-census-2026-12-14.md): Lean's own
//! whnf cache skips such terms (`useWHNFCache`), and the census found 29433's and 37427's repeats
//! of them reproduce their name generator advance and cache writes exactly. Off unless
//! `SLEAN_INTERNAL_WHNF_MEMO=1`; a local measurement, not landed.
//!
//! An entry is the call's result, how far it moved the name generator's counter, the heartbeats it
//! took and the whnf / inferType cache inserts it made (nested ones included). A hit moves the
//! counter as far, charges those heartbeats and makes those inserts again. A call is recorded only
//! when it returned normally and left everything else as it found it: the core state but the name
//! generator (same prefix), the metavariable context, `zetaDeltaFVarIds`, `postponed`, the
//! diagnostics, and every Meta cache but those two, with no cache replaced wholesale. Hits and
//! records keep their distance from a heartbeat limit (`remaining >= max(4 * delta, max / 8)`),
//! so that real work decides where a limit is hit. Entries are keyed by the term, the Meta and core
//! contexts (configuration, local context and instances, options) by object, all held so that
//! their addresses stay theirs, and die at each new environment (an `addDecl`); at most `CAP` per
//! thread.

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
use std::cell::RefCell;
use std::collections::HashMap;

/// The most entries a thread keeps: two generations of `CAP / 2` (a hit in the old one moves the
/// entry to the young one; the old one is dropped when the young one fills), an approximate LRU.
const CAP: usize = 300_000;

/// The most entries one key keeps (the same term under different local declarations).
const PER_KEY: usize = 4;

/// The fewest nanoseconds a call must take to be recorded: a cheaper call costs less than
/// recording it and checking its entry (`SLEAN_INTERNAL_WHNF_MEMO_MIN` overrides it). Time, not
/// heartbeats: the calls worth memoizing (37427's) allocate little and compute much.
fn min_cost() -> u64 {
    static MIN: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| {
        std::env::var("SLEAN_INTERNAL_WHNF_MEMO_MIN")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(4000)
    })
}

/// The cost table's size (direct-mapped by `Expr.Data`).
const COST_SLOTS: usize = 1 << 16;

thread_local! {
    /// The heartbeats each term (by `Expr.Data`, direct-mapped) took the last time it was
    /// reduced: a term first seen, or last seen cheap, is reduced with no bookkeeping beyond
    /// this, so that the memo costs nothing where it cannot pay (a call's bookkeeping holds its
    /// term, which also costs the term's in-place updates).
    static COSTS: RefCell<Vec<(u64, u64)>> = RefCell::new(vec![(0, 0); COST_SLOTS]);
}

fn cost_slot(data: u64) -> usize {
    ((data ^ (data >> 29) ^ (data >> 47)) as usize) & (COST_SLOTS - 1)
}

/// The heartbeats `data`'s term took last, if this thread saw it.
fn known_cost(data: u64) -> Option<u64> {
    COSTS.with(|c| {
        let (d, cost) = c.borrow()[cost_slot(data)];
        (d == data).then_some(cost)
    })
}

fn note_cost(data: u64, cost: u64) {
    COSTS.with(|c| c.borrow_mut()[cost_slot(data)] = (data, cost));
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
    guarded: u64,
    stores: u64,
    not_ok: u64,
    impure: u64,
    /// Pure calls not recorded: cheaper than `min_cost`.
    cheap: u64,
    clears: u64,
    /// Misses whose term was seen last with other context parts: which parts differed.
    part_diffs: [u64; 12],
    /// Misses whose term (by `Expr.Data`) was seen with the same parts (an entry cleared away,
    /// or a hash collision).
    same_parts_misses: u64,
}

thread_local! {
    /// Diagnostics: the context parts each term (by `Expr.Data`) was last seen with.
    static LAST_PARTS: RefCell<HashMap<u64, [u64; 12]>> = RefCell::new(HashMap::new());
}

/// Diagnostics for a miss of `data` under `parts`.
fn note_miss(data: u64, parts: &[u64; 12]) {
    let prev = LAST_PARTS.with(|l| {
        let mut l = l.borrow_mut();
        if l.len() > 1 << 22 {
            l.clear();
        }
        l.insert(data, *parts)
    });
    if let Some(prev) = prev {
        MEMO.with(|memo| {
            let mut memo = memo.borrow_mut();
            if prev == *parts {
                memo.stats.same_parts_misses += 1;
            } else {
                for i in 0..12 {
                    if prev[i] != parts[i] {
                        memo.stats.part_diffs[i] += 1;
                    }
                }
            }
        });
    }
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
    static LOG: RefCell<Vec<Vec<Insert>>> = const { RefCell::new(Vec::new()) };
    /// Wholesale replacements of the Meta cache on this thread.
    static REPLACED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Whether the memo is on.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("SLEAN_INTERNAL_WHNF_MEMO").is_ok_and(|v| v == "1"))
}

/// Records an insert into `Meta.Cache` field `field` for the calls being recorded.
pub fn log_insert(field: usize, key: &Obj, value: &Obj) {
    if !enabled() {
        return;
    }
    LOG.with(|l| {
        if let Some(top) = l.borrow_mut().last_mut() {
            top.push(Insert {
                field,
                key: key.clone(),
                value: value.clone(),
            });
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

/// Whether `delta` heartbeats may be charged by a hit (or a call recorded) now: always without a
/// limit, else while the budget left is at least `max(4 * delta, max / 8)`.
fn headroom(m: &MetaM<'_>, delta: u64) -> bool {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().ctx().to_cold();
    let max = cold.max_heartbeats().to_u64().unwrap_or(u64::MAX);
    if max == 0 {
        return true;
    }
    let init = cold.init_heartbeats().to_u64().unwrap_or(0);
    let used = crate::exact_index::heartbeats().saturating_sub(init);
    max.saturating_sub(used) >= (delta.saturating_mul(4)).max(max / 8)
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
/// configuration's key, `zetaDeltaSet`, the local instances, `defEqCtx?` and `synthPendingDepth`
/// by object, and its flags (`trackZetaDelta`, `univApprox`, `inTypeClassResolution`,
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
            // Not the local context (field 2): the entry names the declarations it read.
            if i == 2 {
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
    parts[7] = cc.to_cold().as_obj().addr() as u64;
    held.push(cc.to_cold().as_obj().clone());
    // Not `currRecDepth`: the entry records it, and a hit needs a depth at most that.
    parts[9] = u64::from(cc.option_flags());
    parts[10] = u64::from(cc.suppress_elab_errors()) | u64::from(cc.is_recording_deps()) << 1;
    (parts, held)
}

/// A hash of [`context_parts`]' numbers.
fn hash_parts(parts: &[u64; 12]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    parts.hash(&mut h);
    h.finish()
}

/// `whnf e` through the memo: `f` is the body.
pub fn whnf(
    m: &mut MetaM<'_>,
    e: Expr,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::imports::MetaResult<Expr>,
) -> crate::imports::MetaResult<Expr> {
    if !enabled() || !e.has_fvar() || e.has_expr_mvar() || e.has_level_mvar() {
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
    if known_cost(data).is_none_or(|c| c < min_cost()) {
        let t = std::time::Instant::now();
        let r = f(m, e);
        note_cost(data, t.elapsed().as_nanos() as u64);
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
        if headroom(m, heartbeats) {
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
        MEMO.with(|memo| memo.borrow_mut().stats.guarded += 1);
    } else if stats_on() {
        note_miss(e.data(), &parts);
    }
    // A recorded call.
    let before = snap(m);
    let hb = crate::exact_index::heartbeats();
    let t0 = std::time::Instant::now();
    LOG.with(|l| l.borrow_mut().push(Vec::new()));
    let held = e.clone();
    let r = f(m, e);
    let inserts = LOG.with(|l| {
        let mut l = l.borrow_mut();
        let mine = l.pop().unwrap_or_default();
        if let Some(parent) = l.last_mut() {
            parent.extend(mine.iter().cloned());
        }
        mine
    });
    match &r {
        Ok(result) => {
            let after = snap(m);
            let delta = crate::exact_index::heartbeats().saturating_sub(hb);
            let took = t0.elapsed().as_nanos() as u64;
            note_cost(data, took);
            let pure = replayable(&before, &after, &inserts);
            let cheap = took < min_cost();
            if pure && cheap {
                MEMO.with(|memo| memo.borrow_mut().stats.cheap += 1);
            }
            let decls = if pure && !cheap && headroom(m, delta) {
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
                        inserts,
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

/// Whether counts are written (`SLEAN_INTERNAL_WHNF_MEMO_STATS` names a file).
fn stats_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("SLEAN_INTERNAL_WHNF_MEMO_STATS").is_ok())
}

/// Appends this thread's counts to `SLEAN_INTERNAL_WHNF_MEMO_STATS`'s file every 10 s.
fn dump() {
    static FILE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    let Some(path) = FILE
        .get_or_init(|| std::env::var("SLEAN_INTERNAL_WHNF_MEMO_STATS").ok())
        .as_deref()
    else {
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
        let line = format!(
            "{{\"tid\":\"{:?}\",\"lookups\":{},\"hits\":{},\"guarded\":{},\"stores\":{},\"not_ok\":{},\"impure\":{},\"cheap\":{},\"clears\":{},\"entries\":{},\"same_parts_misses\":{},\"part_diffs\":{:?}}}\n",
            std::thread::current().id(),
            s.lookups,
            s.hits,
            s.guarded,
            s.stores,
            s.not_ok,
            s.impure,
            s.cheap,
            s.clears,
            memo.young_len,
            s.same_parts_misses,
            s.part_diffs
        );
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
        {
            let _ = f.write_all(line.as_bytes());
        }
    });
}
