//! spec 027 FR12: a replay memo of `whnf` (`Lean/Meta/WHNF.lean`'s `whnfImp`) on terms with free
//! variables and no metavariables, which Lean's own whnf cache skips (`useWHNFCache`). Proofs that
//! reduce the same such terms again and again (Lean-workbook 37427 and 29433, through
//! `getStuckMVar?`'s `whnf` of major premises) spend most of their time redoing them.
//!
//! An entry is the call's result, how far it moved the name generator's counter, the heartbeats it
//! took and what it did with the Meta caches, in order (nested calls' included): the lookups it
//! made and what they found, its inserts into the whnf, inferType and unification caches, and its
//! emptyings of the unification caches. A hit first makes those lookups again: a call meeting the
//! same answers takes the same path, so only when each finds what it found does the hit move the
//! counter as far, charge those heartbeats, make those inserts and emptyings again and return the
//! result (the caller's own term when the call returned its term); else the call runs. Names and
//! caches are then those of the real call, and so are messages and modules (spec 001 DEC-8). A
//! call is recorded only when it returned normally and left everything else as it found it: the
//! core state but the name generator (same prefix), the metavariable context,
//! `zetaDeltaFVarIds`, `postponed`, the diagnostics, and every other Meta cache, with each write
//! to a cache one of its recorded events and no cache replaced wholesale. The states are held
//! while a call is recorded, so that a write copies what it changes and shows.
//!
//! An entry is keyed by the term (structural equality), the Meta and core contexts (configuration,
//! `zetaDeltaSet`, local instances, `synthPendingDepth`, options) by object, all held
//! so that their addresses stay theirs, and dies at each new environment (an `addDecl`). The local
//! context is checked through the declarations the call could read: those of the term's free
//! variables, closed over their types and values, each the very object recorded, whatever else
//! the context holds. A hit needs `currRecDepth` at most the recorded one, so that it cannot skip
//! a `maxRecDepth` error.
//!
//! Without a heartbeat limit (`maxHeartbeats` 0), or under one while at least an eighth of it is
//! left (`SLEAN_TUNE=whnf-memo-limited=0`: only without one): a replayed count is the recorded
//! call's, which an allocation-counted rerun need not match, so near the limit real work decides
//! where it is hit. A term is recorded only once it was seen making at least
//! `whnf-memo-min-work` entries into `whnf` and `isExprDefEqAux` (`SLEAN_TUNE`, default 8): a cheaper call costs less
//! than its entry.
//! Entries per thread: two generations of `CAP / 2`, a hit in the old one moving to the young one.
//! `SLEAN_LOG=whnf-memo` reports each thread's counts.

use crate::meta::basic::MetaOps as _;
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

/// The most cache events (lookups, inserts, emptyings) a recorded call may make, nested calls'
/// included: past it, the call and every call around it go unrecorded, so that the events of a
/// large unification (millions, each frame copying its callees') are not held.
const MAX_EVENTS: usize = 1 << 16;

/// The most events a thread's entries hold, over both generations: past half of it, the young
/// generation becomes the old one (as at `CAP / 2` entries).
const EVENT_BUDGET: usize = 1 << 22;

/// The fewest Meta core entries a call must make (its own included: [`tick`]) to be recorded
/// (`SLEAN_TUNE=whnf-memo-min-work`): a cheaper call costs less than recording it and checking
/// its entry. Entries, not heartbeats: the calls worth replaying (37427's) allocate little and
/// compute much; and not time, which a loaded machine would make decide differently.
fn min_cost() -> u64 {
    static MIN: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| slean_config::tune::<u64>("whnf-memo-min-work").unwrap_or(8))
}

/// The Meta core entries this thread made in its session ([`tick`]).
const WORK: crate::session::Field<std::cell::Cell<u64>> =
    crate::session::Field(|s| &s.whnf_memo.work);

/// Counts an entry of `whnf` or `isExprDefEqAux` (the two memos' own entries; hooks on hotter
/// functions cost more than they told, a thread-local access each): the memos' deterministic
/// measure of what a call costs.
fn tick() {
    WORK.with(|w| w.set(w.get().wrapping_add(1)));
}

fn work() -> u64 {
    WORK.with(|w| w.get())
}

/// The cost table's first and largest sizes (direct-mapped by `Expr.Data`): it starts at 16 KiB
/// and doubles while terms keep evicting each other, up to 1 MiB. A thread's table was 1 MiB from
/// its first use, whose pages faulting in as terms landed all over it were 3-5% of a Mathlib
/// build's page faults (kernel-perf, Dec 16).
const MIN_COST_SLOTS: usize = 1 << 10;
const MAX_COST_SLOTS: usize = 1 << 16;

/// The cost table and the evictions since it last grew.
#[derive(Default)]
struct Costs {
    slots: Vec<(u64, u64)>,
    evictions: usize,
}

/// The Meta core entries each term (by `Expr.Data`, direct-mapped) made the last time it was
/// reduced: a term first seen, or last seen cheap, is reduced with no bookkeeping beyond this, so
/// that the memo costs nothing where it cannot pay (a call's bookkeeping holds its term, which also
/// costs the term's in-place updates).
const COSTS: crate::session::Field<RefCell<Costs>> = crate::session::Field(|s| &s.whnf_memo.costs);

fn cost_slot(data: u64, len: usize) -> usize {
    ((data ^ (data >> 29) ^ (data >> 47)) as usize) & (len - 1)
}

/// The heartbeats `data`'s term took last, if this thread saw it.
fn known_cost(data: u64) -> Option<u64> {
    COSTS.with(|c| {
        let c = c.borrow();
        if c.slots.is_empty() {
            return None;
        }
        let (d, cost) = c.slots[cost_slot(data, c.slots.len())];
        (d == data).then_some(cost)
    })
}

fn note_cost(data: u64, cost: u64) {
    COSTS.with(|c| {
        let mut c = c.borrow_mut();
        if c.slots.is_empty() {
            c.slots = vec![(0, 0); MIN_COST_SLOTS];
        }
        let len = c.slots.len();
        let (d, _) = c.slots[cost_slot(data, len)];
        if d != 0 && d != data {
            c.evictions += 1;
            if c.evictions > len / 2 && len < MAX_COST_SLOTS {
                grow_costs(&mut c);
            }
        }
        let len = c.slots.len();
        c.slots[cost_slot(data, len)] = (data, cost);
    })
}

/// Doubles the cost table, keeping its entries.
fn grow_costs(c: &mut Costs) {
    let len = c.slots.len() * 2;
    let old = std::mem::replace(&mut c.slots, vec![(0, 0); len]);
    for (d, cost) in old {
        if d != 0 {
            c.slots[cost_slot(d, len)] = (d, cost);
        }
    }
    c.evictions = 0;
}

/// `fvar_closure`'s sets and stack.
type Scratch = (
    slean_leanobj::fx::FxHashSet<usize>,
    slean_leanobj::fx::FxHashSet<usize>,
    Vec<Expr>,
);

/// `fvar_closure`'s sets and stack, kept between calls (a fresh set's growth cost more than the
/// walk).
const SCRATCH: crate::session::Field<RefCell<Scratch>> =
    crate::session::Field(|s| &s.whnf_memo.scratch);

/// What a recorded call did with `Meta.Cache` (its field, by index), in order.
#[derive(Clone)]
enum Event {
    /// An insert of `value` at `key`.
    Insert { field: usize, key: Obj, value: Obj },
    /// A lookup of `key`, and what it found (held, so that its address stays its own).
    Lookup {
        field: usize,
        key: Obj,
        found: Option<Obj>,
    },
    /// The field emptied.
    Reset { field: usize },
}

/// A call being recorded: where its events (nested calls' included) start in the thread's
/// buffer, how many writes each of `Meta.Cache`'s fields saw (each must be one of the events,
/// else the call is not replayed), and whether it made more than [`MAX_EVENTS`] events.
struct Frame {
    start: usize,
    writes: [u32; 6],
    overflowed: bool,
    /// The thread's count of inserts and emptyings per field when the call started.
    logged0: [u32; 6],
}

/// What a hit replays: the result, how far the call moved the name generator's index, the
/// heartbeats it took, and its cache events.
struct Payload<R> {
    result: R,
    ngen: Nat,
    heartbeats: u64,
    events: Vec<Event>,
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
    /// The result was the term itself (whnf left it as it was): a hit returns the caller's term,
    /// so that the callers' pointer-equality checks (`r == e`: nothing changed) still see it.
    result_is_input: bool,
    payload: std::rc::Rc<Payload<Expr>>,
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
    /// Entries that fitted but whose lookups found something else now.
    unverified: u64,
    clears: u64,
}

#[derive(Default)]
struct Memo {
    env: usize,
    /// The young generation and the old one.
    map: HashMap<[u64; 2], Vec<Entry>>,
    old: HashMap<[u64; 2], Vec<Entry>>,
    /// Entries in `map`, and the events they hold.
    young_len: usize,
    young_events: usize,
    stats: Stats,
    last_dump: Option<std::time::Instant>,
}

/// The local declarations of `e`'s free variables, closed over their types and values, as (fvar
/// id, declaration object) pairs; `None` when a free variable is not in `lctx`.
fn fvar_closure(
    lctx: &lean_types::lean::local_context::LocalContext,
    e: &Expr,
) -> Option<Vec<(Obj, Obj)>> {
    use crate::core::rt::views::ExprView;
    use lean_types::lean::local_context::{LocalContextApi as _, LocalDeclView};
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

const MEMO: crate::session::Field<RefCell<Memo>> = crate::session::Field(|s| &s.whnf_memo.memo);
/// The calls being recorded, innermost last, the events they made in order, and the first frame
/// that has not overflowed (overflowing goes outside in: an outer frame holds more).
const LOG: crate::session::Field<RefCell<Log>> = crate::session::Field(|s| &s.whnf_memo.log);
/// Wholesale replacements of the Meta cache on this thread, in its session.
const REPLACED: crate::session::Field<std::cell::Cell<u64>> =
    crate::session::Field(|s| &s.whnf_memo.replaced);

/// The calls being recorded on a thread, innermost last, the events they made in order, the first
/// frame that has not overflowed (overflowing goes outside in: an outer frame holds more), and
/// the inserts and emptyings per field pushed so far.
#[derive(Default)]
struct Log {
    frames: Vec<Frame>,
    buf: Vec<Event>,
    ok_from: usize,
    logged: [u32; 6],
}

/// The calls being recorded on every thread: the hooks below cost a load while it is 0.
static FRAMES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn recording() -> bool {
    FRAMES.load(std::sync::atomic::Ordering::Relaxed) > 0
}

/// Adds the events `make` gives to the calls being recorded on this thread, unless none of them can
/// store any more (all past [`MAX_EVENTS`]), when `make` is not called.
fn push_events<I: IntoIterator<Item = Event>>(make: impl FnOnce() -> I) {
    LOG.with(|l| {
        let mut l = l.borrow_mut();
        let Log {
            frames,
            buf,
            ok_from,
            logged,
        } = &mut *l;
        if *ok_from >= frames.len() {
            return;
        }
        for ev in make() {
            if let Event::Insert { field, .. } | Event::Reset { field } = &ev {
                if let Some(n) = logged.get_mut(*field) {
                    *n += 1;
                }
            }
            buf.push(ev);
        }
        while *ok_from < frames.len() && buf.len() - frames[*ok_from].start > MAX_EVENTS {
            frames[*ok_from].overflowed = true;
            *ok_from += 1;
        }
        // Events no frame can store are dropped.
        if *ok_from == frames.len() {
            let keep = frames.last().map_or(0, |f| f.start);
            buf.truncate(keep);
        }
    });
}

/// Records an insert into `Meta.Cache` field `field` for the calls being recorded.
pub fn log_insert(field: usize, key: &Obj, value: &Obj) {
    if recording() {
        push_events(|| {
            [Event::Insert {
                field,
                key: key.clone(),
                value: value.clone(),
            }]
        });
    }
}

/// Records a lookup in `Meta.Cache` field `field` and what it found, for the calls being
/// recorded.
pub fn log_lookup(field: usize, key: &Obj, found: Option<&Obj>) {
    if recording() {
        push_events(|| {
            [Event::Lookup {
                field,
                key: key.clone(),
                found: found.cloned(),
            }]
        });
    }
}

/// Records the emptying of `Meta.Cache` field `field`, for the calls being recorded.
pub fn log_reset(field: usize) {
    if recording() {
        push_events(|| [Event::Reset { field }]);
    }
}

/// Counts a write to `Meta.Cache` field `field` (`modify_meta_cache_field`), for the calls being
/// recorded.
pub fn note_write(field: usize) {
    if recording() {
        LOG.with(|l| {
            if let Some(f) = l.borrow_mut().frames.last_mut() {
                if let Some(w) = f.writes.get_mut(field) {
                    *w += 1;
                }
            }
        });
    }
}

/// Starts recording a call.
fn open_frame() {
    FRAMES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    LOG.with(|l| {
        let mut l = l.borrow_mut();
        let start = l.buf.len();
        let logged0 = l.logged;
        l.frames.push(Frame {
            start,
            writes: [0; 6],
            overflowed: false,
            logged0,
        });
    });
}

/// The innermost recorded call so far: whether it overflowed, its writes per field, and its
/// inserts and emptyings per field.
fn frame_state() -> (bool, [u32; 6], [u32; 6]) {
    LOG.with(|l| {
        let l = l.borrow();
        let f = l.frames.last().expect("an open frame");
        let mut logged = [0u32; 6];
        for (i, n) in logged.iter_mut().enumerate() {
            *n = l.logged[i] - f.logged0[i];
        }
        (f.overflowed, f.writes, logged)
    })
}

/// The innermost recorded call's events, repeated lookups dropped.
fn frame_events() -> Vec<Event> {
    LOG.with(|l| {
        let l = l.borrow();
        let f = l.frames.last().expect("an open frame");
        compact(&l.buf[f.start.min(l.buf.len())..])
    })
}

/// Ends recording the innermost call: its writes count for its caller too, whose events hold its
/// own.
fn close_frame() {
    LOG.with(|l| {
        let mut l = l.borrow_mut();
        let Log {
            frames,
            buf,
            ok_from,
            ..
        } = &mut *l;
        let f = frames.pop().expect("an open frame");
        *ok_from = (*ok_from).min(frames.len());
        match frames.last_mut() {
            Some(p) => {
                for (a, b) in p.writes.iter_mut().zip(f.writes) {
                    *a += b;
                }
                if p.overflowed {
                    buf.truncate(f.start);
                }
            }
            None => buf.clear(),
        }
    });
    FRAMES.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
}

/// A shallow fingerprint of a cache key: its fields' addresses and its scalars (keys are made
/// afresh for each lookup, of the same objects).
fn key_print(key: &Obj) -> u64 {
    use std::hash::{BuildHasher, Hash, Hasher};
    let mut h = slean_leanobj::fx::FxBuildHasher::default().build_hasher();
    match key.ctor() {
        Some(c) => {
            for i in 0..c.num_objs() {
                c.field(i).addr().hash(&mut h);
            }
            let n = c.scalar_size();
            c.tag().hash(&mut h);
            for off in 0..n {
                c.u8(off).hash(&mut h);
            }
        }
        None => key.addr().hash(&mut h),
    }
    h.finish()
}

/// `events` without the lookups that repeat an earlier one (the same field, key and answer)
/// with no insert or emptying of their field between: they find what it found. A field's
/// lookups between two of its writes form one epoch, part of the key: a write starts the next
/// epoch rather than dropping the field's keys from the set, which made a long trace quadratic.
fn compact(events: &[Event]) -> Vec<Event> {
    let mut epochs: Vec<u32> = Vec::new();
    let mut seen: slean_leanobj::fx::FxHashSet<(usize, u32, u64, usize)> = Default::default();
    let mut out = Vec::with_capacity(events.len());
    for ev in events {
        match ev {
            Event::Lookup { field, key, found } => {
                let answer = found.as_ref().map_or(0, |o| o.addr());
                let epoch = epochs.get(*field).copied().unwrap_or(0);
                if seen.insert((*field, epoch, key_print(key), answer)) {
                    out.push(ev.clone());
                }
            }
            Event::Insert { field, .. } | Event::Reset { field } => {
                if epochs.len() <= *field {
                    epochs.resize(*field + 1, 0);
                }
                epochs[*field] += 1;
                out.push(ev.clone());
            }
        }
    }
    out
}

/// Notes a wholesale replacement of the Meta cache (a reset or a restore).
pub fn cache_replaced() {
    REPLACED.with(|r| r.set(r.get() + 1));
}

/// The addresses of a constructor object's object fields.
fn fields(o: &Obj) -> Vec<usize> {
    o.ctor()
        .map(|c| (0..c.num_objs()).map(|i| c.field(i).addr()).collect())
        .unwrap_or_default()
}

/// What a call may change, before and after it.
struct Snap {
    ngen_obj: usize,
    prefix: usize,
    /// The name generator's index, a `Nat`: replayed counts can pass a machine word (a proof
    /// stock Lean would never finish can replay a subproblem's names exponentially often, as
    /// Lean-workbook 21397 does), as stock's index can.
    idx: Nat,
    core: Vec<usize>,
    meta: Vec<usize>,
    cache: Vec<usize>,
    replaced: u64,
    /// The core and Meta states, held: a write during the call then copies what it changes
    /// rather than updating it in place, so that the addresses above show every change.
    _held: [Obj; 2],
}

fn snap(m: &MetaM<'_>) -> Snap {
    let (ngen_obj, prefix, idx, core, core_obj) = m.inner().with_state(|s| {
        let ng = s.ngen();
        (
            ng.as_obj().addr(),
            ng.name_prefix().as_obj().addr(),
            ng.idx().clone(),
            fields(s.as_obj()),
            s.as_obj().clone(),
        )
    });
    let (meta, cache, meta_obj) = m.with_state(|s| {
        let o = s.as_obj();
        let cache = o
            .ctor()
            .filter(|c| c.num_objs() > 1)
            .map(|c| fields(c.field(1)))
            .unwrap_or_default();
        (fields(o), cache, o.clone())
    });
    Snap {
        ngen_obj,
        prefix,
        idx,
        core,
        meta,
        cache,
        replaced: REPLACED.with(|r| r.get()),
        _held: [core_obj, meta_obj],
    }
}

/// The caches a hit replays: whnf, inferType and the unification caches.
fn replayed_field(i: usize) -> bool {
    use crate::meta::imports::{
        CACHE_DEF_EQ_PERM, CACHE_DEF_EQ_TRANS, CACHE_INFER_TYPE, CACHE_WHNF,
    };
    i == CACHE_WHNF || i == CACHE_INFER_TYPE || i == CACHE_DEF_EQ_TRANS || i == CACHE_DEF_EQ_PERM
}

/// Whether a call that went from `a` to `b`, with `writes` to and `logged` inserts and emptyings
/// of each cache field, changed nothing but the name generator's counter and the replayed caches,
/// each write to those one of its events.
fn replayable(a: &Snap, b: &Snap, writes: &[u32; 6], logged: &[u32; 6]) -> bool {
    if (0..6).any(|i| writes[i] > logged[i] || (logged[i] > 0 && !replayed_field(i))) {
        return false;
    }
    let ngen_field = a.core.iter().position(|&x| x == a.ngen_obj);
    let core_same = a.core.len() == b.core.len()
        && (0..a.core.len()).all(|i| a.core[i] == b.core[i] || Some(i) == ngen_field);
    let meta_same =
        a.meta.len() == b.meta.len() && (0..a.meta.len()).all(|i| i == 1 || a.meta[i] == b.meta[i]);
    let cache_same = a.cache.len() == b.cache.len()
        && (0..a.cache.len())
            .all(|i| a.cache[i] == b.cache[i] || (replayed_field(i) && logged[i] > 0));
    a.prefix == b.prefix
        && b.idx >= a.idx
        && core_same
        && meta_same
        && cache_same
        && a.replaced == b.replaced
}

/// Whether the call runs without a heartbeat limit (`maxHeartbeats` 0), or with at least an eighth
/// of its limit left (unless `SLEAN_TUNE=whnf-memo-limited=0`): below that, real work decides where
/// the limit is hit.
fn unlimited(m: &MetaM<'_>) -> bool {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().ctx().to_cold();
    let max = cold.max_heartbeats().to_u64().unwrap_or(u64::MAX);
    if max == 0 {
        return true;
    }
    static LIMITED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*LIMITED.get_or_init(|| slean_config::tune::<u64>("whnf-memo-limited") != Some(0)) {
        return false;
    }
    let init = cold.init_heartbeats().to_u64().unwrap_or(0);
    let used = crate::meta::exact_index::heartbeats().saturating_sub(init);
    max.saturating_sub(used) >= max / 8
}

/// `key`'s entry in `Meta.Cache` field `field` of `c`; `Err` for a field this version's cache
/// shape cannot be read here (v4.37's `BudgetedCache` inferType and `SynthInstanceCache`, whose
/// ported paths are held there and log nothing): a lookup there is never verified.
fn cache_find(
    c: &lean_types::lean::meta::basic::Cache,
    field: usize,
    key: &Obj,
) -> Result<Option<Obj>, ()> {
    use crate::meta::imports::*;
    use lean_types::lean::meta::basic::{
        CacheApi as _, DefEqCacheKey, ExprConfigCacheKey, InfoCacheKey,
    };
    Ok(match field {
        CACHE_INFER_TYPE => return find_infer_type(c, key),
        CACHE_FUN_INFO => c
            .fun_info()
            .find(InfoCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()),
        CACHE_SYNTH_INSTANCE => return find_synth_instance(c, key),
        CACHE_WHNF => c
            .whnf()
            .find(ExprConfigCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()),
        CACHE_DEF_EQ_TRANS => c
            .def_eq_trans()
            .find(DefEqCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()),
        CACHE_DEF_EQ_PERM => c
            .def_eq_perm()
            .find(DefEqCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()),
        _ => return Err(()),
    })
}

/// The inferType cache's entry for `key` (up to v4.36: a `PersistentHashMap`).
fn find_infer_type(c: &lean_types::lean::meta::basic::Cache, key: &Obj) -> Result<Option<Obj>, ()> {
    {
        use lean_types::lean::meta::basic::{CacheApi as _, ExprConfigCacheKey};
        Ok(c.infer_type()
            .find(ExprConfigCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()))
    }
}

/// The synthInstance cache's transient entry for `key` (up to v4.36: a `PersistentHashMap`).
fn find_synth_instance(
    c: &lean_types::lean::meta::basic::Cache,
    key: &Obj,
) -> Result<Option<Obj>, ()> {
    {
        use lean_types::lean::meta::basic::{CacheApi as _, SynthInstanceCacheKey};
        Ok(c.synth_instance()
            .find(SynthInstanceCacheKey::cast_ref(key))
            .map(|v| v.as_obj().clone()))
    }
}

/// `c` with `value` inserted at `key` in its field `field` (a replayed one).
fn cache_insert(
    c: lean_types::lean::meta::basic::Cache,
    field: usize,
    key: &Obj,
    value: &Obj,
) -> lean_types::lean::meta::basic::Cache {
    use crate::meta::imports::*;
    use lean_types::lean::meta::basic::{CacheApi as _, DefEqCacheKey, ExprConfigCacheKey};
    match field {
        CACHE_INFER_TYPE => {
            let map = c.infer_type().clone().insert(
                ExprConfigCacheKey::from_obj(key.clone()),
                Expr::from_obj(value.clone()),
            );
            c.with_infer_type(map)
        }
        CACHE_WHNF => {
            let map = c.whnf().clone().insert(
                ExprConfigCacheKey::from_obj(key.clone()),
                Expr::from_obj(value.clone()),
            );
            c.with_whnf(map)
        }
        CACHE_DEF_EQ_TRANS => {
            let map = c.def_eq_trans().clone().insert(
                DefEqCacheKey::from_obj(key.clone()),
                lean_types::Boxed::from_obj(value.clone()),
            );
            c.with_def_eq_trans(map)
        }
        CACHE_DEF_EQ_PERM => {
            let map = c.def_eq_perm().clone().insert(
                DefEqCacheKey::from_obj(key.clone()),
                lean_types::Boxed::from_obj(value.clone()),
            );
            c.with_def_eq_perm(map)
        }
        _ => c,
    }
}

/// `c` with its field `field` (a unification cache) emptied.
fn cache_reset(
    c: lean_types::lean::meta::basic::Cache,
    field: usize,
) -> lean_types::lean::meta::basic::Cache {
    use crate::meta::imports::*;
    use lean_containers::PersistentHashMapExt;
    use lean_types::lean::meta::basic::CacheApi as _;
    match field {
        CACHE_DEF_EQ_TRANS => c.with_def_eq_trans(PersistentHashMapExt::empty()),
        CACHE_DEF_EQ_PERM => c.with_def_eq_perm(PersistentHashMapExt::empty()),
        _ => c,
    }
}

/// Makes a recorded call's cache events again, when each of its lookups finds now what it found
/// then (the call would then take the same path, minting the same names), and adds them to the
/// calls being recorded; false, changing nothing, when one finds something else.
fn replay_events(m: &mut MetaM<'_>, events: &[Event]) -> bool {
    use lean_types::lean::meta::basic::StateApi as _;
    let mut c = m.with_state(|s| s.cache().clone());
    for ev in events {
        match ev {
            Event::Lookup { field, key, found } => {
                let Ok(now) = cache_find(&c, *field, key) else {
                    return false;
                };
                let same = match (&now, found) {
                    (None, None) => true,
                    (Some(x), Some(y)) => x.addr() == y.addr(),
                    _ => false,
                };
                if !same {
                    return false;
                }
            }
            Event::Insert { field, key, value } => c = cache_insert(c, *field, key, value),
            Event::Reset { field } => c = cache_reset(c, *field),
        }
    }
    m.state().update(|s| s.with_cache(c));
    if recording() {
        push_events(|| events.iter().cloned());
    }
    true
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
    {
        parts[7] = cc.to_cold().as_obj().addr() as u64;
        held.push(cc.to_cold().as_obj().clone());
    }
    // Not `currRecDepth`: the entry records it, and a hit needs a depth at most that.
    {
        parts[9] = u64::from(cc.option_flags());
        parts[10] = u64::from(cc.suppress_elab_errors()) | u64::from(cc.is_recording_deps()) << 1;
    }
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
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::meta::imports::MetaResult<Expr>,
) -> crate::meta::imports::MetaResult<Expr> {
    tick();
    if !e.has_fvar()
        || e.has_expr_mvar()
        || e.has_level_mvar()
        || !unlimited(m)
        || m.context().track_zeta_delta()
    {
        return f(m, e);
    }
    let custom = m.context().custom_can_unfold_predicate_q().get().is_some();
    if custom {
        return f(m, e);
    }
    // A term first seen, or last seen cheap: reduce it, noting what it took.
    let data = e.data();
    if known_cost(data).is_none_or(|c| c < min_cost()) {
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
            memo.young_events = 0;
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
        // The entries that fit, the young generation's first: (old, payload, result is input).
        let mut out = Vec::new();
        for (old, generation) in [(false, &memo.map), (true, &memo.old)] {
            if let Some(v) = generation.get(&key) {
                out.extend(
                    v.iter()
                        .filter(|en| fits(en))
                        .map(|en| (old, en.payload.clone(), en.result_is_input)),
                );
            }
        }
        out
    });
    let tried = !found.is_empty();
    for (old, p, result_is_input) in found {
        if !replay_events(m, &p.events) {
            continue;
        }
        m.inner_mut().state().update(|s| {
            let ng = s.ngen().clone();
            let idx = ng.idx().add(&p.ngen);
            s.with_ngen(NameGenerator::mk(ng.name_prefix().clone(), idx))
        });
        crate::meta::exact_index::set_heartbeats(
            crate::meta::exact_index::heartbeats().saturating_add(p.heartbeats),
        );
        MEMO.with(|memo| {
            let mut memo = memo.borrow_mut();
            let memo = &mut *memo;
            memo.stats.hits += 1;
            // A hit in the old generation moves the entry to the young one.
            if old {
                if let Some(v) = memo.old.get_mut(&key) {
                    if let Some(pos) = v.iter().position(|en| std::rc::Rc::ptr_eq(&en.payload, &p))
                    {
                        let en = v.swap_remove(pos);
                        if v.is_empty() {
                            memo.old.remove(&key);
                        }
                        memo.young_len += 1;
                        memo.map.entry(key).or_default().push(en);
                    }
                }
            }
        });
        dump();
        return Ok(if result_is_input { e } else { p.result.clone() });
    }
    if tried {
        MEMO.with(|memo| memo.borrow_mut().stats.unverified += 1);
    }
    // A recorded call.
    let before = snap(m);
    let hb = crate::meta::exact_index::heartbeats();
    let w0 = work();
    open_frame();
    let held = e.clone();
    let r = f(m, e);
    let (overflowed, writes, logged) = frame_state();
    match &r {
        Ok(result) => {
            let after = snap(m);
            let delta = crate::meta::exact_index::heartbeats().saturating_sub(hb);
            let took = work().wrapping_sub(w0);
            note_cost(data, took);
            let pure = !overflowed && replayable(&before, &after, &writes, &logged);
            let cheap = took < min_cost();
            if pure && cheap {
                MEMO.with(|memo| memo.borrow_mut().stats.cheap += 1);
            }
            let decls = if pure && !cheap {
                fvar_closure(m.lctx(), &held)
            } else {
                None
            };
            let events = if decls.is_some() {
                frame_events()
            } else {
                Vec::new()
            };
            close_frame();
            if let Some(decls) = decls {
                MEMO.with(|memo| {
                    let mut memo = memo.borrow_mut();
                    let memo = &mut *memo;
                    if memo.young_len >= CAP / 2 || memo.young_events >= EVENT_BUDGET / 2 {
                        memo.old = std::mem::take(&mut memo.map);
                        memo.young_len = 0;
                        memo.young_events = 0;
                        memo.stats.clears += 1;
                    }
                    memo.stats.stores += 1;
                    memo.young_events += events.len();
                    let v = memo.map.entry(key).or_default();
                    // The same problem may be recorded again (at another depth, or with caches
                    // that answered otherwise): the oldest entry goes.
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
                        payload: std::rc::Rc::new(Payload {
                            result: result.clone(),
                            ngen: after.idx.sub(&before.idx),
                            heartbeats: delta,
                            events,
                        }),
                    });
                    memo.young_len += 1;
                });
            } else if !pure {
                MEMO.with(|memo| memo.borrow_mut().stats.impure += 1);
            }
        }
        Err(_) => {
            close_frame();
            MEMO.with(|memo| memo.borrow_mut().stats.not_ok += 1)
        }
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
                "isDefEq: {} lookups, {} hits, {} unverified, {} stores, {} not ok, {} impure, {} cheap, {} generations, {} young entries",
                t.lookups, t.hits, t.unverified, t.stores, t.not_ok, t.impure, t.cheap, t.clears, d.young_len
            )
        });
        to.write(&format!(
            "whnf-memo: thread {:?}: whnf: {} lookups, {} hits, {} unverified, {} stores, {} not ok, {} impure, {} cheap, {} generations, {} young entries; {}\n",
            std::thread::current().id(),
            s.lookups,
            s.hits,
            s.unverified,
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
    payload: std::rc::Rc<Payload<bool>>,
}

#[derive(Default)]
struct DefEqMemo {
    env: usize,
    map: HashMap<[u64; 2], Vec<DefEqEntry>>,
    old: HashMap<[u64; 2], Vec<DefEqEntry>>,
    young_len: usize,
    young_events: usize,
    stats: Stats,
}

const DEFEQ: crate::session::Field<RefCell<DefEqMemo>> =
    crate::session::Field(|s| &s.whnf_memo.defeq);

/// The memos' part of this thread's elaboration session ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    work: std::cell::Cell<u64>,
    costs: RefCell<Costs>,
    scratch: RefCell<Scratch>,
    memo: RefCell<Memo>,
    log: RefCell<Log>,
    replaced: std::cell::Cell<u64>,
    defeq: RefCell<DefEqMemo>,
}

impl Session {
    pub(crate) fn reset(&self) {
        self.work.set(0);
        crate::session::clear(&self.costs);
        crate::session::clear(&self.scratch);
        crate::session::clear(&self.memo);
        crate::session::clear(&self.log);
        self.replaced.set(0);
        crate::session::clear(&self.defeq);
    }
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
    f: impl FnOnce(&mut MetaM<'_>, Expr, Expr) -> crate::meta::imports::MetaResult<bool>,
) -> crate::meta::imports::MetaResult<bool> {
    tick();
    if !(t.has_fvar() || s.has_fvar())
        || t.has_expr_mvar()
        || t.has_level_mvar()
        || s.has_expr_mvar()
        || s.has_level_mvar()
        || !unlimited(m)
        || m.context().track_zeta_delta()
    {
        return f(m, t, s);
    }
    let custom = m.context().custom_can_unfold_predicate_q().get().is_some();
    if custom {
        return f(m, t, s);
    }
    // A pair first seen, or last seen cheap: decide it, noting what it took.
    let data = pair_data(&t, &s);
    if known_cost(data).is_none_or(|c| c < min_cost()) {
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
            memo.young_events = 0;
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
        let mut out = Vec::new();
        for (old, generation) in [(false, &memo.map), (true, &memo.old)] {
            if let Some(v) = generation.get(&key) {
                out.extend(
                    v.iter()
                        .filter(|en| fits(en))
                        .map(|en| (old, en.payload.clone())),
                );
            }
        }
        out
    });
    let tried = !found.is_empty();
    for (old, p) in found {
        if !replay_events(m, &p.events) {
            continue;
        }
        m.inner_mut().state().update(|st| {
            let ng = st.ngen().clone();
            let idx = ng.idx().add(&p.ngen);
            st.with_ngen(NameGenerator::mk(ng.name_prefix().clone(), idx))
        });
        crate::meta::exact_index::set_heartbeats(
            crate::meta::exact_index::heartbeats().saturating_add(p.heartbeats),
        );
        DEFEQ.with(|memo| {
            let mut memo = memo.borrow_mut();
            let memo = &mut *memo;
            memo.stats.hits += 1;
            if old {
                if let Some(v) = memo.old.get_mut(&key) {
                    if let Some(pos) = v.iter().position(|en| std::rc::Rc::ptr_eq(&en.payload, &p))
                    {
                        let en = v.swap_remove(pos);
                        if v.is_empty() {
                            memo.old.remove(&key);
                        }
                        memo.young_len += 1;
                        memo.map.entry(key).or_default().push(en);
                    }
                }
            }
        });
        dump();
        return Ok(p.result);
    }
    if tried {
        DEFEQ.with(|memo| memo.borrow_mut().stats.unverified += 1);
    }
    // A recorded call.
    let before = snap(m);
    let hb = crate::meta::exact_index::heartbeats();
    let w0 = work();
    open_frame();
    let (held_t, held_s) = (t.clone(), s.clone());
    let r = f(m, t, s);
    let (overflowed, writes, logged) = frame_state();
    match &r {
        Ok(result) => {
            let after = snap(m);
            let delta = crate::meta::exact_index::heartbeats().saturating_sub(hb);
            let took = work().wrapping_sub(w0);
            note_cost(data, took);
            let pure = !overflowed && replayable(&before, &after, &writes, &logged);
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
            let events = if decls.is_some() {
                frame_events()
            } else {
                Vec::new()
            };
            close_frame();
            if let Some(decls) = decls {
                let result = *result;
                DEFEQ.with(|memo| {
                    let mut memo = memo.borrow_mut();
                    let memo = &mut *memo;
                    if memo.young_len >= CAP / 2 || memo.young_events >= EVENT_BUDGET / 2 {
                        memo.old = std::mem::take(&mut memo.map);
                        memo.young_len = 0;
                        memo.young_events = 0;
                        memo.stats.clears += 1;
                    }
                    memo.stats.stores += 1;
                    memo.young_events += events.len();
                    let v = memo.map.entry(key).or_default();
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
                        payload: std::rc::Rc::new(Payload {
                            result,
                            ngen: after.idx.sub(&before.idx),
                            heartbeats: delta,
                            events,
                        }),
                    });
                    memo.young_len += 1;
                });
            } else if !pure {
                DEFEQ.with(|memo| memo.borrow_mut().stats.impure += 1);
            }
        }
        Err(_) => {
            close_frame();
            DEFEQ.with(|memo| memo.borrow_mut().stats.not_ok += 1)
        }
    }
    dump();
    r
}

#[cfg(test)]
mod cost_table_tests {
    use super::*;

    /// spec 027 FR12: the cost table starts small, keeps what it was told while terms do not evict
    /// each other, and doubles (keeping its entries) once evictions pass half its slots, up to its
    /// largest size.
    #[test]
    fn the_cost_table_grows_with_evictions() {
        let len = || COSTS.with(|c| c.borrow().slots.len());
        assert_eq!(known_cost(7), None);
        note_cost(7, 70);
        assert_eq!(len(), MIN_COST_SLOTS);
        assert_eq!(known_cost(7), Some(70));
        // Terms landing on 7's slot evict each other: past half the slots, the table doubles.
        let colliding: Vec<u64> = (1..u64::MAX)
            .map(|k| 7 + k * MIN_COST_SLOTS as u64 * 64)
            .filter(|&d| cost_slot(d, MIN_COST_SLOTS) == cost_slot(7, MIN_COST_SLOTS))
            .take(MIN_COST_SLOTS / 2 + 2)
            .collect();
        for &d in &colliding {
            note_cost(d, 1);
        }
        assert!(len() > MIN_COST_SLOTS, "the table grew");
        let last = *colliding.last().unwrap();
        assert_eq!(known_cost(last), Some(1), "an entry kept across growth");
        for d in 0..(4 * MAX_COST_SLOTS as u64) {
            note_cost(d.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, 2);
        }
        assert_eq!(len(), MAX_COST_SLOTS, "never past the largest size");
    }
}
