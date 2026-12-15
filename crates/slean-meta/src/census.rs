//! A redundancy and boundary census of the Meta core's entry points (the coordinator's Step 3,
//! Phase 3.0 P0, shared with perf-meta's design `slean/step3-phase30-design.md`): a measurement,
//! off unless `SLEAN_INTERNAL_META_CENSUS` names a file, never landed as is.
//!
//! Each call of `whnf`, `whnfCore`, `inferType`, `isExprDefEqAux`, `instantiateMVars` and
//! `synthInstance?` gets a key: the function, the input's class (closed, free variables,
//! metavariables), the Meta configuration's key (which covers the transparency), the inputs'
//! `Expr.Data` (hash, depth, flags, loose bound-variable range), and for a class that depends on a
//! context, that context's object (the local context for free variables, the metavariable
//! context for metavariables: a conservative fingerprint, any change is a new key). A call whose
//! key was seen before on its thread is a repeat; it is pure when it minted no fresh name and
//! left the metavariable context as it was. The inclusive time of an outermost repeat is what a
//! memo of that shape could save at most.
//!
//! Boundary fields (perf-meta's P1 kill test): whether an interpreter is active on the thread
//! (the call is within user code's dynamic extent), how many of the inputs' objects were not seen
//! on the thread before (a lower bound on what a decoder must decode: addresses are reused after
//! frees), how the metavariable context's root relates to recent exits (the same as the last one,
//! a restore of one of the last 64, or new), and the assignments and fresh metavariables a call
//! made. Every 10 s each thread appends its totals to the file as one JSON line.

use crate::basic::MetaOps as _;
use lean_obj::{Obj, Value};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::meta_types::NameGeneratorApi as _;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
use lean_types::monad::MetaM;
use std::cell::RefCell;
use std::collections::{HashSet, VecDeque};
use std::time::Instant;

/// The functions counted.
#[derive(Clone, Copy)]
pub enum Kind {
    Whnf = 0,
    WhnfCore = 1,
    InferType = 2,
    IsDefEq = 3,
    InstantiateMVars = 4,
    SynthInstance = 5,
}

const NK: usize = 6;
const KINDS: [&str; NK] = [
    "whnf",
    "whnfCore",
    "inferType",
    "isDefEq",
    "instantiateMVars",
    "synthInstance",
];
const CLASSES: [&str; 3] = ["closed", "fvar", "mvar"];

struct Frame {
    kind: usize,
    class: usize,
    repeat: bool,
    start: Instant,
    ngen: usize,
    mctx: usize,
    assigned: u64,
    mvars: u64,
}

/// Per function and class.
#[derive(Default, Clone, Copy)]
struct Row {
    calls: u64,
    repeats: u64,
    pure_repeats: u64,
    savable_ns: u64,
    pure_savable_ns: u64,
    incl_ns: u64,
    in_interp: u64,
    new_nodes: u64,
    input_nodes_new_calls: u64,
    mctx_same: u64,
    mctx_restore: u64,
    mctx_restore_deep: u64,
    mctx_new: u64,
    assignments: u64,
    fresh_mvars: u64,
    minted_calls: u64,
}

#[derive(Default)]
struct Stats {
    rows: [[Row; 3]; NK],
    top_ns: u64,
    repeat_depth: usize,
    last_dump: Option<Instant>,
    started: Option<Instant>,
}

thread_local! {
    static SEEN: RefCell<HashSet<[u64; 3]>> = RefCell::new(HashSet::new());
    static NODES: RefCell<HashSet<usize>> = RefCell::new(HashSet::new());
    static EXITS: RefCell<VecDeque<usize>> = const { RefCell::new(VecDeque::new()) };
    static STACK: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
    static STATS: RefCell<Stats> = RefCell::new(Stats::default());
}

/// The census's file, when on.
fn file() -> Option<&'static str> {
    static FILE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    FILE.get_or_init(|| std::env::var("SLEAN_INTERNAL_META_CENSUS").ok())
        .as_deref()
}

/// A boxed natural number's value (0 for a big one).
fn nat(o: &Obj) -> u64 {
    if o.is_scalar() {
        (o.addr() >> 1) as u64
    } else {
        0
    }
}

/// The name generator's counter and the metavariable context, by object, with the context's
/// `eAssignment` size and `mvarCounter` (`MetavarContext` fields 7 and 2; a `PersistentHashMap`
/// holds its size at field 1).
fn effects(m: &mut MetaM<'_>) -> (usize, usize, u64, u64) {
    let ngen = m.inner().with_state(|s| s.ngen().idx().as_obj().addr());
    let (mctx, assigned, mvars) = m.with_mctx_ref(|mc| {
        let o = mc.as_obj();
        let fields = o.ctor().filter(|c| c.num_objs() > 7).map(|c| {
            // The `eAssignment` map, by object (a change: the call assigned).
            let assigned = c.field(7).addr() as u64;
            (assigned, nat(c.field(2)))
        });
        let (assigned, mvars) = fields.unwrap_or((0, 0));
        (o.addr(), assigned, mvars)
    });
    (ngen, mctx, assigned, mvars)
}

/// The objects reachable from `o` not seen on this thread before (and now seen), but persistent
/// ones (reference count 0: imported, in a frozen base once decoded).
fn new_nodes(o: &Obj) -> u64 {
    NODES.with(|nodes| {
        let mut nodes = nodes.borrow_mut();
        if nodes.len() > 1 << 26 {
            nodes.clear();
        }
        let mut n = 0u64;
        let mut todo = vec![o.clone()];
        while let Some(x) = todo.pop() {
            if x.is_scalar() || x.rc() == 0 || !nodes.insert(x.addr()) {
                continue;
            }
            n += 1;
            if let Some(c) = x.ctor() {
                for i in 0..c.num_objs() {
                    todo.push(c.field(i).clone());
                }
            }
        }
        n
    })
}

/// Per-declaration allocated nodes (new objects seen by the hooks between two `addDecl`s on this
/// thread): the finished declarations' count, sum, maximum and how many passed 1e6 and 1e7.
#[derive(Default)]
struct Decls {
    epoch: u64,
    current: u64,
    count: u64,
    sum: u64,
    max: u64,
    over_1e6: u64,
    over_1e7: u64,
}

/// A result's fingerprint for shadow mode: `None` for an exception (never memoized).
pub trait Fingerprint {
    fn fingerprint(&self) -> Option<u64>;
    /// The result as the call corpus records it (`Err` for an exception or another kind).
    fn corpus(&self) -> Result<crate::corpus::CorpusResult<'_>, ()> {
        Err(())
    }
}

impl Fingerprint for crate::imports::MetaResult<Expr> {
    fn fingerprint(&self) -> Option<u64> {
        self.as_ref().ok().map(|e| e.data())
    }
    fn corpus(&self) -> Result<crate::corpus::CorpusResult<'_>, ()> {
        self.as_ref()
            .map(crate::corpus::CorpusResult::Expr)
            .map_err(|_| ())
    }
}

impl Fingerprint for crate::imports::MetaResult<bool> {
    fn fingerprint(&self) -> Option<u64> {
        self.as_ref().ok().map(|b| u64::from(*b))
    }
    fn corpus(&self) -> Result<crate::corpus::CorpusResult<'_>, ()> {
        self.as_ref()
            .map(|b| crate::corpus::CorpusResult::Bool(*b))
            .map_err(|_| ())
    }
}

impl Fingerprint for crate::imports::MetaResult<Option<Expr>> {
    fn fingerprint(&self) -> Option<u64> {
        self.as_ref()
            .ok()
            .map(|o| o.as_ref().map_or(1, |e| e.data()))
    }
}

/// What a replay memo would have to reproduce for a call (perf-meta's conditions): its result,
/// the name generator's advance, the heartbeats charged, the Meta cache writes by field, and
/// whether the metavariable context, `zetaDeltaFVarIds` and `postponed` came out as they went in.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Summary {
    result: u64,
    ngen: u64,
    heartbeats: u64,
    writes: [u32; 8],
    state_same: bool,
}

/// Shadow-mode comparisons of a repeat against its key's first `Ok` call.
#[derive(Default, Clone, Copy)]
struct Shadow {
    checked: u64,
    result_eq: u64,
    ngen_eq: u64,
    heartbeats_eq: u64,
    writes_eq: u64,
    state_same: u64,
    all_eq: u64,
    eligible_savable_ns: u64,
}

thread_local! {
    static DECLS: RefCell<Decls> = RefCell::new(Decls::default());
    static CACHE_WRITES: RefCell<[u32; 8]> = const { RefCell::new([0; 8]) };
    static SUMMARIES: RefCell<std::collections::HashMap<[u64; 3], Summary>> =
        RefCell::new(std::collections::HashMap::new());
    static SHADOW: RefCell<[[Shadow; 3]; NK]> = RefCell::new([[Shadow::default(); 3]; NK]);
}

/// Counts a write of `Meta.Cache` field `i` (`modify_meta_cache_field`), when the census is on.
pub fn cache_write(i: usize) {
    if file().is_some() && i < 8 {
        CACHE_WRITES.with(|w| w.borrow_mut()[i] += 1);
    }
}

/// The objects of `Meta.State`'s `mctx`, `zetaDeltaFVarIds` and `postponed` (fields 0, 2, 3).
fn state_roots(m: &MetaM<'_>) -> [usize; 3] {
    m.with_state(|s| {
        s.as_obj()
            .ctor()
            .filter(|c| c.num_objs() > 3)
            .map_or([0; 3], |c| {
                [c.field(0).addr(), c.field(2).addr(), c.field(3).addr()]
            })
    })
}

/// Adds `fresh` new nodes to the running declaration, closing it first when an `addDecl` started
/// since.
fn count_decl(fresh: u64) {
    let epoch = slean_env::add_decl::DECL_EPOCH.load(std::sync::atomic::Ordering::Relaxed);
    DECLS.with(|d| {
        let mut d = d.borrow_mut();
        if epoch != d.epoch {
            if d.current > 0 {
                let c = d.current;
                d.count += 1;
                d.sum += c;
                d.max = d.max.max(c);
                d.over_1e6 += u64::from(c >= 1_000_000);
                d.over_1e7 += u64::from(c >= 10_000_000);
            }
            d.epoch = epoch;
            d.current = 0;
        }
        d.current += fresh;
    });
}

/// Runs `f` (the counted function's body on `e`, and `s` for `isDefEq`), counting the call.
pub fn track<R: Fingerprint>(
    m: &mut MetaM<'_>,
    kind: Kind,
    e: &Expr,
    s: Option<&Expr>,
    f: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    let corpus = if crate::corpus::enabled() {
        crate::corpus::begin(m, kind as usize, e, s)
    } else {
        None
    };
    if file().is_none() {
        let r = f(m);
        if let Some(h) = corpus {
            crate::corpus::end(h, r.corpus());
        }
        return r;
    }
    let has_mvar = |x: &Expr| x.has_expr_mvar() || x.has_level_mvar();
    let mvar = has_mvar(e) || s.is_some_and(has_mvar);
    let fvar = e.has_fvar() || s.is_some_and(|x| x.has_fvar());
    let class = if mvar {
        2
    } else if fvar {
        1
    } else {
        0
    };
    let lctx = m.lctx().as_obj().addr() as u64;
    let (ngen, mctx, assigned, mvars) = effects(m);
    let ctx = match class {
        0 => 0,
        1 => lctx,
        _ => lctx.rotate_left(32) ^ mctx as u64,
    };
    // The configuration's key covers the transparency.
    let config = m.context().keyed_config().key();
    let head = config ^ ((kind as u64) << 59) ^ ((class as u64) << 56);
    let key = [
        head,
        e.data(),
        s.map_or(0, |x| x.data().rotate_left(17)) ^ ctx,
    ];
    let repeat = SEEN.with(|seen| {
        let mut seen = seen.borrow_mut();
        if seen.len() > 1 << 26 {
            seen.clear();
        }
        !seen.insert(key)
    });
    let fresh = new_nodes(e.as_obj()) + s.map_or(0, |x| new_nodes(x.as_obj()));
    count_decl(fresh);
    let in_interp = slean_ir::interp::interpreter_active();
    let restore = EXITS.with(|exits| exits.borrow().iter().position(|&a| a == mctx));
    STATS.with(|st| {
        let mut st = st.borrow_mut();
        if st.started.is_none() {
            st.started = Some(Instant::now());
        }
        let row = &mut st.rows[kind as usize][class];
        row.calls += 1;
        row.new_nodes += fresh;
        if fresh > 0 {
            row.input_nodes_new_calls += 1;
        }
        if in_interp {
            row.in_interp += 1;
        }
        match restore {
            Some(0) => row.mctx_same += 1,
            Some(k) if k < 4 => row.mctx_restore += 1,
            Some(_) => row.mctx_restore_deep += 1,
            None => row.mctx_new += 1,
        }
        if repeat {
            row.repeats += 1;
            st.repeat_depth += 1;
        }
    });
    STACK.with(|stack| {
        stack.borrow_mut().push(Frame {
            kind: kind as usize,
            class,
            repeat,
            start: Instant::now(),
            ngen,
            mctx,
            assigned,
            mvars,
        })
    });
    let heartbeats = slean_ir::abi::heartbeats();
    let writes = CACHE_WRITES.with(|w| *w.borrow());
    let roots = state_roots(m);
    let r = f(m);
    if let Some(h) = corpus {
        crate::corpus::end(h, r.corpus());
    }
    let summary = r.fingerprint().map(|result| {
        let after = CACHE_WRITES.with(|w| *w.borrow());
        let mut delta = [0u32; 8];
        for i in 0..8 {
            delta[i] = after[i].wrapping_sub(writes[i]);
        }
        let ngen_after = m.inner().with_state(|s| s.ngen().idx().as_obj().addr());
        Summary {
            result,
            ngen: ((ngen_after >> 1) as u64).wrapping_sub((ngen >> 1) as u64),
            heartbeats: slean_ir::abi::heartbeats().wrapping_sub(heartbeats),
            writes: delta,
            state_same: state_roots(m) == roots,
        }
    });
    let (ngen_after, mctx_after, assigned_after, mvars_after) = effects(m);
    EXITS.with(|exits| {
        let mut exits = exits.borrow_mut();
        if exits.front() != Some(&mctx_after) {
            exits.push_front(mctx_after);
            exits.truncate(64);
        }
    });
    let frame = STACK
        .with(|stack| stack.borrow_mut().pop())
        .expect("a frame");
    let outer = STACK.with(|stack| stack.borrow().is_empty());
    let ns = frame.start.elapsed().as_nanos() as u64;
    STATS.with(|st| {
        let mut st = st.borrow_mut();
        if outer {
            st.top_ns += ns;
        }
        let pure = ngen_after == frame.ngen && mctx_after == frame.mctx;
        let repeat_depth = st.repeat_depth;
        let row = &mut st.rows[frame.kind][frame.class];
        row.incl_ns += ns;
        row.assignments += u64::from(assigned_after != frame.assigned);
        row.fresh_mvars += mvars_after.saturating_sub(frame.mvars);
        if ngen_after != frame.ngen {
            row.minted_calls += 1;
        }
        if frame.repeat {
            if pure {
                row.pure_repeats += 1;
            }
            if repeat_depth == 1 {
                row.savable_ns += ns;
                if pure {
                    row.pure_savable_ns += ns;
                }
            }
        }
        // Shadow mode: a repeat compared against its key's first `Ok` call; the first one stored.
        if let Some(sm) = summary {
            SUMMARIES.with(|map| {
                let mut map = map.borrow_mut();
                if map.len() > 1 << 22 {
                    map.clear();
                }
                // Compared against the key's previous `Ok` call (the steady state: a first call
                // fills the caches its repeats then hit), which is then replaced.
                if let Some(first) = map.get(&key).copied().filter(|_| frame.repeat) {
                    SHADOW.with(|sh| {
                        let mut sh = sh.borrow_mut();
                        let d = &mut sh[frame.kind][frame.class];
                        d.checked += 1;
                        d.result_eq += u64::from(first.result == sm.result);
                        d.ngen_eq += u64::from(first.ngen == sm.ngen);
                        d.heartbeats_eq += u64::from(first.heartbeats == sm.heartbeats);
                        d.writes_eq += u64::from(first.writes == sm.writes);
                        d.state_same += u64::from(sm.state_same && first.state_same);
                        if first == sm && sm.state_same {
                            d.all_eq += 1;
                            if repeat_depth == 1 {
                                d.eligible_savable_ns += ns;
                            }
                        }
                    });
                }
                map.insert(key, sm);
            });
        }
        if frame.repeat {
            st.repeat_depth -= 1;
        }
        let now = Instant::now();
        if st
            .last_dump
            .is_none_or(|t| now.duration_since(t).as_secs() >= 10)
        {
            st.last_dump = Some(now);
            dump(&st);
        }
    });
    r
}

/// Appends the thread's totals to the census's file.
fn dump(st: &Stats) {
    let Some(path) = file() else { return };
    let mut rows = Vec::new();
    for k in 0..NK {
        for c in 0..3 {
            let r = &st.rows[k][c];
            if r.calls > 0 {
                rows.push(format!(
                    "{{\"f\":\"{}\",\"class\":\"{}\",\"calls\":{},\"repeats\":{},\"pure_repeats\":{},\"savable_ms\":{},\"pure_savable_ms\":{},\"incl_ms\":{},\"in_interp\":{},\"new_nodes\":{},\"calls_with_new_nodes\":{},\"mctx_same\":{},\"mctx_restore\":{},\"mctx_restore_deep\":{},\"mctx_new\":{},\"assigning_calls\":{},\"fresh_mvars\":{},\"minted_calls\":{}}}",
                    KINDS[k],
                    CLASSES[c],
                    r.calls,
                    r.repeats,
                    r.pure_repeats,
                    r.savable_ns / 1_000_000,
                    r.pure_savable_ns / 1_000_000,
                    r.incl_ns / 1_000_000,
                    r.in_interp,
                    r.new_nodes,
                    r.input_nodes_new_calls,
                    r.mctx_same,
                    r.mctx_restore,
                    r.mctx_restore_deep,
                    r.mctx_new,
                    r.assignments,
                    r.fresh_mvars,
                    r.minted_calls
                ));
            }
        }
    }
    let nodes = NODES.with(|n| n.borrow().len());
    let mut shadow = Vec::new();
    SHADOW.with(|sh| {
        let sh = sh.borrow();
        for k in 0..NK {
            for c in 0..3 {
                let d = &sh[k][c];
                if d.checked > 0 {
                    shadow.push(format!(
                        "{{\"f\":\"{}\",\"class\":\"{}\",\"checked\":{},\"result_eq\":{},\"ngen_eq\":{},\"heartbeats_eq\":{},\"writes_eq\":{},\"state_same\":{},\"all_eq\":{},\"eligible_savable_ms\":{}}}",
                        KINDS[k],
                        CLASSES[c],
                        d.checked,
                        d.result_eq,
                        d.ngen_eq,
                        d.heartbeats_eq,
                        d.writes_eq,
                        d.state_same,
                        d.all_eq,
                        d.eligible_savable_ns / 1_000_000
                    ));
                }
            }
        }
    });
    let decls = DECLS.with(|d| {
        let d = d.borrow();
        format!(
            "{{\"done\":{},\"sum\":{},\"max\":{},\"over_1e6\":{},\"over_1e7\":{},\"current\":{}}}",
            d.count, d.sum, d.max, d.over_1e6, d.over_1e7, d.current
        )
    });
    let line = format!(
        "{{\"pid\":{},\"tid\":\"{:?}\",\"t_ms\":{},\"top_ms\":{},\"distinct_nodes\":{},\"decls\":{},\"rows\":[{}],\"shadow\":[{}]}}\n",
        std::process::id(),
        std::thread::current().id(),
        st.started.map_or(0, |t| t.elapsed().as_millis()),
        st.top_ns / 1_000_000,
        nodes,
        decls,
        rows.join(","),
        shadow.join(",")
    );
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = f.write_all(line.as_bytes());
    }
}
