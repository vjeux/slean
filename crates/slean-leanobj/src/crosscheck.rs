//! How check mode ([`crate::crosscheck_m`], `SLEAN_RUST_CHECK`) compares a port's result with
//! its compiled original's: the same objects, the same scalar bytes (cached data included) and,
//! when asked, the same sharing (a result graph serialized with node ids by first visit), with
//! structural digests for the common case. Safe code over lean-obj's object reader
//! ([`lean_obj::graph::node`], spec 003 DEC-4).

use crate::fx::FxHashMap;
use lean_obj::graph::{Node, node};
use lean_obj::{LTask, Nat, Obj, Value};
use slean_rt::lean::{
    LeanArray, LeanClosure, LeanMPZ, LeanMaxCtorTag, LeanPromise, LeanRef, LeanScalarArray,
    LeanString, LeanTask, LeanThunk,
};

lean_obj::import! {
    fn lean_io_get_task_state(t: &Obj) -> u8 = "lean_io_get_task_state";
}

/// `IO.TaskState.finished`'s value (`lean_io_get_task_state`: the task's value is set).
const TASK_STATE_FINISHED: u8 = 2;

/// How a result is compared.
pub enum Shape {
    /// The whole object graph ([`serialize`]).
    Full,
    /// An `EStateM.Result` (`ok a s` / `error e s`) whose state holds address-keyed containers
    /// each run lays out by its own allocations (spec 025 FR4): only the constructor and its value
    /// or error (field 0) are compared, and Lean's result is kept, its state included.
    EStateValue,
}

impl Shape {
    /// The serialization of `r` under this shape (a constructor for `EStateValue`).
    pub fn of(&self, r: &Obj) -> Vec<u64> {
        let mut out = Vec::new();
        let mut ids = FxHashMap::default();
        // By default results compare structurally: one digest, whatever their sharing
        // ([`same_result`]); the serialization (sharing included) follows it when
        // `SLEAN_RUST_CHECK_SHARING` compares it or `SLEAN_RUST_CHECK_VERBOSE` logs it.
        let full = compares_sharing() || std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some();
        let mut memo = FxHashMap::default();
        match self {
            Shape::Full => {
                out.push(structural(r, None, &mut memo));
                if full {
                    serialize_diff(r, None, &mut out, &mut ids);
                }
            }
            Shape::EStateValue => {
                let c = r.ctor().expect("an EStateM.Result");
                let v = c.field(0);
                out.push(mix(c.tag() as u64, structural(v, None, &mut memo)));
                if full {
                    serialize_diff(v, None, &mut out, &mut ids);
                }
            }
        }
        out
    }
}

/// [`serialize`] of `new` relative to `old`, walking both in parallel: a node that is `old`'s
/// node at the same position is written as a marker without descending, so only the parts of
/// `new` that differ from `old` are written. Equal results mean equal objects, given the same
/// `old` (`None`: nothing to share).
pub fn serialize_diff(
    new: &Obj,
    old: Option<&Obj>,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
) {
    let mut budget = usize::MAX;
    walk(new, old, out, ids, &mut budget);
}

/// Whether checks also compare sharing (`SLEAN_RUST_CHECK_SHARING=1`): by default results are
/// compared structurally, whatever their sharing.
pub fn compares_sharing() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| std::env::var_os("SLEAN_RUST_CHECK_SHARING").is_some())
}

/// Whether checks also compare heartbeats (`SLEAN_CHECK_HEARTBEATS=1`): by default only results.
pub fn compares_heartbeats() -> bool {
    static H: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *H.get_or_init(|| std::env::var_os("SLEAN_CHECK_HEARTBEATS").is_some())
}

/// Whether two [`Shape::of`] results are the same result: their structural digests, and their
/// serializations too when [`compares_sharing`].
pub fn same_result(a: &[u64], b: &[u64]) -> bool {
    if compares_sharing() {
        a == b
    } else {
        a.first() == b.first()
    }
}

/// Mixes word `w` into digest `h`.
pub fn mix(h: u64, w: u64) -> u64 {
    let x = (h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    x ^ (x >> 29)
}

/// What a position holding the old version's own object digests to.
const SAME_AS_OLD: u64 = 0x5a3e_0000_0000_0001;

/// Objects of at most this many nodes are digested by content even where they are the old
/// version's own (see [`digest`]).
pub const SMALL_SHARED_NODES: usize = 16;

/// A structural digest of `new`: by value, whatever its sharing (a DAG costs its size: `memo`
/// caches digests by address), with the positions where `new` holds `old`'s object (at the same
/// place) digested as such. Kinds are treated as in [`serialize_diff`]: strings, big numbers and
/// scalar arrays by value, finished tasks by their value and running ones by kind, closures by
/// arity and fixed arguments, and the contents of closures, refs and thunks by value when small.
pub fn structural(new: &Obj, old: Option<&Obj>, memo: &mut FxHashMap<(usize, usize), u64>) -> u64 {
    let mut budget = usize::MAX;
    if memo.is_empty() {
        IMPURE.with(|s| s.borrow_mut().clear());
    }
    digest(new, old, memo, &mut budget).unwrap_or(0)
}

thread_local! {
    /// Content digests of persistent data (reference count 0: compacted-region objects and
    /// objects marked persistent, such as an imported environment), by address. Such objects are
    /// never mutated or freed, so their digests hold for the whole process: a check whose values
    /// reach an environment digests its imported part once, not at every call (spec 002 FR10).
    /// Cached: subgraphs of at least [`CACHED_MIN_NODES`] nodes rooted at pure data
    /// (constructors, arrays, strings, numbers, scalar arrays) that reaches no thunk, task or
    /// ref, whose contents change as they run, and closures (a persistent closure never
    /// changes). Per thread: a lookup happens at every persistent node a walk visits, and a lock
    /// there cost more than the walk itself.
    static PERSISTENT_DIGESTS: std::cell::RefCell<FxHashMap<usize, u64>> =
        std::cell::RefCell::new(FxHashMap::default());
    /// Content digests of heap data, cached the same way: each object is held by a reference of
    /// ours while its entry lives, so its address is not reused and Lean code, seeing it shared,
    /// never updates it in place. A check whose values reach the current environment or
    /// context (`Info.updateContext?`, an error message's context) digests their unchanged parts
    /// once, not at every call.
    static HEAP_DIGESTS: std::cell::RefCell<FxHashMap<usize, (Obj, u64)>> =
        std::cell::RefCell::new(FxHashMap::default());
}

/// At most this many retained heap digests per thread; then all are released.
const HEAP_DIGESTS_MAX: usize = 1 << 14;

/// The cache key of `o`: its address, whether tasks digest as running (bit 0; objects are
/// aligned) and whether closures digest by arity (bit 1), since a subgraph holding a task or a
/// closure digests differently in those modes.
fn cache_key(o: &Obj) -> usize {
    o.addr() | opaque_tasks() as usize | (closures_by_arity() as usize) << 1
}

thread_local! {
    /// Whether every closure digests by its remaining arity only (see [`pair_closure_mode`]).
    static CLOSURES_BY_ARITY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether a digest since the last [`pair_closure_mode`] reset reached a Rust closure.
    static SAW_RUST_CLOSURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn closures_by_arity() -> bool {
    CLOSURES_BY_ARITY.with(|c| c.get())
}

/// Closures in a compared pair (spec 002 FR14): a Rust closure (`Closure::from_fn`, a port's
/// `MessageData.ofLazyM`) where the original has a compiled Lean lambda digests by arity only,
/// and then so does every closure of the pair. `PairClosures::Start` before the port's digests
/// resets; `Check` after them says whether they reached a Rust closure (then the caller redoes
/// them, and does Lean's, in that mode); `End` after Lean's resets.
pub fn pair_closure_mode(step: PairClosures) -> bool {
    match step {
        PairClosures::Start => {
            SAW_RUST_CLOSURE.with(|s| s.set(false));
            CLOSURES_BY_ARITY.with(|c| c.set(false));
            false
        }
        PairClosures::Check => {
            let saw = SAW_RUST_CLOSURE.with(|s| s.get());
            if saw {
                CLOSURES_BY_ARITY.with(|c| c.set(true));
            }
            saw
        }
        PairClosures::End => {
            CLOSURES_BY_ARITY.with(|c| c.set(false));
            false
        }
    }
}

/// The steps of [`pair_closure_mode`].
pub enum PairClosures {
    Start,
    Check,
    End,
}

/// Whether tasks digest as running here (see [`with_opaque_tasks`]).
fn opaque_tasks() -> bool {
    TASK_PASS.with(|p| matches!(*p.borrow(), TaskPass::Opaque))
}

/// Caches the digest of heap object `o`, holding a reference to it (see [`HEAP_DIGESTS`]).
fn cache_heap_digest(o: &Obj, h: u64) {
    HEAP_DIGESTS.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() >= HEAP_DIGESTS_MAX {
            // Releases the references the entries held.
            c.clear();
        }
        c.entry(cache_key(o))
            .and_modify(|e| e.1 = h)
            .or_insert_with(|| (o.clone(), h));
    });
}

/// At most this many cached persistent digests per thread (about 160 MB).
const PERSISTENT_DIGESTS_MAX: usize = 1 << 23;

/// The smallest subgraph whose digest is cached. An imported environment is some 50M nodes: caching
/// every subgraph of 16 filled the cache a tenth of the way through, and every later digest walked
/// the rest (128M visits per SynthInstance error, whose message holds the environment).
pub const CACHED_MIN_NODES: u64 = 256;

thread_local! {
    /// Nodes [`digest`] visited on this thread (for the cost tests).
    static VISITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Whether the subgraph being digested reaches a thunk, task or ref (see [`Taint`]).
    static TAINT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The nodes of the current walk found to reach a thunk, task or ref, for memo hits.
    static IMPURE: std::cell::RefCell<crate::fx::FxHashSet<usize>> = std::cell::RefCell::new(Default::default());
}

/// Restores the enclosing node's taint when a node's digest ends (returned or abandoned):
/// the enclosing node reaches what this one reaches.
struct Taint {
    outer: bool,
}

impl Drop for Taint {
    fn drop(&mut self) {
        TAINT.with(|t| t.set(t.get() || self.outer));
    }
}

/// Nodes digested on this thread so far.
pub fn digest_visits() -> u64 {
    VISITS.with(|v| v.get())
}

/// Whether an object of kind `tag` is data whose content digest can be cached: a constructor,
/// an array, a string, a big number or a scalar array.
fn is_data(tag: u8) -> bool {
    tag <= LeanMaxCtorTag
        || tag == LeanArray
        || tag == LeanString
        || tag == LeanMPZ
        || tag == LeanScalarArray
}

/// `old` when it is an object of `new`'s kind `tag` (whose parts then pair with `new`'s).
fn same_kind(old: Option<&Obj>, tag: u8) -> Option<&Obj> {
    old.filter(|o| o.tag() == Some(tag))
}

/// The object fields of `o` when it is a constructor, its elements when an array (the old
/// version's parts, positionally).
fn parts(o: Option<&Obj>) -> &[Obj] {
    match o.map(node) {
        Some(Node::Ctor { fields, .. }) => fields,
        Some(Node::Array(elems)) => elems,
        _ => &[],
    }
}

/// [`structural`] within a budget of nodes; `None` when it ran out.
#[allow(non_upper_case_globals)]
fn digest(
    new: &Obj,
    old: Option<&Obj>,
    memo: &mut FxHashMap<(usize, usize), u64>,
    budget: &mut usize,
) -> Option<u64> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    VISITS.with(|v| v.set(v.get() + 1));
    if old.is_some_and(|o| o.ptr_eq(new)) {
        // A small object is digested by its content even when it is the old version's own, as a
        // fresh equal one is (a port building `#[]` where Lean reuses a closed term): sharing
        // never changes a digest. Larger shared parts stay one marker, so the cost is the change.
        if new.is_scalar() {
            return Some(mix(1, new.addr() as u64));
        }
        let mut b = SMALL_SHARED_NODES;
        if let Some(h) = digest(new, None, &mut FxHashMap::default(), &mut b) {
            return Some(h);
        }
        return Some(SAME_AS_OLD);
    }
    let Some(tag) = new.tag() else {
        return Some(mix(1, new.addr() as u64));
    };
    let old_addr = old.map_or(0, Obj::addr);
    // Digests are cached per (new, old) pair, so a DAG costs its size whether or not it is
    // compared with an old version (unfolding shared subterms made checks of calls that add
    // declarations take minutes).
    if let Some(h) = memo.get(&(new.addr(), old_addr)) {
        if IMPURE.with(|s| s.borrow().contains(&new.addr())) {
            TAINT.with(|t| t.set(true));
        }
        return Some(*h);
    }
    // Persistent data is digested once per process (see [`PERSISTENT_DIGESTS`]): only for
    // content digests (no old version) of unbounded walks, so budgeted walks (the contents of
    // closures, refs and thunks) cost what they always did.
    let cacheable =
        old.is_none() && *budget > usize::MAX / 2 && (is_data(tag) || tag == LeanClosure);
    let persistent = cacheable && new.rc() == 0;
    if cacheable {
        let key = cache_key(new);
        let hit = if persistent {
            PERSISTENT_DIGESTS.with(|c| c.borrow().get(&key).copied())
        } else {
            HEAP_DIGESTS.with(|c| c.borrow().get(&key).map(|e| e.1))
        };
        if let Some(h) = hit {
            memo.insert((new.addr(), 0), h);
            return Some(h);
        }
    }
    let visits0 = VISITS.with(|v| v.get());
    let taint = Taint {
        outer: TAINT.with(|t| t.replace(false)),
    };
    let old = same_kind(old, tag);
    let mut h = mix(2, tag as u64);
    match node(new) {
        Node::Ctor {
            fields, scalars, ..
        } => {
            let mut words = Vec::new();
            write_scalars(fields.len(), scalars, &mut words);
            h = words.iter().fold(h, |h, w| mix(h, *w));
            let olds = parts(old);
            for (i, f) in fields.iter().enumerate() {
                h = mix(h, digest(f, olds.get(i), memo, budget)?);
            }
        }
        Node::String(bytes) => {
            let mut words = Vec::new();
            write_string(bytes, &mut words);
            h = words.iter().fold(h, |h, w| mix(h, *w));
        }
        Node::Array(elems) => {
            h = mix(h, elems.len() as u64);
            let olds = parts(old);
            for (i, e) in elems.iter().enumerate() {
                h = mix(h, digest(e, olds.get(i), memo, budget)?);
            }
        }
        Node::Opaque(LeanMPZ) => {
            let mut words = Vec::new();
            write_nat(new, &mut words);
            h = words.iter().fold(h, |h, w| mix(h, *w));
        }
        Node::Opaque(LeanTask) if task_finished_for_pair(new) => {
            let v = finished_task_value(new).expect("a finished task");
            h = digest(v, old.and_then(finished_task_value), memo, budget)?;
        }
        // A task still running, or a promise (an `IO.CancelToken`'s, a snapshot's), resolved by
        // timing: each run makes its own, so its address would differ (spec 002 FR11).
        Node::Opaque(LeanTask | LeanPromise) => h = mix(h, PENDING_TASK),
        Node::ScalarArray { elem, data } => {
            h = mix(
                mix(h, elem as u64),
                (data.len() / (elem.max(1) as usize)) as u64,
            );
            for c in data.chunks(8) {
                h = mix(h, le_word(c));
            }
        }
        Node::Thunk(v) => {
            h = mix(
                h,
                shared_digest(new, || match v {
                    None => Some(PENDING_TASK),
                    Some(v) => contents_digest(v, memo, budget),
                })?,
            );
        }
        Node::Ref(v) => h = mix(h, shared_digest(new, || contents_digest(v, memo, budget))?),
        Node::Closure { arity, fixed, .. } => {
            let rust = lean_obj::closure::is_rust_closure(new);
            if rust {
                SAW_RUST_CLOSURE.with(|s| s.set(true));
            }
            if rust || closures_by_arity() {
                // By its remaining arity only (spec 002 FR14).
                h = mix(mix(h, CLOSURE_BY_ARITY), arity as u64 - fixed.len() as u64);
            } else {
                h = mix(mix(h, arity as u64), fixed.len() as u64);
                for a in fixed {
                    h = mix(h, contents_digest(a, memo, budget)?);
                }
            }
        }
        Node::Opaque(_) | Node::Scalar(_) => h = mix(h, new.addr() as u64),
    }
    // A persistent closure never changes (its function and fixed arguments are fixed): what
    // its arguments reach does not taint it.
    // A task digests as running in opaque mode, whatever it does meanwhile.
    let impure = if tag == LeanThunk || tag == LeanRef || (tag == LeanTask && !opaque_tasks()) {
        true
    } else if tag == LeanClosure {
        false
    } else {
        TAINT.with(|t| t.get())
    };
    TAINT.with(|t| t.set(impure));
    if impure {
        IMPURE.with(|s| s.borrow_mut().insert(new.addr()));
    }
    let cost = VISITS.with(|v| v.get()) - visits0;
    if cacheable && !impure && cost >= CACHED_MIN_NODES {
        if persistent {
            PERSISTENT_DIGESTS.with(|c| {
                let mut c = c.borrow_mut();
                if c.len() < PERSISTENT_DIGESTS_MAX {
                    c.insert(cache_key(new), h);
                }
            });
        } else {
            cache_heap_digest(new, h);
        }
    }
    drop(taint);
    memo.insert((new.addr(), old_addr), h);
    Some(h)
}

/// Up to 8 bytes as a little-endian word, zero-padded.
fn le_word(c: &[u8]) -> u64 {
    let mut w = [0u8; 8];
    w[..c.len()].copy_from_slice(c);
    u64::from_le_bytes(w)
}

/// The digest of a value inside a closure, ref or thunk: by value within [`CONTENTS_BUDGET`]
/// nodes, otherwise by address (see [`contents`]).
fn contents_digest(
    v: &Obj,
    memo: &mut FxHashMap<(usize, usize), u64>,
    budget: &mut usize,
) -> Option<u64> {
    if v.is_scalar() {
        return Some(mix(1, v.addr() as u64));
    }
    let allowed = CONTENTS_BUDGET.min(*budget);
    let mut b = allowed;
    // `large` is computed only when the bounded digest ran out at the full budget: a large value
    // by address only when it is persistent (imported data both runs share); otherwise by value,
    // unbounded: each run can build its own (the environment after the call's declaration,
    // captured by an attribute's closure), and the persistent parts inside are digested once per
    // process (spec 002 FR14).
    let small = digest(v, None, memo, &mut b);
    let large = if small.is_none() && allowed >= CONTENTS_BUDGET {
        if v.rc() == 0 {
            Some(v.addr() as u64)
        } else {
            let mut unbounded = usize::MAX;
            Some(digest(v, None, memo, &mut unbounded).unwrap_or(v.addr() as u64))
        }
    } else {
        None
    };
    match small {
        Some(h) => {
            *budget -= allowed - b;
            Some(mix(SMALL_CONTENTS, h))
        }
        None if allowed < CONTENTS_BUDGET => None,
        None => {
            *budget -= allowed.min(*budget);
            large.map(|h| mix(LARGE_CONTENTS, h))
        }
    }
}

/// [`serialize_diff`] with a budget of nodes; `false` when it ran out (the output is then
/// incomplete).
#[allow(non_upper_case_globals)]
fn walk(
    new: &Obj,
    old: Option<&Obj>,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if old.is_some_and(|o| o.ptr_eq(new)) {
        out.push(u64::MAX);
        return true;
    }
    let Some(tag) = new.tag() else {
        out.extend([0, new.addr() as u64]);
        return true;
    };
    // A single-threaded object with a single reference is reached once: no id needed. (Its
    // reference count is the same in both results when they are equal, so both skip the same
    // nodes.) A multi-threaded object always gets one: other threads change its count meanwhile.
    if new.rc() != 1 {
        if let Some(id) = ids.get(&new.addr()) {
            out.extend([1, *id]);
            return true;
        }
        let id = ids.len() as u64;
        ids.insert(new.addr(), id);
    }
    out.push(2 + tag as u64);
    let old = same_kind(old, tag);
    match node(new) {
        Node::Ctor {
            fields, scalars, ..
        } => {
            write_scalars(fields.len(), scalars, out);
            let olds = parts(old);
            for (i, f) in fields.iter().enumerate() {
                if !walk(f, olds.get(i), out, ids, budget) {
                    return false;
                }
            }
        }
        Node::String(bytes) => write_string(bytes, out),
        Node::Array(elems) => {
            out.push(elems.len() as u64);
            let olds = parts(old);
            for (i, e) in elems.iter().enumerate() {
                if !walk(e, olds.get(i), out, ids, budget) {
                    return false;
                }
            }
        }
        // A big number (each run computes its own) by value.
        Node::Opaque(LeanMPZ) => write_nat(new, out),
        Node::Opaque(LeanTask) if task_finished_for_pair(new) => {
            // A finished task (`Task.pure v`: each run creates its own) by its value.
            let v = finished_task_value(new).expect("a finished task");
            return walk(v, old.and_then(finished_task_value), out, ids, budget);
        }
        // A task still running (each run starts its own, e.g. the `checked` branch an
        // environment update maps over): its value is not there yet, and waiting could block
        // on a promise this thread resolves later. Compared by kind only; a promise likewise
        // (see `digest`).
        Node::Opaque(LeanTask | LeanPromise) => out.push(PENDING_TASK),
        Node::ScalarArray { elem, data } => {
            // `ByteArray`, `FloatArray`, ... (each run may create its own) by value.
            out.extend([elem as u64, (data.len() / (elem.max(1) as usize)) as u64]);
            out.extend(data.chunks(8).map(le_word));
        }
        Node::Thunk(None) => out.push(PENDING_TASK),
        Node::Thunk(Some(v)) | Node::Ref(v) => return contents(v, out, budget),
        Node::Closure { arity, fixed, .. } => {
            // By arity and fixed arguments, not by function: a port's lambdas are its own
            // functions, not the compiled module's.
            out.extend([arity as u64, fixed.len() as u64]);
            for a in fixed {
                if !contents(a, out, budget) {
                    return false;
                }
            }
        }
        Node::Opaque(_) | Node::Scalar(_) => out.push(new.addr() as u64),
    }
    true
}

/// Nodes a value inside a closure, ref or thunk may have to be written by value. Large enough for
/// the parser values a port builds afresh (256 compared their captured parsers by address: 19,546
/// false mismatches in Lean.Parser.Basic), small enough that a captured environment stays by
/// address; digests are memoized per (new, old) pair, so a DAG costs its size.
const CONTENTS_BUDGET: usize = 1 << 16;

/// A value inside a closure, a ref or an evaluated thunk (each run may create its own holder):
/// by value when small (each run builds its own small values), otherwise by address (a large one,
/// such as an environment a closure captures, is the same object in both runs, and walking it
/// per call would cost the whole environment). Small values get their own ids. Charges the nodes
/// visited to `budget`.
fn contents(v: &Obj, out: &mut Vec<u64>, budget: &mut usize) -> bool {
    if v.is_scalar() {
        out.extend([0, v.addr() as u64]);
        return true;
    }
    let mut tmp = Vec::new();
    let mut ids = FxHashMap::default();
    let allowed = CONTENTS_BUDGET.min(*budget);
    let mut b = allowed;
    if walk(v, None, &mut tmp, &mut ids, &mut b) {
        *budget -= allowed - b;
        out.push(SMALL_CONTENTS);
        out.push(tmp.len() as u64);
        out.extend(tmp);
        true
    } else if allowed < CONTENTS_BUDGET {
        // The enclosing small value is over its own budget.
        false
    } else {
        *budget -= allowed.min(*budget);
        out.extend([LARGE_CONTENTS, v.addr() as u64]);
        true
    }
}

const SMALL_CONTENTS: u64 = 0x7a5c_0000_0000_0002;
const LARGE_CONTENTS: u64 = 0x7a5c_0000_0000_0003;

/// What [`serialize_diff`] writes for a task that has not finished.
const PENDING_TASK: u64 = 0x7a5c_0000_0000_0001;

/// What a closure digested by arity writes before its remaining arity (spec 002 FR14).
const CLOSURE_BY_ARITY: u64 = 0x7a5c_0000_0000_0004;

/// The value of a finished task (`t` is a task).
fn finished_task_value(t: &Obj) -> Option<&Obj> {
    // Finished: the value is set and never written again while the task lives, so `get` returns
    // it without waiting.
    (lean_io_get_task_state(t) == TASK_STATE_FINISHED).then(|| LTask::<Obj>::cast_ref(t).get())
}

/// A natural number by value: its 64-bit limbs, least significant first.
fn write_nat(o: &Obj, out: &mut Vec<u64>) {
    let limbs = Nat::cast_ref(o).limbs().unwrap_or(&[]);
    out.push(limbs.len() as u64);
    out.extend_from_slice(limbs);
}

/// A constructor's object field count and its scalar area as words (object sizes are multiples
/// of 8, and Lean zeroes the padding of the last word).
fn write_scalars(n: usize, scalars: &[u8], out: &mut Vec<u64>) {
    let words = scalars.len().div_ceil(8);
    out.extend([n as u64, words as u64]);
    out.extend(scalars.chunks(8).map(|c| {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_ne_bytes(w)
    }));
}

/// A string's bytes (its UTF-8 text and the NUL) by value.
fn write_string(bytes: &[u8], out: &mut Vec<u64>) {
    out.push(bytes.len() as u64);
    out.extend(bytes.iter().map(|&b| b as u64));
}

/// A canonical serialization of the object graph at `o`: each node is written on first visit
/// (tag, field count, scalar bytes, then its children); later visits write a back reference.
/// Equal serializations mean equal structure, scalars and sharing. Strings are written by
/// value, big numbers and finished tasks by their value; other objects that are not constructors
/// or arrays (closures, thunks, ...) by their contents when small, otherwise by address.
pub fn serialize(o: &Obj) -> Vec<u64> {
    let mut out = Vec::new();
    let mut ids = FxHashMap::default();
    serialize_diff(o, None, &mut out, &mut ids);
    out
}

/// How the two serializations of a compared pair see tasks: a task the first one saw still
/// running is written as running by the second too, even if it finished in between (the same
/// task object reached from both results, such as a declaration's `constInfo` in an
/// environment both runs read, must serialize the same way).
enum TaskPass {
    Off,
    Record(FxHashMap<usize, bool>),
    Replay(FxHashMap<usize, bool>),
    /// Every task as running, whatever its state: the digests of a monadic call's states
    /// (see [`with_opaque_tasks`]).
    Opaque,
}

thread_local! {
    static TASK_PASS: std::cell::RefCell<TaskPass> = const { std::cell::RefCell::new(TaskPass::Off) };
}

/// Starts the first serialization of a compared pair (see [`TaskPass`]).
pub fn begin_pair() {
    TASK_PASS.with(|t| *t.borrow_mut() = TaskPass::Record(FxHashMap::default()));
    SHARED_PASS.with(|s| *s.borrow_mut() = SharedPass::Record(FxHashMap::default()));
}

/// Switches to the second serialization of the pair.
pub fn second_of_pair() {
    TASK_PASS.with(|t| {
        let mut t = t.borrow_mut();
        if let TaskPass::Record(m) = std::mem::replace(&mut *t, TaskPass::Off) {
            *t = TaskPass::Replay(m);
        }
    });
    SHARED_PASS.with(|s| {
        let mut s = s.borrow_mut();
        if let SharedPass::Record(m) = std::mem::replace(&mut *s, SharedPass::Off) {
            *s = SharedPass::Replay(m);
        }
    });
}

/// Ends the pair.
pub fn end_pair() {
    TASK_PASS.with(|t| *t.borrow_mut() = TaskPass::Off);
    SHARED_PASS.with(|s| *s.borrow_mut() = SharedPass::Off);
}

/// Runs `f` with every task digested as running (never by its value). A monadic call's states
/// hold the tasks it started (a realization's kernel-checking task in the environment): each
/// run starts its own, finishing at a different time, so digesting their values when finished
/// made equal states differ; what the tasks compute shows in the rest of the state.
pub fn with_opaque_tasks<R>(f: impl FnOnce() -> R) -> R {
    let saved = TASK_PASS.with(|t| std::mem::replace(&mut *t.borrow_mut(), TaskPass::Opaque));
    let r = f();
    TASK_PASS.with(|t| *t.borrow_mut() = saved);
    r
}

/// Runs `f` with every finished task digested by its value (running ones as running), outside any
/// pair's record or replay: what [`with_opaque_tasks`] hides.
pub fn with_value_tasks<R>(f: impl FnOnce() -> R) -> R {
    let saved = TASK_PASS.with(|t| std::mem::replace(&mut *t.borrow_mut(), TaskPass::Off));
    let r = f();
    TASK_PASS.with(|t| *t.borrow_mut() = saved);
    r
}

/// Whether to write task `t` by its value, given the pair's first serialization.
fn task_finished_for_pair(t: &Obj) -> bool {
    if TASK_PASS.with(|p| matches!(*p.borrow(), TaskPass::Opaque)) {
        return false;
    }
    let now = finished_task_value(t).is_some();
    TASK_PASS.with(|p| match &mut *p.borrow_mut() {
        TaskPass::Off | TaskPass::Opaque => now,
        TaskPass::Record(m) => {
            m.insert(t.addr(), now);
            now
        }
        TaskPass::Replay(m) => match m.get(&t.addr()) {
            Some(&first) => first && now,
            None => now,
        },
    })
}

/// How the two digests of a compared pair see refs and thunks: a ref or thunk the first digest
/// reached is digested the same way by the second when it reaches the same object (both results
/// share it, e.g. an environment's realization map, which other threads fill meanwhile); refs and
/// thunks each run made itself are digested by their contents (spec 002 FR11).
enum SharedPass {
    Off,
    Record(FxHashMap<usize, u64>),
    Replay(FxHashMap<usize, u64>),
}

thread_local! {
    static SHARED_PASS: std::cell::RefCell<SharedPass> =
        const { std::cell::RefCell::new(SharedPass::Off) };
}

/// The digest of ref or thunk `o`'s contents (`compute`), as the pair's first digest saw it.
fn shared_digest(o: &Obj, compute: impl FnOnce() -> Option<u64>) -> Option<u64> {
    let replayed = SHARED_PASS.with(|s| match &*s.borrow() {
        SharedPass::Replay(m) => m.get(&o.addr()).copied(),
        _ => None,
    });
    if let Some(h) = replayed {
        return Some(h);
    }
    let h = compute()?;
    SHARED_PASS.with(|s| {
        if let SharedPass::Record(m) = &mut *s.borrow_mut() {
            m.insert(o.addr(), h);
        }
    });
    Some(h)
}
