//! Call-by-call comparison of a port of a monadic Lean function (`MetaM`, `CoreM`, `TermElabM`,
//! `CommandElabM`, ...) with Lean's compiled original (PORTING.md, "Checking").
//!
//! In Lean v4.36.0's C, a monadic function takes its explicit arguments, then the contexts and
//! `ST.Ref`s of its monad stack (`MetaM`: `Meta.Context`, `ST.Ref Meta.State`, `Core.Context`,
//! `ST.Ref Core.State`; the world token is erased), and returns an `EStateM` result: constructor
//! 0 holding the value, or 1 holding the exception. [`compare`] runs both on the same arguments
//! from the same states, in the order of slean-leanobj's `port::object`:
//! 1. snapshot the value of every state ref (a reference to it: Lean's states are persistent);
//! 2. run the port; serialize its result, and each final state as its differences from the
//!    snapshot, and note the heartbeats it added; release its result;
//! 3. put the snapshot back in the refs and run Lean's original; serialize the same way;
//! 4. compare results and states structurally (by value, whatever their sharing; with
//!    `SLEAN_RUST_CHECK_SHARING` their serializations too) and, with `SLEAN_CHECK_HEARTBEATS`,
//!    heartbeat deltas. Lean's result, states and heartbeats are kept, so checking never
//!    changes the output.
//!
//! The snapshot holds a reference to each state during both runs, so both see the same sharing
//! (an update in place in a normal run becomes a copy in both). Side effects outside the refs
//! (other `IO.Ref`s, files, tasks) happen twice and are not compared.
//!
//! [`monadic`] is the entry point ports call: it compares only when `SLEAN_RUST_CHECK` names the
//! module, and logs mismatches like `port::object`; [`monadic_unless`] skips the logging for calls
//! whose Lean result its caller says are not comparable.
//!
//! Serialization ([`serialize_value`]) is [`crate::crosscheck::serialize_diff`]'s, extended to
//! the objects monadic results carry: closures (lazy messages, continuations) by function and
//! captured values, thunks by their value once forced, otherwise by their closure.

use crate::abi::{heartbeats, set_heartbeats};
use crate::fx::FxHashMap;
use crate::port;
use slean_rt::lean::*;
use std::sync::atomic::{AtomicU64, Ordering};

unsafe extern "C" {
    fn lean_st_ref_get(r: *mut lean_object) -> *mut lean_object;
    fn lean_st_ref_put(r: *mut lean_object, v: *mut lean_object) -> *mut lean_object;
}

/// What differed between the port's run and Lean's.
#[derive(Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// The results (value or exception), as serialized words.
    Result { lean: usize, port: usize },
    /// The final value of state ref `index`, as serialized differences from the snapshot.
    State {
        index: usize,
        lean: usize,
        port: usize,
    },
    /// The number of heartbeats (small allocations) each run added.
    Heartbeats { lean: u64, port: u64 },
}

/// The outcome of one compared call.
pub struct Checked {
    /// Lean's result (owned).
    pub result: *mut lean_object,
    pub mismatches: Vec<Mismatch>,
    /// Under `SLEAN_RUST_CHECK_VERBOSE`: for each differing result or state, its words around
    /// the first difference (Lean's, the port's).
    pub details: Vec<(String, String, String)>,
}

/// Where `a` and `b` (live objects) first differ by digest (tasks as running, as the check compares
/// them), as a path of field indices: at each pair of constructors of one shape, the first field
/// whose content digests differ; then the kinds of the two objects there. A macro, expanded in
/// the caller's unsafe block.
macro_rules! digest_diff_path {
    ($a:expr, $b:expr, $depth:expr) => {{
        let d = |o: *mut lean_object| {
            crate::crosscheck::with_opaque_tasks(|| {
                crate::crosscheck::structural(o, std::ptr::null_mut(), &mut FxHashMap::default())
            })
        };
        let (mut a, mut b): (*mut lean_object, *mut lean_object) = ($a, $b);
        let mut path = Vec::new();
        for _ in 0..$depth {
            if !lean_is_scalar(a)
                && !lean_is_scalar(b)
                && lean_ptr_tag(a) == LeanArray as u8
                && lean_ptr_tag(b) == LeanArray as u8
            {
                let (na, nb) = (lean_array_size(a), lean_array_size(b));
                if na != nb {
                    path.push(format!("size {na} vs {nb}"));
                    break;
                }
                let Some(i) =
                    (0..na).find(|&i| d(lean_array_get_core(a, i)) != d(lean_array_get_core(b, i)))
                else {
                    break;
                };
                path.push(format!("[{i}]"));
                a = lean_array_get_core(a, i);
                b = lean_array_get_core(b, i);
                continue;
            }
            if lean_is_scalar(a)
                || lean_is_scalar(b)
                || lean_ptr_tag(a) != lean_ptr_tag(b)
                || lean_ptr_tag(a) as u32 > LeanMaxCtorTag as u32
                || lean_ctor_num_objs(a) != lean_ctor_num_objs(b)
            {
                break;
            }
            let n = lean_ctor_num_objs(a);
            let Some(i) = (0..n).find(|&i| d(lean_ctor_get(a, i)) != d(lean_ctor_get(b, i))) else {
                // Every field digests equal with tasks as running: either the scalar areas differ,
                // or a finished task's value does (the whole-state digest reads those by value).
                let (mut sa, mut sb) = (Vec::new(), Vec::new());
                write_ctor_scalars(a, n, &mut sa);
                write_ctor_scalars(b, n, &mut sb);
                if sa != sb {
                    path.push("scalars".to_string());
                } else {
                    let dv = |o: *mut lean_object| {
                        crate::crosscheck::with_value_tasks(|| {
                            crate::crosscheck::structural(
                                o,
                                std::ptr::null_mut(),
                                &mut FxHashMap::default(),
                            )
                        })
                    };
                    match (0..n).find(|&i| dv(lean_ctor_get(a, i)) != dv(lean_ctor_get(b, i))) {
                        Some(i) => {
                            path.push(format!("{i} (a task's value; opaque digests equal)"));
                            // Where the values differ inside: tasks by their values, closures
                            // by function, arity and fixed arguments.
                            let (fa, fb) = (lean_ctor_get(a, i), lean_ctor_get(b, i));
                            path.extend(crate::crosscheck_m::value_diff_path(fa, fb, 256));
                        }
                        None => path.push("a task's value (opaque digests equal)".to_string()),
                    }
                }
                break;
            };
            path.push(i.to_string());
            a = lean_ctor_get(a, i);
            b = lean_ctor_get(b, i);
        }
        let kind = |o: *mut lean_object| {
            if lean_is_scalar(o) {
                format!("box({})", lean_unbox(o))
            } else {
                format!("kind {}", lean_ptr_tag(o))
            }
        };
        format!("{} [{} vs {}]", path.join("."), kind(a), kind(b))
    }};
}

/// Runs `port` and then `lean` (Lean's original) from the same states (the values of `refs`) and
/// compares them; see the module documentation. `owned` are the arguments the function consumes:
/// each run gets a fresh reference to them just before it starts (so both see the same counts),
/// and the caller's references are released after both, as in `port::object`.
///
/// # Safety
/// `refs` are live `ST.Ref` objects the two calls use as their states, not used by other threads
/// meanwhile; `owned` are live objects; the closures return owned `EStateM` results.
// Out of line: inlined, its locals would sit in the frame of every exported entry point, a frame
// live under each nested call of the port (spec 023 FR6).
#[inline(never)]
pub unsafe fn compare(
    refs: &[*mut lean_object],
    owned: &[*mut lean_object],
    port: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> Checked {
    unsafe {
        let refs = &live_refs!(refs);
        // Placeholders in owned slots are not objects either; only objects are counted.
        let owned = &owned
            .iter()
            .copied()
            .filter(|&o| (o as usize) >= 4096 && (o as usize) & 7 == 0)
            .collect::<Vec<*mut lean_object>>();
        let snapshot: Vec<*mut lean_object> = refs.iter().map(|&r| lean_st_ref_get(r)).collect();
        for &o in owned {
            lean_inc(o);
        }
        let start = heartbeats();
        let r_port = port::as_side(port::Side::Port, &port);
        let h_port = heartbeats() - start;
        // A ref or thunk both runs' values and states reach is digested once, at the port's
        // turn: other threads change their contents in between (spec 002 FR11).
        crate::crosscheck::begin_pair();
        // A Rust closure in the port's value or states: every closure of the pair by arity
        // (spec 002 FR14).
        use crate::crosscheck::PairClosures;
        crate::crosscheck::pair_closure_mode(PairClosures::Start);
        let mut words_port = serialize_value(r_port);
        let mut states_port = serialize_states(refs, &snapshot);
        if crate::crosscheck::pair_closure_mode(PairClosures::Check) {
            words_port = serialize_value(r_port);
            states_port = serialize_states(refs, &snapshot);
        }
        // Under SLEAN_RUST_CHECK_VERBOSE, the port's final states are kept to locate a difference.
        let verbose = std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some();
        let finals_port: Vec<*mut lean_object> = if verbose {
            refs.iter().map(|&r| lean_st_ref_get(r)).collect()
        } else {
            Vec::new()
        };
        lean_dec(r_port);
        for (&r, &s) in refs.iter().zip(&snapshot) {
            lean_inc(s);
            lean_dec(lean_st_ref_put(r, s));
        }
        // Lean's run starts from the port's heartbeat count, so both see the same budget: a
        // `maxHeartbeats` limit near the end of a command otherwise stops only the second run.
        set_heartbeats(start);
        for &o in owned {
            lean_inc(o);
        }
        let r_lean = port::as_side(port::Side::Lean, lean);
        let h_lean = heartbeats() - start;
        crate::crosscheck::second_of_pair();
        let words_lean = serialize_value(r_lean);
        let states_lean = serialize_states(refs, &snapshot);
        crate::crosscheck::end_pair();
        crate::crosscheck::pair_closure_mode(PairClosures::End);
        // A heartbeat difference is confirmed by one more run of the port from the same state
        // (see `port::warm_heartbeats`: the first use of a shared closed term allocates in
        // whichever implementation runs first); Lean's resulting state is put back after it.
        let heartbeats_agree = h_lean == h_port || {
            let after: Vec<*mut lean_object> = refs.iter().map(|&r| lean_st_ref_get(r)).collect();
            for (&r, &s) in refs.iter().zip(&snapshot) {
                lean_inc(s);
                lean_dec(lean_st_ref_put(r, s));
            }
            set_heartbeats(start);
            let warm = port::as_side(port::Side::Port, || {
                port::warm_heartbeats(owned, || lean_dec(port()))
            });
            for (&r, s) in refs.iter().zip(after) {
                lean_dec(lean_st_ref_put(r, s));
            }
            warm == h_lean
        };
        // Each run consumed a fresh reference; release the caller's.
        for &o in owned {
            lean_dec(o);
        }
        for s in snapshot {
            lean_dec(s);
        }
        let mut details = Vec::new();
        if verbose {
            if !crate::crosscheck::same_result(&words_lean, &words_port) {
                let (a, b) = first_difference(&words_lean, &words_port);
                details.push(("result".to_string(), a, b));
            }
            for (index, (a, b)) in states_lean.iter().zip(&states_port).enumerate() {
                if !crate::crosscheck::same_result(a, b) {
                    let (a, b) = first_difference(a, b);
                    // Where the two final states first differ, as a path of field indices.
                    let lean_final = without_caches(lean_st_ref_get(refs[index]));
                    let path = finals_port.get(index).map(|&p| {
                        lean_inc(p);
                        let p = without_caches(p);
                        let path = digest_diff_path!(lean_final, p, 64);
                        lean_dec(p);
                        path
                    });
                    lean_dec(lean_final);
                    details.push((
                        format!("state {index} (path: {})", path.unwrap_or_default()),
                        a,
                        b,
                    ));
                }
            }
        }
        for p in finals_port {
            lean_dec(p);
        }
        let mut mismatches = Vec::new();
        if !crate::crosscheck::same_result(&words_lean, &words_port) {
            mismatches.push(Mismatch::Result {
                lean: words_lean.len(),
                port: words_port.len(),
            });
        }
        for (index, (a, b)) in states_lean.iter().zip(&states_port).enumerate() {
            if !crate::crosscheck::same_result(a, b) {
                mismatches.push(Mismatch::State {
                    index,
                    lean: a.len(),
                    port: b.len(),
                });
            }
        }
        if !heartbeats_agree {
            mismatches.push(Mismatch::Heartbeats {
                lean: h_lean,
                port: h_port,
            });
        }
        set_heartbeats(start + h_lean);
        Checked {
            result: r_lean,
            mismatches,
            details,
        }
    }
}

static CALLS: AtomicU64 = AtomicU64::new(0);

/// A monadic entry point of a ported module: runs `port` alone, or, when `SLEAN_RUST_CHECK`
/// names `module`, [`compare`]s it with `lean`, logs each mismatch (`SLEAN_RUST_CHECK_LOG`)
/// and returns Lean's result. `port` and `lean` are the plain calls on the caller's references;
/// `owned` lists the arguments they consume (see [`compare`]).
///
/// # Safety
/// As for [`compare`].
pub unsafe fn monadic(
    module: &str,
    function: &str,
    refs: &[*mut lean_object],
    owned: &[*mut lean_object],
    port: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    unsafe { monadic_unless(module, function, refs, owned, port, lean, |_| false) }
}

/// [`monadic`], except that a call is not compared when `skip` holds for Lean's result: one
/// that shows the two runs need not agree, such as an interruption (another thread cancelled
/// the computation, and each run stopped wherever the cancellation found it).
///
/// # Safety
/// As for [`compare`]; `skip` gets Lean's result borrowed.
pub unsafe fn monadic_unless(
    module: &str,
    function: &str,
    refs: &[*mut lean_object],
    owned: &[*mut lean_object],
    port: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
    skip: impl FnOnce(*mut lean_object) -> bool,
) -> *mut lean_object {
    if !port::checked(module) {
        return port();
    }
    match port::plan_for(function) {
        port::Plan::Only(port::Side::Port) => return port(),
        port::Plan::Only(port::Side::Lean) => return lean(),
        port::Plan::Skip => return port::as_side(port::Side::Lean, lean),
        port::Plan::Compare => {}
    }
    let _comparing = port::Comparing::begin();
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let c = unsafe { compare(refs, owned, port, lean) };
    if skip(c.result) {
        return c.result;
    }
    log_mismatches(module, function, call, &c);
    c.result
}

/// Logs a compared call's mismatches. Cold and out of line, so [`monadic_unless`]'s frame, live
/// under every nested call of the port, stays small (spec 023 FR6).
#[cold]
#[inline(never)]
fn log_mismatches(module: &str, function: &str, call: u64, c: &Checked) {
    for (what, a, b) in &c.details {
        port::log_mismatch(
            module,
            function,
            call,
            &format!("{what}: {a}"),
            &format!("{what}: {b}"),
        );
    }
    for m in &c.mismatches {
        let (expected, actual) = match m {
            Mismatch::Result { lean, port } => (
                format!("result: {}", size(*lean)),
                format!("result: {} (differs)", size(*port)),
            ),
            Mismatch::State { index, lean, port } => (
                format!("state {index}: changes {}", size(*lean)),
                format!("state {index}: changes {} (differs)", size(*port)),
            ),
            Mismatch::Heartbeats { .. } if !port::compares_heartbeats(module) => continue,
            Mismatch::Heartbeats { lean, port } => {
                (format!("{lean} heartbeats"), format!("{port} heartbeats"))
            }
        };
        port::log_mismatch(module, function, call, &expected, &actual);
    }
}

/// [`monadic`] for handles with state cells that are restored but not compared (`restored`):
/// grind's goal, grind and sym states, whose address-keyed maps are laid out by the addresses
/// each run allocates (spec 025 FR5). They are put back between the two runs and end as Lean's
/// run left them. A call whose Lean run ends in the interrupt exception is not compared (spec 025
/// FR6). The generated `export!` entries of such handles call this (spec 016 FR5).
///
/// # Safety
/// As for [`compare`]; `restored` are live `ST.Ref`s.
pub unsafe fn monadic_cells(
    module: &str,
    function: &str,
    compared: &[*mut lean_object],
    restored: &[*mut lean_object],
    owned: &[*mut lean_object],
    port: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    if !port::checked(module) {
        return port();
    }
    match port::plan_for(function) {
        port::Plan::Only(port::Side::Port) => return port(),
        port::Plan::Only(port::Side::Lean) => return lean(),
        port::Plan::Skip => return port::as_side(port::Side::Lean, lean),
        port::Plan::Compare => {}
    }
    let _comparing = port::Comparing::begin();
    // SAFETY: `restored` are live references (the caller's contract) or placeholders, which
    // `live_refs` drops. Each restored cell is held by a reference of ours until its final state is
    // stored back: an owned slot's cell would otherwise be freed when `compare` releases the
    // caller's references, before that store. Each snapshot is an owned reference to a state, put
    // back before Lean's run and released at the end; Lean's final states are owned references
    // stored back after the comparison.
    unsafe {
        let restored = &live_refs!(restored);
        for &r in restored {
            lean_inc(r);
        }
        let snapshot: Vec<*mut lean_object> =
            restored.iter().map(|&r| lean_st_ref_get(r)).collect();
        let lean_final = std::cell::RefCell::new(Vec::new());
        let lean = || {
            for (&r, &s) in restored.iter().zip(&snapshot) {
                lean_inc(s);
                lean_dec(lean_st_ref_put(r, s));
            }
            let res = lean();
            *lean_final.borrow_mut() = restored.iter().map(|&r| lean_st_ref_get(r)).collect();
            res
        };
        let res = monadic_unless(
            module,
            function,
            compared,
            owned,
            port,
            lean,
            is_interrupted,
        );
        for (&r, s) in restored.iter().zip(lean_final.into_inner()) {
            lean_dec(lean_st_ref_put(r, s));
        }
        for s in snapshot {
            lean_dec(s);
        }
        for &r in restored {
            lean_dec(r);
        }
        res
    }
}

/// lean.h's `LeanRef`: the tag of an `ST.Ref` object.
const LEAN_REF: u8 = 253;

/// The slot values among `$cells` that are `ST.Ref` objects, as a `Vec`. Compiled callers pass a
/// placeholder for a state slot the callee does not use (`box(0)`, a small unboxed value, or a
/// static object), which is neither snapshotted, compared nor restored. Only an aligned address
/// above the first page can be an object, and only an object's header is read. Expands inside
/// the caller's `unsafe` block: each such value must be a live or static object.
macro_rules! live_refs {
    ($cells:expr) => {
        $cells
            .iter()
            .copied()
            .filter(|&r| {
                (r as usize) >= 4096
                    && (r as usize) & 7 == 0
                    && !lean_is_scalar(r)
                    && lean_ptr_tag(r) == LEAN_REF
            })
            .collect::<Vec<*mut lean_object>>()
    };
}
use live_refs;

unsafe extern "C" {
    static l_Lean_interruptExceptionId: *mut lean_object;
}

/// Whether `r`, a monadic result (borrowed), is the error `Exception.internal
/// interruptExceptionId`: another thread cancelled the computation, and each run stopped wherever
/// the cancellation found it, so the two runs need not agree.
pub fn is_interrupted(r: *mut lean_object) -> bool {
    // SAFETY: `r` is a live monadic result (`EST.Out`, borrowed); constructor fields are read only
    // after their tags and counts are checked, and the global is set by Lean's initializer.
    unsafe {
        if lean_is_scalar(r) || lean_obj_tag(r) != 1 {
            return false;
        }
        let e = lean_ctor_get(r, 0);
        // `Exception.internal` is constructor 1, its `InternalExceptionId` a `Nat`.
        if lean_is_scalar(e) || lean_obj_tag(e) != 1 || lean_ctor_num_objs(e) == 0 {
            return false;
        }
        let i = lean_ctor_get(e, 0);
        lean_is_scalar(i) && std::ptr::eq(i, l_Lean_interruptExceptionId)
    }
}

/// The state fields check mode does not compare (spec 002 FR14): Lean's caches, transparent by
/// design, whose entries depend on what else ran. Each is `(fields of the state, the cache's
/// field, fields of the cache)`, recognized by those shapes: `Core.State.cache` (a `Core.Cache`)
/// and `Meta.State.cache` (a `Meta.Cache`).
pub const CACHE_FIELDS: &[(u32, u32, u32)] = &[(10, 5, 2), (5, 1, 6)];

/// State `s` (owned) with its cache field ([`CACHE_FIELDS`]) replaced by `box(0)`, or `s` itself
/// when it is not a known state.
///
/// # Safety
/// `s` is an owned reference to a live object.
pub unsafe fn without_caches(s: *mut lean_object) -> *mut lean_object {
    // SAFETY: `s` is live; a constructor's fields are read within its field count, and the copy
    // takes a reference to each field it shares before `s` is released.
    unsafe {
        if lean_is_scalar(s) || lean_ptr_tag(s) != 0 {
            return s;
        }
        let n = lean_ctor_num_objs(s);
        let known = CACHE_FIELDS.iter().find(|&&(objs, k, m)| {
            objs == n && {
                let c = lean_ctor_get(s, k);
                !lean_is_scalar(c) && lean_ptr_tag(c) == 0 && lean_ctor_num_objs(c) == m
            }
        });
        let Some(&(_, k, _)) = known else {
            return s;
        };
        let t = lean_alloc_ctor(0, n, 0);
        for i in 0..n {
            let f = if i == k {
                lean_box(0)
            } else {
                lean_ctor_get(s, i)
            };
            if i != k {
                lean_inc(f);
            }
            lean_ctor_set(t, i, f);
        }
        lean_dec(s);
        t
    }
}

unsafe fn serialize_states(
    refs: &[*mut lean_object],
    snapshot: &[*mut lean_object],
) -> Vec<Vec<u64>> {
    unsafe {
        refs.iter()
            .zip(snapshot)
            .map(|(&r, &old)| {
                let new = without_caches(lean_st_ref_get(r));
                lean_inc(old);
                let old = without_caches(old);
                // The tasks a call starts finish at different times in the two runs.
                let mut out = vec![crate::crosscheck::with_opaque_tasks(|| {
                    crate::crosscheck::structural(new, old, &mut FxHashMap::default())
                })];
                // The serialization (sharing included) only when it is compared or logged: it
                // costs the size of what changed, unbounded, while the digest above costs the
                // change (spec 002 FR10).
                if full_serialization() {
                    // Tasks as running here too, so a logged difference is one the digest saw.
                    crate::crosscheck::with_opaque_tasks(|| {
                        let mut ids = FxHashMap::default();
                        serialize_value_diff(new, old, &mut out, &mut ids);
                    });
                }
                lean_dec(new);
                lean_dec(old);
                out
            })
            .collect()
    }
}

/// A canonical serialization of the object graph at `o` (see [`serialize_value_diff`]).
///
/// # Safety
/// `o` is a valid Lean object or boxed scalar.
pub unsafe fn serialize_value(o: *mut lean_object) -> Vec<u64> {
    // Word 0: the structural digest, which is all that is compared unless sharing is
    // (`crate::crosscheck::same_result`).
    unsafe {
        // Tasks digest as running: a value can hold a task each run made (an environment's
        // `checked`, through an error message's context), finished or not by timing (spec 002
        // FR11).
        crate::crosscheck::with_opaque_tasks(|| {
            let mut out = vec![crate::crosscheck::structural(
                o,
                std::ptr::null_mut(),
                &mut FxHashMap::default(),
            )];
            if full_serialization() {
                let mut ids = FxHashMap::default();
                serialize_value_diff(o, std::ptr::null_mut(), &mut out, &mut ids);
            }
            out
        })
    }
}

/// [`crate::crosscheck::serialize_diff`] (nodes written on first visit, back references after,
/// positions identical to `old` written as one marker) with structural closures and thunks.
/// Every node gets an id, whatever its reference count: the counts are not the same in the two
/// runs (the second runs after the first's effects outside the compared states, e.g. on objects
/// they share), and counting the first visit of a node with one reference as "no id" made equal
/// states serialize differently (even with Lean's own function in both runs).
///
/// # Safety
/// `new` and `old` are valid Lean objects or boxed scalars (`old` may be null).
pub unsafe fn serialize_value_diff(
    new: *mut lean_object,
    old: *mut lean_object,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
) {
    if new == old {
        out.push(u64::MAX);
        return;
    }
    if lean_is_scalar(new) {
        out.extend([0, new as u64]);
        return;
    }
    unsafe {
        if let Some(id) = ids.get(&(new as usize)) {
            out.extend([1, *id]);
            return;
        }
        let id = ids.len() as u64;
        ids.insert(new as usize, id);
        let tag = lean_ptr_tag(new);
        out.push(2 + tag as u64);
        let same_kind = !old.is_null() && !lean_is_scalar(old) && lean_ptr_tag(old) == tag;
        let child =
            |i: u32, n_old: u32, get: &dyn Fn(*mut lean_object, u32) -> *mut lean_object| {
                if same_kind && i < n_old {
                    get(old, i)
                } else {
                    std::ptr::null_mut()
                }
            };
        if tag <= LeanMaxCtorTag {
            let n = lean_ctor_num_objs(new);
            write_ctor_scalars(new, n, out);
            let n_old = if same_kind {
                lean_ctor_num_objs(old)
            } else {
                0
            };
            for i in 0..n {
                let o = child(i, n_old, &|x, i| lean_ctor_get(x, i));
                serialize_value_diff(lean_ctor_get(new, i), o, out, ids);
            }
        } else if tag == LeanArray {
            let n = lean_array_size(new);
            out.push(n as u64);
            let n_old = if same_kind { lean_array_size(old) } else { 0 };
            for i in 0..n {
                let o = if i < n_old {
                    lean_array_get_core(old, i)
                } else {
                    std::ptr::null_mut()
                };
                serialize_value_diff(lean_array_get_core(new, i), o, out, ids);
            }
        } else if tag == LeanString {
            let bytes = std::slice::from_raw_parts(lean_string_cstr(new), lean_string_size(new));
            out.push(bytes.len() as u64);
            out.extend(bytes.iter().map(|&b| b as u64));
        } else if tag == LeanClosure {
            // The same function with the same captured values.
            let n = lean_closure_num_fixed(new);
            out.extend([
                lean_closure_fun(new) as u64,
                lean_closure_arity(new) as u64,
                n as u64,
            ]);
            let n_old = if same_kind {
                lean_closure_num_fixed(old)
            } else {
                0
            };
            for i in 0..n {
                let o = child(i, n_old, &|x, i| lean_closure_get(x, i));
                serialize_value_diff(lean_closure_get(new, i), o, out, ids);
            }
        } else if tag == LeanThunk {
            // A forced thunk by its value, otherwise by its closure.
            let t = new as *mut lean_thunk_object;
            let v = (*t).m_value.load(std::sync::atomic::Ordering::Acquire);
            if !v.is_null() {
                out.push(0);
                serialize_value_diff(v, std::ptr::null_mut(), out, ids);
            } else {
                out.push(1);
                let c = (*t).m_closure.load(std::sync::atomic::Ordering::Acquire);
                serialize_value_diff(c, std::ptr::null_mut(), out, ids);
            }
        } else {
            // Numbers, tasks, references, external objects: by address (they come from the
            // inputs, or are compared by the callers that know them).
            out.push(new as u64);
        }
    }
}

unsafe fn write_ctor_scalars(o: *mut lean_object, n: u32, out: &mut Vec<u64>) {
    unsafe {
        let size = lean_object_byte_size(o);
        let fields = size_of::<lean_object>() + n as usize * size_of::<*mut lean_object>();
        // Object sizes are multiples of 8, and Lean zeroes the padding of the last word.
        let words = std::slice::from_raw_parts(
            (o as *const u8).add(fields) as *const u64,
            (size - fields) / 8,
        );
        out.extend([n as u64, words.len() as u64]);
        out.extend_from_slice(words);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe extern "C" {
        fn lean_st_mk_ref(v: *mut lean_object) -> *mut lean_object;
    }

    /// Defined by Lean's `Init`, which unit tests do not link; slean-rt's references to it are
    /// never reached here.
    #[unsafe(no_mangle)]
    extern "C-unwind" fn lean_io_eprintln(_: *mut lean_object) -> *mut lean_object {
        panic!("lean_io_eprintln is defined by Lean's Init, not linked into unit tests")
    }

    /// A state `{ n : Nat, log : List Nat }` (a 2-field constructor; in the callers' unsafe
    /// blocks).
    macro_rules! state {
        ($n:expr, $log:expr) => {{
            let s = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(s, 0, lean_box($n));
            lean_ctor_set(s, 1, $log);
            s
        }};
    }

    /// `x :: l` (in the callers' unsafe blocks).
    macro_rules! cons {
        ($x:expr, $l:expr) => {{
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, lean_box($x));
            lean_ctor_set(c, 1, $l);
            c
        }};
    }

    /// `EStateM.Result.ok v` without its state (in the callers' unsafe blocks).
    macro_rules! ok {
        ($v:expr) => {{
            let r = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(r, 0, $v);
            r
        }};
    }

    /// `modify fun s => { n := s.n + k, log := s.n :: s.log }; return s.n`, allocating `extra`
    /// more objects.
    unsafe fn step(r: *mut lean_object, k: usize, extra: usize) -> *mut lean_object {
        unsafe {
            let s = lean_st_ref_get(r);
            let n = lean_unbox(lean_ctor_get(s, 0));
            let log = lean_ctor_get(s, 1);
            lean_inc(log);
            lean_dec(s);
            let s2 = state!(n + k, cons!(n, log));
            lean_dec(lean_st_ref_put(r, s2));
            for _ in 0..extra {
                lean_dec(ok!(lean_box(0)));
            }
            ok!(lean_box(n))
        }
    }

    /// spec 002 FR11: a ref both runs' states reach is digested once per pair, at the port's
    /// turn: contents another thread changes in between (here, the second run) do not differ.
    #[test]
    fn refs_in_states_are_digested_once_per_pair() {
        unsafe {
            let shared = lean_st_mk_ref(lean_box(1));
            let r = lean_st_mk_ref(lean_box(0));
            let set = |touch: bool| {
                if touch {
                    lean_dec(lean_st_ref_put(shared, lean_box(2)));
                }
                lean_inc(shared);
                let s = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(s, 0, shared);
                lean_dec(lean_st_ref_put(r, s));
                ok!(lean_box(0))
            };
            let c = compare(&[r], &[], || set(false), || set(true));
            assert!(
                c.mismatches.is_empty(),
                "the ref is digested at the port's turn"
            );
            lean_dec(r);
            lean_dec(shared);
        }
    }

    /// spec 002 FR14: runs whose states differ only in a known cache field (a `Meta.State`'s
    /// `cache`) agree; a difference elsewhere in the state is still a mismatch. spec 002 FR11: a
    /// difference no field's digest shows with tasks as running is located where it lies: the
    /// scalar area only when those bytes differ, else the field holding a finished task whose
    /// value differs.
    #[test]
    fn caches_are_not_compared() {
        unsafe {
            let meta_state = |cache: usize, other: usize| {
                let c = lean_alloc_ctor(0, 6, 0);
                for i in 0..6 {
                    lean_ctor_set(c, i, lean_box(cache));
                }
                let s = lean_alloc_ctor(0, 5, 0);
                lean_ctor_set(s, 0, lean_box(other));
                lean_ctor_set(s, 1, c);
                for i in 2..5 {
                    lean_ctor_set(s, i, lean_box(0));
                }
                s
            };
            let r = lean_st_mk_ref(meta_state(0, 0));
            let set = |cache: usize, other: usize| {
                lean_dec(lean_st_ref_put(r, meta_state(cache, other)));
                ok!(lean_box(0))
            };
            let c = compare(&[r], &[], || set(1, 7), || set(2, 7));
            assert!(c.mismatches.is_empty(), "only the cache differs");
            let c = compare(&[r], &[], || set(1, 7), || set(1, 8));
            assert!(!c.mismatches.is_empty(), "another field differs");
            lean_dec(r);
            // Where a difference lies when every field's opaque digest agrees.
            let with_scalar = |x: u8| {
                let o = lean_alloc_ctor(0, 1, 1);
                lean_ctor_set(o, 0, lean_box(5));
                lean_ctor_set_uint8(o, size_of::<*mut lean_object>() as u32, x);
                o
            };
            let (a, b) = (with_scalar(0), with_scalar(1));
            let p = digest_diff_path!(a, b, 8);
            assert!(p.starts_with("scalars "), "{p}");
            let with_task = |v: usize| {
                let o = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(o, 0, slean_rt::task::lean_task_pure(lean_box(v)));
                o
            };
            let (c, d) = (with_task(1), with_task(2));
            let q = digest_diff_path!(c, d, 8);
            // ... and located inside the task's value.
            assert!(
                q.starts_with("0 (a task's value; opaque digests equal).task.(box(1) vs box(2))"),
                "{q}"
            );
            for o in [a, b, c, d] {
                lean_dec(o);
            }
        }
    }

    /// One compared call on a fresh state ref (the objects are the test's own, so it is safe to
    /// call).
    fn run(port_k: usize, port_extra: usize) -> (usize, Vec<Mismatch>) {
        unsafe {
            let r = lean_st_mk_ref(state!(5, lean_box(0)));
            let c = compare(&[r], &[], || step(r, port_k, port_extra), || step(r, 1, 0));
            let v = lean_unbox(lean_ctor_get(c.result, 0));
            lean_dec(c.result);
            // Lean's state is the one kept.
            let s = lean_st_ref_get(r);
            assert_eq!(lean_unbox(lean_ctor_get(s, 0)), 5 + 1);
            lean_dec(s);
            lean_dec(r);
            (v, c.mismatches)
        }
    }

    #[test]
    fn identical_runs_match() {
        let (v, m) = run(1, 0);
        assert_eq!(v, 5);
        assert_eq!(m, vec![]);
    }

    #[test]
    fn a_different_state_is_reported() {
        let (_, m) = run(2, 0);
        assert!(
            matches!(m.as_slice(), [Mismatch::State { index: 0, .. }]),
            "{m:?}"
        );
    }

    #[test]
    fn extra_allocations_are_reported() {
        let h = heartbeats();
        let (_, m) = run(1, 3);
        // Each step allocates a state, a list cell and the result, plus the port's 3 extra.
        assert_eq!(m, vec![Mismatch::Heartbeats { lean: 3, port: 6 }]);
        // The count continues from Lean's run alone: the ref and the initial state, then Lean's
        // 3.
        assert_eq!(heartbeats() - h, 2 + 3);
    }

    #[test]
    fn owned_arguments_get_one_reference_per_run() {
        unsafe {
            let r = lean_st_mk_ref(state!(0, lean_box(0)));
            let arg = cons!(7, lean_box(0));
            // Our own reference, to observe the count afterwards; the caller's is the other.
            lean_inc(arg);
            let seen = std::cell::RefCell::new(Vec::new());
            let consume = |x: *mut lean_object| {
                seen.borrow_mut().push(lean_internal_get_rc(x));
                lean_dec(x);
                ok!(lean_box(0))
            };
            let c = compare(&[r], &[arg], || consume(arg), || consume(arg));
            assert_eq!(c.mismatches, vec![]);
            // Both runs saw ours, the caller's and their own fresh reference.
            assert_eq!(*seen.borrow(), vec![3, 3]);
            // Both fresh references were consumed and the caller's released.
            assert_eq!(lean_internal_get_rc(arg), 1);
            lean_dec(arg);
            lean_dec(c.result);
            lean_dec(r);
        }
    }

    #[test]
    fn closures_compare_by_function_and_captures() {
        unsafe extern "C" fn f(_: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
            lean_box(0)
        }
        unsafe {
            let mk = |x: usize| {
                let c = lean_alloc_closure(f as *mut std::ffi::c_void, 2, 1);
                lean_closure_set(c, 0, lean_box(x));
                c
            };
            let (a, b, c) = (mk(1), mk(1), mk(2));
            assert_eq!(serialize_value(a), serialize_value(b));
            assert_ne!(serialize_value(a), serialize_value(c));
            lean_dec(a);
            lean_dec(b);
            lean_dec(c);
        }
    }
}

/// The words of `a` and `b` around their first difference, in hexadecimal.
fn first_difference(a: &[u64], b: &[u64]) -> (String, String) {
    let i = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let all = std::env::var("SLEAN_RUST_CHECK_VERBOSE").is_ok_and(|v| v == "all");
    let start = if all { 0 } else { i.saturating_sub(8) };
    let show = |w: &[u64]| {
        let end = if all { w.len() } else { (i + 24).min(w.len()) };
        let words: Vec<String> = w[start.min(end)..end]
            .iter()
            .map(|x| format!("{x:x}"))
            .collect();
        format!(
            "from word {start} (first difference at {i}): {}",
            words.join(" ")
        )
    };
    (show(a), show(b))
}

/// Whether checks serialize values in full: when sharing is compared
/// (`SLEAN_RUST_CHECK_SHARING`) or differences are logged word by word
/// (`SLEAN_RUST_CHECK_VERBOSE`). Otherwise a value is its structural digest alone.
fn full_serialization() -> bool {
    crate::crosscheck::compares_sharing() || std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some()
}

/// How a compared value's size reads in a mismatch line: its serialization's length, or
/// "by digest" when only the digest was computed.
fn size(words: usize) -> String {
    if words <= 1 {
        "by digest".to_string()
    } else {
        format!("{words} words")
    }
}

/// Where `a` and `b` (live objects) first differ by their value digests (finished tasks by their
/// values), as path steps: at each pair of objects of one kind, the first child whose digest
/// differs (constructor fields, array elements, a finished task's value, a closure's fixed
/// arguments, a ref's or forced thunk's value), ending at the first pair with no differing child:
/// for closures the steps name both functions (addresses), arities and fixed counts.
///
/// # Safety
/// `a` and `b` are valid Lean objects or boxed scalars.
pub unsafe fn value_diff_path(
    a: *mut lean_object,
    b: *mut lean_object,
    depth: usize,
) -> Vec<String> {
    let dv = |o: *mut lean_object| {
        crate::crosscheck::with_value_tasks(|| {
            // SAFETY: `o` is a child of a live object.
            unsafe {
                crate::crosscheck::structural(o, std::ptr::null_mut(), &mut FxHashMap::default())
            }
        })
    };
    let (mut a, mut b) = (a, b);
    let mut path = Vec::new();
    // SAFETY: `a` and `b` are live objects; children are read within their counts.
    unsafe {
        for _ in 0..depth {
            if a == b {
                path.push("(same object)".to_string());
                break;
            }
            if lean_is_scalar(a) || lean_is_scalar(b) || lean_ptr_tag(a) != lean_ptr_tag(b) {
                let kind = |o: *mut lean_object| {
                    if lean_is_scalar(o) {
                        format!("box({})", lean_unbox(o))
                    } else {
                        format!("kind {}", lean_ptr_tag(o))
                    }
                };
                path.push(format!("({} vs {})", kind(a), kind(b)));
                break;
            }
            let tag = lean_ptr_tag(a);
            let mut children: Vec<(String, *mut lean_object, *mut lean_object)> = Vec::new();
            if tag as u32 <= LeanMaxCtorTag as u32 {
                let (na, nb) = (lean_ctor_num_objs(a), lean_ctor_num_objs(b));
                if na != nb {
                    path.push(format!("(fields {na} vs {nb})"));
                    break;
                }
                for i in 0..na {
                    children.push((i.to_string(), lean_ctor_get(a, i), lean_ctor_get(b, i)));
                }
            } else if tag == LeanArray as u8 {
                let (na, nb) = (lean_array_size(a), lean_array_size(b));
                if na != nb {
                    path.push(format!("(size {na} vs {nb})"));
                    break;
                }
                for i in 0..na {
                    children.push((
                        format!("[{i}]"),
                        lean_array_get_core(a, i),
                        lean_array_get_core(b, i),
                    ));
                }
            } else if tag == LeanTask as u8 {
                match (
                    crate::crosscheck::finished_task_value(a),
                    crate::crosscheck::finished_task_value(b),
                ) {
                    (Some(va), Some(vb)) => children.push(("task".to_string(), va, vb)),
                    (va, vb) => {
                        path.push(format!(
                            "(task finished {} vs {})",
                            va.is_some(),
                            vb.is_some()
                        ));
                        break;
                    }
                }
            } else if tag == LeanClosure as u8 {
                let (ca, cb) = (a as *mut lean_closure_object, b as *mut lean_closure_object);
                let (fa, fb) = ((*ca).m_num_fixed as usize, (*cb).m_num_fixed as usize);
                path.push(format!(
                    "closure(fun {:x} vs {:x}, arity {} vs {}, fixed {fa} vs {fb})",
                    (*ca).m_fun as usize,
                    (*cb).m_fun as usize,
                    (*ca).m_arity,
                    (*cb).m_arity,
                ));
                if fa != fb {
                    break;
                }
                for i in 0..fa {
                    children.push((
                        format!("fixed {i}"),
                        *(*ca).m_objs.as_ptr().add(i),
                        *(*cb).m_objs.as_ptr().add(i),
                    ));
                }
            } else if tag == LeanRef as u8 {
                let (ra, rb) = (a as *mut lean_ref_object, b as *mut lean_ref_object);
                children.push(("ref".to_string(), (*ra).m_value, (*rb).m_value));
            } else if tag == LeanThunk as u8 {
                let v = |o: *mut lean_object| {
                    (*(o as *mut lean_thunk_object))
                        .m_value
                        .load(Ordering::Acquire)
                };
                let (va, vb) = (v(a), v(b));
                if va.is_null() || vb.is_null() {
                    path.push(format!(
                        "(thunk forced {} vs {})",
                        !va.is_null(),
                        !vb.is_null()
                    ));
                    break;
                }
                children.push(("thunk".to_string(), va, vb));
            } else {
                path.push(format!("(kind {tag}, by address)"));
                break;
            }
            match children.into_iter().find(|(_, x, y)| dv(*x) != dv(*y)) {
                Some((step, x, y)) => {
                    path.push(step);
                    a = x;
                    b = y;
                }
                None => {
                    path.push("(no child differs: scalars)".to_string());
                    break;
                }
            }
        }
    }
    path
}
