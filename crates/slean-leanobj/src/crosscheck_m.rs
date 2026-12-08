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
//! 4. compare results, states and heartbeat deltas. Lean's result, states and heartbeats are
//!    kept, so checking never changes the output.
//!
//! The snapshot holds a reference to each state during both runs, so both see the same sharing
//! (an update in place in a normal run becomes a copy in both). Side effects outside the refs
//! (other `IO.Ref`s, files, tasks) happen twice and are not compared.
//!
//! [`monadic`] is the entry point ports call: it compares only when `SLEAN_RUST_CHECK` names the
//! module, and logs mismatches like `port::object`.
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

/// Runs `port` and then `lean` (Lean's original) from the same states (the values of `refs`) and
/// compares them; see the module documentation. `owned` are the arguments the function consumes:
/// each run gets a fresh reference to them just before it starts (so both see the same counts),
/// and the caller's references are released after both, as in `port::object`.
///
/// # Safety
/// `refs` are live `ST.Ref` objects the two calls use as their states, not used by other threads
/// meanwhile; `owned` are live objects; the closures return owned `EStateM` results.
pub unsafe fn compare(
    refs: &[*mut lean_object],
    owned: &[*mut lean_object],
    port: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> Checked {
    unsafe {
        let snapshot: Vec<*mut lean_object> = refs.iter().map(|&r| lean_st_ref_get(r)).collect();
        for &o in owned {
            lean_inc(o);
        }
        let start = heartbeats();
        let r_port = port();
        let h_port = heartbeats() - start;
        let words_port = serialize_value(r_port);
        let states_port = serialize_states(refs, &snapshot);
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
        let r_lean = lean();
        let h_lean = heartbeats() - start;
        let words_lean = serialize_value(r_lean);
        let states_lean = serialize_states(refs, &snapshot);
        // A heartbeat difference is confirmed by one more run of the port from the same state
        // (see `port::warm_heartbeats`: the first use of a shared closed term allocates in
        // whichever implementation runs first); Lean's resulting state is put back after it.
        let heartbeats_agree = h_lean == h_port || !heartbeats_compared() || {
            let after: Vec<*mut lean_object> = refs.iter().map(|&r| lean_st_ref_get(r)).collect();
            for (&r, &s) in refs.iter().zip(&snapshot) {
                lean_inc(s);
                lean_dec(lean_st_ref_put(r, s));
            }
            set_heartbeats(start);
            let warm = port::warm_heartbeats(owned, || lean_dec(port()));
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
        if std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some() {
            if words_lean != words_port {
                let (a, b) = first_difference(&words_lean, &words_port);
                details.push(("result".to_string(), a, b));
            }
            for (index, (a, b)) in states_lean.iter().zip(&states_port).enumerate() {
                if a != b {
                    let (a, b) = first_difference(a, b);
                    details.push((format!("state {index}"), a, b));
                }
            }
        }
        let mut mismatches = Vec::new();
        if words_lean != words_port {
            mismatches.push(Mismatch::Result {
                lean: words_lean.len(),
                port: words_port.len(),
            });
        }
        for (index, (a, b)) in states_lean.iter().zip(&states_port).enumerate() {
            if a != b {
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
    if !port::checked(module) {
        return port();
    }
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let c = unsafe { compare(refs, owned, port, lean) };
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
                format!("result: {lean} words"),
                format!("result: {port} words (differs)"),
            ),
            Mismatch::State { index, lean, port } => (
                format!("state {index}: {lean} words of changes"),
                format!("state {index}: {port} words of changes (differs)"),
            ),
            Mismatch::Heartbeats { .. }
                if !port::compares_heartbeats(module) || !heartbeats_compared() =>
            {
                continue;
            }
            Mismatch::Heartbeats { lean, port } => {
                (format!("{lean} heartbeats"), format!("{port} heartbeats"))
            }
        };
        port::log_mismatch(module, function, call, &expected, &actual);
    }
    c.result
}

unsafe fn serialize_states(
    refs: &[*mut lean_object],
    snapshot: &[*mut lean_object],
) -> Vec<Vec<u64>> {
    unsafe {
        refs.iter()
            .zip(snapshot)
            .map(|(&r, &old)| {
                let new = lean_st_ref_get(r);
                let mut out = Vec::new();
                let mut ids = FxHashMap::default();
                serialize_value_diff(new, old, &mut out, &mut ids);
                lean_dec(new);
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
    let mut out = Vec::new();
    let mut ids = FxHashMap::default();
    unsafe { serialize_value_diff(o, std::ptr::null_mut(), &mut out, &mut ids) };
    out
}

/// Memoized digests of the nodes already walked, by (node, `old` counterpart) address.
pub type Digests = FxHashMap<(usize, usize), u64>;

/// The serialization of `new` relative to `old`, compared structurally (the project's bar:
/// results, not sharing): a position identical to `old`'s is one marker; any other node is its
/// kind, scalars and its children's digests, a digest being the hash of that same serialization
/// (memoized), so structurally equal values give the same words whatever is shared and whatever
/// the reference counts. Closures by function and captured values, forced thunks by value.
///
/// # Safety
/// `new` and `old` are valid Lean objects or boxed scalars (`old` may be null).
pub unsafe fn serialize_value_diff(
    new: *mut lean_object,
    old: *mut lean_object,
    out: &mut Vec<u64>,
    digests: &mut Digests,
) {
    if new == old {
        out.push(u64::MAX);
        return;
    }
    if lean_is_scalar(new) {
        out.extend([0, new as u64]);
        return;
    }
    unsafe { node_words(new, old, out, digests) }
}

/// The digest of `new` relative to `old` (see [`serialize_value_diff`]).
unsafe fn digest(new: *mut lean_object, old: *mut lean_object, digests: &mut Digests) -> u64 {
    if new == old {
        return u64::MAX;
    }
    if lean_is_scalar(new) {
        return (new as u64).rotate_left(1) ^ 0x9e37_79b9_7f4a_7c15;
    }
    let key = (new as usize, old as usize);
    if let Some(&h) = digests.get(&key) {
        return h;
    }
    let mut words = Vec::new();
    unsafe { node_words(new, old, &mut words, digests) };
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for w in words {
        h = (h ^ w).wrapping_mul(0x0100_0000_01b3);
    }
    digests.insert(key, h);
    h
}

/// One node (not a scalar): its kind, scalars, and its children's digests.
unsafe fn node_words(
    new: *mut lean_object,
    old: *mut lean_object,
    out: &mut Vec<u64>,
    digests: &mut Digests,
) {
    unsafe {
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
                out.push(digest(lean_ctor_get(new, i), o, digests));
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
                out.push(digest(lean_array_get_core(new, i), o, digests));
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
                out.push(digest(lean_closure_get(new, i), o, digests));
            }
        } else if tag == LeanThunk {
            // A forced thunk by its value, otherwise by its closure.
            let t = new as *mut lean_thunk_object;
            let v = (*t).m_value.load(std::sync::atomic::Ordering::Acquire);
            if !v.is_null() {
                out.push(0);
                out.push(digest(v, std::ptr::null_mut(), digests));
            } else {
                out.push(1);
                let c = (*t).m_closure.load(std::sync::atomic::Ordering::Acquire);
                out.push(digest(c, std::ptr::null_mut(), digests));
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

    /// A state `{ n : Nat, log : List Nat }` (a 2-field constructor).
    unsafe fn state(n: usize, log: *mut lean_object) -> *mut lean_object {
        unsafe {
            let s = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(s, 0, lean_box(n));
            lean_ctor_set(s, 1, log);
            s
        }
    }

    unsafe fn cons(x: usize, l: *mut lean_object) -> *mut lean_object {
        unsafe {
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, lean_box(x));
            lean_ctor_set(c, 1, l);
            c
        }
    }

    unsafe fn ok(v: *mut lean_object) -> *mut lean_object {
        unsafe {
            let r = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(r, 0, v);
            r
        }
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
            let s2 = state(n + k, cons(n, log));
            lean_dec(lean_st_ref_put(r, s2));
            for _ in 0..extra {
                lean_dec(ok(lean_box(0)));
            }
            ok(lean_box(n))
        }
    }

    unsafe fn run(port_k: usize, port_extra: usize) -> (usize, Vec<Mismatch>) {
        unsafe {
            let r = lean_st_mk_ref(state(5, lean_box(0)));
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
        let (v, m) = unsafe { run(1, 0) };
        assert_eq!(v, 5);
        assert_eq!(m, vec![]);
    }

    #[test]
    fn a_different_state_is_reported() {
        let (_, m) = unsafe { run(2, 0) };
        assert!(
            matches!(m.as_slice(), [Mismatch::State { index: 0, .. }]),
            "{m:?}"
        );
    }

    #[test]
    fn extra_allocations_are_not_a_mismatch() {
        // Heartbeats are compared only under `SLEAN_RUST_CHECK_HEARTBEATS`.
        let h = heartbeats();
        let (_, m) = unsafe { run(1, 3) };
        assert_eq!(m, vec![]);
        // The count continues from Lean's run alone: the ref and the initial state, then Lean's
        // 3.
        assert_eq!(heartbeats() - h, 2 + 3);
    }

    #[test]
    fn sharing_is_not_compared() {
        unsafe {
            let leaf = || {
                let c = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(c, 0, lean_box(7));
                c
            };
            let pair = |a, b| {
                let c = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(c, 0, a);
                lean_ctor_set(c, 1, b);
                c
            };
            let x = leaf();
            lean_inc(x);
            let shared = pair(x, x);
            let unshared = pair(leaf(), leaf());
            let other = pair(leaf(), lean_box(7));
            assert_eq!(serialize_value(shared), serialize_value(unshared));
            assert_ne!(serialize_value(shared), serialize_value(other));
            for o in [shared, unshared, other] {
                lean_dec(o);
            }
        }
    }

    #[test]
    fn owned_arguments_get_one_reference_per_run() {
        unsafe {
            let r = lean_st_mk_ref(state(0, lean_box(0)));
            let arg = cons(7, lean_box(0));
            // Our own reference, to observe the count afterwards; the caller's is the other.
            lean_inc(arg);
            let seen = std::cell::RefCell::new(Vec::new());
            let consume = |x: *mut lean_object| {
                seen.borrow_mut().push(lean_internal_get_rc(x));
                lean_dec(x);
                ok(lean_box(0))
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

/// Whether heartbeats are compared: only with `SLEAN_RUST_CHECK_HEARTBEATS=1` (the project's bar
/// is results; heartbeats are approximately Lean's).
fn heartbeats_compared() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_RUST_CHECK_HEARTBEATS").is_some())
}
