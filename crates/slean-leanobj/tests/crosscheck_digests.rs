//! Check mode's structural digests ([`slean_leanobj::crosscheck`]): what they cost (spec 002
//! FR10) and what they tell apart (spec 002 FR11, FR14; spec 004 FR2). The objects are built
//! through the runtime's C ABI here, so the library itself holds no `unsafe` for them (spec 003
//! DEC-4).

use lean_obj::Obj;
use slean_leanobj::crosscheck::{
    CACHED_MIN_NODES, PairClosures, SMALL_SHARED_NODES, digest_visits, pair_closure_mode,
    serialize, structural, with_opaque_tasks,
};
use slean_leanobj::fx::FxHashMap;
use slean_rt::lean::*;

/// Defined by Lean's `Init`, which these tests do not link; slean-rt's references to it are never
/// reached here.
#[unsafe(no_mangle)]
extern "C-unwind" fn lean_io_eprintln(_: *mut lean_object) -> *mut lean_object {
    panic!("lean_io_eprintln is defined by Lean's Init, not linked into these tests")
}

/// Defined by Lean's compiled code; never read by these tests.
#[unsafe(no_mangle)]
static mut l_Lean_interruptExceptionId: *mut lean_object = std::ptr::null_mut();

/// An owned handle on the object `p` (whose reference it takes).
fn own(p: *mut lean_object) -> Obj {
    // SAFETY: every caller passes a fresh reference to a valid object or boxed scalar.
    unsafe { lean_obj::ffi::from_raw(p) }
}

/// A constructor with `fields` (references it takes).
fn ctor(tag: u32, fields: &[*mut lean_object]) -> *mut lean_object {
    // SAFETY: a fresh constructor whose fields are each set once, to references it takes.
    unsafe {
        let c = lean_alloc_ctor(tag, fields.len() as u32, 0);
        for (i, f) in fields.iter().enumerate() {
            lean_ctor_set(c, i as u32, *f);
        }
        c
    }
}

/// A new reference to `o`.
fn inc(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: `o` is a live object of the caller's.
    unsafe { lean_inc(o) };
    o
}

/// Field `i` of constructor `o` (borrowed).
fn field(o: *mut lean_object, i: u32) -> *mut lean_object {
    // SAFETY: `o` is a live constructor with more than `i` object fields.
    unsafe { lean_ctor_get(o, i) }
}

/// A binary tree of constructors of depth `d` with leaves `box(leaf)`: 2^(d+1) - 1 nodes.
fn tree(d: u32, leaf: usize) -> *mut lean_object {
    if d == 0 {
        return ctor(1, &[lean_box(leaf)]);
    }
    ctor(0, &[tree(d - 1, leaf), tree(d - 1, leaf)])
}

/// `t` with its leftmost leaf replaced: new nodes on the path, the rest shared with `t`.
fn replace_leftmost(t: *mut lean_object, d: u32) -> *mut lean_object {
    if d == 0 {
        return ctor(1, &[lean_box(9)]);
    }
    let r = inc(field(t, 1));
    ctor(0, &[replace_leftmost(field(t, 0), d - 1), r])
}

/// `t` with its leftmost leaf replaced by `leaf` (owned).
fn with_leftmost(t: *mut lean_object, d: u32, leaf: *mut lean_object) -> *mut lean_object {
    if d == 0 {
        return leaf;
    }
    let r = inc(field(t, 1));
    ctor(0, &[with_leftmost(field(t, 0), d - 1, leaf), r])
}

/// The content digest of `o` (borrowed).
fn d(o: &Obj) -> u64 {
    structural(o, None, &mut FxHashMap::default())
}

/// spec 002 FR10: checks cost the change. A content digest of persistent data walks it once
/// per process (and equals the digest of equal heap data); a state's digest against the
/// version the call started from visits only the changed path.
#[test]
fn digests_cost_the_change() {
    let fresh = || FxHashMap::default();
    let p = tree(12, 5);
    // SAFETY: `p` is a live object tree, never freed afterwards.
    unsafe { lean_mark_persistent(p) };
    let p = own(p);
    let v0 = digest_visits();
    let d1 = structural(&p, None, &mut fresh());
    let v1 = digest_visits();
    let d2 = structural(&p, None, &mut fresh());
    let v2 = digest_visits();
    assert_eq!(d1, d2);
    assert!(
        v1 - v0 >= 8191,
        "the first walk visits every node ({})",
        v1 - v0
    );
    assert_eq!(v2 - v1, 1, "the second is one lookup");
    let h_raw = tree(12, 5);
    let new = own(replace_leftmost(h_raw, 12));
    let h = own(h_raw);
    assert_eq!(
        structural(&h, None, &mut fresh()),
        d1,
        "persistence does not change the digest"
    );
    let v3 = digest_visits();
    let changed = structural(&new, Some(&h), &mut fresh());
    let v4 = digest_visits();
    assert!(
        v4 - v3 <= 13 * (SMALL_SHARED_NODES as u64 + 2) + 2,
        "the changed path only, and a bounded look at each shared sibling ({} nodes)",
        v4 - v3
    );
    assert_ne!(changed, structural(&h, Some(&h), &mut fresh()));
    // A small object digests by content even where it is the old version's own: a fresh, equal
    // `#[]` digests as the reused one (sharing never changes a digest).
    // SAFETY: fresh empty arrays.
    let (empty, empty2) = unsafe { (lean_mk_empty_array(), lean_mk_empty_array()) };
    let hp = lean_obj::ffi::into_raw(h.clone());
    let old2 = own(ctor(0, &[inc(empty), inc(hp)]));
    let reused = own(ctor(0, &[empty, inc(hp)]));
    let fresh_empty = own(ctor(0, &[empty2, hp]));
    assert_eq!(
        structural(&reused, Some(&old2), &mut fresh()),
        structural(&fresh_empty, Some(&old2), &mut fresh())
    );
    drop((old2, reused, fresh_empty, new, h));
    // Persistent data reaching a thunk, task or ref is walked at every digest (its contents can
    // change), while the pure subgraphs beside it stay cached: the second digest visits the path
    // to the task and its siblings (the small ones in full), not the tree.
    let t = tree(12, 6);
    // SAFETY: a finished task holding a boxed scalar.
    let task = unsafe { lean_task_pure(lean_box(7)) };
    let p = with_leftmost(t, 12, task);
    drop(own(t));
    // SAFETY: `p` is a live object tree, never freed afterwards.
    unsafe { lean_mark_persistent(p) };
    let p = own(p);
    let v0 = digest_visits();
    let d1 = structural(&p, None, &mut fresh());
    let v1 = digest_visits();
    let d2 = structural(&p, None, &mut fresh());
    let v2 = digest_visits();
    assert_eq!(d1, d2);
    assert!(
        v1 - v0 >= 8191,
        "the first walk visits every node ({})",
        v1 - v0
    );
    assert!(v2 - v1 > 1, "the path to the task is walked again");
    assert!(
        v2 - v1 < 2 * CACHED_MIN_NODES + 2 * 13,
        "only that path, its cached siblings and the small ones in full ({} nodes)",
        v2 - v1
    );
    // Heap data is cached too, while we hold it: a second content digest of the same tree is
    // one lookup, and the tree is no longer exclusive (Lean code copies it rather than updating
    // it in place).
    let heap = own(tree(9, 1));
    let v5 = digest_visits();
    let d1 = structural(&heap, None, &mut fresh());
    let v6 = digest_visits();
    let d2 = structural(&heap, None, &mut fresh());
    let v7 = digest_visits();
    assert_eq!(d1, d2);
    assert!(v6 - v5 >= 1023, "the first digest walks the tree");
    assert!(v7 - v6 <= 2, "the second is a lookup ({} nodes)", v7 - v6);
    assert!(!heap.is_exclusive());
}

/// What `extern "C"` closures in these tests call: never called.
unsafe extern "C" fn never(_: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
    unreachable!()
}

/// A compiled-style closure of arity 2 with fixed argument `x` (a reference it takes), inside a
/// constructor.
fn lam_of(x: *mut lean_object) -> Obj {
    // SAFETY: a fresh closure over a C function of arity 2, its one fixed argument set once.
    let c = unsafe {
        let c = lean_alloc_closure(never as *mut core::ffi::c_void, 2, 1);
        lean_closure_set(c, 0, x);
        c
    };
    own(ctor(0, &[c]))
}

#[test]
fn sharing_does_not_change_the_digest() {
    let a = ctor(1, &[lean_box(5)]);
    let shared = own(ctor(0, &[inc(a), inc(a)]));
    let unshared = own(ctor(0, &[ctor(1, &[lean_box(5)]), ctor(1, &[lean_box(5)])]));
    let other = own(ctor(0, &[ctor(1, &[lean_box(5)]), ctor(1, &[lean_box(6)])]));
    let other_tag = own(ctor(0, &[ctor(1, &[lean_box(5)]), ctor(2, &[lean_box(5)])]));
    assert_eq!(d(&shared), d(&unshared));
    assert_ne!(d(&shared), d(&other));
    assert_ne!(d(&shared), d(&other_tag));
    // Large positions holding the old version's own objects digest as such (one marker).
    let big = tree(6, 1);
    let new = own(ctor(0, &[inc(big), lean_box(7)]));
    let old = own(ctor(0, &[big, lean_box(8)]));
    let mut memo = FxHashMap::default();
    let d_new = structural(&new, Some(&old), &mut memo);
    let d_same = structural(&new, Some(&new), &mut memo);
    assert_ne!(d_new, d_same);
    // A small one digests by content, as a fresh equal one does (a port building `#[]` where
    // Lean reuses a closed term): sharing never changes a digest.
    let small_new = own(ctor(0, &[inc(a), lean_box(7)]));
    let small_old = own(ctor(0, &[inc(a), lean_box(8)]));
    let small_fresh = own(ctor(0, &[ctor(1, &[lean_box(5)]), lean_box(7)]));
    assert_eq!(
        structural(&small_new, Some(&small_old), &mut FxHashMap::default()),
        structural(&small_fresh, Some(&small_old), &mut FxHashMap::default())
    );
    drop(own(a));
    // spec 004 FR2: a monadic call's state digests see every task as running, so two runs whose
    // tasks finished at different times (or computed through different objects) compare equal;
    // elsewhere a finished task is digested by its value.
    // SAFETY: finished tasks holding boxed scalars.
    let (t1, t2) = unsafe { (lean_task_pure(lean_box(1)), lean_task_pure(lean_box(2))) };
    let s1 = own(ctor(0, &[t1]));
    let s2 = own(ctor(0, &[t2]));
    assert_ne!(d(&s1), d(&s2), "finished tasks are digested by value");
    assert_eq!(with_opaque_tasks(|| d(&s1)), with_opaque_tasks(|| d(&s2)));
    // spec 002 FR11: a pure call's results are digested the same way, so a task each run made
    // (`env.checked.map`) compares equal whether it finished in time or not.
    // SAFETY: the task manager is started before the promise is made; the promise and its
    // result task are fresh references.
    let (pending, pending_task, finished_task) = unsafe {
        slean_rt::task::lean_init_task_manager();
        let pending = slean_rt::task::lean_io_promise_new();
        let pending_task = slean_rt::task::lean_io_promise_result_opt(pending);
        (pending, pending_task, lean_task_pure(lean_box(3)))
    };
    let p1 = own(ctor(0, &[pending_task]));
    let p2 = own(ctor(0, &[finished_task]));
    assert_ne!(d(&p1), d(&p2), "a finished task is digested by its value");
    assert_eq!(with_opaque_tasks(|| d(&p1)), with_opaque_tasks(|| d(&p2)));
    drop((p1, p2, own(pending)));
    // spec 002 FR14: a Rust closure where the original has a compiled lambda: the pair's
    // closures digest by remaining arity; two compiled closures still by contents.
    let f = lean_obj::closure::Closure::from_fn(1, |a| a[0].clone());
    let rust = own(ctor(0, &[lean_obj::ffi::into_raw(f)]));
    let (lam5, lam6) = (lam_of(lean_box(5)), lam_of(lean_box(6)));
    assert_ne!(d(&lam5), d(&lam6), "compiled closures by contents");
    pair_closure_mode(PairClosures::Start);
    let _ = d(&rust);
    assert!(
        pair_closure_mode(PairClosures::Check),
        "the port's value has a Rust closure"
    );
    assert_eq!(d(&rust), d(&lam5), "both by arity in that pair");
    pair_closure_mode(PairClosures::End);
    assert_ne!(d(&lam5), d(&lam6), "contents again after the pair");
    // spec 002 FR14: a large value a closure captures (past the contents budget) digests by
    // value unless it is persistent: each run can build its own, and equal ones, built
    // separately, digest equal.
    let (big1, big1_again, big2) = (
        lam_of(tree(17, 1)),
        lam_of(tree(17, 1)),
        lam_of(tree(17, 2)),
    );
    assert_eq!(
        d(&big1),
        d(&big1_again),
        "equal large captures, built separately"
    );
    assert_ne!(d(&big1), d(&big2), "different large captures");
    // spec 002 FR11: promises (an `IO.CancelToken`'s: each run makes its own) digest as running,
    // not by address.
    // SAFETY: fresh promises.
    let (pr1, pr2) = unsafe {
        (
            own(slean_rt::task::lean_io_promise_new()),
            own(slean_rt::task::lean_io_promise_new()),
        )
    };
    assert_eq!(d(&pr1), d(&pr2));
    assert_eq!(serialize(&pr1), serialize(&pr2));
}
