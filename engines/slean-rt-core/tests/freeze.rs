//! Freezing a thread-shared object graph (spec 010 FR17): this binary links slean-rt-core alone and
//! builds its objects with the runtime's own allocator.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::object::{freeze_shared, is_kept};
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_io_promise_resolve,
    lean_task_spawn_core,
};

/// A constructor of `fields`.
unsafe fn ctor(fields: &[*mut lean_object]) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(0, fields.len() as u32, 0);
        for (i, &f) in fields.iter().enumerate() {
            lean_ctor_set(o, i as u32, f);
        }
        o
    }
}

/// Whether `o`'s count is sticky: never freed, never counted.
unsafe fn sticky(o: *mut lean_object) -> bool {
    unsafe { lean_is_never_freed(o) && lean_internal_get_rc(o) != 0 }
}

/// A raw pointer that may cross threads (the objects behind it are thread-shared).
#[derive(Clone, Copy)]
struct P(*mut lean_object);
unsafe impl Send for P {}
unsafe impl Sync for P {}

/// spec 010 FR17: the constructors, arrays and closure arguments of a multi-threaded graph become
/// sticky, and references taken and dropped afterwards leave them so; persistent objects, a
/// mutable cell's contents and the objects of a graph that is not thread-shared are untouched.
#[test]
fn freezing_makes_the_immutable_shared_graph_sticky() {
    // SAFETY: objects built and owned here; the graph is marked multi-threaded before freezing.
    unsafe {
        let leaf = ctor(&[lean_box(1)]);
        let persistent = ctor(&[lean_box(2)]);
        lean_mark_persistent(persistent);
        let arr = lean_alloc_array(2, 2);
        lean_array_set_core(arr, 0, leaf);
        lean_array_set_core(arr, 1, persistent);
        let held = ctor(&[lean_box(3)]);
        lean_inc(held);
        let cell = lean_st_mk_ref(held);
        let root = ctor(&[arr, cell]);
        lean_mark_mt(root);
        freeze_shared(root);
        assert!(sticky(root) && sticky(arr) && sticky(leaf));
        assert_eq!(
            lean_internal_get_rc(persistent),
            0,
            "persistent stays persistent"
        );
        assert!(sticky(cell), "a mutable cell is frozen itself");
        assert!(lean_is_unstuck_mt(held), "but what it holds is not");
        // references taken and dropped touch no count
        let before = lean_internal_get_rc(leaf);
        for _ in 0..1000 {
            lean_inc(leaf);
        }
        for _ in 0..1000 {
            lean_dec(leaf);
        }
        assert_eq!(lean_internal_get_rc(leaf), before);
        lean_dec(root);
        assert!(sticky(leaf) && sticky(root), "never freed");
        lean_dec(held);
        // a graph that is not thread-shared: single-threaded objects are left as they are
        let st = ctor(&[lean_box(4)]);
        freeze_shared(st);
        assert_eq!(lean_internal_get_rc(st), 1);
        lean_dec(st);
    }
}

/// spec 010 FR17: freezing while other threads take and drop references to the same objects frees
/// nothing and leaves every count sticky: an update that read the count before the swap lands
/// within the sticky range's margin.
#[test]
fn freezing_is_safe_while_other_threads_count() {
    // SAFETY: a thread-shared graph, owned by the main thread until the end; the other threads
    // only take and drop references of their own.
    unsafe {
        for _ in 0..50 {
            let leaves: Vec<*mut lean_object> = (0..64).map(|i| ctor(&[lean_box(i)])).collect();
            let root = ctor(&leaves);
            lean_mark_mt(root);
            let shared: Vec<P> = leaves.iter().map(|&l| P(l)).collect();
            let start = std::sync::Barrier::new(5);
            std::thread::scope(|s| {
                for t in 0..4 {
                    let (shared, start) = (&shared, &start);
                    s.spawn(move || {
                        start.wait();
                        for k in 0..2000 {
                            let P(o) = shared[(k * 7 + t) % shared.len()];
                            lean_inc(o);
                            lean_dec(o);
                        }
                    });
                }
                start.wait();
                freeze_shared(root);
            });
            for &l in &leaves {
                assert!(sticky(l), "count {}", lean_internal_get_rc(l));
            }
            assert!(sticky(root));
        }
    }
}

/// spec 010 FR26: a single-threaded graph becomes persistent whole (a reference's contents
/// included), and the multi-threaded objects it reaches become sticky; references taken and dropped
/// afterwards write to none of them, and nothing is freed.
#[test]
fn marking_persistent_stops_every_count() {
    // SAFETY: objects built and owned here; the shared part is marked multi-threaded first.
    unsafe {
        let shared_leaf = ctor(&[lean_box(3)]);
        let shared = ctor(&[shared_leaf]);
        lean_mark_mt(shared);
        let r = lean_alloc_small_object(core::mem::size_of::<lean_ref_object>() as u32)
            as *mut lean_ref_object;
        lean_set_st_header(r as *mut lean_object, LeanRef as u32, 0);
        let cell_value = ctor(&[lean_box(4)]);
        (*r).m_value = cell_value;
        let leaf = ctor(&[lean_box(5)]);
        let root = ctor(&[leaf, shared, r as *mut lean_object]);
        lean_mark_persistent(root);
        for o in [root, leaf, r as *mut lean_object, cell_value] {
            assert_eq!(
                lean_internal_get_rc(o),
                0,
                "a single-threaded object is persistent"
            );
        }
        assert!(
            sticky(shared) && sticky(shared_leaf),
            "a multi-threaded object is sticky"
        );
        lean_inc(root);
        lean_inc(leaf);
        lean_dec(leaf);
        lean_dec(root);
        lean_dec(root);
        assert_eq!(lean_internal_get_rc(root), 0);
        assert_eq!(lean_internal_get_rc(leaf), 0);
        lean_inc(shared);
        lean_dec(shared);
        assert!(sticky(shared));
        // a second marking finds nothing to do
        lean_mark_persistent(root);
        assert_eq!(lean_internal_get_rc(root), 0);
    }
}

/// The value the thunks of the test below compute: a constructor holding a constructor.
extern "C" fn thunk_value(_unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: fresh objects, returned owned.
    unsafe { ctor(&[ctor(&[lean_box(5)])]) }
}

/// spec 010 FR36: forcing a thunk that is never freed (persistent) freezes its value, children
/// included, instead of marking it multi-threaded; a thread-shared thunk that may be freed still
/// marks its value multi-threaded.
#[test]
fn a_never_freed_thunk_freezes_its_value() {
    // SAFETY: thunks over a closure of `thunk_value`, owned here; the persistent one is never
    // freed, the other is released once.
    unsafe {
        let mk = || lean_mk_thunk(lean_alloc_closure(thunk_value as *mut _, 1, 0));
        let frozen = mk();
        lean_mark_persistent(frozen);
        let v = lean_thunk_get(frozen);
        let child = lean_ctor_get(v, 0);
        assert_eq!(lean_internal_get_rc(v), 0, "the value is persistent");
        assert_eq!(lean_internal_get_rc(child), 0, "and so are its children");
        let shared = mk();
        lean_mark_mt(shared);
        let v = lean_thunk_get(shared);
        assert!(
            lean_internal_get_rc(v) < 0 && !lean_is_never_freed(v),
            "a shared thunk's value is multi-threaded and counted"
        );
        lean_dec(shared);
    }
}

/// spec 010 FR39: marking a graph multi-threaded marks each object once, however many parents
/// share it: a node whose two fields are the same child, a child shared by many parents, leaves
/// (a constructor without object fields, a string) and an object several references hold, whose
/// count is kept (negated) rather than reset.
#[test]
fn marking_a_shared_dag_marks_each_object_once() {
    // SAFETY: objects built and owned here, single-threaded until marked.
    unsafe {
        let leaf = ctor(&[lean_box(1)]);
        let s = lean_mk_string(c"shared".as_ptr());
        // a chain of nodes each holding its child twice: two references to every child
        let mut chain = ctor(&[leaf, s]);
        let mut nodes = vec![chain];
        for _ in 0..20 {
            lean_inc(chain);
            chain = ctor(&[chain, chain]);
            nodes.push(chain);
        }
        // 64 parents sharing the chain's top
        let arr = lean_alloc_array(64, 64);
        for i in 0..64 {
            lean_inc(chain);
            lean_array_set_core(arr, i, ctor(&[chain, lean_box(i)]));
        }
        lean_dec(chain);
        lean_mark_mt(arr);
        assert!(lean_internal_get_rc(arr) == -1);
        for i in 0..64 {
            assert_eq!(lean_internal_get_rc(lean_array_get_core(arr, i)), -1);
        }
        // the top: 64 parents' references; below it, each node two (its parent's fields)
        assert_eq!(lean_internal_get_rc(*nodes.last().unwrap()), -64);
        for &n in &nodes[1..nodes.len() - 1] {
            assert_eq!(lean_internal_get_rc(n), -2);
        }
        assert_eq!(lean_internal_get_rc(nodes[0]), -2);
        assert_eq!(lean_internal_get_rc(leaf), -1);
        assert_eq!(lean_internal_get_rc(s), -1);
        // marking again changes nothing
        lean_mark_mt(arr);
        assert_eq!(lean_internal_get_rc(*nodes.last().unwrap()), -64);
        lean_dec(arr);
    }
}

/// spec 010 FR63: marking persistent a constructor whose fields are scalars or persistent sets its
/// count alone, and one with a counted field still marks that field, as the walk does.
#[test]
fn marking_a_node_over_persistent_fields_sets_its_count_alone() {
    // SAFETY: fresh objects, held here; persistent ones are never freed.
    unsafe {
        let child = ctor(&[lean_box(1)]);
        lean_mark_persistent(child);
        let node = ctor(&[child, lean_box(2)]);
        lean_mark_persistent(node);
        assert_eq!(
            lean_internal_get_rc(node),
            0,
            "the node over a persistent field"
        );
        let counted = ctor(&[lean_box(3)]);
        let parent = ctor(&[counted, node]);
        lean_mark_persistent(parent);
        assert_eq!(lean_internal_get_rc(parent), 0);
        assert_eq!(
            lean_internal_get_rc(counted),
            0,
            "a counted field is walked"
        );
    }
}

/// spec 010 FR26: marking a graph persistent is safe while other threads take and drop references to
/// the root and to parts deep in it: every object ends up never freed, and its fields are what they
/// were once those threads have dropped all they held. (A plain store of 0 left a count of 1, and the
/// object freed under its holder.)
#[test]
fn marking_persistent_is_safe_while_other_threads_count() {
    // SAFETY: objects built and owned here, marked multi-threaded before another thread sees them;
    // each thread drops the references it took, the last ones after the marking.
    unsafe {
        for _ in 0..2000 {
            let leaf = ctor(&[lean_box(7)]);
            let arr = lean_alloc_array(1, 1);
            lean_array_set_core(arr, 0, leaf);
            let shared = ctor(&[arr]);
            lean_mark_mt(shared);
            // this thread's own objects over it, as a constant's builder makes them
            let root = ctor(&[shared, ctor(&[lean_box(8)])]);
            let go = std::sync::Arc::new(std::sync::Barrier::new(3));
            let threads = [shared, leaf].map(|o| {
                lean_inc(o);
                let (o, go) = (P(o), go.clone());
                std::thread::spawn(move || {
                    let o = o;
                    go.wait();
                    for _ in 0..200 {
                        lean_inc(o.0);
                        lean_dec(o.0);
                    }
                    lean_dec(o.0);
                })
            });
            go.wait();
            lean_mark_persistent(root);
            for t in threads {
                t.join().unwrap();
            }
            for o in [root, shared, arr, leaf] {
                assert!(is_kept(o), "count {}", lean_internal_get_rc(o));
            }
            assert_eq!(
                lean_internal_get_rc(root),
                0,
                "its own object is persistent"
            );
            assert_eq!(lean_unbox(lean_ctor_get(leaf, 0)), 7);
        }
    }
}

/// spec 010 FR26: a thunk other threads hold, inside a value marked persistent while one of them
/// forces it, is never freed, and neither is the value it computes.
#[test]
fn a_thunk_forced_while_it_is_marked_keeps_its_value() {
    // SAFETY: a thunk over a closure of `thunk_value`, marked multi-threaded before another thread
    // forces it (a borrowed read of its value); that thread's reference is dropped by it.
    unsafe {
        for _ in 0..2000 {
            let thunk = lean_mk_thunk(lean_alloc_closure(thunk_value as *mut _, 1, 0));
            lean_mark_mt(thunk);
            let root = ctor(&[thunk]);
            lean_inc(thunk);
            let go = std::sync::Arc::new(std::sync::Barrier::new(2));
            let forcing = {
                let (t, go) = (P(thunk), go.clone());
                std::thread::spawn(move || {
                    let t = t;
                    go.wait();
                    for i in 0..200 {
                        lean_inc(t.0);
                        if i == 20 {
                            lean_thunk_get(t.0);
                        }
                        lean_dec(t.0);
                    }
                    lean_dec(t.0);
                })
            };
            go.wait();
            lean_mark_persistent(root);
            forcing.join().unwrap();
            assert!(is_kept(root) && is_kept(thunk));
            let v = lean_thunk_get(thunk);
            assert_ne!(
                lean_internal_get_rc(v),
                1,
                "a value its thunk alone keeps is shared"
            );
            assert_eq!(lean_unbox(lean_ctor_get(lean_ctor_get(v, 0), 0)), 5);
        }
    }
}

/// The task manager of this process, started once.
fn tasks() {
    static STARTED: std::sync::Once = std::sync::Once::new();
    // SAFETY: started once, before any task of these tests.
    STARTED.call_once(|| lean_init_task_manager_using(4));
}

/// A task's function that ends after a while, with a constructor over a constructor.
extern "C" fn slow_value(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(std::time::Duration::from_millis(30));
    // SAFETY: fresh objects, returned owned.
    unsafe { ctor(&[ctor(&[lean_box(6)])]) }
}

/// spec 010 FR26: marking a value persistent waits for the tasks it reaches, as Lean's does (`lean`
/// showed the output of a task an `initialize` had started only since marking its value waited for
/// it), whoever else holds them: a task, one a reference or a thunk holds, a promise's; and what they
/// compute is never freed.
#[test]
fn marking_persistent_waits_for_the_tasks_it_reaches() {
    tasks();
    // SAFETY: a task, and the cells over it, marked multi-threaded and held by this test too, as a
    // task that captured them holds them; the promise is resolved by another thread, which has a
    // reference of its own.
    unsafe {
        let task = || {
            let c = lean_alloc_closure(slow_value as *mut _, 1, 0);
            lean_task_spawn_core(c, 0, true)
        };
        let shared = |o: *mut lean_object| {
            lean_mark_mt(o);
            lean_inc(o);
            o
        };
        extern "C" fn captured(t: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
            t
        }
        let thunk = |forced: bool, t: *mut lean_object| {
            let c = lean_alloc_closure(captured as *mut _, 2, 1);
            lean_closure_set(c, 0, t);
            let th = shared(lean_mk_thunk(c));
            if forced {
                lean_thunk_get(th);
            }
            th
        };
        let promise = || {
            let p = shared(lean_io_promise_new());
            let q = P(p);
            lean_inc(p);
            std::thread::spawn(move || {
                let q = q;
                let v = slow_value(lean_box(0));
                lean_mark_mt(v);
                lean_dec(lean_io_promise_resolve(v, q.0));
                lean_dec(q.0);
            });
            (p, (*lean_to_promise(p)).m_result as *mut lean_object)
        };
        let over = |cell: fn(*mut lean_object) -> *mut lean_object| {
            let t = shared(task());
            (shared(cell(t)), t)
        };
        let forced = shared(task());
        let unforced = shared(task());
        let cases = [
            ("a task", over(|t| t)),
            ("a reference's task", over(|t| lean_st_mk_ref(t))),
            ("a computed thunk's task", (thunk(true, forced), forced)),
            ("a waiting thunk's task", (thunk(false, unforced), unforced)),
            ("a promise's task", promise()),
        ];
        for (what, (cell, task)) in cases {
            let root = ctor(&[cell]);
            lean_mark_persistent(root);
            let v = (*lean_to_task(task))
                .m_value
                .load(core::sync::atomic::Ordering::SeqCst);
            assert!(!v.is_null(), "{what} still runs");
            for o in [root, cell, task] {
                assert!(is_kept(o), "{what}: count {}", lean_internal_get_rc(o));
            }
            // (a promise's task has `some` of the value)
            let mut part = v;
            while !lean_is_scalar(part) {
                assert!(
                    is_kept(part),
                    "{what}: count {}",
                    lean_internal_get_rc(part)
                );
                part = lean_ctor_get(part, 0);
            }
            assert_eq!(lean_unbox(part), 6, "{what}");
        }
    }
}

/// The thunk of the test below, never freed.
static KEPT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// spec 010 FR36: forcing a thunk that is never freed waits for no task its value holds: one of them
/// may wait for the thunk.
#[test]
fn forcing_a_kept_thunk_waits_for_no_task() {
    use core::sync::atomic::Ordering;
    /// Waits for the thunk's value.
    extern "C" fn needs_the_thunk(_unit: *mut lean_object) -> *mut lean_object {
        // SAFETY: the thunk is never freed.
        unsafe {
            lean_thunk_get(KEPT.load(Ordering::SeqCst) as *mut lean_object);
        }
        lean_box(1)
    }
    /// The thunk's value: a constructor over a running task that waits for it.
    extern "C" fn value(_unit: *mut lean_object) -> *mut lean_object {
        // SAFETY: a fresh task and constructor, returned owned.
        unsafe {
            let c = lean_alloc_closure(needs_the_thunk as *mut _, 1, 0);
            ctor(&[lean_task_spawn_core(c, 0, true)])
        }
    }
    tasks();
    // SAFETY: a fresh thunk, never freed once marked.
    unsafe {
        let thunk = lean_mk_thunk(lean_alloc_closure(value as *mut _, 1, 0));
        lean_mark_persistent(thunk);
        KEPT.store(thunk as usize, Ordering::SeqCst);
        let (done, forced) = std::sync::mpsc::channel();
        let t = P(thunk);
        std::thread::spawn(move || {
            let t = t;
            done.send(P(lean_thunk_get(t.0))).unwrap();
        });
        let v = forced
            .recv_timeout(std::time::Duration::from_secs(20))
            .expect("forcing the thunk waits for a task that waits for the thunk");
        assert!(is_kept(v.0) && is_kept(lean_ctor_get(v.0, 0)));
        assert_eq!(lean_unbox(lean_task_get(lean_ctor_get(v.0, 0))), 1);
    }
}

/// spec 010 FR26: a reference other threads read and change while a value over it is marked is read
/// and changed as ever, and what it holds in the end is whole.
#[test]
fn a_reference_changed_while_it_is_marked_keeps_its_values() {
    // SAFETY: a reference marked multi-threaded before another thread sees it, which has a reference
    // of its own to it; the values it stores are marked multi-threaded by `lean_st_ref_swap`.
    unsafe {
        for _ in 0..1000 {
            let cell = lean_st_mk_ref(ctor(&[ctor(&[lean_box(9)])]));
            lean_mark_mt(cell);
            let root = ctor(&[cell]);
            lean_inc(cell);
            let go = std::sync::Arc::new(std::sync::Barrier::new(2));
            let changing = {
                let (r, go) = (P(cell), go.clone());
                std::thread::spawn(move || {
                    let r = r;
                    go.wait();
                    for _ in 0..50 {
                        lean_dec(lean_st_ref_swap(r.0, ctor(&[ctor(&[lean_box(9)])])));
                        let v = lean_st_ref_get(r.0);
                        assert_eq!(lean_unbox(lean_ctor_get(lean_ctor_get(v, 0), 0)), 9);
                        lean_dec(v);
                    }
                    lean_dec(r.0);
                })
            };
            go.wait();
            lean_mark_persistent(root);
            changing.join().unwrap();
            assert!(is_kept(root) && is_kept(cell));
            let v = lean_st_ref_get(cell);
            assert_eq!(lean_unbox(lean_ctor_get(lean_ctor_get(v, 0), 0)), 9);
        }
    }
}
