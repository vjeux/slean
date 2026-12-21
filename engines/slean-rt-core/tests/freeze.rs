//! Freezing a thread-shared object graph (spec 010 FR17): this binary links slean-rt-core alone and
//! builds its objects with the runtime's own allocator.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::object::{freeze_persistent, freeze_shared};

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
fn freeze_persistent_stops_every_count() {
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
        freeze_persistent(root);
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
        // a second freeze finds nothing to do
        freeze_persistent(root);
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
