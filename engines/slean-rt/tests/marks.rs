//! `lean_mark_mt` and `lean_mark_persistent` (slean-rt-core's object.rs) on object graphs with
//! shared children, persistent and scalar children, an array longer than the marks' inline work
//! stack, a closure and a reference: every heap object is marked, persistent ones are left alone.

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::object::is_kept;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

unsafe extern "C-unwind" fn first(a: *mut lean_object, _b: *mut lean_object) -> *mut lean_object {
    a
}

/// A graph over the persistent object `p`, and its heap objects: a constructor shared by the
/// others, an array of 100 elements (the shared constructor, scalars, `p` and fresh constructors),
/// a closure, a reference to the closure, and the root.
fn graph(p: *mut lean_object) -> (*mut lean_object, Vec<*mut lean_object>) {
    // SAFETY: fresh objects, each field set once with an owned reference (`p` is persistent, so it
    // needs no count).
    unsafe {
        let mut heap = Vec::new();
        let shared = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(shared, 0, p);
        heap.push(shared);
        let arr = lean_alloc_array(100, 100);
        for i in 0..100 {
            let v = match i % 4 {
                0 => {
                    lean_inc(shared);
                    shared
                }
                1 => lean_box(i),
                2 => p,
                _ => {
                    let c = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(c, 0, lean_box(i));
                    heap.push(c);
                    c
                }
            };
            lean_array_set_core(arr, i, v);
        }
        heap.push(arr);
        let clo = lean_alloc_closure(first as *mut c_void, 2, 1);
        lean_inc(shared);
        lean_closure_set(clo, 0, shared);
        heap.push(clo);
        let r = lean_st_mk_ref(clo);
        heap.push(r);
        let root = lean_alloc_ctor(2, 3, 0);
        lean_ctor_set(root, 0, arr);
        lean_ctor_set(root, 1, r);
        lean_ctor_set(root, 2, p);
        heap.push(root);
        (root, heap)
    }
}

/// spec 010 FR1: the marks reach every heap object of a graph, through shared children and past
/// persistent and scalar ones, which they leave alone; and a graph marked persistent is never freed.
#[test]
fn marks_reach_every_heap_object() {
    // SAFETY: the graphs' objects stay alive: marked persistent, they are never freed.
    unsafe {
        let p = lean_alloc_ctor(3, 0, 0);
        lean_mark_persistent(p);
        assert!(lean_is_persistent(p));
        let (root, heap) = graph(p);
        lean_mark_mt(root);
        for (i, &o) in heap.iter().enumerate() {
            assert!(lean_is_mt(o), "object {i} of the graph is multi-threaded");
        }
        assert!(lean_is_persistent(p));
        // spec 010 FR26: other threads may hold these: the count of each frees nothing any more, and
        // is not 0, which a reference dropped at that moment would change
        lean_mark_persistent(root);
        for (i, &o) in heap.iter().enumerate() {
            let rc = lean_internal_get_rc(o);
            assert!(is_kept(o) && rc != 0, "object {i} of the graph: count {rc}");
        }
        let (root, heap) = graph(p);
        lean_mark_persistent(root);
        for (i, &o) in heap.iter().enumerate() {
            assert!(
                lean_is_persistent(o),
                "object {i} of the second graph is persistent"
            );
        }
    }
}
