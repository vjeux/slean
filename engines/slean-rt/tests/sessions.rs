//! spec 044: global reference cells (created before a process's pristine phase ends) seen through
//! sessions, each session reading and writing its own copy, and local cells left alone.

use slean_rt_core::lean::*;
use slean_rt_core::session::{self, GLOBAL_CELL, Session};
use std::sync::OnceLock;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// A pointer that may cross threads (the cell is multi-threaded).
#[derive(Clone, Copy)]
struct Shared(*mut lean_object);
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

/// A heap object holding `n` (a constructor with one `usize` field).
fn boxed_count(n: usize) -> *mut lean_object {
    // SAFETY: a fresh constructor with no object fields and one usize scalar field.
    unsafe {
        let o = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(o, 0, n);
        o
    }
}

/// The count a cell holds (`ST.Ref.get`, the value released after).
fn read(r: Shared) -> usize {
    // SAFETY: `r` is a live cell holding a `boxed_count` object; `get` returns a new reference.
    unsafe {
        let v = lean_st_ref_get(r.0);
        let n = lean_ctor_get_usize(v, 0);
        lean_dec(v);
        n
    }
}

/// `ST.Ref.set r (boxed_count n)`, through `swap` as Lean's `Ref.set` does.
fn write(r: Shared, n: usize) {
    // SAFETY: `r` is a live cell; the old value moves to us and is released.
    unsafe {
        let old = lean_st_ref_swap(r.0, boxed_count(n));
        lean_dec(old);
    }
}

/// The process's one global cell, made during its pristine phase and holding 1 when it ended.
fn global_cell() -> Shared {
    static CELL: OnceLock<Shared> = OnceLock::new();
    *CELL.get_or_init(|| {
        session::enable();
        // SAFETY: a fresh cell taking the fresh count.
        let r = unsafe { lean_st_mk_ref(boxed_count(1)) };
        assert!(session::freeze() >= 1);
        Shared(r)
    })
}

/// spec 044 FR2: a cell made during the pristine phase is global: marked so, and multi-threaded,
/// with its pristine value.
#[test]
fn global_cells_carry_their_pristine_value() {
    let g = global_cell();
    // SAFETY: a live cell's header.
    unsafe {
        assert_ne!((*g.0).m_other & GLOBAL_CELL, 0);
        assert!(lean_is_mt(g.0));
    }
    assert_eq!(read(g), 1);
}

/// spec 044 FR3: two sessions writing one global cell at once each see only their own writes, and
/// the cell itself keeps its pristine value, which a new session starts from.
#[test]
fn two_sessions_write_one_global_cell() {
    let g = global_cell();
    let threads: Vec<_> = (0..2)
        .map(|t| {
            std::thread::spawn(move || {
                let s = Session::new();
                s.run(|| {
                    assert_eq!(read(g), 1, "a session starts from the pristine value");
                    for i in 0..10_000 {
                        let mine = 100 * (t + 1) + i % 7;
                        write(g, mine);
                        assert_eq!(read(g), mine, "a session reads its own write");
                    }
                })
                .expect("the session's run");
                // the session's copy outlives its run, as the session does
                s.run(|| read(g)).expect("the session's run")
            })
        })
        .collect();
    let lasts: Vec<usize> = threads.into_iter().map(|h| h.join().unwrap()).collect();
    assert_eq!(lasts, [100 + 9_999 % 7, 200 + 9_999 % 7]);
    assert_eq!(read(g), 1, "no session wrote the global cell");
    assert_eq!(Session::new().run(|| read(g)), Ok(1));
}

/// spec 044 FR2: a cell made after the pristine phase, in a session or not, is local: unmarked,
/// and read and written in place whatever session is bound.
#[test]
fn local_cells_take_the_plain_path() {
    let _ = global_cell();
    let s = Session::new();
    let local = s
        .run(|| {
            // SAFETY: a fresh cell taking the fresh count.
            let r = Shared(unsafe { lean_st_mk_ref(boxed_count(5)) });
            write(r, 6);
            r
        })
        .expect("the session's run");
    // SAFETY: a live cell's header.
    assert_eq!(unsafe { (*local.0).m_other } & GLOBAL_CELL, 0);
    assert_eq!(read(local), 6, "the session's write is the cell's own");
    assert_eq!(Session::new().run(|| read(local)), Ok(6));
    // SAFETY: the reference `lean_st_mk_ref` returned.
    unsafe { lean_dec(local.0) };
}

/// spec 044 OQ2: `Runtime.forget` (`lean_runtime_forget`) in a session hands the reference to the
/// session, which releases it when it ends, as a forked child's exit gave its memory back (Lean's
/// `runFrontend` forgets its snapshot tree, which holds the module's environment: every session
/// of a `lake build` worker kept its module's); outside any session the reference is kept for
/// good.
#[test]
fn runtime_forget_in_a_session_is_released_when_it_ends() {
    let o = Shared(boxed_count(7));
    // SAFETY: `o` is live: the test keeps one reference to read its count, and hands the other to
    // `Runtime.forget`.
    unsafe {
        lean_inc(o.0);
        let s = Session::new();
        s.run(|| slean_rt_core::object::lean_runtime_forget(o.0))
            .expect("the session's run");
        assert_eq!(lean_internal_get_rc(o.0), 2, "the session holds it");
        drop(s);
        // (by one of slean's threads, spec 044 FR47)
        let end = std::time::Instant::now() + std::time::Duration::from_secs(20);
        slean_base::desks::rests(|| {
            while lean_internal_get_rc(o.0) != 1 && std::time::Instant::now() < end {
                std::thread::yield_now();
            }
        });
        assert_eq!(
            lean_internal_get_rc(o.0),
            1,
            "the session's end released it"
        );
        lean_inc(o.0);
        slean_rt_core::object::lean_runtime_forget(o.0);
        assert_eq!(
            lean_internal_get_rc(o.0),
            2,
            "kept for good with no session"
        );
    }
}
