//! Unit tests of `slean_lean::session`, moved from `src/session.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{Obj, Value};
use slean_lean::session::*;
use std::cell::RefCell;

mod tests {
    use super::*;

    /// spec 006 FR13: a session's state is reset when the outermost `run` begins and ends, and a
    /// nested `run` keeps the enclosing session's.
    #[test]
    fn sessions_start_and_end_clean() {
        const HITS: Field<std::cell::Cell<u64>> = Field(|s| &s.proof_cache.hits);
        HITS.with(|h| h.set(5));
        ElabSession::run(|| {
            assert_eq!(HITS.with(|h| h.get()), 0, "a session starts clean");
            HITS.with(|h| h.set(7));
            ElabSession::run(|| assert_eq!(HITS.with(|h| h.get()), 7, "nested: the same session"));
            assert_eq!(HITS.with(|h| h.get()), 7);
        });
        assert_eq!(HITS.with(|h| h.get()), 0, "and ends clean");
        let r = std::panic::catch_unwind(|| {
            ElabSession::run(|| {
                HITS.with(|h| h.set(9));
                panic!("unwinding");
            })
        });
        assert!(r.is_err());
        assert_eq!(
            HITS.with(|h| h.get()),
            0,
            "an unwinding session ends clean too"
        );
        assert_eq!(DEPTH.with(|d| d.get()), 0);
    }

    /// spec 003 FR22: a thread's realization entry (the imported constants' realization context
    /// it last used, with its parts) is released when the thread's binding changes. Its reset
    /// forgot what the entry held, so each context a thread had realized in stayed, with every
    /// value realized there and, through their kernel replays, that session's kernel environments
    /// and imported constant map: a third of FLT's modules' import maps at LEAN_NUM_THREADS=1.
    #[test]
    fn a_threads_realization_entry_goes_with_its_session() {
        use slean_lean::env::environment::{realize_map_ref, realize_parts_of};
        std::thread::spawn(|| {
            slean_base::session_cache::follow(1);
            let r = realize_map_ref();
            assert!(realize_parts_of(&RealizeMapRef::from_obj(r.clone())).is_some());
            let parts = held(&r);
            assert!(
                !parts.is_exclusive(),
                "held by the reference and the thread's entry"
            );
            slean_base::session_cache::follow(2);
            drop(r);
            assert!(
                parts.is_exclusive(),
                "the entry released the parts when the thread changed session"
            );
            slean_base::session_cache::follow(0);
        })
        .join()
        .unwrap();
    }

    type RealizeMapRef = lean_types::init::system::st::Ref<Obj, Obj>;

    /// What the reference `r` holds, as slean's own code reads it.
    fn held(r: &Obj) -> Obj {
        let cell = lean_obj::monad::LeanRef::<Obj>::new(r.clone());
        cell.expect("a reference").get()
    }

    /// spec 017 FR72: the values realized move into parts only in a reference slean made for them, and until
    /// compiled code reads it: that finds Lean's map there, which stays.
    #[test]
    fn realized_values_leave_their_parts_when_lean_code_reads_them() {
        use lean_types::externs::init::system::st::{prim_mk_ref, r_ref_get_};
        use slean_lean::env::environment::{realize_map_ref, realize_parts_of};
        std::thread::spawn(|| {
            // Lean's empty `NameMap`: its `leaf`, boxed 1.
            let empty = |v: &Obj| v.unbox() == Some(1);
            let lean_s_own = prim_mk_ref::<Obj, Obj>(Obj::boxed(1));
            assert!(realize_parts_of(&lean_s_own).is_none());
            assert!(empty(&held(lean_s_own.as_obj())));

            let r = realize_map_ref();
            let of = RealizeMapRef::from_obj(r.clone());
            assert!(realize_parts_of(&of).is_some());
            assert!(!empty(&held(&r)), "the parts");
            // Several threads that read it at once all find Lean's map.
            let shared = lean_obj::Shared::new(r.clone());
            std::thread::scope(|s| {
                for _ in 0..8 {
                    s.spawn(|| {
                        let r = RealizeMapRef::from_obj(shared.get().clone());
                        assert!(empty(&r_ref_get_(&r)));
                    });
                }
            });
            assert!(empty(&held(&r)));
            // The thread that had the parts finds them gone, whatever it does next.
            assert!(realize_parts_of(&of).is_none());
            assert!(empty(&held(&r)));
        })
        .join()
        .unwrap();
    }

    /// spec 015 FR90: the `==` and the `hash` of a key run while the table of realized values isn't locked: were
    /// they a user's, an error in them would find a lock held, and end the file. Each looks its own key up
    /// in the table, too, which with the lock held would wait for ever.
    #[test]
    fn keys_are_compared_while_the_table_is_free() {
        use lean_obj::closure::Closure;
        use lean_types::init::prelude::{BEq, Hashable};
        use slean_lean::env::environment::{
            Asked, RealizeSlot, realize_map_ref, realize_parts_of, realize_slot,
        };
        use std::sync::atomic::{AtomicU32, Ordering};
        static CALLS: AtomicU32 = AtomicU32::new(0);
        fn table() -> RealizeMapRef {
            thread_local! { static TABLE: Obj = realize_map_ref(); }
            RealizeMapRef::from_obj(TABLE.with(Obj::clone))
        }
        /// The slot of the key `k`: whether its value was there.
        fn found(k: usize, type_name: &str) -> bool {
            let (free, deeper) = (slean_base::sync::held(), type_name == "Outer");
            let called = move || {
                assert_eq!(slean_base::sync::held(), free);
                if deeper {
                    CALLS.fetch_add(1, Ordering::Relaxed);
                    found(7, "Inner");
                }
            };
            let hash = Closure::from_fn(1, move |_| {
                called();
                Obj::new_ctor(0, [], 8).u64(0, 3).finish()
            });
            let eq = Closure::from_fn(2, move |a| {
                called();
                Obj::boxed((a[0].unbox() == a[1].unbox()) as usize)
            });
            let asked = Asked {
                type_name: &slean_lean::data::names::name(&[type_name]),
                key: &Obj::boxed(k),
                beq: &BEq::<Obj>::from_obj(eq.into_obj()),
                hashable: &Hashable::<Obj>::from_obj(hash.into_obj()),
            };
            match realize_slot(&table(), &asked).expect("the values are in parts") {
                RealizeSlot::Found(_) => true,
                RealizeSlot::Inserted(promise) => {
                    let value = Obj::boxed(k);
                    lean_types::externs::init::system::promise::resolve(value, &promise);
                    false
                }
            }
        }
        std::thread::spawn(|| {
            // (the value of a new key is a promise)
            slean_rt::task::keep_or_init_task_manager(1, true);
            assert!(realize_parts_of(&table()).is_some());
            assert_eq!(
                [1, 2, 1, 2, 3].map(|k| found(k, "Outer")),
                [false, false, true, true, false]
            );
            // (each `hash`; the second key with the first, …)
            assert_eq!(CALLS.load(Ordering::Relaxed), 5 + 1 + 1 + 2 + 2);
        })
        .join()
        .unwrap();
    }

    /// spec 003 FR22: the warm slots a thread keeps for its native questions are its bound
    /// session's, gone when the thread's binding changes (a task's end, another session's work):
    /// each holds its last question's session's environment, and Lake's idle workers kept about 35
    /// of FLT's environments alive at once in a build running one module at a time.
    #[test]
    fn the_warm_question_slots_go_with_the_threads_session() {
        use slean_lean::meta::arena::{put_persist, take_persist, warm_persists};
        std::thread::spawn(|| {
            slean_base::session_cache::follow(1);
            let lctx = slean_lean::data::vocab::local_context::mk_empty(lean_obj::Obj::boxed(0));
            let (a, b) = (take_persist(&lctx), take_persist(&lctx));
            put_persist(a, Some(1000));
            put_persist(b, Some(1000));
            assert_eq!(warm_persists(), 2, "two slots kept warm between questions");
            slean_base::session_cache::follow(1);
            assert_eq!(
                warm_persists(),
                2,
                "and kept while the thread runs the same session"
            );
            slean_base::session_cache::follow(0);
            assert_eq!(warm_persists(), 0, "none kept past its binding");
        })
        .join()
        .unwrap();
    }

    /// spec 027 FR54: a large arena serves the next question of its declaration and no question of the next
    /// declaration; a small one serves both, and one past every limit none.
    #[test]
    fn a_large_arena_is_kept_for_its_declaration_only() {
        use slean_lean::meta::arena::{declaration_done, put_persist, take_persist, warm_persists};
        std::thread::spawn(|| {
            let lctx = slean_lean::data::vocab::local_context::mk_empty(lean_obj::Obj::boxed(0));
            for (left, within, after) in [
                (Some(290 << 20), 1, 0),
                (Some(17 << 20), 1, 0),
                (Some(15 << 20), 1, 1),
                (None, 0, 0),
            ] {
                put_persist(take_persist(&lctx), left);
                assert_eq!(warm_persists(), within, "for the next question: {left:?}");
                declaration_done();
                assert_eq!(warm_persists(), after, "for the next declaration: {left:?}");
            }
        })
        .join()
        .unwrap();
    }

    /// spec 027 FR54: questions asked within others, as deep as they come, each find a warm arena again while their arenas are
    /// small together; of large ones two are kept, the outermost question's among them.
    #[test]
    fn nested_questions_find_their_arenas_warm() {
        use slean_lean::meta::arena::{put_persist, take_persist, warm_persists};
        std::thread::spawn(|| {
            let lctx = slean_lean::data::vocab::local_context::mk_empty(lean_obj::Obj::boxed(0));
            // What's there after `depth` questions within each other left arenas of so many bytes.
            let kept = |depth: usize, bytes: usize| {
                let slots: Vec<_> = (0..depth).map(|_| take_persist(&lctx)).collect();
                assert_eq!(warm_persists(), 0);
                for slot in slots.into_iter().rev() {
                    put_persist(slot, Some(bytes));
                }
                let kept = warm_persists();
                (0..kept).for_each(|_| drop(take_persist(&lctx)));
                kept
            };
            assert_eq!(kept(7, 1 << 20), 7);
            assert_eq!(kept(9, 3 << 20), 5);
            assert_eq!(kept(5, 100 << 20), 2);
            // What goes when it's too much is the deepest one's, and the outermost's, which the next question takes, stays.
            let slots: Vec<_> = (0..3).map(|_| take_persist(&lctx)).collect();
            let outermost: *const _ = &*slots[0];
            for (slot, bytes) in slots.into_iter().rev().zip([1 << 20, 1 << 20, 100 << 20]) {
                put_persist(slot, Some(bytes));
            }
            assert_eq!(warm_persists(), 2);
            assert!(std::ptr::eq(outermost, &*take_persist(&lctx)));
        })
        .join()
        .unwrap();
    }
}
