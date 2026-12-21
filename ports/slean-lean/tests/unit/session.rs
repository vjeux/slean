//! Unit tests of `slean_lean::session`, moved from `src/session.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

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
        use lean_types::externs::init::system::st::{prim_mk_ref, r_ref_get_};
        std::thread::spawn(|| {
            slean_base::session_cache::follow(1);
            // Lean's empty `NameMap` (its `leaf`, boxed 1), which the parts replace
            let r = prim_mk_ref::<lean_obj::Obj, lean_obj::Obj>(lean_obj::Obj::boxed(1));
            assert!(slean_lean::env::environment::realize_parts_of(&r).is_some());
            let parts = r_ref_get_(&r);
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

    /// spec 003 FR22: the warm slots a thread keeps for its native questions are its bound
    /// session's, gone when the thread's binding changes (a task's end, another session's work):
    /// each holds its last question's session's environment, and Lake's idle workers kept about 35
    /// of FLT's environments alive at once in a build running one module at a time.
    #[test]
    fn the_warm_question_slots_go_with_the_threads_session() {
        use slean_lean::meta::whnf_shadow::{put_persist, take_persist, warm_persists};
        std::thread::spawn(|| {
            slean_base::session_cache::follow(1);
            let lctx = slean_lean::data::vocab::local_context::mk_empty(lean_obj::Obj::boxed(0));
            let (a, b) = (take_persist(&lctx), take_persist(&lctx));
            put_persist(a);
            put_persist(b);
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
}
