//! A Step 3 call corpus replayed through the reference checker's reductions (spec 027 FR24).
//!
//! The environment is `closed_values.rs`'s export (unary naturals `N` with `N.pred` by
//! recursion); `data/corpus` is a corpus in the recorder's format (format (a)) of five calls:
//! `whnf (N.pred (N.s N.z))` is `N.z` (3 calls), `whnf (N.pred (N.s x))` with `x : N` free is `x`
//! (2), `N.pred (N.s N.z) =?= N.z` holds (4), a record whose recorded answer is wrong (1), and
//! `whnfCore (N.pred (N.s N.z))`, which does not unfold `N.pred` (5).

use slean_meta_arena::corpus::replay;

/// spec 027 FR24: each distinct call is replayed once and counted with its weight: the kernel's
/// answers are the recorded ones, with a free variable from the call's own declarations, except
/// the one record whose recorded answer is not the kernel's.
#[test]
fn a_call_corpus_replays_against_the_recorded_answers() {
    let text = include_str!("../../../engines/slean-kernel/tests/data/closed-values.ndjson");
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/corpus");
    let (store, env) = (&ex.store, &env);
    let (tallies, shown) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(slean_meta_arena::corpus::STACK + (64 << 20))
            .spawn_scoped(s, || replay(store, env, &dir, 10))
            .expect("spawn")
            .join()
            .expect("the replay thread")
    })
    .expect("the corpus replays");
    let t = |c: &str| {
        tallies
            .iter()
            .find(|(x, _)| x == c)
            .expect("a class")
            .1
            .clone()
    };
    let (whnf, core, defeq) = (t("whnf"), t("whnfCore"), t("isDefEq"));
    assert_eq!(
        (whnf.distinct, whnf.calls, whnf.same, whnf.other),
        (3, 6, 5, 1)
    );
    assert_eq!((core.distinct, core.calls, core.same), (1, 5, 5));
    assert_eq!((defeq.distinct, defeq.calls, defeq.same), (1, 4, 4));
    assert_eq!(shown.len(), 1, "{shown:?}");
    assert!(shown[0].contains("calls-0.jsonl:5"), "{shown:?}");
}
