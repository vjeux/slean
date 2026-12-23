//! Structure eta of a `Prop` major premise is disabled by default to match stock Lean v4.36.0
//! and official `leanchecker` 100% (spec 014 DEC-13 reverted).
//!
//! The exports are two tests of the Lean Kernel Arena (github.com/leanprover/lean-kernel-arena,
//! Apache License 2.0): lean4export's output (Lean v4.36.0) for its
//! `tests/corner-cases/eta-struct-major.lean`, restricted to one theorem each:
//! - `eta-struct-major-and-no-whnf.ndjson`: `andConst (Omega _ ⟨.intro, .intro⟩) = 1` by
//!   `Eq.refl 1`, where `andConst h := And.rec (fun _ _ => 1) h` and `Omega` (Coquand's
//!   paradox, via `propext`) is a proof with no weak head normal form;
//! - `eta-struct-major-and.ndjson`: `And.rec f ⟨x.1, x.2⟩ = And.rec f x` by `Eq.refl`.
//!
//! Stock Lean v4.36.0 and official `leanchecker` reject `eta-struct-major-and` and do not accept
//! `eta-struct-major-and-no-whnf`.

use slean_kernel::nbe::{Buffers, Limits, Worker, check_export_nbe};
use slean_kernel::{CheckError, CheckOptions, Failure, Loading, NoLoader};
use std::sync::mpsc;
use std::time::Duration;

const AND_NO_WHNF: &str = include_str!("data/eta-struct-major-and-no-whnf.ndjson");
const AND_ETA: &str = include_str!("data/eta-struct-major-and.ndjson");

/// The kernel's verdict on `text` (`check_export_nbe`).
fn verdict(text: &'static str) -> Result<(), CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
        let opts = CheckOptions {
            threads: 2,
            ..CheckOptions::default()
        };
        tx.send(check_export_nbe(&ex.store, &ex.decls, &opts).result)
            .ok();
    });
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR1: matching stock Lean v4.36.0, a `Prop` recursor's major premise without a weak
/// head normal form is not eta-expanded (`eta-struct-major-and-no-whnf` hits its step budget
/// instead of being accepted).
#[test]
fn a_proof_major_without_a_weak_head_normal_form_is_expanded() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND_NO_WHNF.as_bytes(), 1)
                .expect("read the export");
            let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let holding = Loading::new(NoLoader);
            let mut w = Worker::<false>::with_loader(&ex.store, &env, Buffers::new(), &holding);
            w.set_stack_room(64 << 20);
            w.set_limits(Limits {
                steps: Some(50_000),
                ..Limits::default()
            });
            (0..ex.decls.len())
                .map(|k| {
                    w.check(&ex.decls, k)
                        .map_err(|e| (e.failure(), e.to_string()))
                })
                .find(|r| r.is_err())
                .unwrap_or(Ok(()))
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    assert!(
        matches!(r, Err((Failure::Decline | Failure::Reject, _))),
        "stock Lean does not accept Prop eta: {r:?}"
    );
}

/// spec 014 FR1: matching stock Lean v4.36.0 and official `leanchecker`, `And.rec f ⟨x.1, x.2⟩ =
/// And.rec f x` is rejected (`eta-struct-major-and`).
#[test]
fn an_and_major_is_expanded() {
    let r = verdict(AND_ETA);
    assert!(r.is_err(), "stock Lean rejects And major eta: {r:?}");
}
