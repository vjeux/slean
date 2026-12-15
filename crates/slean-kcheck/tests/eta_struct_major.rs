//! Structure eta of a proof before its recursor reduces it (spec 014 DEC-13).
//!
//! The exports are two tests of the Lean Kernel Arena (github.com/leanprover/lean-kernel-arena,
//! Apache License 2.0): lean4export's output (Lean v4.36.0) for its
//! `tests/corner-cases/eta-struct-major.lean`, restricted to one theorem each:
//! - `eta-struct-major-and-no-whnf.ndjson`: `andConst (Omega _ ⟨.intro, .intro⟩) = 1` by
//!   `Eq.refl 1`, where `andConst h := And.rec (fun _ _ => 1) h` and `Omega` (Coquand's
//!   paradox, via `propext`) is a proof with no weak head normal form;
//! - `eta-struct-major-and.ndjson`: `And.rec f ⟨x.1, x.2⟩ = And.rec f x` by `Eq.refl`.
//!
//! The arena expects either verdict on both. Reducing the major premise first does not
//! terminate on the first (nor in Lean v4.36.0); expanding it first accepts both at once.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckError, CheckOptions, check_export_with};
use std::sync::mpsc;
use std::time::Duration;

const AND_NO_WHNF: &str = include_str!("data/eta-struct-major-and-no-whnf.ndjson");
const AND_ETA: &str = include_str!("data/eta-struct-major-and.ndjson");

/// The verdict of the evaluation-based kernel (`nbe`) or of the reference port, which must come
/// within a minute (the arena's time limit for these tests).
fn verdict(text: &'static str, nbe: bool) -> Result<(), CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let ex = slean_ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
        let opts = CheckOptions {
            threads: 2,
            ..CheckOptions::default()
        };
        let report = if nbe {
            check_export_nbe(&ex.store, &ex.decls, &opts)
        } else {
            check_export_with(&ex.store, &ex.decls, &opts)
        };
        tx.send(report.result).ok();
    });
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR1: a recursor whose major premise is a proof without a weak head normal form
/// reduces on the proof's expansion, in both kernels: the arena's `eta-struct-major-and-no-whnf`
/// is accepted, not timed out.
#[test]
fn a_proof_major_without_a_weak_head_normal_form_is_expanded() {
    for nbe in [true, false] {
        let r = verdict(AND_NO_WHNF, nbe);
        assert!(r.is_ok(), "nbe = {nbe}: {r:?}");
    }
}

/// spec 014 FR1: `And.rec f ⟨x.1, x.2⟩ = And.rec f x` holds by the expansion of `x`, in both
/// kernels (the arena's `eta-struct-major-and`).
#[test]
fn an_and_major_is_expanded() {
    for nbe in [true, false] {
        let r = verdict(AND_ETA, nbe);
        assert!(r.is_ok(), "nbe = {nbe}: {r:?}");
    }
}
