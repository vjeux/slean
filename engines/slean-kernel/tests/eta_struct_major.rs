//! Structure eta of a proof before its recursor reduces it, as Lean v4.37.0's kernel has it (spec 036 FR13:
//! `to_cnstr_when_structure` asks whether the recursor eliminates into every sort, and a proof is not reduced
//! first). Lean v4.36.0 refuses the first export and does not end on the second.
//!
//! The exports are two tests of the Lean Kernel Arena (github.com/leanprover/lean-kernel-arena,
//! Apache License 2.0): lean4export's output (Lean v4.36.0) for its
//! `tests/corner-cases/eta-struct-major.lean`, restricted to one theorem each:
//! - `eta-struct-major-and.ndjson`: `And.rec f ⟨x.1, x.2⟩ = And.rec f x` by `Eq.refl`;
//! - `eta-struct-major-and-no-whnf.ndjson`: `andConst (Omega _ ⟨.intro, .intro⟩) = 1` by
//!   `Eq.refl 1`, where `andConst h := And.rec (fun _ _ => 1) h` and `Omega` (Coquand's
//!   paradox, via `propext`) is a proof with no weak head normal form.
//!
//! Lean v4.37.0's `leanchecker --from-export` accepts both.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckError, CheckOptions};
use std::sync::mpsc;
use std::time::Duration;

const AND_NO_WHNF: &str = include_str!("data/eta-struct-major-and-no-whnf.ndjson");
const AND_ETA: &str = include_str!("data/eta-struct-major-and.ndjson");

/// The kernel's verdict on `text`, which must come within a minute.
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

/// spec 014 FR1, spec 036 FR13: a recursor whose major premise is a proof without a weak head normal form
/// reduces on the proof's expansion (`eta-struct-major-and-no-whnf`), as Lean v4.37.0's does.
#[test]
fn a_proof_major_without_a_weak_head_normal_form_is_expanded() {
    let r = verdict(AND_NO_WHNF);
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR1, spec 036 FR13: `And.rec f ⟨x.1, x.2⟩ = And.rec f x` holds by the expansion of `x`
/// (`eta-struct-major-and`), as in Lean v4.37.0.
#[test]
fn an_and_major_is_expanded() {
    let r = verdict(AND_ETA);
    assert!(r.is_ok(), "{r:?}");
}
