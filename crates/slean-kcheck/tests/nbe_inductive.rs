//! The evaluation-based checker type-checks an inductive block's own terms for the reference
//! port, in the environment Lean's kernel checks each in (spec 014 FR9).
//!
//! The exports are lean4export's for `inductive T | a : T | b (x : T) (h : (fun _ : T => Nat) x)
//! : T` (Lean v4.36.0), with the type of `h` written out unreduced (Lean's elaborator had
//! reduced it to `Nat`) in the constructor's type, the recursor's minor premise and the rule:
//! - `ctor-type-names-a-field.ndjson`: `h : (fun _ : T => Nat) x`, a valid block;
//! - `ctor-type-names-own-ctor.ndjson`: `h : (fun _ : T => Nat) T.a`, which names the block's
//!   own constructor `T.a`. Lean's kernel checks constructor types before it declares the
//!   constructors, so it rejects the block (`unknown constant`). Every other check of the
//!   block passes: the field's type reduces to `Nat` (positive, small enough), and the
//!   export's recursor is the one the kernel generates for this constructor type.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};

const NAMES_OWN_CTOR: &str = include_str!("data/ctor-type-names-own-ctor.ndjson");
const NAMES_A_FIELD: &str = include_str!("data/ctor-type-names-a-field.ndjson");

fn check(text: &str, threads: usize) -> Result<(), slean_kernel::CheckError> {
    let ex = slean_export::read_bytes(text.as_bytes(), threads).expect("read the export");
    let opts = CheckOptions {
        threads,
        ..CheckOptions::default()
    };
    check_export_nbe(&ex.store, &ex.decls, &opts).result
}

/// spec 014 FR9: a constructor's type is checked with the block's inductive types visible
/// but not its constructors: one that names a constructor of its own block is rejected (a
/// checker that saw the constructors there would accept it), and the same block with a
/// variable in that place is accepted, at any number of threads.
#[test]
fn nbe_rejects_a_constructor_type_naming_its_own_constructor() {
    for threads in [1, 2, 4] {
        let err = check(NAMES_OWN_CTOR, threads).expect_err("the block must be rejected");
        assert_eq!(err.error.failure, Failure::Reject, "{err}");
        assert!(err.error.msg.contains("T.a"), "{err}");
        check(NAMES_A_FIELD, threads).expect("the valid block must be accepted");
    }
}
