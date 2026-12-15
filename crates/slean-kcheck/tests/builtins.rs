//! Literals stand for the built-in `Nat` and `String`, and the quotient package's names are its
//! own (spec 014 FR20).
//!
//! The exports are adversarial tests of gruszka (github.com/jasisz/gruszka, `tests/adv`, commit
//! 5f61b5dc, MIT OR Apache-2.0), lean4export's format:
//! - `bad_issue5_*`: a `Nat` or `String` that is not the built-in inductive type (a proposition
//!   `False`, safe or unsafe; missing; a `Nat` whose `Nat.succ` is a definition), and a theorem
//!   of `False` (or an unsafe use) proved by a literal;
//! - `bad_m24s_quot_*`: a name of the quotient package declared as something else (an axiom
//!   `Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind`; a definition `Quot`), the last using the
//!   quotient rule on its own `Quot` to prove `0 = 1`;
//! - `good_issue5_nat_literals`: literals of the built-in `Nat`, accepted.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckError, CheckOptions, check_export_with};
use std::sync::mpsc;
use std::time::Duration;

macro_rules! export {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("data/gruszka/", $name, ".ndjson")),
        )
    };
}

const BAD: &[(&str, &str)] = &[
    export!("bad_issue5_nat_missing"),
    export!("bad_issue5_nat_safe_def"),
    export!("bad_issue5_nat_succ_not_ctor"),
    export!("bad_issue5_string_missing"),
    export!("bad_issue5_string_safe_def"),
    export!("bad_issue5_unsafe_nat"),
    export!("bad_issue5_unsafe_nat_explicit"),
    export!("bad_issue5_unsafe_string"),
    export!("bad_m24s_quot_axiom_ctor"),
    export!("bad_m24s_quot_axiom_ind"),
    export!("bad_m24s_quot_axiom_lift"),
    export!("bad_m24s_quot_axiom_type"),
    export!("bad_m24s_quot_def_type_kind"),
    export!("bad_m24s_quot_def_zero_eq_one"),
];

const GOOD: &[(&str, &str)] = &[export!("good_issue5_nat_literals")];

/// The verdict of the evaluation-based kernel (`nbe`) or of the reference port.
fn verdict(text: &'static str, nbe: bool) -> Result<(), CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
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
        })
        .expect("spawn");
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR20: a literal of a `Nat` or `String` that is not the built-in, and a name of the
/// quotient package declared as anything but its quotient constant, are rejected by both
/// kernels: no theorem of `False` or `0 = 1` gets through.
#[test]
fn literals_and_quotients_need_the_built_ins() {
    for &(name, text) in BAD {
        for nbe in [true, false] {
            let r = verdict(text, nbe);
            assert!(r.is_err(), "{name} (nbe = {nbe}) is accepted");
        }
    }
}

/// spec 014 FR20: literals of the built-in `Nat` are accepted by both kernels.
#[test]
fn literals_of_the_built_ins_are_accepted() {
    for &(name, text) in GOOD {
        for nbe in [true, false] {
            let r = verdict(text, nbe);
            assert!(r.is_ok(), "{name} (nbe = {nbe}): {r:?}");
        }
    }
}
