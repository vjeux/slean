//! The Lean Kernel Arena's adversarial preludes (spec 014 FR63, FR64): exports that prove `False`
//! from a forged built-in, each rejected, with one worker and with four; and Lean's own prelude,
//! whose operations stay native and whose `String` types literals.
//!
//! The exports (tests/data/bad-prelude) are the arena's (github.com/leanprover/lean-kernel-arena,
//! Apache 2.0: `tests/bad-prelude/nat-add-native` and the `forged-nat-*` and `str-*-lit` of its
//! pull request #510), lean4export 3.2.0 exports of Lean v4.38.0-rc1 brought to 3.1.0's format
//! (the five inductive flags dropped, `isReflexive` as Lean's kernel computes it):
//! - `nat-add-native`, `forged-nat-{sub,div,shiftleft,beq,mul,gcd}-false`: a `Nat` operation of
//!   the built-in's type whose definition is not Lean's (`Nat.add n m := 0`), and `False` from its
//!   native value on literals;
//! - `str-empty-type-lit`, `str-wrong-ctor-lit`: a `String` without constructors, or with one
//!   without fields, inhabited by a string literal.
//!
//! `nat-native.ndjson.zst` is `NatNative.lean`'s theorems, exported by Lean v4.36.0's `leanexport`
//! (`leanexport NatNative -- add_big … str_lit`): every native operation on numerals that
//! unfolding never reaches (`2^60 * 2^60 = 2^120 := rfl`), and a string literal.

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;
use std::sync::mpsc;
use std::time::Duration;

macro_rules! export {
    ($name:literal) => {
        (
            $name,
            include_bytes!(concat!("data/bad-prelude/", $name, ".ndjson")).as_slice(),
        )
    };
}

/// The kernel's verdict on `text` with `threads` workers, in at most 60 seconds: `Ok` accepted,
/// `Err` the failure's message.
fn verdict(text: Vec<u8>, threads: usize) -> Result<(), String> {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(&text, 2).expect("read the export");
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            let r = check_export_nbe(&ex.store, &ex.decls, &opts).result;
            tx.send(r.map_err(|e| e.to_string())).ok();
        })
        .expect("spawn");
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR63, FR64: each export proving `False` from a forged `Nat` operation or `String` is
/// rejected, at its proof of `False` (or its literal), with one worker and with four.
#[test]
fn forged_builtins_are_rejected() {
    let bad = [
        export!("nat-add-native"),
        export!("forged-nat-sub-false"),
        export!("forged-nat-div-false"),
        export!("forged-nat-shiftleft-false"),
        export!("forged-nat-beq-false"),
        export!("forged-nat-mul-false"),
        export!("forged-nat-gcd-false"),
        export!("str-empty-type-lit"),
        export!("str-wrong-ctor-lit"),
    ];
    for (name, text) in bad {
        for threads in [1, 4] {
            match verdict(text.to_vec(), threads) {
                Ok(()) => panic!("{name} (-j {threads}) is accepted"),
                Err(e) => assert!(
                    e.contains("type mismatch") || e.contains("not the built-in type"),
                    "{name} (-j {threads}) is rejected for another reason: {e}"
                ),
            }
        }
    }
}

/// spec 014 FR63, FR64: Lean's own prelude keeps every native operation (each theorem needs one
/// on numerals far past unfolding) and types its string literals, with one worker and with four.
#[test]
fn leans_prelude_stays_native() {
    let z = include_bytes!("data/bad-prelude/nat-native.ndjson.zst");
    let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
    for threads in [1, 4] {
        if let Err(e) = verdict(text.clone(), threads) {
            panic!("nat-native (-j {threads}) is not accepted: {e}");
        }
    }
}
