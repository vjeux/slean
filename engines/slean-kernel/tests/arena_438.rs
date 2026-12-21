//! The Lean Kernel Arena's Lean 4.38 tests the kernel's checks of an export's own built-ins
//! answer (spec 014 FR62–FR66), with one worker and with four.
//!
//! The exports (tests/data/arena-438) are the arena's (github.com/leanprover/lean-kernel-arena,
//! Apache 2.0), lean4export 3.2.0's format (Lean v4.38.0-rc1); the larger ones are compressed
//! with zstd:
//! - `nat-add-native` (`tests/bad-prelude`) and the `forged-nat-*` of its pull request #510: a
//!   `Nat.add`, `Nat.sub`, `Nat.div`, `Nat.shiftLeft` or `Nat.beq` of the right type whose
//!   definition is not Lean's, and a proof of `False` from its native value on literals;
//! - `str-empty-type-lit` and `str-wrong-ctor-lit` (#510): a `String` without constructors, or
//!   with one constructor without fields, inhabited by a string literal;
//! - `nested-in-nonuniform` (`tests/bugs`): a container rejected for a non-uniform parameter, and
//!   a nested inductive over it whose auxiliary types never end;
//! - `nat-shift-huge` and `str-lit-utf8` (`tests/bugs`): Lean's prelude, whose `Nat.shiftRight`
//!   by 2^64 and string literals must stay native (the checks' positive controls);
//! - `106_levelImaxRightOne` (`tests/renovation`): `imax u 1`, equal to `max u 1` only by
//!   canonical forms.
//! - `unit-like-eta-nested` (`tests/perf`): `∀ x y : S22, x = y`, where `S0` has a field of
//!   `Unit` and `S (k+1)` two fields of `S k`, all unit-like: deciding so field by field visits
//!   2²² leaves unless each `S k`'s answer is remembered (spec 014 FR72).

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;
use std::sync::mpsc;
use std::time::Duration;

macro_rules! export {
    ($name:literal) => {
        (
            $name,
            include_bytes!(concat!("data/arena-438/", $name, ".ndjson")).as_slice(),
        )
    };
}

macro_rules! zst {
    ($name:literal) => {
        (
            $name,
            include_bytes!(concat!("data/arena-438/", $name, ".ndjson.zst")).as_slice(),
        )
    };
}

/// The kernel's verdict on `text` with `threads` workers, in at most 30 seconds (the arena's
/// timeout for `nested-in-nonuniform`): `Ok` accepted, `Err` the failure's message.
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
    rx.recv_timeout(Duration::from_secs(30))
        .expect("the check terminates")
}

/// spec 014 FR63, FR64, FR66: each export proving `False` from a forged built-in, or looping
/// over a rejected container, is rejected, with one worker and with four.
#[test]
fn forged_builtins_and_endless_nesting_are_rejected() {
    let bad = [
        export!("nat-add-native"),
        export!("forged-nat-sub-false"),
        export!("forged-nat-div-false"),
        export!("forged-nat-shiftleft-false"),
        export!("forged-nat-beq-false"),
        export!("str-empty-type-lit"),
        export!("str-wrong-ctor-lit"),
        export!("nested-in-nonuniform"),
    ];
    for (name, text) in bad {
        for threads in [1, 4] {
            let r = verdict(text.to_vec(), threads);
            assert!(r.is_err(), "{name} (-j {threads}) is accepted");
        }
    }
}

/// spec 014 FR62, FR63, FR64: Lean's own prelude keeps its native operations and string
/// literals (a huge shift computes natively), and `imax u 1 ≡ max u 1`, with one worker and
/// with four.
#[test]
fn leans_prelude_and_levels_are_accepted() {
    let good = [
        zst!("nat-shift-huge"),
        zst!("str-lit-utf8"),
        zst!("106_levelImaxRightOne"),
    ];
    for (name, z) in good {
        let text = zstd::decode_all(z).expect("decompress the export");
        for threads in [1, 4] {
            if let Err(e) = verdict(text.clone(), threads) {
                panic!("{name} (-j {threads}) is not accepted: {e}");
            }
        }
    }
}

/// spec 014 FR72: a structure nested 22 deep in unit-like structures of two fields is decided
/// unit-like once per type, not once per leaf of its 2²² (the arena's `perf/unit-like-eta-nested`:
/// 0.8 s in a release build before, under a millisecond after; a debug build visiting every leaf
/// takes far more than the 10 seconds allowed here).
#[test]
fn a_nested_unit_like_structure_is_decided_once_per_type() {
    let (name, z) = zst!("unit-like-eta-nested");
    let text = zstd::decode_all(z).expect("decompress the export");
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(&text, 2).expect("read the export");
            let opts = CheckOptions {
                threads: 1,
                ..CheckOptions::default()
            };
            let r = check_export_nbe(&ex.store, &ex.decls, &opts).result;
            tx.send(r.map_err(|e| e.to_string())).ok();
        })
        .expect("spawn");
    let r = rx
        .recv_timeout(Duration::from_secs(10))
        .expect("the check ends in 10 seconds");
    assert_eq!(r, Ok(()), "{name} is accepted");
}
