//! The Lean Kernel Arena's adversarial preludes (spec 014 FR63, FR64): exports that prove `False`
//! from a forged built-in, each rejected, with one worker and with four; and Lean's own prelude,
//! whose operations stay native and whose `String` types literals.
//!
//! The exports (tests/data/bad-prelude) are the arena's (github.com/leanprover/lean-kernel-arena,
//! Apache 2.0: `tests/bad-prelude/nat-add-native` and the `forged-nat-*` and `str-*-lit` of its
//! pull request #510), lean4export 3.2.0 exports of Lean v4.38.0-rc1:
//! - `nat-add-native`, `forged-nat-{sub,div,shiftleft,beq,mul,gcd,mod,land,xor,pow}-false`: a `Nat`
//!   operation of the built-in's type whose definition is not Lean's (`Nat.add n m := 0`), and `False`
//!   from its native value on literals;
//! - `nat-lor-sampled`: a `Nat.lor` that has Lean's values at some arguments, and others elsewhere;
//! - `str-empty-type-lit`, `str-wrong-ctor-lit`: a `String` without constructors, or with one
//!   without fields, inhabited by a string literal.
//!
//! Three more are slean's, exports of the preludes beside them (`leanexport DivElsewhere -- bad`):
//! - `forged-nat-div-elsewhere` (`DivElsewhere.lean`): a `Nat.div` with Lean's values at some arguments;
//! - `str-of-an-empty-array` (`EmptyString.lean`): a `String` of Lean's shape that has no value, as there's
//!   no `Array`;
//! - `str-byte-longer-than-itself` (`LongerByte.lean`): a `UInt8.ofNat` with a literal in it, by which that
//!   literal's first byte is its own successor.
//!
//! `nat-add-without-an-end` is the arena's `other/nat-lit-add` with another value for `Nat.add`.
//!
//! `nat-native.ndjson.zst` is `NatNative.lean`'s theorems, exported by Lean v4.36.0's `leanexport`
//! (`leanexport NatNative -- add_big … str_lit`): every native operation on numerals that
//! unfolding never reaches (`2^60 * 2^60 = 2^120 := rfl`), and a string literal.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};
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
/// `Err` the failure's message, and whether it's refused or not decided.
fn verdict(text: Vec<u8>, threads: usize) -> Result<(), (Failure, String)> {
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
            tx.send(r.map_err(|e| (e.error.failure(), e.to_string())))
                .ok();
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
        export!("forged-nat-mod-false"),
        export!("forged-nat-land-false"),
        export!("forged-nat-xor-false"),
        export!("forged-nat-pow-false"),
        export!("nat-lor-sampled"),
        export!("forged-nat-div-elsewhere"),
        export!("str-empty-type-lit"),
        export!("str-wrong-ctor-lit"),
    ];
    for (name, text) in bad {
        for threads in [1, 4] {
            match verdict(text.to_vec(), threads) {
                Ok(()) => panic!("{name} (-j {threads}) is accepted"),
                Err((failure, e)) => assert!(
                    failure == Failure::Reject
                        && (e.contains("TypeMismatch") || e.contains("not the built-in type")),
                    "{name} (-j {threads}) is rejected for another reason: {e}"
                ),
            }
        }
    }
}

/// spec 014 FR63: a `Nat.add` that goes on for ever, longer by an argument at each step (`(fun x => x x x) (fun x => x x x)`, which has no type),
/// is refused as stock Lean refuses it, and as soon: what its equations are asked ends by what it copies, too, not only by its steps.
/// (By their number alone it took seven minutes.)
#[test]
fn an_operation_that_grows_for_ever_is_refused_at_once() {
    let (_, text) = export!("nat-add-without-an-end");
    let ex = slean_olean::ndjson::read_bytes(text, 1).expect("read the export");
    let before = std::time::Instant::now();
    let r = check_export_nbe(&ex.store, &ex.decls, &CheckOptions::default()).result;
    let said = r.expect_err("no type");
    assert_eq!(
        (said.name.as_str(), said.error.to_string().as_str()),
        ("Nat.add", "funExpected")
    );
    let took = before.elapsed();
    assert!(took < Duration::from_secs(5), "{took:?}");
}

/// spec 014 FR64: a string literal needs the `String` of a Lean release, not only one of its shape, and the `UInt8.ofNat` of one, which its
/// bytes are made of. Another one may be a later release's, so there's no verdict.
#[test]
fn a_string_of_no_release_is_not_decided() {
    let bad = [
        export!("str-of-an-empty-array"),
        export!("str-byte-longer-than-itself"),
    ];
    for (name, text) in bad {
        for threads in [1, 4] {
            match verdict(text.to_vec(), threads) {
                Ok(()) => panic!("{name} (-j {threads}) is accepted"),
                Err((failure, e)) => assert!(
                    failure == Failure::Decline && e.contains("no Lean version this kernel knows"),
                    "{name} (-j {threads}): {e}"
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
            panic!("nat-native (-j {threads}) is not accepted: {}", e.1);
        }
    }
}

/// spec 014 FR64: a byte array literal is `Array.mk [UInt8.ofNat b, …]`, and its size and its bytes are computed (0 past the last one):
/// four theorems that stock Lean v4.38.0-rc1 accepts, over its own prelude.
#[test]
fn byte_array_literals_are_their_bytes() {
    let z = include_bytes!("data/bad-prelude/byte-array-literals.ndjson.zst");
    let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
    assert_eq!(verdict(text.clone(), 1), Ok(()));
    let text = String::from_utf8(text).expect("text");
    let other = text.replacen(
        r#""byteArrayVal":"0102ff""#,
        r#""byteArrayVal":"0102fe""#,
        1,
    );
    assert_ne!(text, other);
    let (failure, _) = verdict(other.into(), 1).expect_err("another byte");
    assert_eq!(failure, Failure::Reject);
}
