//! spec 002 FR35: ports of Lean's data functions called with counts that Lean counts down one by
//! one. tests/lean/runtime/numbers_past_64_bits.lean compares the same functions with stock Lean on
//! numbers it can compute with; past 2^64 steps only the definitions say what the answer is.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::lean::data::lsp::basic_aux::{
    Position as LspPosition, PositionApi as LspPositionApi,
};
use lean_types::lean::data::position::{FileMap, FileMapApi, Position, PositionApi};
use slean_lean::data::data::lsp_utf16::*;

/// 2^64 + `n`.
fn big(n: u64) -> Nat {
    Nat::from_u64(u64::MAX).add(&nat(1)).add(&nat(n))
}
fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn pos(n: Nat) -> PosRaw {
    PosRaw::mk(n)
}

/// spec 002 FR35: past the end of a text, a step is one byte, one code point and one UTF-16 unit,
/// however many steps there are.
#[test]
fn steps_past_the_end_of_a_text_are_counted_exactly() {
    // 3 code points: 1 + 4 + 2 bytes, 1 + 2 + 1 UTF-16 units.
    let s = LString::new("a𝔸é");
    let units = |n: Nat, off: Nat| codepoint_pos_to_utf16_pos_from(&s, n, pos(off));
    assert_eq!(units(big(3), nat(0)), big(4));
    assert_eq!(units(big(3), nat(1)), big(4));
    // Inside a character no character starts: byte 2, 3 and 4 are one step each, then `é`.
    assert_eq!(units(big(3), nat(2)), big(3));
    assert_eq!(units(big(3), big(9)), big(3));
    assert_eq!(codepoint_pos_to_utf16_pos(&s, big(3)), big(4));
    assert_eq!(
        codepoint_pos_to_utf16_pos_from_aux(&s, big(3), pos(nat(0)), big(0)),
        big(0).add(&big(4))
    );

    let points = |n: Nat, off: Nat| utf16_pos_to_codepoint_pos_from(&s, n, pos(off));
    assert_eq!(points(big(4), nat(0)), big(3));
    assert_eq!(points(big(4), big(1)), big(4));
    assert_eq!(utf16_pos_to_codepoint_pos(&s, big(4)), big(3));
    // One unit wanted, a character of two there: one code point.
    assert_eq!(points(nat(1), nat(1)), nat(1));

    let bytes = |off: Nat, n: Nat| {
        codepoint_pos_to_utf8_pos_from(&s, pos(off), n)
            .byte_idx()
            .clone()
    };
    assert_eq!(bytes(nat(0), big(3)), big(7));
    assert_eq!(bytes(big(1), big(3)), big(1).add(&big(3)));

    let text = FileMap::mk(
        s.clone(),
        LArray::from_vec(vec![pos(nat(0)), pos(nat(7)), pos(nat(7))]),
    );
    let at = |line: Nat, character: Nat| {
        lsp_pos_to_utf8_pos(&text, LspPosition::mk(line, character))
            .byte_idx()
            .clone()
    };
    assert_eq!(at(nat(0), big(4)), big(7));
    assert_eq!(at(big(0), big(4)), big(11));
    let p = lean_pos_to_lsp_pos(text.clone(), Position::mk(big(1), big(3)));
    assert_eq!((p.line(), p.character()), (&big(0), &big(3)));
    let p = lean_pos_to_lsp_pos(text, Position::mk(nat(1), big(3)));
    assert_eq!((p.line(), p.character()), (&nat(0), &big(4)));
}

/// spec 002 FR35: a number of JSON whose power of ten doesn't fit in memory ends the process as Lean's
/// `Nat.pow` does. (Working it out went on for ever.)
#[test]
fn a_power_of_ten_past_memory_ends_the_process() {
    const CHILD: &str = "SLEAN_POW10_CHILD";
    if let Ok(e) = std::env::var(CHILD) {
        let e = Nat::from_u64(e.parse().unwrap());
        let n = slean_lean::data::data::json::shiftl(
            slean_lean::data::data::json::from_nat(nat(1)),
            &e,
        );
        unreachable!(
            "{:?}",
            lean_types::lean::data::json::basic::JsonNumberApi::exponent(&n)
        );
    }
    for e in [1u64 << 32, 9_012_345_612_345_678] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "data_big_numbers::a_power_of_ten_past_memory_ends_the_process",
            ])
            .env(CHILD, e.to_string())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{e}: {stderr}");
        assert!(
            stderr.contains("Nat.pow exponent is too big"),
            "{e}: {stderr}"
        );
    }
}
