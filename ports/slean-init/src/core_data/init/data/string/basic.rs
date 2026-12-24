//! Init/Data/String/Basic.lean (Lean 4, Apache 2.0): decoding UTF-8, positions and slices
//! (spec 002 FR29). Its `@[extern]` functions (`validateUTF8`, `Pos.Raw.next`/`prev`/`extract`) are
//! the runtime's natives already.

use lean_obj::{LByteArray, LString, Nat, Value};
use lean_types::ByteArray;
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos, StringPosApi};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::prelude::*;
use slean_rt::string as rt_string;

type LOption<T> = lean_types::Option<T>;

fn bytes(a: &ByteArray) -> &[u8] {
    LByteArray::cast_ref(a.as_obj()).as_slice()
}

/// `String.fromUTF8? a`: the string, when `a` is valid UTF-8.
#[lean_obj::lean_export("String.fromUTF8?")]
pub fn string_from_utf8_q(a: ByteArray) -> LOption<LString> {
    match std::str::from_utf8(bytes(&a)) {
        Ok(s) => LOption::some(LString::new(s)),
        Err(_) => LOption::none(),
    }
}

/// `String.fromUTF8! a`: the string, else the panic `invalid UTF-8 string` and `""`.
#[lean_obj::lean_export("String.fromUTF8!")]
pub fn string_from_utf8_bang(a: ByteArray) -> LString {
    match std::str::from_utf8(bytes(&a)) {
        Ok(s) => LString::new(s),
        Err(_) => LString::from_obj(lean_obj::lean_h::panic_fn_borrowed(
            LString::new("").as_obj(),
            LString::new(
                "PANIC at String.fromUTF8! Init.Data.String.Basic:193:46: invalid UTF-8 string",
            ),
        )),
    }
}

/// `String.Slice.copy s`: the slice's text (`String.extract`, which is `lean_string_utf8_extract` in this version: an end inside a
/// character counts as the text's end, and a start inside one gives no text).
#[lean_obj::lean_export("String.Slice.toString", boxed)]
#[lean_obj::lean_export("String.Slice.copy", boxed)]
pub fn string_slice_copy(s: &Slice) -> LString {
    rt_string::utf8_extract(
        s.str(),
        s.start_inclusive().offset().byte_idx(),
        s.end_exclusive().offset().byte_idx(),
    )
}

/// `String.pos! s off`: `off` when it is a character boundary of `s` (its end included), else
/// the panic of `String.Slice.pos!` and the start.
#[lean_obj::lean_export("String.pos!", boxed)]
pub fn string_pos_bang(s: LString, off: &PosRaw) -> StringPos {
    let b = s.as_bytes();
    let valid = match off.byte_idx().to_small() {
        Some(i) if i < b.len() => slean_base::utf8::starts(b[i]),
        Some(i) => i == b.len(),
        None => false,
    };
    if valid {
        return StringPos::mk(off.clone());
    }
    let p = lean_obj::lean_h::panic_fn_borrowed(
        Nat::small(0).as_obj(),
        LString::new(
            "PANIC at String.Slice.pos! Init.Data.String.Basic:1661:4: Offset is not at a valid \
             UTF-8 character boundary",
        ),
    );
    StringPos::from_obj(p)
}

/// `String.firstDiffPos a b`: the first byte position where the characters differ, or the end of
/// the shorter string.
#[lean_obj::lean_export("String.firstDiffPos", boxed)]
pub fn string_first_diff_pos(a: &LString, b: &LString) -> PosRaw {
    let (x, y) = (a.as_bytes(), b.as_bytes());
    let stop = x.len().min(y.len());
    let mut i = 0;
    while i < stop {
        let ca = rt_string::utf8_get(a, &Nat::small(i));
        let cb = rt_string::utf8_get(b, &Nat::small(i));
        if ca != cb {
            break;
        }
        i += slean_base::utf8::width(x[i]);
    }
    PosRaw::mk(Nat::small(i))
}

/// `String.Internal.offsetOfPosImpl s pos` (`lean_string_offsetofpos`,
/// `String.Pos.Raw.offsetOfPos`): how many characters start before byte `pos`, at most the
/// string's length (`offsetOfPosAux` walks from 0 by `Pos.Raw.next`, so only character starts
/// count, and a position inside a character counts that character).
#[lean_obj::lean_export("String.Internal.offsetOfPosImpl", symbol = "lean_string_offsetofpos")]
pub fn string_offset_of_pos_impl(s: LString, pos: PosRaw) -> Nat {
    let t = s.as_str();
    let n = match pos.byte_idx().to_u64() {
        Some(p) => t
            .char_indices()
            .take_while(|&(b, _)| (b as u64) < p)
            .count(),
        None => t.chars().count(),
    };
    Nat::small(n)
}

#[cfg(test)]
mod offset_of_pos_tests {
    use super::*;

    /// spec 002 FR29: `String.Pos.Raw.offsetOfPos`'s documented examples
    /// (`lean_string_offsetofpos`): a byte inside a multi-byte character counts it, a position
    /// past the end gives the length.
    #[test]
    fn offset_of_pos_counts_the_characters_before() {
        let at = |p: usize| {
            string_offset_of_pos_impl(LString::new("L∃∀N"), PosRaw::mk(Nat::small(p))).to_u64()
        };
        for (p, n) in [(0, 0), (1, 1), (2, 2), (4, 2), (5, 3), (50, 4)] {
            assert_eq!(at(p), Some(n), "offsetOfPos ⟨{p}⟩");
        }
    }
}

/// `String.decLE a b`: `¬ b < a` (strings ordered by characters, which UTF-8's byte order keeps).
#[lean_obj::lean_export("String.decLE", boxed)]
pub fn string_dec_le(a: &lean_obj::LString, b: &lean_obj::LString) -> bool {
    !(b.as_bytes() < a.as_bytes())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLE", module = "Init.Data.String.Basic")] pub c_l_string_instle "String.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLT", module = "Init.Data.String.Basic")] pub c_l_string_instlt "String.instLT" = { boxed(0) } }
}
