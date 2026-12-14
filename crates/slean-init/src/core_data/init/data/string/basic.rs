//! Init/Data/String/Basic.lean (Lean 4, Apache 2.0): decoding UTF-8, positions and slices
//! (spec 002 FR29). Its `@[extern]` functions (`validateUTF8`, `Pos.Raw.next`/`prev`/`extract`) are
//! the runtime's natives already.

use lean_obj::{LByteArray, LString, Nat, Value};
use lean_types::ByteArray;
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos, StringPosApi};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::prelude::*;
use slean_rt::slean_rt_std::string as rt_string;

type LOption<T> = lean_types::Option<T>;

fn bytes(a: &ByteArray) -> &[u8] {
    LByteArray::cast_ref(a.as_obj()).as_slice()
}

/// `String.fromUTF8? a`: the string, when `a` is valid UTF-8.
pub fn string_from_utf8_q(a: ByteArray) -> LOption<LString> {
    match std::str::from_utf8(bytes(&a)) {
        Ok(s) => LOption::some(LString::new(s)),
        Err(_) => LOption::none(),
    }
}

/// `String.fromUTF8! a`: the string, else the panic `invalid UTF-8 string` and `""`.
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

/// `String.Slice.copy s`: the slice's text.
pub fn string_slice_copy(s: &Slice) -> LString {
    rt_string::utf8_extract(
        s.str(),
        s.start_inclusive().offset().byte_idx(),
        s.end_exclusive().offset().byte_idx(),
    )
}

/// `String.pos! s off`: `off` when it is a character boundary of `s` (its end included), else
/// the panic of `String.Slice.pos!` and the start.
pub fn string_pos_bang(s: LString, off: &PosRaw) -> StringPos {
    let b = s.as_bytes();
    let valid = match off.byte_idx().to_small() {
        Some(i) if i < b.len() => b[i] & 0xc0 != 0x80,
        Some(i) => i == b.len(),
        None => false,
    };
    if valid {
        return StringPos::mk(off.clone());
    }
    let p = lean_obj::lean_h::panic_fn_borrowed(
        Nat::small(0).as_obj(),
        LString::new(
            "PANIC at String.Slice.pos! Init.Data.String.Basic:1586:4: Offset is not at a valid \
             UTF-8 character boundary",
        ),
    );
    StringPos::from_obj(p)
}

/// `String.firstDiffPos a b`: the first byte position where the characters differ, or the end of
/// the shorter string.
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
        i += rt_string::utf8_width(x[i]);
    }
    PosRaw::mk(Nat::small(i))
}
