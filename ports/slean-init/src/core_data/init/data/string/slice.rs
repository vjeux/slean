//! Init/Data/String/Slice.lean and the slices' positions of Init/Data/String/Basic.lean (Lean 4,
//! Apache 2.0) (spec 002 FR29), on the slice's bytes. A slice's bounds and its positions are valid
//! by construction (their proofs are erased), so nothing here checks more than memory safety needs.

use crate::core_data::init::prelude::panic_message;
use lean_obj::{LString, Nat, Value};
use lean_types::init::data::string::defs::{Slice, SliceApi, SlicePos, StringPos};
use lean_types::prelude::*;

/// Where the slice starts and ends in its string's bytes.
#[inline(always)]
fn bounds(s: &Slice) -> (usize, usize) {
    let at = |p: &StringPos| p.as_obj().unbox().unwrap_or(0);
    (at(s.start_inclusive()), at(s.end_exclusive()))
}

/// The slice's text.
#[inline]
fn text(s: &Slice) -> &str {
    let (b, e) = bounds(s);
    s.str().as_str().get(b..e).unwrap_or_default()
}

/// The slice's bytes.
#[inline]
pub(super) fn bytes(s: &Slice) -> &[u8] {
    let (b, e) = bounds(s);
    s.str().as_bytes().get(b..e).unwrap_or_default()
}

/// `String.Slice.isNat s`: digits, with `_` only right after a digit, ending in a digit.
#[lean_obj::lean_export("String.Slice.isNat", boxed)]
pub fn slice_is_nat(s: &Slice) -> bool {
    let mut last_was_digit = false;
    for c in text(s).chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `String.Slice.toNat! s`: the decimal number (`_` ignored), else the panic `Nat expected` and 0.
#[lean_obj::lean_export("String.Slice.toNat!", boxed)]
pub fn slice_to_nat_bang(s: &Slice) -> Nat {
    if !slice_is_nat(s) {
        panic_message(
            "PANIC at String.Slice.toNat! Init.Data.String.Slice.Numeric:109:4: Nat expected",
        );
        return Nat::small(0);
    }
    let ten = Nat::small(10);
    text(s)
        .chars()
        .fold(Nat::small(0), |n, c| match c.to_digit(10) {
            Some(d) => n.mul(&ten).add(&Nat::small(d as usize)),
            None => n,
        })
}

/// `String.Slice.trimAscii s`: without the leading and trailing `Char.isWhitespace` characters
/// (space, tab, carriage return, line feed).
#[lean_obj::lean_export("String.Slice.trimAscii")]
pub fn slice_trim_ascii(s: Slice) -> Slice {
    let t = text(&s);
    let ws = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
    let lead = t.len() - t.trim_start_matches(ws).len();
    let trail = t.len() - t.trim_end_matches(ws).len();
    let b = s.start_inclusive().as_obj().unbox().unwrap_or(0);
    let (nb, ne) = if lead == t.len() {
        (b + lead, b + lead)
    } else {
        (b + lead, b + t.len() - trail)
    };
    let pos = |i: usize| StringPos::from_obj(Nat::small(i).into_obj());
    Slice::mk(
        LString::cast_ref(s.str().as_obj()).clone(),
        pos(nb),
        pos(ne),
    )
}

/// A position's offset in the slice (a position is its offset).
#[inline(always)]
fn offset(p: &lean_obj::Obj) -> usize {
    p.unbox().unwrap_or(usize::MAX)
}

#[inline(always)]
fn pos(i: usize) -> lean_obj::Obj {
    Nat::small(i).into_obj()
}

/// The first byte of the character at position `p`, with the string's bytes and its index in them;
/// `None` at the slice's end.
#[inline(always)]
fn lead<'a>(s: &'a Slice, p: &SlicePos) -> Option<(u8, &'a [u8], usize)> {
    let (b, e) = bounds(s);
    let i = b.saturating_add(offset(p.as_obj()));
    if i >= e {
        return None;
    }
    let all = s.str().as_bytes();
    Some((*all.get(i)?, all, i))
}

/// The bytes of a character whose first byte is `c` (`UInt8.utf8ByteSize`).
#[inline(always)]
fn width(c: u8) -> usize {
    match c {
        0..0x80 => 1,
        0x80..0xE0 => 2,
        0xE0..0xF0 => 3,
        0xF0.. => 4,
    }
}

/// The character whose first byte is `c`, at index `i` of `all`. spec 002 FR29: only its own bytes
/// are read: decoding the rest of the slice for each character made walking a slice quadratic
/// (`core::str::from_utf8` was 1.1% of Iris' `Algebra.CMRA` under its style linters, which walk
/// every line).
#[inline(always)]
fn character((c, all, i): (u8, &[u8], usize)) -> char {
    if c < 0x80 {
        c as char
    } else {
        multibyte(all, i)
    }
}

/// The character of two to four bytes at index `i` of `all` (`'A'` where none starts).
#[inline(never)]
fn multibyte(all: &[u8], i: usize) -> char {
    let c = u32::from(all[i]);
    let next = |k: usize| u32::from(all.get(i + k).copied().unwrap_or(0) & 0x3F);
    let code = match all[i] {
        0xC0..0xE0 => (c & 0x1F) << 6 | next(1),
        0xE0..0xF0 => (c & 0x0F) << 12 | next(1) << 6 | next(2),
        0xF0.. => (c & 0x07) << 18 | next(1) << 12 | next(2) << 6 | next(3),
        _ => return 'A',
    };
    char::from_u32(code).unwrap_or('A')
}

/// `String.Pos.Raw.isValidForSlice s p`: `p` starts a character of `s` or is its end.
#[lean_obj::lean_export("String.Pos.Raw.isValidForSlice", boxed)]
pub fn pos_raw_is_valid_for_slice(s: &Slice, p: &lean_types::init::prelude::PosRaw) -> bool {
    let b = bytes(s);
    match offset(p.as_obj()) {
        i if i < b.len() => (b[i] & 0xC0) != 0x80,
        i => i == b.len(),
    }
}

// The functions a loop over a slice's positions calls at each step are inlined into their C
// entries: called, they took their arguments through the stack.

/// `String.Slice.Pos.get? pos`: the character at `pos`, `none` at the end.
#[lean_obj::lean_export("String.Slice.Pos.get?", boxed)]
#[inline(always)]
pub fn slice_pos_get_q(s: &Slice, p: &SlicePos) -> lean_types::Option<lean_types::Boxed<u32>> {
    match lead(s, p) {
        Some(at) => lean_types::Option::some(lean_types::Boxed::new(character(at) as u32)),
        None => lean_types::Option::none(),
    }
}

/// The position after the character at `p`, whose first byte is `c`.
#[inline(always)]
fn after(p: &SlicePos, c: u8) -> SlicePos {
    SlicePos::from_obj(pos(offset(p.as_obj()) + width(c)))
}

<<<<<<< branch
/// `String.Slice.Pos.nextFast pos h` (`Slice.Pos.next`'s runtime form, `@[csimp]
/// next_eq_nextFast`).
#[lean_obj::lean_export("String.Slice.Pos.nextFast", erased = [2], boxed, red_arg(x0 borrowed, x1 borrowed), red_arg_boxed)]
||||||| base
/// `String.Slice.Pos.next pos h`.
#[lean_obj::lean_export("String.Slice.Pos.next", erased = [2], boxed, red_arg(x0 borrowed, x1 borrowed), red_arg_boxed)]
=======
/// `String.Slice.Pos.next pos h`.
#[lean_obj::lean_export("String.Slice.Pos.next", erased = [2], boxed, red_arg(x0 borrowed, x1 borrowed), red_arg_boxed)]
#[inline(always)]
>>>>>>> main
pub fn slice_pos_next(s: &Slice, p: &SlicePos) -> SlicePos {
    after(p, lead(s, p).map_or(0, |(c, ..)| c))
}

/// `String.Slice.Pos.next? pos`: `none` at the end.
#[lean_obj::lean_export("String.Slice.Pos.next?", boxed)]
#[inline(always)]
pub fn slice_pos_next_q(s: &Slice, p: &SlicePos) -> lean_types::Option<SlicePos> {
    match lead(s, p) {
        Some((c, ..)) => lean_types::Option::some(after(p, c)),
        None => lean_types::Option::none(),
    }
}

/// `String.Slice.Pos.nextn p n`: `next` `n` times, stopping at the end.
#[lean_obj::lean_export("String.Slice.Pos.nextn", boxed)]
pub fn slice_pos_nextn(s: &Slice, p: SlicePos, n: Nat) -> SlicePos {
    let b = bytes(s);
    let mut i = offset(p.as_obj());
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    while n > 0 && i < b.len() {
        i += width(b[i]);
        n -= 1;
    }
    SlicePos::from_obj(pos(i))
}

/// `String.Slice.compare s t` (src/Init/Data/String/Slice/Basic.lean): the common prefix's bytes
/// compared (`Pattern.Internal.memcmpSliceCompare`), then the sizes: their bytes,
/// lexicographically.
#[lean_obj::lean_export("String.Slice.compare", boxed, ret_repr = u8)]
pub fn slice_compare(s: &Slice, t: &Slice) -> lean_types::init::data::ord::basic::Ordering {
    use lean_types::init::data::ord::basic::Ordering;
    match bytes(s).cmp(bytes(t)) {
        std::cmp::Ordering::Less => Ordering::Lt,
        std::cmp::Ordering::Equal => Ordering::Eq,
        std::cmp::Ordering::Greater => Ordering::Gt,
    }
}

/// `String.Slice.blt s t`: whether `s` is lexicographically smaller than `t` (`decide (s.copy <
/// t.copy)`, through `Pattern.Internal.memcmpSliceLt`): their bytes, lexicographically, as UTF-8
/// orders code points.
#[lean_obj::lean_export("String.Slice.blt", boxed)]
pub fn slice_blt(s: &Slice, t: &Slice) -> bool {
    bytes(s) < bytes(t)
}

/// `String.Slice.instDecidableLT s t`: `s.blt t`.
#[lean_obj::lean_export("String.Slice.instDecidableLT", boxed)]
pub fn slice_inst_decidable_lt(s: &Slice, t: &Slice) -> bool {
    slice_blt(s, t)
}

/// `String.Slice.instDecidableLE s t`: `¬ t < s`.
#[lean_obj::lean_export("String.Slice.instDecidableLE", boxed)]
pub fn slice_inst_decidable_le(s: &Slice, t: &Slice) -> bool {
    !slice_blt(t, s)
}

/// `String.Slice.instMax`'s `max` (`_lam_0`, `maxOfLe`): `s` when `t ≤ s`, else `t`.
#[lean_obj::lean_export("String.Slice.instMax._lam_0", boxed)]
pub fn slice_inst_max_lam_0(s: &Slice, t: &Slice) -> Slice {
    if slice_inst_decidable_le(t, s) {
        s.clone()
    } else {
        t.clone()
    }
}

/// `String.Slice.instMin`'s `min` (`_lam_0`, `minOfLe`): `s` when `s ≤ t`, else `t`.
#[lean_obj::lean_export("String.Slice.instMin._lam_0", boxed)]
pub fn slice_inst_min_lam_0(s: &Slice, t: &Slice) -> Slice {
    if slice_inst_decidable_le(s, t) {
        s.clone()
    } else {
        t.clone()
    }
}

/// `String.Slice.subslice! s newStart newEnd` (Init/Data/String/Subslice.lean): the subslice
/// between the two positions; when `newStart > newEnd`, its panic and `default` (the end position
/// twice).
#[lean_obj::lean_export("String.Slice.subslice!", boxed)]
pub fn subslice_bang(
    s: &Slice,
    new_start: SlicePos,
    new_end: SlicePos,
) -> lean_types::init::data::string::subslice::Subslice {
    use lean_types::init::data::string::subslice::Subslice;
    if offset(new_start.as_obj()) <= offset(new_end.as_obj()) {
        return Subslice::from_obj(
            lean_obj::Obj::new_ctor(0, [new_start.into_obj(), new_end.into_obj()], 0).finish(),
        );
    }
    let end = pos(bytes(s).len());
    let default = lean_obj::Obj::new_ctor(0, [end.clone(), end], 0).finish();
    Subslice::from_obj(lean_obj::lean_h::panic_fn_borrowed(
        &default,
        LString::new(
            "PANIC at String.Slice.subslice! Init.Data.String.Subslice:128:4: Trying to construct \
             a degenerate subslice",
        ),
    ))
}

// ---- spec 002 FR28: slice functions slean's Rust calls ----

/// `String.Slice.Pos.get! pos` (Init/Data/String/Basic.lean): the character at `pos`; at the end,
/// the panic and `'A'` (`Char`'s default).
#[lean_obj::lean_export("String.Slice.Pos.get!", boxed)]
#[inline(always)]
pub fn slice_pos_get_bang(s: &Slice, p: &SlicePos) -> char {
    match lead(s, p) {
        Some(at) => character(at),
        None => no_character(),
    }
}

/// `get!`'s panic at the end position, and `Char`'s default.
#[cold]
fn no_character() -> char {
    let d = lean_obj::lean_h::panic_fn_borrowed(
        &lean_obj::Obj::boxed('A' as usize),
        LString::new(
            "PANIC at String.Slice.Pos.get! Init.Data.String.Basic:1218:29: Cannot retrieve \
             character at end position",
        ),
    );
    d.unbox()
        .and_then(|c| char::from_u32(c as u32))
        .unwrap_or('A')
}

/// `String.Slice.Pos.next! pos` (Init/Data/String/Basic.lean): the position after its character;
/// at the end, the panic and the start (`s.Pos`'s default).
#[lean_obj::lean_export("String.Slice.Pos.next!", boxed)]
#[inline(always)]
pub fn slice_pos_next_bang(s: &Slice, p: &SlicePos) -> SlicePos {
    match lead(s, p) {
        Some((c, ..)) => after(p, c),
        None => no_next(),
    }
}

/// `next!`'s panic at the end position, and the start position.
#[cold]
fn no_next() -> SlicePos {
    SlicePos::from_obj(lean_obj::lean_h::panic_fn_borrowed(
        &pos(0),
        LString::new(
            "PANIC at String.Slice.Pos.next! Init.Data.String.Basic:2156:29: Cannot advance the \
             end position",
        ),
    ))
}

/// `String.Slice.pos! s off` (Init/Data/String/Basic.lean): `off` when it starts a character of
/// `s` or is its end, else the panic and the start.
#[lean_obj::lean_export("String.Slice.pos!", boxed)]
pub fn slice_pos_bang(s: &Slice, off: &lean_types::init::prelude::PosRaw) -> SlicePos {
    if pos_raw_is_valid_for_slice(s, off) {
        return SlicePos::from_obj(off.as_obj().clone());
    }
    SlicePos::from_obj(lean_obj::lean_h::panic_fn_borrowed(
        &pos(0),
        LString::new(
            "PANIC at String.Slice.pos! Init.Data.String.Basic:1681:4: Offset is not at a valid \
             UTF-8 character boundary",
        ),
    ))
}

/// `String.Slice.beq s₁ s₂`: the same bytes (`Internal.memcmpSlice` over equal sizes).
#[lean_obj::lean_export("String.Slice.beq", boxed)]
pub fn slice_beq(a: &Slice, b: &Slice) -> bool {
    bytes(a) == bytes(b)
}

/// `String.Slice.instHAppend`'s `s ++ t` (`_lam_0`): the string with the slice's text appended.
#[lean_obj::lean_export("String.Slice.instHAppend._lam_0", boxed)]
pub fn slice_inst_happend_lam(s: lean_obj::Obj, t: &lean_obj::Obj) -> lean_obj::Obj {
    let text = crate::core_data::init::data::string::basic::string_slice_copy(Slice::cast_ref(t));
    LString::from_obj(s).append(text.as_str()).into_obj()
}

/// `String.Slice.instToFormat`'s `format s` (`_lam_0`): `Format.text s.copy`.
#[lean_obj::lean_export("String.Slice.instToFormat._lam_0", boxed)]
pub fn slice_inst_to_format_lam(s: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let text = crate::core_data::init::data::string::basic::string_slice_copy(Slice::cast_ref(s));
    Format::text(text).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_string_slice_beq_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_beq___boxed" / 2;
        pap fn p_l_string_slice_hash_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_hash___boxed" / 1;
        pap fn p_l_string_slice_insthappend_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_instHAppend___lam__0___boxed" / 2;
        pap fn p_l_string_slice_compare_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_compare___boxed" / 2;
        pap fn p_l_string_slice_insttoformat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_instToFormat___lam__0___boxed" / 1;
        pap fn p_l_string_slice_tostring_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_toString___boxed" / 1;
        pap fn p_l_string_slice_instmax_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_instMax___lam__0___boxed" / 2;
        pap fn p_l_string_slice_instmin_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_Slice_instMin___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("panic._at_.String.Slice.Pos.get!.spec_0._boxed_const_1", module = "Init.Data.String.Basic")] pub c_l_panic_at_00string_slice_pos_get_x21_spec_0_boxed_const_1 "panic._at_.String.Slice.Pos.get!.spec_0._boxed_const_1" = { let x_1 = 65u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instBEq", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instbeq "String.Slice.instBEq" = { obj(p_l_string_slice_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instHAppend", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_insthappend "String.Slice.instHAppend" = { obj(p_l_string_slice_insthappend_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instHashable", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_insthashable "String.Slice.instHashable" = { obj(p_l_string_slice_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instLE", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instle "String.Slice.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instLT", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instlt "String.Slice.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instMax", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instmax "String.Slice.instMax" = { obj(p_l_string_slice_instmax_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instMin", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instmin "String.Slice.instMin" = { obj(p_l_string_slice_instmin_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instOrd", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_instord "String.Slice.instOrd" = { obj(p_l_string_slice_compare_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instToFormat", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_insttoformat "String.Slice.instToFormat" = { obj(p_l_string_slice_insttoformat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instToString", module = "Init.Data.String.Slice.Basic")] pub c_l_string_slice_insttostring "String.Slice.instToString" = { obj(p_l_string_slice_tostring_boxed_0()) } }
}
