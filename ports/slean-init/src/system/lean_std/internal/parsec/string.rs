//! `Std.Internal.Parsec.String` (src/Std/Internal/Parsec/String.lean): a parser's input is a
//! string with a byte position in it (`(s : String) × s.Pos`).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::core::{Sigma, SigmaApi as _};
use lean_types::init::data::string::defs::StringPos;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean_std::internal::parsec::basic::{
    Error, ErrorApi as _, ErrorView, ParseResult, ParseResultApi as _, ParseResultView,
};

/// The byte offset of `p`, a position of `s` (one that isn't, which only `unsafe` code makes, is taken for the end).
pub(crate) fn offset(s: &LString, p: &Obj) -> usize {
    Nat::cast_ref(p).cut().min(s.as_bytes().len())
}

pub(crate) fn position(n: usize) -> StringPos {
    StringPos::from_obj(Nat::from_u64(n as u64).into_obj())
}

/// `Std.Internal.Parsec.Error`'s `ToString`: `unexpected end of input`, or the message.
pub(crate) fn error_text(e: &Error) -> String {
    match e.view() {
        ErrorView::Eof => "unexpected end of input".to_string(),
        ErrorView::Other { s } => s.as_str().to_string(),
    }
}

/// `skipWs it` (private): the position past the tabs, line feeds, carriage returns and spaces at
/// `it`; `it` itself when there are none.
#[lean_obj::lean_export(
    "_private.Std.Internal.Parsec.String.0.Std.Internal.Parsec.String.skipWs",
    boxed
)]
pub fn skip_ws(s: &LString, it: StringPos) -> StringPos {
    let bytes = s.as_bytes();
    let start = offset(s, it.as_obj());
    let mut i = start;
    while i < bytes.len() && matches!(bytes[i], b'\t' | b'\n' | b'\r' | b' ') {
        i += 1;
    }
    if i == start { it } else { position(i) }
}

/// `Std.Internal.Parsec.String.Parser.run p s`: `p` from the start of `s`; its value, or
/// `offset N: <error>` with the byte offset where it failed.
#[lean_obj::lean_export("Std.Internal.Parsec.String.Parser.run", erased = [0], red_arg(x1, x2))]
pub fn parser_run(p: Obj, s: LString) -> Except<LString, Obj> {
    let it = Sigma::<LString, StringPos>::mk(s, position(0));
    let r = ParseResult::<Obj, Obj>::from_obj(Closure::from_obj(p).into_apply1(it.into_obj()));
    match r.view() {
        ParseResultView::Success { res, .. } => Except::ok(res.clone()),
        ParseResultView::Error { pos, err } => {
            let at = Sigma::<LString, StringPos>::cast_ref(pos).snd();
            let msg = format!("offset {}: {}", Nat::cast_ref(at.as_obj()), error_text(err));
            Except::error(LString::new(&msg))
        }
    }
}

/// `Std.Internal.Parsec.String.pstring s`: `s` when the input continues with it (the position
/// moved past it), else `expected: <s>` where the input stands.
#[lean_obj::lean_export("Std.Internal.Parsec.String.pstring")]
pub fn pstring(
    s: LString,
    it: Sigma<LString, StringPos>,
) -> ParseResult<LString, Sigma<LString, StringPos>> {
    let at = offset(it.fst(), it.snd().as_obj());
    let rest = it.fst().as_bytes().get(at..).unwrap_or(&[]);
    if rest.starts_with(s.as_bytes()) {
        let next = Sigma::mk(it.fst().clone(), position(at + s.as_str().len()));
        ParseResult::success(next, s)
    } else {
        let msg = LString::new("expected: ").append_string(&s);
        ParseResult::error(it, Error::other(msg))
    }
}

// `instance : Input (Sigma String.Pos) Char String.Pos.Raw` (String.lean): its fields, in order
// (the compiler's `_lam_0` .. `_lam_5`). An iterator is the string and a valid position on it (its
// byte offset); `next!` and `get!` are String.Slice.Pos's (Init/Data/String/Basic.lean), which
// panic at the end position.

/// The iterator's string and byte offset.
fn iterator(it: &Obj) -> (&LString, usize) {
    let c = it.ctor().expect("a Sigma String.Pos");
    let s = LString::cast_ref(c.field(0));
    (s, offset(s, c.field(1)))
}

/// The character at a valid position before the end.
fn char_at(s: &LString, i: usize) -> Option<char> {
    s.as_str().get(i..).and_then(|t| t.chars().next())
}

/// `⟨s, p⟩`.
fn with_position(s: &LString, p: usize) -> Obj {
    Obj::new_ctor(0, [s.clone().into_obj(), position(p).into_obj()], 0).finish()
}

/// `pos it := it.2.offset`.
#[lean_obj::lean_export(
    "Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_0",
    boxed
)]
pub fn inst_input_sigma_string_pos_char_raw_lam_0(it: &Obj) -> Obj {
    it.ctor().expect("a Sigma String.Pos").field(1).clone()
}

/// `next it := ⟨it.1, it.2.next!⟩`: past the character; at the end, `Slice.Pos.next!`'s panic and
/// the default position (the start).
#[lean_obj::lean_export("Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_1")]
pub fn inst_input_sigma_string_pos_char_raw_lam_1(it: Obj) -> Obj {
    let (s, i) = iterator(&it);
    match char_at(s, i) {
        Some(c) => with_position(s, i + c.len_utf8()),
        None => {
            lean_obj::lean_h::panic_fn_borrowed(
                position(0).as_obj(),
                LString::new(
                    "PANIC at String.Slice.Pos.next! Init.Data.String.Basic:1573:29: Cannot \
                     advance the end position",
                ),
            );
            with_position(s, 0)
        }
    }
}

/// `curr it := it.2.get!`: the character; at the end, `Slice.Pos.get!`'s panic and `default`
/// (`'A'`).
#[lean_obj::lean_export(
    "Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_2",
    boxed
)]
pub fn inst_input_sigma_string_pos_char_raw_lam_2(it: &Obj) -> u32 {
    let (s, i) = iterator(it);
    match char_at(s, i) {
        Some(c) => u32::from(c),
        None => {
            lean_obj::lean_h::panic_fn_borrowed(
                &Obj::boxed(65),
                LString::new(
                    "PANIC at String.Slice.Pos.get! Init.Data.String.Basic:1181:29: Cannot \
                     retrieve character at end position",
                ),
            );
            65
        }
    }
}

/// `hasNext it := ¬it.2.IsAtEnd`: the position is before the end.
#[lean_obj::lean_export(
    "Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_3",
    boxed
)]
pub fn inst_input_sigma_string_pos_char_raw_lam_3(it: &Obj) -> u8 {
    let (s, i) = iterator(it);
    u8::from(i < s.as_str().len())
}

/// `next' it h := ⟨it.1, it.2.next h⟩`: past the character (not at the end, by `h`).
#[lean_obj::lean_export("Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_4", erased = [1])]
pub fn inst_input_sigma_string_pos_char_raw_lam_4(it: Obj) -> Obj {
    let (s, i) = iterator(&it);
    let len = char_at(s, i).map_or(0, char::len_utf8);
    with_position(s, i + len)
}

/// `curr' it h := it.2.get h`: the character (not at the end, by `h`).
#[lean_obj::lean_export("Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw._lam_5", erased = [1], boxed)]
pub fn inst_input_sigma_string_pos_char_raw_lam_5(it: &Obj) -> u32 {
    let (s, i) = iterator(it);
    char_at(s, i).map_or(65, u32::from)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0___boxed" / 1;
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_1_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__1" / 1;
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2___boxed" / 1;
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3___boxed" / 1;
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_4_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__4" / 2;
        pap fn p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw", module = "Std.Internal.Parsec.String")] pub c_l_std_internal_parsec_string_instinputsigmastringposcharraw "Std.Internal.Parsec.String.instInputSigmaStringPosCharRaw" = {
        let v5581_x_1 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_5_boxed_0());
        let v5581_x_2 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_4_0());
        let v5581_x_3 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_3_boxed_0());
        let v5581_x_4 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_2_boxed_0());
        let v5581_x_5 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_1_0());
        let v5581_x_6 = obj(p_l_std_internal_parsec_string_instinputsigmastringposcharraw_lam_0_boxed_0());
        ctor(0, [v5581_x_6.clone(), v5581_x_5.clone(), v5581_x_4.clone(), v5581_x_3.clone(), v5581_x_2.clone(), v5581_x_1.clone()], 0).finish()
    } }
}
