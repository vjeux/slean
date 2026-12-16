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

/// A position's byte offset.
fn offset(p: &Obj) -> usize {
    Nat::cast_ref(p).to_u64().map_or(usize::MAX, |n| n as usize)
}

fn position(n: usize) -> StringPos {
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
pub fn skip_ws(s: &LString, it: StringPos) -> StringPos {
    let bytes = s.as_str().as_bytes();
    let start = offset(it.as_obj());
    let mut i = start;
    while i < bytes.len() && matches!(bytes[i], b'\t' | b'\n' | b'\r' | b' ') {
        i += 1;
    }
    if i == start { it } else { position(i) }
}

/// `Std.Internal.Parsec.String.Parser.run p s`: `p` from the start of `s`; its value, or
/// `offset N: <error>` with the byte offset where it failed.
pub fn parser_run(p: Obj, s: LString) -> Except<LString, Obj> {
    let it = Sigma::<LString, StringPos>::mk(s, position(0));
    let r = ParseResult::<Obj, Obj>::from_obj(Closure::cast_ref(&p).apply1(it.into_obj()));
    match r.view() {
        ParseResultView::Success { res, .. } => Except::ok(res.clone()),
        ParseResultView::Error { pos, err } => {
            let at = Sigma::<LString, StringPos>::cast_ref(pos);
            let msg = format!("offset {}: {}", offset(at.snd().as_obj()), error_text(err));
            Except::error(LString::new(&msg))
        }
    }
}

/// `Std.Internal.Parsec.String.pstring s`: `s` when the input continues with it (the position
/// moved past it), else `expected: <s>` where the input stands.
pub fn pstring(
    s: LString,
    it: Sigma<LString, StringPos>,
) -> ParseResult<LString, Sigma<LString, StringPos>> {
    let at = offset(it.snd().as_obj());
    let rest = it.fst().as_str().as_bytes().get(at..).unwrap_or(&[]);
    if rest.starts_with(s.as_str().as_bytes()) {
        let next = Sigma::mk(it.fst().clone(), position(at + s.as_str().len()));
        ParseResult::success(next, s)
    } else {
        let msg = format!("expected: {}", s.as_str());
        ParseResult::error(it, Error::other(LString::new(&msg)))
    }
}
