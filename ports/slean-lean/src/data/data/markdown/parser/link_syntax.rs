//! Lean/Data/Markdown/Parser/LinkSyntax.lean (Lean v4.37.0, Apache 2.0).
//!
//! The link destination and link title grammar of CommonMark §6.3, which inline links and link
//! reference definitions share.

use crate::data::data::markdown::inline_cursor::{Cur, Src};
use crate::data::data::markdown::text::{is_ascii_control, is_ascii_punctuation};
use lean_types::Prod;
use lean_types::init::data::string::defs::Slice;
use lean_types::lean::data::markdown::inline::LinkDestinationApi;
use lean_types::lean::data::markdown::inline::LinkTitleApi;
use lean_types::lean::data::markdown::inline::{LinkDestination, LinkTitle};
use lean_types::lean::data::markdown::inline_cursor::InlineCursor;
use lean_types::lean::data::markdown::inline_cursor::InlineCursorApi;
use lean_types::prelude::*;
use slean_init::core_data::init::data::char::basic::char_is_whitespace;

type LOption<T> = lean_types::Option<T>;

/// Whether `c` at the cursor and the character after it (at `next`) are a backslash escape of
/// an ASCII punctuation character.
fn escape_at(src: &Src, c: char, next: Cur) -> bool {
    c == '\\' && next.front_q(src).is_some_and(is_ascii_punctuation)
}

/// `parseLinkDestination? cur`: a link destination at `cur` and the cursor after it.
///
/// A bracketed destination is `<`, characters other than an unescaped `<` or `>` or a line ending,
/// then `>`. An unbracketed one, possibly empty, has no ASCII whitespace or control characters,
/// its parentheses balance and nest at most 32 deep, and it ends before a `)` with no matching `(`.
pub fn parse_link_destination(src: &Src, cur: Cur) -> Option<(LinkDestination, Cur)> {
    if cur.front_q(src) == Some('<') {
        let (oa, ob) = cur.char_subslice_q(src)?;
        let mut cur = cur.drop1(src);
        let url_start = cur.start;
        while !cur.is_empty() {
            let c = cur.front(src);
            let next = cur.drop1(src);
            if escape_at(src, c, next) {
                cur = next.drop1(src);
            } else if c == '>' {
                let (ca, cb) = cur.char_subslice_q(src)?;
                let angles = Prod::new(src.subslice(oa, ob), src.subslice(ca, cb));
                let url = src.clamped(url_start, cur.start);
                return Some((LinkDestination::mk(LOption::some(angles), url), next));
            } else if c == '<' || c == '\n' || c == '\r' {
                return None;
            } else {
                cur = next;
            }
        }
        None
    } else {
        let url_start = cur.start;
        let mut cur = cur;
        let mut paren_depth = 0usize;
        while !cur.is_empty() {
            let c = cur.front(src);
            let next = cur.drop1(src);
            if escape_at(src, c, next) {
                cur = next.drop1(src);
            } else if char_is_whitespace(c) || is_ascii_control(c) {
                break;
            } else if c == '(' {
                paren_depth += 1;
                if paren_depth > 32 {
                    return None;
                }
                cur = next;
            } else if c == ')' {
                if paren_depth == 0 {
                    break;
                }
                paren_depth -= 1;
                cur = next;
            } else {
                cur = next;
            }
        }
        if paren_depth != 0 {
            return None;
        }
        let url = src.clamped(url_start, cur.start);
        Some((LinkDestination::mk(LOption::none(), url), cur))
    }
}

/// `parseLinkTitle? cur`: a link title at `cur`, which points at its opener (`"`, `'` or `(`),
/// running to the first unescaped matching closer (`"`, `'` or `)`; an unescaped `(` inside a
/// parenthesized title fails), and the cursor after the closer.
pub fn parse_link_title(src: &Src, cur: Cur) -> Option<(LinkTitle, Cur)> {
    let closer_char = match cur.front_q(src) {
        Some('"') => '"',
        Some('\'') => '\'',
        Some('(') => ')',
        _ => return None,
    };
    let (oa, ob) = cur.char_subslice_q(src)?;
    let content_start = ob;
    let mut cur = cur.drop1(src);
    while !cur.is_empty() {
        let c = cur.front(src);
        let next = cur.drop1(src);
        if escape_at(src, c, next) {
            cur = next.drop1(src);
        } else if c == closer_char {
            let (ca, cb) = cur.char_subslice_q(src)?;
            let content = src.lines_between(content_start, cur.start);
            let title = LinkTitle::mk(src.subslice(oa, ob), content, src.subslice(ca, cb));
            return Some((title, next));
        } else if c == '(' && closer_char == ')' {
            return None;
        } else {
            cur = next;
        }
    }
    None
}

/// `parseLinkDestination? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseLinkDestination?", boxed)]
pub fn parse_link_destination_q(
    s: &Slice,
    cur: InlineCursor,
) -> LOption<Prod<LinkDestination, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match parse_link_destination(&src, Cur::of(&cur)) {
        Some((d, after)) => LOption::some(Prod::new(d, src.lean_cursor(after, cur.line()))),
        None => LOption::none(),
    }
}

/// `parseLinkTitle? cur`.
#[lean_obj::lean_export("Lean.Markdown.parseLinkTitle?", boxed)]
pub fn parse_link_title_q(s: &Slice, cur: InlineCursor) -> LOption<Prod<LinkTitle, InlineCursor>> {
    let src = Src::new(s, cur.source());
    match parse_link_title(&src, Cur::of(&cur)) {
        Some((t, after)) => LOption::some(Prod::new(t, src.lean_cursor(after, cur.line()))),
        None => LOption::none(),
    }
}
