//! Lean/Data/Markdown/Parser/Cursor.lean (Lean v4.37.0, Apache 2.0).
//!
//! The block parser's line cursor: a position in one source line, the line's end, the visual
//! column of the position (CommonMark counts indentation in columns, and a tab advances to the
//! next tab stop), and whether the tab at the position is partly consumed (§2.2's partial tabs).

use crate::data::data::markdown::lines::{
    char_at, pos_at, pos_offset, slice_bytes, subslice_clamped,
};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj};
use lean_types::init::data::string::defs::Slice;
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::lean::data::markdown::block::ColumnsApi;
use lean_types::lean::data::markdown::block::VerbatimLineApi;
use lean_types::lean::data::markdown::block::{Columns, VerbatimLine};
use lean_types::lean::data::markdown::parser::cursor::Cursor;
use lean_types::lean::data::markdown::parser::cursor::CursorApi;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type LOption<T> = lean_types::Option<T>;

/// `Columns.space c`: the columns after a space, `c + 1`.
fn space(col: &Columns) -> Columns {
    Columns::mk(col.count().add(&Nat::small(1)))
}

/// `Cursor.ofLine line`: a cursor at the start of `line`, at column 0.
#[lean_obj::lean_export(
    "Lean.Markdown.Cursor.ofLine",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn cursor_of_line(_s: &Slice, line: &Subslice) -> Cursor {
    Cursor::mk(
        line.start_inclusive().clone(),
        line.end_exclusive().clone(),
        Columns::mk(Nat::small(0)),
        false,
    )
}

/// `Cursor.isEmpty c`: whether the cursor is at the end of the line, `c.stop ≤ c.pos`.
#[lean_obj::lean_export(
    "Lean.Markdown.Cursor.isEmpty",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn cursor_is_empty(_s: &Slice, c: &Cursor) -> bool {
    pos_offset(c.stop()) <= pos_offset(c.pos())
}

/// `Cursor.toEol c`: the rest of the line, from the cursor to its end.
#[lean_obj::lean_export("Lean.Markdown.Cursor.toEol", boxed, red_arg(x1))]
pub fn cursor_to_eol(s: &Slice, c: Cursor) -> Subslice {
    subslice_clamped(s, c.pos().clone(), c.stop().clone())
}

/// `Cursor.intoTab c cols`: `cols` more columns of the tab at the cursor, which stays at the tab
/// (§2.2's partial tab rule).
#[lean_obj::lean_export(
    "Lean.Markdown.Cursor.intoTab",
    boxed,
    red_arg(x1, x2 borrowed),
    red_arg_boxed
)]
pub fn cursor_into_tab(_s: &Slice, c: Cursor, cols: &Columns) -> Cursor {
    let col = Columns::mk(c.col().count().add(cols.count()));
    c.with_col(col).with_partial_tab(true)
}

/// `Cursor.front? c`: the character at the cursor, unless it is at the end of the line.
#[lean_obj::lean_export("Lean.Markdown.Cursor.front?", boxed)]
pub fn cursor_front_q(s: &Slice, c: &Cursor) -> LOption<Boxed<u32>> {
    let (p, stop) = (pos_offset(c.pos()), pos_offset(c.stop()));
    let b = slice_bytes(s);
    if p < stop && p < b.len() {
        LOption::some(Boxed::new(char_at(b, p).0 as u32))
    } else {
        LOption::none()
    }
}

/// `Cursor.next c`: the cursor one character further, one column further and not in a tab, or
/// `c` at the end of the line.
#[lean_obj::lean_export("Lean.Markdown.Cursor.next", boxed)]
pub fn cursor_next(s: &Slice, c: Cursor) -> Cursor {
    let (p, stop) = (pos_offset(c.pos()), pos_offset(c.stop()));
    if p >= stop {
        return c;
    }
    let q = char_at(slice_bytes(s), p).1;
    let col = space(c.col());
    c.with_pos(pos_at(q)).with_col(col).with_partial_tab(false)
}

/// `Cursor.advanceWhile c pred`: the cursor past the longest prefix of characters that satisfy
/// `pred`, each one column (`pred` rejects tabs), and the number of characters it passed.
#[lean_obj::lean_export("Lean.Markdown.Cursor.advanceWhile")]
pub fn cursor_advance_while(s: Slice, c: Cursor, pred: Closure) -> Prod<Cursor, Nat> {
    let (c, n) = advance_while_by(&s, c, |ch| {
        pred.apply1(Obj::boxed(ch as usize)).unbox() == Some(1)
    });
    Prod::new(c, Nat::small(n))
}

/// `Cursor.advanceWhile c pred` for a predicate in Rust: the cursor and the characters passed.
fn advance_while_by(s: &Slice, c: Cursor, pred: impl Fn(char) -> bool) -> (Cursor, usize) {
    let b = slice_bytes(s);
    let stop = pos_offset(c.stop()).min(b.len());
    let start = pos_offset(c.pos());
    let mut p = start;
    let mut count = 0;
    while p < stop {
        let (ch, q) = char_at(b, p);
        if !pred(ch) {
            break;
        }
        count += 1;
        p = q;
    }
    if count == 0 {
        return (c, 0);
    }
    let col = Columns::mk(c.col().count().add(&Nat::small(count)));
    (
        c.with_pos(pos_at(p)).with_col(col).with_partial_tab(false),
        count,
    )
}

/// `Cursor.isBlank c`: whether the rest of the line is only spaces and tabs.
#[lean_obj::lean_export("Lean.Markdown.Cursor.isBlank", boxed)]
pub fn cursor_is_blank(s: &Slice, c: Cursor) -> bool {
    let (after, _) = advance_while_by(s, c, |ch| ch == ' ' || ch == '\t');
    cursor_is_empty(s, &after)
}

/// `Cursor.verbatimLine c`: the rest of the line as a line of verbatim block content. A partly
/// consumed tab at the cursor is left out of the source, its remaining columns (`c.col.tabWidth`)
/// becoming the line's leading spaces.
#[lean_obj::lean_export("Lean.Markdown.Cursor.verbatimLine", boxed)]
pub fn cursor_verbatim_line(s: &Slice, c: Cursor) -> VerbatimLine {
    if c.partial_tab() {
        let four = Nat::small(4);
        let tab_width = four.sub(&c.col().count().modulo(&four));
        let stop = c.stop().clone();
        let next = cursor_next(s, c);
        VerbatimLine::mk(subslice_clamped(s, next.pos().clone(), stop), tab_width)
    } else {
        VerbatimLine::mk(cursor_to_eol(s, c), Nat::small(0))
    }
}
