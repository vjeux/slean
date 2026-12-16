//! Init/Data/Format/Instances.lean (Lean 4, Apache 2.0): multi-line strings as `Format`s
//! (spec 002 FR29).

use lean_obj::{LString, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};

/// `Format.joinSep xs sep` over formats already made.
fn join_sep(xs: Vec<Format>, sep: &Format) -> Format {
    let mut it = xs.into_iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    it.fold(first, |acc, x| {
        Format::append(Format::append(acc, sep.clone()), x)
    })
}

/// `String.toFormat s`: the lines of `s` joined by `Format.line`.
pub fn string_to_format(s: LString) -> Format {
    let lines: Vec<Format> = s
        .as_str()
        .split('\n')
        .map(|l| Format::text(LString::new(l)))
        .collect();
    join_sep(lines, &Format::line())
}

/// `instToFormatRaw` (`String.Pos.Raw`)'s `format p` (`_lam_0`): its byte index's digits.
pub fn inst_to_format_pos_raw_lam(p: lean_obj::Obj) -> lean_obj::Obj {
    let digits = crate::core_data::init::data::repr::nat_repr_fast(lean_obj::Nat::from_obj(p));
    Format::text(digits).into_obj()
}
