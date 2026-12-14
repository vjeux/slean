//! Init/Data/Format/Instances.lean (Lean 4, Apache 2.0): `Format`ting arrays and multi-line
//! strings (spec 002 FR29).

use crate::core_data::init::data::format::basic::sbracket;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi, ToFormat, ToFormatApi};

/// `format a` with the instance `inst`.
fn format_with(inst: &Obj, a: Obj) -> Format {
    let inst = ToFormat::<Obj>::cast_ref(inst);
    Format::from_obj(Closure::cast_ref(inst.format()).apply1(a))
}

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

/// `List.format`: `[]`, or the elements between brackets, separated by `,` and a line.
fn list_format(inst: &Obj, xs: Vec<Obj>) -> Format {
    if xs.is_empty() {
        return Format::text(LString::new("[]"));
    }
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let items = xs.into_iter().map(|a| format_with(inst, a)).collect();
    sbracket(join_sep(items, &sep))
}

/// `instToFormatArray`: `format a := "#" ++ format a.toList`.
pub fn inst_to_format_array(inst: ToFormat<Obj>) -> ToFormat<LArray<Obj>> {
    let f = Closure::from_fn_with(vec![inst.into_obj()], 1, |caps, mut args| {
        let a = LArray::<Obj>::from_obj(args.remove(0));
        let body = list_format(&caps[0], a.iter().cloned().collect());
        Format::append(Format::text(LString::new("#")), body).into_obj()
    });
    ToFormat::mk(f.into_obj())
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
