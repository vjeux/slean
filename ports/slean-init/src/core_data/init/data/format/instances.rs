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
#[lean_obj::lean_export("String.toFormat")]
pub fn string_to_format(s: LString) -> Format {
    let mut at = 0;
    let lines: Vec<Format> = s
        .as_str()
        .split('\n')
        .map(|l| {
            let from = at;
            at += l.len() + 1;
            Format::text(s.part(from, from + l.len()))
        })
        .collect();
    join_sep(lines, &Format::line())
}

/// `instToFormatRaw` (`String.Pos.Raw`)'s `format p` (`_lam_0`): its byte index's digits.
#[lean_obj::lean_export("instToFormatRaw._lam_0")]
pub fn inst_to_format_pos_raw_lam(p: lean_obj::Obj) -> lean_obj::Obj {
    let digits = crate::core_data::init::data::repr::nat_repr_fast(lean_obj::Nat::from_obj(p));
    Format::text(digits).into_obj()
}

/// `List.format xs`: `"[]"`, or the elements' formats in a `sbracket`, `,` and a line between
/// them.
fn list_format(
    inst: lean_types::init::data::format::basic::ToFormat<lean_obj::Obj>,
    xs: lean_types::List<lean_obj::Obj>,
) -> Format {
    use crate::core_data::init::data::format::basic::{join_sep, sbracket};
    use lean_types::ListApi as _;
    if xs.is_nil() {
        return Format::text(LString::new("[]"));
    }
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    sbracket(join_sep(inst, xs, sep))
}

/// `instance [ToFormat α] : ToFormat (Array α)`: `format a := "#" ++ format a.toList` (a
/// `ToFormat` is its `format`).
#[lean_obj::lean_export("instToFormatArray", erased = [0], red_arg(x1))]
pub fn inst_to_format_array(
    inst: lean_types::init::data::format::basic::ToFormat<lean_obj::Obj>,
) -> lean_types::init::data::format::basic::ToFormat<lean_obj::LArray<lean_obj::Obj>> {
    use lean_types::ListApi as _;
    use lean_types::init::data::format::basic::ToFormat;
    let f = lean_obj::closure::Closure::from_fn_with(vec![inst.into_obj()], 1, |c, mut a| {
        let arr = lean_obj::LArray::<lean_obj::Obj>::from_obj(a.pop().expect("an array"));
        let list = lean_types::List::from_vec(arr.iter().cloned().collect());
        let inst = ToFormat::<lean_obj::Obj>::cast_ref(&c[0]).clone();
        Format::append(Format::text(LString::new("#")), list_format(inst, list)).into_obj()
    });
    ToFormat::from_obj(f.into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insttoformatraw_lam_0_0() -> lean_obj::closure::Closure = "l_instToFormatRaw___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToFormatRaw", module = "Init.Data.Format.Instances")] pub c_l_insttoformatraw "instToFormatRaw" = { obj(p_l_insttoformatraw_lam_0_0()) } }
}
