//! Init/Data/Format/Syntax.lean (Lean 4, Apache 2.0): `Syntax` as a `Format` and a `String`
//! (spec 002 FR29).

use crate::core_data::init::data::format::basic::{paren, sbracket};
use crate::core_data::init::data::repr::string_quote;
use crate::core_data::init::data::to_string::name::name_to_string;
use crate::core_data::init::meta::defs::name_replace_prefix;
use crate::core_data::init::prelude::null_kind;
use lean_obj::{LString, LeanLazy, Nat, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{
    Name, NameApi, PosRaw, PosRawApi, SourceInfo, SourceInfoView, SubstringRaw, SubstringRawApi,
    Syntax, SyntaxView,
};
use lean_types::prelude::*;
use slean_rt::string as rt_string;

type LOption<T> = lean_types::Option<T>;

static LEAN_PARSER: LeanLazy<Name> = LeanLazy::new(|| {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new("Parser"),
    )
});

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn pos_text(p: &PosRaw) -> Format {
    Format::text(LString::new(&p.byte_idx().to_string()))
}

fn substring_quoted(s: &SubstringRaw) -> Format {
    let t = rt_string::utf8_extract(s.str(), s.start_pos().byte_idx(), s.stop_pos().byte_idx());
    Format::text(string_quote(t))
}

/// `formatInfo showInfo info f`: `f` with the positions (and, for original syntax, the
/// surrounding whitespace) around it.
fn format_info(show_info: bool, info: &SourceInfo, f: Format) -> Format {
    if !show_info {
        return f;
    }
    let cat = |parts: Vec<Format>| -> Format {
        parts
            .into_iter()
            .reduce(Format::append)
            .unwrap_or_else(Format::nil)
    };
    match info.view() {
        SourceInfoView::Original {
            leading,
            pos,
            trailing,
            end_pos,
        } => cat(vec![
            substring_quoted(leading),
            text(":"),
            pos_text(pos),
            text(":"),
            f,
            text(":"),
            pos_text(end_pos),
            text(":"),
            substring_quoted(trailing),
        ]),
        SourceInfoView::Synthetic {
            pos,
            end_pos,
            canonical,
        } => cat(vec![
            pos_text(pos),
            text(if canonical { "!:" } else { ":" }),
            f,
            text(":"),
            pos_text(end_pos),
        ]),
        _ => f,
    }
}

/// `Format.joinSep xs line`.
fn join_lines(xs: Vec<Format>) -> Format {
    let mut it = xs.into_iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    it.fold(first, |acc, x| {
        Format::append(Format::append(acc, Format::line()), x)
    })
}

/// `formatStxAux maxDepth showInfo depth stx`.
fn format_stx_aux(max_depth: Option<&Nat>, show_info: bool, depth: &Nat, stx: &Syntax) -> Format {
    match stx.view() {
        SyntaxView::Atom { info, val } => {
            format_info(show_info, info, Format::text(string_quote(val.clone())))
        }
        SyntaxView::Ident { info, val, .. } => format_info(
            show_info,
            info,
            Format::append(text("`"), Format::text(name_to_string(val.clone(), true))),
        ),
        SyntaxView::Node { info, kind, args } => {
            let depth = depth.add(&Nat::small(1));
            let elided = !args.is_empty() && max_depth.is_some_and(|m| depth > *m);
            let parts = |depth: &Nat| -> Vec<Format> {
                args.iter()
                    .map(|a| format_stx_aux(max_depth, show_info, depth, a))
                    .collect()
            };
            if *kind == null_kind() {
                sbracket(if elided {
                    text("..")
                } else {
                    join_lines(parts(&depth))
                })
            } else {
                let shorter =
                    name_replace_prefix(kind.clone(), LEAN_PARSER.get(), &Name::anonymous());
                let header =
                    format_info(show_info, info, Format::text(name_to_string(shorter, true)));
                let mut body = vec![header];
                if elided {
                    body.push(text(".."));
                } else {
                    body.extend(parts(&depth));
                }
                paren(join_lines(body))
            }
        }
        _ => text("<missing>"),
    }
}

/// `Lean.Syntax.formatStx stx maxDepth showInfo`.
#[lean_obj::lean_export("Lean.Syntax.formatStx", boxed)]
pub fn syntax_format_stx(stx: Syntax, max_depth: LOption<Nat>, show_info: bool) -> Format {
    // (also a message's that is printed with `pp.raw.showInfo`)
    if show_info {
        lean_obj::reads(lean_obj::Reads::Place);
    }
    format_stx_aux(max_depth.get(), show_info, &Nat::small(0), &stx)
}

/// `Syntax.instToFormat`'s `format stx` (`_lam_0`): `stx.formatStx none false`.
#[lean_obj::lean_export("Lean.Syntax.instToFormat._lam_0")]
pub fn syntax_inst_to_format_lam(stx: lean_obj::Obj) -> lean_obj::Obj {
    syntax_format_stx(Syntax::from_obj(stx), LOption::none(), false).into_obj()
}

/// `Syntax.instToString`'s `toString f` (`_lam_0`): the format at the default width.
#[lean_obj::lean_export("Lean.Syntax.instToString._lam_0")]
pub fn syntax_inst_to_string_lam(f: lean_obj::Obj) -> lean_obj::Obj {
    let w = crate::core_data::init::data::format::basic::def_width();
    crate::core_data::init::data::format::basic::pretty(
        Format::from_obj(f),
        &w,
        Nat::small(0),
        Nat::small(0),
    )
    .into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_function_comp_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Function_comp" / 6;
        pap fn p_l_lean_syntax_insttoformat_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Syntax_instToFormat___lam__0" / 1;
        pap fn p_l_lean_syntax_insttostring_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Syntax_instToString___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instToFormat", module = "Init.Data.Format.Syntax")] pub c_l_lean_syntax_insttoformat "Lean.Syntax.instToFormat" = { c_l_lean_syntax_insttoformat_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_syntax_insttoformat_closed_0 "Lean.Syntax.instToFormat._closed_0" = { obj(p_l_lean_syntax_insttoformat_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instToString", module = "Init.Data.Format.Syntax")] pub c_l_lean_syntax_insttostring "Lean.Syntax.instToString" = {
        let v5225_x_1 = c_l_lean_syntax_insttoformat_closed_0();
        let v5225_x_2 = obj(p_l_lean_syntax_insttostring_lam_0_0());
        obj(p_l_function_comp_5(boxed(0), boxed(0), boxed(0), v5225_x_2.clone(), v5225_x_1.clone()))
    } }
}
