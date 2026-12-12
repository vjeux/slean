//! The port entries of `Lean.PrettyPrinter.Formatter` (ports.txt), with the signatures
//! `cargo xtask abi-gen --exports` derives from compiled Lean (`FormatterM` handle; borrowed
//! parameters by reference; the erased proof of `withForbiddens.formatter` not passed).

#![forbid(unsafe_code)]

use crate::formatter as f;
use crate::formatter::FResult;
use lean_obj::{Int, LArray, LString, Nat, Obj};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, PosRaw, SourceInfo, Syntax};
use lean_types::monad::FormatterM;
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// A name built once per call site (compiled code hoists such names as closed terms; the
/// coordinator's perf item, Dec 11).
macro_rules! static_name {
    ($($p:literal),+) => {{
        static N: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&[$($p),+]));
        N.get()
    }};
}

/// `getStack`.
pub fn get_stack(m: &mut FormatterM<'_>) -> FResult<LArray<Format>> {
    Ok(f::get_stack(m))
}
/// `getStackSize`.
pub fn get_stack_size(m: &mut FormatterM<'_>) -> FResult<Nat> {
    Ok(f::get_stack_size(m))
}
/// `setStack`.
pub fn set_stack(m: &mut FormatterM<'_>, stack: LArray<Format>) -> FResult<Obj> {
    f::set_stack(m, stack)
}
/// `push`.
pub fn push(m: &mut FormatterM<'_>, x: Format) -> FResult<Obj> {
    f::push(m, x)
}
/// `resetLeadWord`.
pub fn reset_lead_word(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::reset_lead_word(m)
}
/// `pushWhitespace`.
pub fn push_whitespace(m: &mut FormatterM<'_>, x: Format) -> FResult<Obj> {
    f::push_whitespace(m, x)
}
/// `pushLine`.
pub fn push_line(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::push_line(m)
}
/// `pushAlign`.
pub fn push_align(m: &mut FormatterM<'_>, force: bool) -> FResult<Obj> {
    f::push_align(m, force)
}
/// `visitArgs`.
pub fn visit_args(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::visit_args(m, x)
}
/// `concat`.
pub fn concat(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::concat(m, x)
}
/// `indent`.
pub fn indent(m: &mut FormatterM<'_>, x: Obj, indent: lean_types::Option<Int>) -> FResult<Obj> {
    f::indent(m, x, indent)
}
/// `fill`.
pub fn fill(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::fill(m, x)
}
/// `group`.
pub fn group(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::group(m, x)
}
/// `withMaybeTag`.
pub fn with_maybe_tag(
    m: &mut FormatterM<'_>,
    pos: &lean_types::Option<PosRaw>,
    x: Obj,
) -> FResult<Obj> {
    f::with_maybe_tag(m, pos, x)
}
/// `orelse.formatter`.
pub fn orelse_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    f::orelse_formatter(m, p1, p2)
}
/// `recover.formatter`, `recover'.formatter`, `withoutInfo.formatter`.
pub fn id_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `getExprPos?`.
pub fn get_expr_pos(stx: &Syntax) -> lean_types::Option<PosRaw> {
    lean_types::Option::from_option(f::get_expr_pos(stx))
}
/// `withAntiquot.formatter`.
pub fn with_antiquot_formatter(m: &mut FormatterM<'_>, anti_p: Obj, p: Obj) -> FResult<Obj> {
    f::with_antiquot_formatter(m, anti_p, p)
}
/// `withAntiquotSuffixSplice.formatter`.
pub fn with_antiquot_suffix_splice_formatter(
    m: &mut FormatterM<'_>,
    _kind: &Name,
    p: Obj,
    suffix: Obj,
) -> FResult<Obj> {
    f::with_antiquot_suffix_splice_formatter(m, p, suffix)
}
/// `tokenWithAntiquot.formatter`.
pub fn token_with_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::token_with_antiquot_formatter(m, p)
}
/// `categoryParser.formatter`.
pub fn category_parser_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    f::category_parser_formatter(m, cat)
}
/// `categoryFormatter`.
pub fn category_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    f::category_formatter(m, cat)
}
/// `parserOfStack.formatter`.
pub fn parser_of_stack_formatter(
    m: &mut FormatterM<'_>,
    offset: &Nat,
    _prec: &Nat,
) -> FResult<Obj> {
    f::parser_of_stack_formatter(m, offset)
}
/// `error.formatter`.
pub fn error_formatter(m: &mut FormatterM<'_>, _msg: &LString) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `errorAtSavedPos.formatter`.
pub fn error_at_saved_pos_formatter(
    m: &mut FormatterM<'_>,
    _msg: &LString,
    _delta: bool,
) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `lookahead.formatter`, `notFollowedBy.formatter`.
pub fn ignore_formatter(m: &mut FormatterM<'_>, _p: &Obj) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `andthen.formatter`.
pub fn andthen_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    f::andthen_formatter(m, p1, p2)
}
/// `node.formatter`.
pub fn node_formatter(m: &mut FormatterM<'_>, k: Name, p: Obj) -> FResult<Obj> {
    f::node_formatter(m, k, p)
}
/// `withFn.formatter`.
pub fn with_fn_formatter(m: &mut FormatterM<'_>, _f: &Obj, p: Obj) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `withForbiddens.formatter`.
pub fn with_forbiddens_formatter(
    m: &mut FormatterM<'_>,
    _tks: &LArray<LString>,
    p: Obj,
) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `trailingNode.formatter`.
pub fn trailing_node_formatter(
    m: &mut FormatterM<'_>,
    k: Name,
    _prec: &Nat,
    _lhs_prec: &Nat,
    p: Obj,
) -> FResult<Obj> {
    f::trailing_node_formatter(m, k, p)
}
/// `pushToken`.
pub fn push_token(
    m: &mut FormatterM<'_>,
    info: SourceInfo,
    tk: LString,
    ident: bool,
) -> FResult<Obj> {
    f::push_token(m, info, tk, ident)
}
/// `identNoAntiquot.formatter`.
pub fn ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::ident_no_antiquot_formatter(m)
}
/// `rawIdentNoAntiquot.formatter`.
pub fn raw_ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::raw_ident_no_antiquot_formatter(m)
}
/// `identEq.formatter`.
pub fn ident_eq_formatter(m: &mut FormatterM<'_>, _id: &Name) -> FResult<Obj> {
    f::raw_ident_no_antiquot_formatter(m)
}
/// `visitAtom`.
pub fn visit_atom(m: &mut FormatterM<'_>, k: Name) -> FResult<Obj> {
    f::visit_atom(m, k)
}
/// `charLitNoAntiquot.formatter`: `visitAtom charLitKind`.
pub fn char_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("char").clone())
}
/// `strLitNoAntiquot.formatter`: `visitAtom strLitKind`.
pub fn str_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("str").clone())
}
/// `nameLitNoAntiquot.formatter`: `visitAtom nameLitKind`.
pub fn name_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("name").clone())
}
/// `numLitNoAntiquot.formatter`: `visitAtom numLitKind`.
pub fn num_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("num").clone())
}
/// `scientificLitNoAntiquot.formatter`: `visitAtom scientificLitKind`.
pub fn scientific_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("scientific").clone())
}
/// `fieldIdx.formatter`: `visitAtom fieldIdxKind`.
pub fn field_idx_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("fieldIdx").clone())
}
/// `hexnum.formatter`: `visitAtom hexnumKind`.
pub fn hexnum_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("hexnum").clone())
}
/// `manyNoAntiquot.formatter`, `many1NoAntiquot.formatter`.
pub fn many_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::many_no_antiquot_formatter(m, p)
}
/// `optionalNoAntiquot.formatter`.
pub fn optional_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::optional_no_antiquot_formatter(m, p)
}
/// `many1Unbox.formatter`.
pub fn many1_unbox_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::many1_unbox_formatter(m, p)
}
/// `sepByNoAntiquot.formatter`, `sepBy1NoAntiquot.formatter`.
pub fn sep_by_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj, p_sep: Obj) -> FResult<Obj> {
    f::sep_by_no_antiquot_formatter(m, p, p_sep)
}
/// `checkWsBefore.formatter`.
pub fn check_ws_before_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::check_ws_before_formatter(m)
}
/// The formatters that do nothing: `checkPrec.formatter`, `checkLhsPrec.formatter`,
/// `setLhsPrec.formatter`, `checkStackTop.formatter`, `checkLinebreakBefore.formatter`,
/// `checkTailWs.formatter`, `checkColEq/Ge/Gt.formatter`, `checkLineEq.formatter`,
/// `eoi.formatter`, `checkNoImmediateColon.formatter`, `skip.formatter`.
pub fn skip_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `checkNoWsBefore.formatter`: `resetLeadWord`.
pub fn check_no_ws_before_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::reset_lead_word(m)
}
/// `pushNone.formatter`, `hygieneInfoNoAntiquot.formatter`: `goLeft`.
pub fn go_left_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::go_left_formatter(m)
}
/// `interpolatedStr.formatter`.
pub fn interpolated_str_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::interpolated_str_formatter(m, p)
}

/// One entry per declaration (export! names each port's item after its function).
macro_rules! entries {
    ($( $(#[$doc:meta])* $name:ident ($($arg:ident: $ty:ty),*) => $target:expr; )*) => {
        $( $(#[$doc])* pub fn $name(m: &mut FormatterM<'_> $(, $arg: $ty)*) -> FResult<Obj> { $target(m $(, $arg)*) } )*
    };
}

entries! {
    /// `recover.formatter`.
    recover_formatter(p: Obj) => f::id_formatter;
    /// `recover'.formatter`.
    recover_prime_formatter(p: Obj) => f::id_formatter;
    /// `withoutInfo.formatter`.
    without_info_formatter(p: Obj) => f::id_formatter;
    /// `lookahead.formatter`.
    lookahead_formatter(p: &Obj) => ignore_formatter;
    /// `notFollowedBy.formatter`.
    not_followed_by_formatter(p: &Obj) => ignore_formatter;
    /// `many1NoAntiquot.formatter`.
    many1_no_antiquot_formatter(p: Obj) => f::many_no_antiquot_formatter;
    /// `sepBy1NoAntiquot.formatter`.
    sep_by1_no_antiquot_formatter(p: Obj, p_sep: Obj) => f::sep_by_no_antiquot_formatter;
    /// `checkPrec.formatter`.
    check_prec_formatter() => f::skip_formatter;
    /// `checkLhsPrec.formatter`.
    check_lhs_prec_formatter() => f::skip_formatter;
    /// `setLhsPrec.formatter`.
    set_lhs_prec_formatter() => f::skip_formatter;
    /// `checkStackTop.formatter`.
    check_stack_top_formatter() => f::skip_formatter;
    /// `checkLinebreakBefore.formatter`.
    check_linebreak_before_formatter() => f::skip_formatter;
    /// `checkTailWs.formatter`.
    check_tail_ws_formatter() => f::skip_formatter;
    /// `checkColEq.formatter`.
    check_col_eq_formatter() => f::skip_formatter;
    /// `checkColGe.formatter`.
    check_col_ge_formatter() => f::skip_formatter;
    /// `checkColGt.formatter`.
    check_col_gt_formatter() => f::skip_formatter;
    /// `checkLineEq.formatter`.
    check_line_eq_formatter() => f::skip_formatter;
    /// `eoi.formatter`.
    eoi_formatter() => f::skip_formatter;
    /// `checkNoImmediateColon.formatter`.
    check_no_immediate_colon_formatter() => f::skip_formatter;
    /// `pushNone.formatter`.
    push_none_formatter() => f::go_left_formatter;
    /// `hygieneInfoNoAntiquot.formatter`.
    hygiene_info_no_antiquot_formatter() => f::go_left_formatter;
}

// src/Lean/Parser.lean:111-115: the token kinds' formatters, `@[builtin_formatter <kind>]`
// registrations of the generated `Parser.Term` combinators (whose own registrations carry the
// parser's name, not the kind).

/// `ident.formatter := Parser.Term.ident.formatter`.
#[lean_obj::builtin_formatter(
    "ident",
    decl = "Lean.PrettyPrinter.Formatter.ident.formatter",
    lean_src = "Lean/Parser.lean:111"
)]
pub fn ident_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    lean_calls::lean::parser::term::ident_formatter(m).map(drop)
}
/// `numLit.formatter := Parser.Term.num.formatter`.
#[lean_obj::builtin_formatter(
    "num",
    decl = "Lean.PrettyPrinter.Formatter.numLit.formatter",
    lean_src = "Lean/Parser.lean:112"
)]
pub fn num_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    lean_calls::lean::parser::term::num_formatter(m).map(drop)
}
/// `scientificLit.formatter := Parser.Term.scientific.formatter`.
#[lean_obj::builtin_formatter(
    "scientific",
    decl = "Lean.PrettyPrinter.Formatter.scientificLit.formatter",
    lean_src = "Lean/Parser.lean:113"
)]
pub fn scientific_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    lean_calls::lean::parser::term::scientific_formatter(m).map(drop)
}
/// `charLit.formatter := Parser.Term.char.formatter`.
#[lean_obj::builtin_formatter(
    "char",
    decl = "Lean.PrettyPrinter.Formatter.charLit.formatter",
    lean_src = "Lean/Parser.lean:114"
)]
pub fn char_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    lean_calls::lean::parser::term::char_formatter(m).map(drop)
}
/// `strLit.formatter := Parser.Term.str.formatter`.
#[lean_obj::builtin_formatter(
    "str",
    decl = "Lean.PrettyPrinter.Formatter.strLit.formatter",
    lean_src = "Lean/Parser.lean:115"
)]
pub fn str_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    lean_calls::lean::parser::term::str_formatter(m).map(drop)
}
