//! The port entries of `Lean.PrettyPrinter.Formatter` (ports.txt), with the signatures
//! abi-verify checks against compiled Lean's IR (`FormatterM` handle; borrowed
//! parameters by reference; the erased proof of `withForbiddens.formatter` not passed).

#![forbid(unsafe_code)]

use crate::pp::formatter as f;
use crate::pp::formatter::FResult;
use lean_obj::{Int, LArray, LString, Nat, Obj};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, PosRaw, SourceInfo, Syntax};
use lean_types::monad::FormatterM;
use lean_types::prelude::*;

use crate::core::rt::names::name;

/// A name built once per call site (compiled code hoists such names as closed terms; the
/// coordinator's perf item, Dec 11).
macro_rules! static_name {
    ($($p:literal),+) => {{
        static N: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&[$($p),+]));
        N.get()
    }};
}

/// `getStack`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.getStack", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_stack(m: &mut FormatterM<'_>) -> FResult<LArray<Format>> {
    Ok(f::get_stack(m))
}
/// `getStackSize`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.getStackSize", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_stack_size(m: &mut FormatterM<'_>) -> FResult<Nat> {
    Ok(f::get_stack_size(m))
}
/// `setStack`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.setStack", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn set_stack(m: &mut FormatterM<'_>, stack: LArray<Format>) -> FResult<Obj> {
    f::set_stack(m, stack)
}
/// `push`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.push", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn push(m: &mut FormatterM<'_>, x: Format) -> FResult<Obj> {
    f::push(m, x)
}
/// `resetLeadWord`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.resetLeadWord", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn reset_lead_word(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::reset_lead_word(m)
}
/// `pushWhitespace`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.pushWhitespace", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn push_whitespace(m: &mut FormatterM<'_>, x: Format) -> FResult<Obj> {
    f::push_whitespace(m, x)
}
/// `pushLine`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.pushLine", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn push_line(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::push_line(m)
}
/// `pushAlign`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.pushAlign", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn push_align(m: &mut FormatterM<'_>, force: bool) -> FResult<Obj> {
    f::push_align(m, force)
}
/// `visitArgs`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.visitArgs", boxed, types(ret = "()"))]
pub fn visit_args(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::visit_args(m, x)
}
/// `concat`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.concat", boxed, types(ret = "()"))]
pub fn concat(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::concat(m, x)
}
/// `indent`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.indent", boxed, types(ret = "()"))]
pub fn indent(m: &mut FormatterM<'_>, x: Obj, indent: lean_types::Option<Int>) -> FResult<Obj> {
    f::indent(m, x, indent)
}
/// `fill`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.fill", boxed, types(ret = "()"))]
pub fn fill(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::fill(m, x)
}
/// `group`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.group", boxed, types(ret = "()"))]
pub fn group(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    f::group(m, x)
}
/// `withMaybeTag`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.withMaybeTag", boxed, types(ret = "()"))]
pub fn with_maybe_tag(
    m: &mut FormatterM<'_>,
    pos: &lean_types::Option<PosRaw>,
    x: Obj,
) -> FResult<Obj> {
    f::with_maybe_tag(m, pos, x)
}
/// `orelse.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.orelse.formatter",
    boxed,
    types(ret = "()")
)]
pub fn orelse_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    f::orelse_formatter(m, p1, p2)
}
/// `recover.formatter`, `recover'.formatter`, `withoutInfo.formatter`.
pub fn id_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `getExprPos?`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.getExprPos?", boxed)]
pub fn get_expr_pos(stx: &Syntax) -> lean_types::Option<PosRaw> {
    lean_types::Option::from_option(f::get_expr_pos(stx))
}
/// `withAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.withAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn with_antiquot_formatter(m: &mut FormatterM<'_>, anti_p: Obj, p: Obj) -> FResult<Obj> {
    f::with_antiquot_formatter(m, anti_p, p)
}
/// `withAntiquotSuffixSplice.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.withAntiquotSuffixSplice.formatter", boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn with_antiquot_suffix_splice_formatter(
    m: &mut FormatterM<'_>,
    _kind: &Name,
    p: Obj,
    suffix: Obj,
) -> FResult<Obj> {
    f::with_antiquot_suffix_splice_formatter(m, p, suffix)
}
/// `tokenWithAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.tokenWithAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn token_with_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::token_with_antiquot_formatter(m, p)
}
/// `categoryParser.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.categoryParser.formatter",
    boxed,
    types(ret = "()")
)]
pub fn category_parser_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    f::category_parser_formatter(m, cat)
}
/// `categoryFormatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.categoryFormatter",
    boxed,
    types(ret = "()")
)]
pub fn category_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    f::category_formatter(m, cat)
}
/// `parserOfStack.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.parserOfStack.formatter", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn parser_of_stack_formatter(
    m: &mut FormatterM<'_>,
    offset: &Nat,
    _prec: &Nat,
) -> FResult<Obj> {
    f::parser_of_stack_formatter(m, offset)
}
/// `error.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.error.formatter",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(ret = "()")
)]
pub fn error_formatter(m: &mut FormatterM<'_>, _msg: &LString) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `errorAtSavedPos.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.errorAtSavedPos.formatter",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(ret = "()")
)]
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
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.andthen.formatter",
    boxed,
    types(ret = "()")
)]
pub fn andthen_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    f::andthen_formatter(m, p1, p2)
}
/// `node.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.node.formatter",
    boxed,
    types(ret = "()")
)]
pub fn node_formatter(m: &mut FormatterM<'_>, k: Name, p: Obj) -> FResult<Obj> {
    f::node_formatter(m, k, p)
}
/// `withFn.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.withFn.formatter", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn with_fn_formatter(m: &mut FormatterM<'_>, _f: &Obj, p: Obj) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `withForbiddens.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.withForbiddens.formatter", erased = [2], boxed, red_arg(x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn with_forbiddens_formatter(
    m: &mut FormatterM<'_>,
    _tks: &LArray<LString>,
    p: Obj,
) -> FResult<Obj> {
    f::id_formatter(m, p)
}
/// `trailingNode.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.trailingNode.formatter", boxed, red_arg(x0, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.pushToken", boxed, types(ret = "()"))]
pub fn push_token(
    m: &mut FormatterM<'_>,
    info: SourceInfo,
    tk: LString,
    ident: bool,
) -> FResult<Obj> {
    f::push_token(m, info, tk, ident)
}
/// `identNoAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.identNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::ident_no_antiquot_formatter(m)
}
/// `rawIdentNoAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.rawIdentNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn raw_ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::raw_ident_no_antiquot_formatter(m)
}
/// `identEq.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.identEq.formatter", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn ident_eq_formatter(m: &mut FormatterM<'_>, _id: &Name) -> FResult<Obj> {
    f::raw_ident_no_antiquot_formatter(m)
}
/// `visitAtom`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.visitAtom", boxed, types(ret = "()"))]
pub fn visit_atom(m: &mut FormatterM<'_>, k: Name) -> FResult<Obj> {
    f::visit_atom(m, k)
}
/// `charLitNoAntiquot.formatter`: `visitAtom charLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.charLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn char_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("char").clone())
}
/// `strLitNoAntiquot.formatter`: `visitAtom strLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.strLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn str_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("str").clone())
}
/// `byteStrLitNoAntiquot.formatter`: `visitAtom byteStrLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.byteStrLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn byte_str_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("byteStr").clone())
}
/// `nameLitNoAntiquot.formatter`: `visitAtom nameLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.nameLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn name_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("name").clone())
}
/// `numLitNoAntiquot.formatter`: `visitAtom numLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.numLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn num_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("num").clone())
}
/// `scientificLitNoAntiquot.formatter`: `visitAtom scientificLitKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.scientificLitNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn scientific_lit_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("scientific").clone())
}
/// `fieldIdx.formatter`: `visitAtom fieldIdxKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.fieldIdx.formatter",
    boxed,
    types(ret = "()")
)]
pub fn field_idx_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("fieldIdx").clone())
}
/// `hexnum.formatter`: `visitAtom hexnumKind`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.hexnum.formatter",
    boxed,
    types(ret = "()")
)]
pub fn hexnum_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::visit_atom(m, static_name!("hexnum").clone())
}
/// `manyNoAntiquot.formatter`, `many1NoAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.manyNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn many_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::many_no_antiquot_formatter(m, p)
}
/// `optionalNoAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.optionalNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn optional_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::optional_no_antiquot_formatter(m, p)
}
/// `many1Unbox.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.many1Unbox.formatter",
    boxed,
    types(ret = "()")
)]
pub fn many1_unbox_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    f::many1_unbox_formatter(m, p)
}
/// `sepByNoAntiquot.formatter`, `sepBy1NoAntiquot.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.sepByNoAntiquot.formatter",
    boxed,
    types(ret = "()")
)]
pub fn sep_by_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj, p_sep: Obj) -> FResult<Obj> {
    f::sep_by_no_antiquot_formatter(m, p, p_sep)
}
/// `checkWsBefore.formatter`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkWsBefore.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn check_ws_before_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::check_ws_before_formatter(m)
}
/// The formatters that do nothing: `checkPrec.formatter`, `checkLhsPrec.formatter`,
/// `setLhsPrec.formatter`, `checkStackTop.formatter`, `checkLinebreakBefore.formatter`,
/// `checkTailWs.formatter`, `checkColEq/Ge/Gt.formatter`, `checkLineEq.formatter`,
/// `eoi.formatter`, `checkNoImmediateColon.formatter`, `skip.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.skip.formatter",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(ret = "()")
)]
pub fn skip_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::skip_formatter(m)
}
/// `checkNoWsBefore.formatter`: `resetLeadWord`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkNoWsBefore.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn check_no_ws_before_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::reset_lead_word(m)
}
/// `pushNone.formatter`, `hygieneInfoNoAntiquot.formatter`: `goLeft`.
pub fn go_left_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    f::go_left_formatter(m)
}
/// `interpolatedStr.formatter`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.interpolatedStr.formatter",
    boxed,
    types(ret = "()")
)]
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
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.recover.formatter", boxed, types(ret = "()"))] recover_formatter(p: Obj) => f::id_formatter;
    /// `recover'.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.recover'.formatter", boxed, types(ret = "()"))] recover_prime_formatter(p: Obj) => f::id_formatter;
    /// `withoutInfo.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.withoutInfo.formatter", boxed, types(ret = "()"))] without_info_formatter(p: Obj) => f::id_formatter;
    /// `lookahead.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.lookahead.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] lookahead_formatter(p: &Obj) => ignore_formatter;
    /// `notFollowedBy.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.notFollowedBy.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] not_followed_by_formatter(p: &Obj) => ignore_formatter;
    /// `many1NoAntiquot.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.many1NoAntiquot.formatter", boxed, types(ret = "()"))] many1_no_antiquot_formatter(p: Obj) => f::many_no_antiquot_formatter;
    /// `sepBy1NoAntiquot.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.sepBy1NoAntiquot.formatter", boxed, types(ret = "()"))] sep_by1_no_antiquot_formatter(p: Obj, p_sep: Obj) => f::sep_by_no_antiquot_formatter;
    /// `checkPrec.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkPrec.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_prec_formatter() => f::skip_formatter;
    /// `checkLhsPrec.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkLhsPrec.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_lhs_prec_formatter() => f::skip_formatter;
    /// `setLhsPrec.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.setLhsPrec.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] set_lhs_prec_formatter() => f::skip_formatter;
    /// `checkStackTop.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkStackTop.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_stack_top_formatter() => f::skip_formatter;
    /// `checkLinebreakBefore.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkLinebreakBefore.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_linebreak_before_formatter() => f::skip_formatter;
    /// `checkTailWs.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkTailWs.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_tail_ws_formatter() => f::skip_formatter;
    /// `checkColEq.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkColEq.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_eq_formatter() => f::skip_formatter;
    /// `checkColGe.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkColGe.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_ge_formatter() => f::skip_formatter;
    /// `checkColGt.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkColGt.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_gt_formatter() => f::skip_formatter;
    /// `checkLineEq.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkLineEq.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_line_eq_formatter() => f::skip_formatter;
    /// `eoi.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.eoi.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] eoi_formatter() => f::skip_formatter;
    /// `checkNoImmediateColon.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkNoImmediateColon.formatter", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_no_immediate_colon_formatter() => f::skip_formatter;
    /// `pushNone.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.pushNone.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] push_none_formatter() => f::go_left_formatter;
    /// `hygieneInfoNoAntiquot.formatter`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.hygieneInfoNoAntiquot.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] hygiene_info_no_antiquot_formatter() => f::go_left_formatter;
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
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.ident.formatter", boxed)]
pub fn ident_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_ident_formatter(m).map(drop)
}
/// `numLit.formatter := Parser.Term.num.formatter`.
#[lean_obj::builtin_formatter(
    "num",
    decl = "Lean.PrettyPrinter.Formatter.numLit.formatter",
    lean_src = "Lean/Parser.lean:112"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.numLit.formatter", boxed)]
pub fn num_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_num_formatter(m).map(drop)
}
/// `scientificLit.formatter := Parser.Term.scientific.formatter`.
#[lean_obj::builtin_formatter(
    "scientific",
    decl = "Lean.PrettyPrinter.Formatter.scientificLit.formatter",
    lean_src = "Lean/Parser.lean:113"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.scientificLit.formatter", boxed)]
pub fn scientific_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_scientific_formatter(m).map(drop)
}
/// `charLit.formatter := Parser.Term.char.formatter`.
#[lean_obj::builtin_formatter(
    "char",
    decl = "Lean.PrettyPrinter.Formatter.charLit.formatter",
    lean_src = "Lean/Parser.lean:114"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.charLit.formatter", boxed)]
pub fn char_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_char_formatter(m).map(drop)
}
/// `byteStrLit.formatter := Parser.Term.byteStr.formatter`.
#[lean_obj::builtin_formatter(
    "byteStr",
    decl = "Lean.PrettyPrinter.Formatter.byteStrLit.formatter",
    lean_src = "Lean/Parser.lean:118"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.byteStrLit.formatter", boxed)]
pub fn byte_str_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_byte_str_formatter(m).map(drop)
}
/// `strLit.formatter := Parser.Term.str.formatter`.
#[lean_obj::builtin_formatter(
    "str",
    decl = "Lean.PrettyPrinter.Formatter.strLit.formatter",
    lean_src = "Lean/Parser.lean:115"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.strLit.formatter", boxed)]
pub fn str_lit_formatter(m: &mut FormatterM<'_>) -> FResult<()> {
    crate::grammar::gen_pp::term::term_str_formatter(m).map(drop)
}
