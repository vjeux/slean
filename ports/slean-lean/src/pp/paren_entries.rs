//! The port entries of `Lean.PrettyPrinter.Parenthesizer` (`# pending` in ports.txt until their batch's
//! landing gate), with the signatures abi-verify checks against compiled Lean's IR
//! (`ParenthesizerM` handle; borrowed parameters by reference; the erased proof of
//! `withForbiddens.parenthesizer` not passed). One function per declaration: export! names each
//! port's item after its function.

#![forbid(unsafe_code)]

use crate::pp::parenthesizer as p;
use crate::pp::parenthesizer::PResult;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::monad::ParenthesizerM;

macro_rules! entries {
    ($( $(#[$doc:meta])* $name:ident ($($arg:ident: $ty:ty),*) => |$m:ident| $body:expr; )*) => {
        $( $(#[$doc])* #[allow(unused_variables)] pub fn $name($m: &mut ParenthesizerM<'_> $(, $arg: $ty)*) -> PResult<Obj> { $body } )*
    };
}

entries! {
    /// `addPrecCheck`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.addPrecCheck", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))] add_prec_check(prec: Nat) => |m| p::add_prec_check(m, &prec);
    /// `visitArgs`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.visitArgs", boxed, types(ret = "()"))] visit_args(x: Obj) => |m| p::visit_args(m, x);
    /// `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.visitToken", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] visit_token() => |m| p::visit_token(m);
    /// `orelse.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.orelse.parenthesizer", boxed, types(ret = "()"))] orelse_parenthesizer(p1: Obj, p2: Obj) => |m| p::orelse_parenthesizer(m, p1, p2);
    /// `recover.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.recover.parenthesizer", boxed, types(ret = "()"))] recover_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `recover'.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.recover'.parenthesizer", boxed, types(ret = "()"))] recover_prime_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `withAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withAntiquot.parenthesizer", boxed, types(ret = "()"))] with_antiquot_parenthesizer(anti_p: Obj, x: Obj) => |m| p::with_antiquot_parenthesizer(m, anti_p, x);
    /// `withAntiquotSuffixSplice.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withAntiquotSuffixSplice.parenthesizer", boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))] with_antiquot_suffix_splice_parenthesizer(kind: &Name, x: Obj, suffix: Obj) => |m| p::with_antiquot_suffix_splice_parenthesizer(m, x, suffix);
    /// `tokenWithAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.tokenWithAntiquot.parenthesizer", boxed, types(ret = "()"))] token_with_antiquot_parenthesizer(x: Obj) => |m| p::token_with_antiquot_parenthesizer(m, x);
    /// `parserOfStack.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.parserOfStack.parenthesizer", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, types(ret = "()"))] parser_of_stack_parenthesizer(offset: &Nat, prec: &Nat) => |m| p::parser_of_stack_parenthesizer(m, offset);
    /// `error.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.error.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] error_parenthesizer(msg: &LString) => |m| p::skip_parenthesizer(m);
    /// `errorAtSavedPos.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.errorAtSavedPos.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] error_at_saved_pos_parenthesizer(msg: &LString, delta: bool) => |m| p::skip_parenthesizer(m);
    /// `atomic.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.atomic.parenthesizer", boxed, types(ret = "()"))] atomic_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `lookahead.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.lookahead.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] lookahead_parenthesizer(x: &Obj) => |m| p::skip_parenthesizer(m);
    /// `notFollowedBy.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.notFollowedBy.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] not_followed_by_parenthesizer(x: &Obj) => |m| p::skip_parenthesizer(m);
    /// `andthen.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.andthen.parenthesizer", boxed, types(ret = "()"))] andthen_parenthesizer(p1: Obj, p2: Obj) => |m| p::andthen_parenthesizer(m, p1, p2);
    /// `node.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.node.parenthesizer", boxed, types(ret = "()"))] node_parenthesizer(k: Name, x: Obj) => |m| p::node_parenthesizer(m, k, x);
    /// `checkPrec.parenthesizer`: `addPrecCheck prec`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkPrec.parenthesizer", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))] check_prec_parenthesizer(prec: Nat) => |m| p::add_prec_check(m, &prec);
    /// `withFn.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withFn.parenthesizer", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed, types(ret = "()"))] with_fn_parenthesizer(f: &Obj, x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `withForbiddens.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withForbiddens.parenthesizer", erased = [2], boxed, red_arg(x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))] with_forbiddens_parenthesizer(tks: &LArray<LString>, x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `leadingNode.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.leadingNode.parenthesizer", boxed, types(ret = "()"))] leading_node_parenthesizer(k: Name, prec: Nat, x: Obj) => |m| p::leading_node_parenthesizer(m, k, &prec, x);
    /// `trailingNode.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.trailingNode.parenthesizer", boxed, types(ret = "()"))] trailing_node_parenthesizer(k: Name, prec: Nat, lhs_prec: Nat, x: Obj) => |m| p::trailing_node_parenthesizer(m, k, &prec, &lhs_prec, x);
    /// `rawCh.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.rawCh.parenthesizer", boxed, red_arg(x2 borrowed, void), red_arg_boxed, types(ret = "()"))] raw_ch_parenthesizer(ch: char) => |m| p::visit_token(m);
    /// `identNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.identNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed, types(ret = "()"))] ident_no_antiquot_parenthesizer() => |m| p::ident_no_antiquot_parenthesizer(m);
    /// `rawIdentNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.rawIdentNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] raw_ident_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `identEq.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.identEq.parenthesizer", boxed, red_arg(x2 borrowed, void), red_arg_boxed, types(ret = "()"))] ident_eq_parenthesizer(id: &Name) => |m| p::visit_token(m);
    /// `charLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.charLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] char_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `strLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.strLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] str_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `byteStrLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.byteStrLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] byte_str_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `nameLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.nameLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] name_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `numLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.numLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] num_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `scientificLitNoAntiquot.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.scientificLitNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] scientific_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `fieldIdx.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.fieldIdx.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] field_idx_parenthesizer() => |m| p::visit_token(m);
    /// `hexnum.parenthesizer`: `visitToken`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.hexnum.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] hexnum_parenthesizer() => |m| p::visit_token(m);
    /// `manyNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.manyNoAntiquot.parenthesizer", boxed, types(ret = "()"))] many_no_antiquot_parenthesizer(x: Obj) => |m| p::many_no_antiquot_parenthesizer(m, x);
    /// `many1NoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.many1NoAntiquot.parenthesizer", boxed, types(ret = "()"))] many1_no_antiquot_parenthesizer(x: Obj) => |m| p::many_no_antiquot_parenthesizer(m, x);
    /// `many1Unbox.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.many1Unbox.parenthesizer", boxed, types(ret = "()"))] many1_unbox_parenthesizer(x: Obj) => |m| p::many1_unbox_parenthesizer(m, x);
    /// `optionalNoAntiquot.parenthesizer`: `visitArgs p`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.optionalNoAntiquot.parenthesizer", boxed, types(ret = "()"))] optional_no_antiquot_parenthesizer(x: Obj) => |m| p::visit_args(m, x);
    /// `sepByNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.sepByNoAntiquot.parenthesizer", boxed, types(ret = "()"))] sep_by_no_antiquot_parenthesizer(x: Obj, sep: Obj) => |m| p::sep_by_no_antiquot_parenthesizer(m, x, sep);
    /// `sepBy1NoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.sepBy1NoAntiquot.parenthesizer", boxed, types(ret = "()"))] sep_by1_no_antiquot_parenthesizer(x: Obj, sep: Obj) => |m| p::sep_by_no_antiquot_parenthesizer(m, x, sep);
    /// `withPosition.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withPosition.parenthesizer", boxed, types(ret = "()"))] with_position_parenthesizer(x: Obj) => |m| p::with_position_parenthesizer(m, x);
    /// `withPositionAfterLinebreak.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withPositionAfterLinebreak.parenthesizer", boxed, types(ret = "()"))] with_position_after_linebreak_parenthesizer(x: Obj) => |m| p::with_position_parenthesizer(m, x);
    /// `withoutInfo.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.withoutInfo.parenthesizer", boxed, types(ret = "()"))] without_info_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `checkStackTop.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkStackTop.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_stack_top_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkWsBefore.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkWsBefore.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_ws_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkNoWsBefore.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkNoWsBefore.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_no_ws_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkLinebreakBefore.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkLinebreakBefore.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_linebreak_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkTailWs.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkTailWs.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_tail_ws_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColEq.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkColEq.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_eq_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColGe.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkColGe.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_ge_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColGt.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkColGt.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_col_gt_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkLineEq.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkLineEq.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_line_eq_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `eoi.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.eoi.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] eoi_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkNoImmediateColon.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkNoImmediateColon.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] check_no_immediate_colon_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `skip.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.skip.parenthesizer", boxed, red_arg(void), red_arg_boxed, types(ret = "()"))] skip_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `pushNone.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.pushNone.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] push_none_parenthesizer() => |m| p::go_left_parenthesizer(m);
    /// `hygieneInfoNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.hygieneInfoNoAntiquot.parenthesizer", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))] hygiene_info_no_antiquot_parenthesizer() => |m| p::go_left_parenthesizer(m);
    /// `interpolatedStr.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.interpolatedStr.parenthesizer", boxed, types(ret = "()"))] interpolated_str_parenthesizer(x: Obj) => |m| p::interpolated_str_parenthesizer(m, x);
    /// `rawStx.parenthesizer`: `goLeft`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.rawStx.parenthesizer", boxed, red_arg(x2 borrowed, void), red_arg_boxed, types(ret = "()"))] raw_stx_parenthesizer(prec: &Nat) => |m| p::go_left_parenthesizer(m);
}

/// `@[builtin_category_parenthesizer rawStx] def rawStx.parenthesizer` (spec 002 FR19): its
/// registration; the port entry is `raw_stx_parenthesizer` above, built by the table macro.
#[lean_obj::builtin_category_parenthesizer(
    "rawStx",
    decl = "Lean.PrettyPrinter.Parenthesizer.rawStx.parenthesizer",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:407"
)]
#[allow(dead_code)]
fn raw_stx_parenthesizer_registration() {}

// src/Lean/Parser.lean:76-80: the token kinds' parenthesizers, `@[builtin_parenthesizer <kind>]`
// registrations of the generated `Parser.Term` combinators (whose own registrations carry the
// parser's name, not the kind).

/// `ident.parenthesizer := Parser.Term.ident.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "ident",
    decl = "Lean.PrettyPrinter.Parenthesizer.ident.parenthesizer",
    lean_src = "Lean/Parser.lean:76"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.ident.parenthesizer", boxed)]
pub fn ident_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_ident_parenthesizer(m).map(drop)
}
/// `numLit.parenthesizer := Parser.Term.num.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "num",
    decl = "Lean.PrettyPrinter.Parenthesizer.numLit.parenthesizer",
    lean_src = "Lean/Parser.lean:77"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.numLit.parenthesizer", boxed)]
pub fn num_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_num_parenthesizer(m).map(drop)
}
/// `scientificLit.parenthesizer := Parser.Term.scientific.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "scientific",
    decl = "Lean.PrettyPrinter.Parenthesizer.scientificLit.parenthesizer",
    lean_src = "Lean/Parser.lean:78"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.scientificLit.parenthesizer", boxed)]
pub fn scientific_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_scientific_parenthesizer(m).map(drop)
}
/// `charLit.parenthesizer := Parser.Term.char.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "char",
    decl = "Lean.PrettyPrinter.Parenthesizer.charLit.parenthesizer",
    lean_src = "Lean/Parser.lean:79"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.charLit.parenthesizer", boxed)]
pub fn char_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_char_parenthesizer(m).map(drop)
}
/// `byteStrLit.parenthesizer := Parser.Term.byteStr.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "byteStr",
    decl = "Lean.PrettyPrinter.Parenthesizer.byteStrLit.parenthesizer",
    lean_src = "Lean/Parser.lean:82"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.byteStrLit.parenthesizer", boxed)]
pub fn byte_str_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_byte_str_parenthesizer(m).map(drop)
}
/// `strLit.parenthesizer := Parser.Term.str.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "str",
    decl = "Lean.PrettyPrinter.Parenthesizer.strLit.parenthesizer",
    lean_src = "Lean/Parser.lean:80"
)]
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.strLit.parenthesizer", boxed)]
pub fn str_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_str_parenthesizer(m).map(drop)
}
