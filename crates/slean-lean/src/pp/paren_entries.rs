//! The port entries of `Lean.PrettyPrinter.Parenthesizer` (`# pending` in ports.txt until their batch's
//! landing gate), with the signatures `cargo xtask abi-gen --exports` derives from compiled Lean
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
    add_prec_check(prec: Nat) => |m| p::add_prec_check(m, &prec);
    /// `visitArgs`.
    visit_args(x: Obj) => |m| p::visit_args(m, x);
    /// `visitToken`.
    visit_token() => |m| p::visit_token(m);
    /// `orelse.parenthesizer`.
    orelse_parenthesizer(p1: Obj, p2: Obj) => |m| p::orelse_parenthesizer(m, p1, p2);
    /// `recover.parenthesizer`.
    recover_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `recover'.parenthesizer`.
    recover_prime_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `withAntiquot.parenthesizer`.
    with_antiquot_parenthesizer(anti_p: Obj, x: Obj) => |m| p::with_antiquot_parenthesizer(m, anti_p, x);
    /// `withAntiquotSuffixSplice.parenthesizer`.
    with_antiquot_suffix_splice_parenthesizer(kind: &Name, x: Obj, suffix: Obj) => |m| p::with_antiquot_suffix_splice_parenthesizer(m, x, suffix);
    /// `tokenWithAntiquot.parenthesizer`.
    token_with_antiquot_parenthesizer(x: Obj) => |m| p::token_with_antiquot_parenthesizer(m, x);
    /// `parserOfStack.parenthesizer`.
    parser_of_stack_parenthesizer(offset: &Nat, prec: &Nat) => |m| p::parser_of_stack_parenthesizer(m, offset);
    /// `error.parenthesizer`.
    error_parenthesizer(msg: &LString) => |m| p::skip_parenthesizer(m);
    /// `errorAtSavedPos.parenthesizer`.
    error_at_saved_pos_parenthesizer(msg: &LString, delta: bool) => |m| p::skip_parenthesizer(m);
    /// `atomic.parenthesizer`.
    atomic_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `lookahead.parenthesizer`.
    lookahead_parenthesizer(x: &Obj) => |m| p::skip_parenthesizer(m);
    /// `notFollowedBy.parenthesizer`.
    not_followed_by_parenthesizer(x: &Obj) => |m| p::skip_parenthesizer(m);
    /// `andthen.parenthesizer`.
    andthen_parenthesizer(p1: Obj, p2: Obj) => |m| p::andthen_parenthesizer(m, p1, p2);
    /// `node.parenthesizer`.
    node_parenthesizer(k: Name, x: Obj) => |m| p::node_parenthesizer(m, k, x);
    /// `checkPrec.parenthesizer`: `addPrecCheck prec`.
    check_prec_parenthesizer(prec: Nat) => |m| p::add_prec_check(m, &prec);
    /// `withFn.parenthesizer`.
    with_fn_parenthesizer(f: &Obj, x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `withForbiddens.parenthesizer`.
    with_forbiddens_parenthesizer(tks: &LArray<LString>, x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `leadingNode.parenthesizer`.
    leading_node_parenthesizer(k: Name, prec: Nat, x: Obj) => |m| p::leading_node_parenthesizer(m, k, &prec, x);
    /// `trailingNode.parenthesizer`.
    trailing_node_parenthesizer(k: Name, prec: Nat, lhs_prec: Nat, x: Obj) => |m| p::trailing_node_parenthesizer(m, k, &prec, &lhs_prec, x);
    /// `rawCh.parenthesizer`: `visitToken`.
    raw_ch_parenthesizer(ch: char) => |m| p::visit_token(m);
    /// `identNoAntiquot.parenthesizer`.
    ident_no_antiquot_parenthesizer() => |m| p::ident_no_antiquot_parenthesizer(m);
    /// `rawIdentNoAntiquot.parenthesizer`: `visitToken`.
    raw_ident_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `identEq.parenthesizer`: `visitToken`.
    ident_eq_parenthesizer(id: &Name) => |m| p::visit_token(m);
    /// `charLitNoAntiquot.parenthesizer`: `visitToken`.
    char_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `strLitNoAntiquot.parenthesizer`: `visitToken`.
    str_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `nameLitNoAntiquot.parenthesizer`: `visitToken`.
    name_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `numLitNoAntiquot.parenthesizer`: `visitToken`.
    num_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `scientificLitNoAntiquot.parenthesizer`: `visitToken`.
    scientific_lit_no_antiquot_parenthesizer() => |m| p::visit_token(m);
    /// `fieldIdx.parenthesizer`: `visitToken`.
    field_idx_parenthesizer() => |m| p::visit_token(m);
    /// `hexnum.parenthesizer`: `visitToken`.
    hexnum_parenthesizer() => |m| p::visit_token(m);
    /// `manyNoAntiquot.parenthesizer`.
    many_no_antiquot_parenthesizer(x: Obj) => |m| p::many_no_antiquot_parenthesizer(m, x);
    /// `many1NoAntiquot.parenthesizer`.
    many1_no_antiquot_parenthesizer(x: Obj) => |m| p::many_no_antiquot_parenthesizer(m, x);
    /// `many1Unbox.parenthesizer`.
    many1_unbox_parenthesizer(x: Obj) => |m| p::many1_unbox_parenthesizer(m, x);
    /// `optionalNoAntiquot.parenthesizer`: `visitArgs p`.
    optional_no_antiquot_parenthesizer(x: Obj) => |m| p::visit_args(m, x);
    /// `sepByNoAntiquot.parenthesizer`.
    sep_by_no_antiquot_parenthesizer(x: Obj, sep: Obj) => |m| p::sep_by_no_antiquot_parenthesizer(m, x, sep);
    /// `sepBy1NoAntiquot.parenthesizer`.
    sep_by1_no_antiquot_parenthesizer(x: Obj, sep: Obj) => |m| p::sep_by_no_antiquot_parenthesizer(m, x, sep);
    /// `withPosition.parenthesizer`.
    with_position_parenthesizer(x: Obj) => |m| p::with_position_parenthesizer(m, x);
    /// `withPositionAfterLinebreak.parenthesizer`.
    with_position_after_linebreak_parenthesizer(x: Obj) => |m| p::with_position_parenthesizer(m, x);
    /// `withoutInfo.parenthesizer`.
    without_info_parenthesizer(x: Obj) => |m| p::id_parenthesizer(m, x);
    /// `checkStackTop.parenthesizer`.
    check_stack_top_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkWsBefore.parenthesizer`.
    check_ws_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkNoWsBefore.parenthesizer`.
    check_no_ws_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkLinebreakBefore.parenthesizer`.
    check_linebreak_before_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkTailWs.parenthesizer`.
    check_tail_ws_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColEq.parenthesizer`.
    check_col_eq_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColGe.parenthesizer`.
    check_col_ge_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkColGt.parenthesizer`.
    check_col_gt_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkLineEq.parenthesizer`.
    check_line_eq_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `eoi.parenthesizer`.
    eoi_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `checkNoImmediateColon.parenthesizer`.
    check_no_immediate_colon_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `skip.parenthesizer`.
    skip_parenthesizer() => |m| p::skip_parenthesizer(m);
    /// `pushNone.parenthesizer`.
    push_none_parenthesizer() => |m| p::go_left_parenthesizer(m);
    /// `hygieneInfoNoAntiquot.parenthesizer`.
    hygiene_info_no_antiquot_parenthesizer() => |m| p::go_left_parenthesizer(m);
    /// `interpolatedStr.parenthesizer`.
    interpolated_str_parenthesizer(x: Obj) => |m| p::interpolated_str_parenthesizer(m, x);
    /// `rawStx.parenthesizer`: `goLeft`.
    raw_stx_parenthesizer(prec: &Nat) => |m| p::go_left_parenthesizer(m);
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
pub fn ident_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_ident_parenthesizer(m).map(drop)
}
/// `numLit.parenthesizer := Parser.Term.num.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "num",
    decl = "Lean.PrettyPrinter.Parenthesizer.numLit.parenthesizer",
    lean_src = "Lean/Parser.lean:77"
)]
pub fn num_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_num_parenthesizer(m).map(drop)
}
/// `scientificLit.parenthesizer := Parser.Term.scientific.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "scientific",
    decl = "Lean.PrettyPrinter.Parenthesizer.scientificLit.parenthesizer",
    lean_src = "Lean/Parser.lean:78"
)]
pub fn scientific_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_scientific_parenthesizer(m).map(drop)
}
/// `charLit.parenthesizer := Parser.Term.char.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "char",
    decl = "Lean.PrettyPrinter.Parenthesizer.charLit.parenthesizer",
    lean_src = "Lean/Parser.lean:79"
)]
pub fn char_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_char_parenthesizer(m).map(drop)
}
/// `strLit.parenthesizer := Parser.Term.str.parenthesizer`.
#[lean_obj::builtin_parenthesizer(
    "str",
    decl = "Lean.PrettyPrinter.Parenthesizer.strLit.parenthesizer",
    lean_src = "Lean/Parser.lean:80"
)]
pub fn str_lit_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<()> {
    crate::grammar::gen_pp::term::term_str_parenthesizer(m).map(drop)
}
