//! The ported declarations of Lean.Parser.Types and Lean.Parser.Basic as abi-gen's `port` items call
//! them (spec 016): each takes its declaration's parameters with Lean's ownership (borrowed `&T`,
//! owned `T`, closures as `Obj`) and runs the safe port in `super::types` and `super::basic`. They
//! are `# pending` in ports.txt until the parser batch is switched on (spec 004).

#![forbid(unsafe_code)]

use super::basic::{self as b, LeadingIdentBehavior as Lib, OrElseOnAntiquotBehavior as Oeb};
use super::imports as imp;
use super::types::{self as t, pos_usize};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, SourceInfo, SubstringRaw, Syntax, SyntaxApi};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::data::trie::Trie;
use lean_types::lean::parser::basic::{
    LeadingIdentBehavior, OrElseOnAntiquotBehavior, PrattParsingTables,
};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

fn cl(o: Obj) -> Closure {
    Closure::from_obj(o)
}

fn u(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn p(x: &PosRaw) -> usize {
    pos_usize(x)
}

fn lib(x: LeadingIdentBehavior) -> Lib {
    Lib::of(x as u8)
}

fn oeb(x: OrElseOnAntiquotBehavior) -> Oeb {
    Oeb::of(x as u8)
}

// ---------------------------------------------------------------------------------------------
// Lean.Parser.Types

/// `Lean.Parser.adaptCacheableContextFn`.
#[lean_obj::lean_export("Lean.Parser.adaptCacheableContextFn")]
pub fn adapt_cacheable_context_fn(
    x0: Obj,
    x1: Obj,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    t::adapt_cacheable_context_fn(cl(x0), cl(x1), &x2, x3)
}

/// `Lean.Parser.adaptUncacheableContextFn`.
#[lean_obj::lean_export("Lean.Parser.adaptUncacheableContextFn")]
pub fn adapt_uncacheable_context_fn(
    x0: Obj,
    x1: Obj,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    t::adapt_uncacheable_context_fn(cl(x0), &cl(x1), &x2, x3)
}

/// `Lean.Parser.Error.toString`.
#[lean_obj::lean_export("Lean.Parser.Error.toString")]
pub fn error_to_string(x0: Error) -> LString {
    LString::new(&t::error_to_string(&x0))
}

/// `Lean.Parser.FirstTokens.toStr`.
#[lean_obj::lean_export("Lean.Parser.FirstTokens.toStr", boxed)]
pub fn first_tokens_to_str(x0: &FirstTokens) -> LString {
    LString::new(&t::first_tokens_to_str(x0))
}

fn char_of(c: u32) -> char {
    char::from_u32(c).unwrap_or('A')
}

/// `Lean.Parser.getNext input pos`: the character after `pos`.
pub fn get_next(x0: &LString, x1: &PosRaw) -> char {
    let next = slean_rt::string::utf8_next(x0, x1.byte_idx());
    char_of(slean_rt::string::utf8_get(x0, &next))
}

/// `Lean.Parser.initCacheForInput`.
pub fn init_cache_for_input(x0: &LString) -> ParserCache {
    t::init_cache_for_input(x0)
}

/// `Lean.Parser.InputContext.atEnd`.
#[lean_obj::lean_export("Lean.Parser.InputContext.atEnd", boxed)]
pub fn input_context_at_end(x0: &InputContext, x1: &PosRaw) -> bool {
    match x1.byte_idx().to_small() {
        Some(i) => t::input_at_end(x0, i),
        None => true,
    }
}

/// `Lean.Parser.InputContext.input`: the input up to `endPos`.
#[lean_obj::lean_export("Lean.Parser.InputContext.input", boxed)]
pub fn input_context_input(x0: &InputContext) -> LString {
    slean_rt::string::utf8_extract(x0.input_string(), &Nat::small(0), x0.end_pos().byte_idx())
}

/// `Lean.Parser.InputContext.mk input fileName endPos _ fileMap`.
#[lean_obj::lean_export("Lean.Parser.InputContext.mk", erased = [3], red_arg(x0, x1, x2, x4))]
pub fn input_context_mk(x0: LString, x1: LString, x2: PosRaw, x4: FileMap) -> InputContext {
    InputContext::mk(x0, x1, x4, x2)
}

/// `instBEqCacheableParserContext`'s comparison: `forbiddenTks` by pointer first.
pub fn inst_b_eq_cacheable_parser_context_unsafe_2(
    x0: &CacheableParserContext,
    x1: &CacheableParserContext,
) -> bool {
    if Value::as_obj(x0).ptr_eq(Value::as_obj(x1)) {
        return true;
    }
    x0.prec() == x1.prec()
        && x0.quot_depth() == x1.quot_depth()
        && x0.suppress_inside_quot() == x1.suppress_inside_quot()
        && match (x0.saved_pos_q().get(), x1.saved_pos_q().get()) {
            (None, None) => true,
            (Some(a), Some(b)) => a.byte_idx() == b.byte_idx(),
            _ => false,
        }
        && (Value::as_obj(x0.forbidden_tks()).ptr_eq(Value::as_obj(x1.forbidden_tks()))
            || (x0.forbidden_tks().len() == x1.forbidden_tks().len()
                && x0
                    .forbidden_tks()
                    .iter()
                    .zip(x1.forbidden_tks().iter())
                    .all(|(a, b)| a.as_bytes() == b.as_bytes())))
}

/// `Lean.Parser.mkAtom`.
pub fn mk_atom(x0: SourceInfo, x1: LString) -> Syntax {
    Syntax::atom(x0, x1)
}

/// `Lean.Parser.mkIdent`.
pub fn mk_ident(x0: SourceInfo, x1: SubstringRaw, x2: Name) -> Syntax {
    b::mk_ident(x0, x1, x2)
}

/// `Lean.Parser.ParserContext.setEndPos`.
pub fn parser_context_set_end_pos(x0: ParserContext, x1: PosRaw) -> ParserContext {
    let core = x0.to_parser_context_core().clone();
    let input = core.to_input_context().clone().with_end_pos(x1);
    ParserContext::mk(core.with_to_input_context(input))
}

/// `Lean.Parser.ParserFn.run p ictx pmctx tokens s`.
#[lean_obj::lean_export("Lean.Parser.ParserFn.run")]
pub fn parser_fn_run(
    x0: Obj,
    x1: InputContext,
    x2: ParserModuleContext,
    x3: Trie<LString>,
    x4: ParserState,
) -> ParserState {
    let cc = CacheableParserContext::mk(
        Nat::small(0),
        Nat::small(0),
        false,
        LOption::none(),
        LArray::new(),
    );
    let c = ParserContext::mk(ParserContextCore::mk(x1, x2, cc, x3));
    t::run(&cl(x0), &c, x4)
}

/// `Lean.Parser.ParserState.allErrors`.
#[lean_obj::lean_export("Lean.Parser.ParserState.allErrors")]
pub fn parser_state_all_errors(x0: ParserState) -> LArray<Prod<PosRaw, Prod<SyntaxStack, Error>>> {
    let mut a = x0.recovered_errors().clone();
    if let Some(e) = x0.error_msg().get() {
        a = a.push(Prod::new(
            x0.pos().clone(),
            Prod::new(x0.stx_stack().clone(), e.clone()),
        ));
    }
    a
}

/// `Lean.Parser.ParserState.mkEOIError`.
pub fn parser_state_mk_eoi_error(x0: ParserState, x1: List<LString>) -> ParserState {
    t::mk_eoi_error(x0, x1)
}

/// `Lean.Parser.ParserState.mkError`.
#[lean_obj::lean_export("Lean.Parser.ParserState.mkError")]
pub fn parser_state_mk_error(x0: ParserState, x1: LString) -> ParserState {
    t::mk_error(x0, x1.as_str())
}

/// `Lean.Parser.ParserState.mkUnexpectedError`.
#[lean_obj::lean_export("Lean.Parser.ParserState.mkUnexpectedError", boxed)]
pub fn parser_state_mk_unexpected_error(
    x0: ParserState,
    x1: LString,
    x2: List<LString>,
    x3: bool,
) -> ParserState {
    t::mk_unexpected_error(x0, x1, x2, x3)
}

/// `Lean.Parser.ParserState.pushSyntax`.
#[lean_obj::lean_export("Lean.Parser.ParserState.pushSyntax")]
pub fn parser_state_push_syntax(x0: ParserState, x1: Syntax) -> ParserState {
    t::push_syntax(x0, x1)
}

/// `Lean.Parser.ParserState.setPos`.
#[lean_obj::lean_export("Lean.Parser.ParserState.setPos")]
pub fn parser_state_set_pos(x0: ParserState, x1: PosRaw) -> ParserState {
    x0.with_pos(x1)
}

/// `Lean.Parser.ParserState.toErrorMsg`.
pub fn parser_state_to_error_msg(x0: InputContext, x1: ParserState) -> LString {
    t::to_error_msg(&x0, &x1)
}

/// `Lean.Parser.SyntaxNodeKindSet.insert`.
pub fn syntax_node_kind_set_insert(
    x0: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>,
    x1: Name,
) -> lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj> {
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    x0.insert(x1, Obj::boxed(0))
}

/// `Lean.Parser.SyntaxStack.back`.
#[lean_obj::lean_export("Lean.Parser.SyntaxStack.back", boxed)]
pub fn syntax_stack_back(x0: &SyntaxStack) -> Syntax {
    t::stack_back(x0)
}

/// `Lean.Parser.SyntaxStack.extract`.
pub fn syntax_stack_extract(x0: &SyntaxStack, x1: &Nat, x2: &Nat) -> LArray<Syntax> {
    t::stack_extract(x0, u(x1), u(x2))
}

/// `Lean.Parser.SyntaxStack.size`.
pub fn syntax_stack_size(x0: &SyntaxStack) -> Nat {
    Nat::small(t::stack_size(x0))
}

/// `Lean.Parser.SyntaxStack.toSubarray`: `raw.toSubarray drop` (`⟨raw, min drop size, size⟩`).
#[lean_obj::lean_export("Lean.Parser.SyntaxStack.toSubarray")]
pub fn syntax_stack_to_subarray(x0: SyntaxStack) -> Obj {
    let size = x0.raw().len();
    let start = u(x0.drop()).min(size);
    Obj::new_ctor(
        0,
        [
            x0.raw().clone().into_obj(),
            Nat::small(start).into_obj(),
            Nat::small(size).into_obj(),
        ],
        0,
    )
    .finish()
}

/// Run `p` and record result in parser cache for any further invocation with this `parserName`, parser context, and parser state.
/// `p` cannot access syntax stack elements pushed before the invocation in order to make caching independent of parser history.
/// As this excludes trailing parsers from being cached, we also reset `lhsPrec`, which is not read but set by leading parsers, to 0
/// in order to increase cache hits. Finally, `errorMsg` is also reset to `none` as a leading parser should not be called in the first
/// place if there was an error.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withCache",
    lean_src = "Lean/Parser/Types.lean:572",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withCache")]
pub fn with_cache(x0: Name, x1: Parser) -> Parser {
    b::with_fn(|f| imp::with_cache_fn_pap(x0.into_obj(), f.into_obj()), x1)
}

/// `Lean.Parser.withCacheFn`.
#[lean_obj::lean_export("Lean.Parser.withCacheFn")]
pub fn with_cache_fn(x0: Name, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    t::with_cache_fn(x0, cl(x1), x2, x3)
}

/// `Lean.Parser.withFn f p`.
pub fn with_fn(x0: Obj, x1: Parser) -> Parser {
    let f = cl(x0);
    b::with_fn(|pf| cl(f.apply1(pf.into_obj())), x1)
}

/// `Lean.Parser.withResetCache p`.
#[lean_obj::lean_export("Lean.Parser.withResetCache")]
pub fn with_reset_cache(x0: Parser) -> Parser {
    b::with_fn(|f| imp::with_reset_cache_fn_pap(f.into_obj()), x0)
}

/// `Lean.Parser.withResetCacheFn`.
#[lean_obj::lean_export("Lean.Parser.withResetCacheFn")]
pub fn with_reset_cache_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    let pf = cl(x0);
    t::with_reset_cache_fn(|c, s| t::run(&pf, c, s), &x1, x2)
}

// ---------------------------------------------------------------------------------------------
// Lean.Parser.Basic: combinators

/// `Lean.Parser.andthen`.
#[lean_obj::lean_export("Lean.Parser.andthen")]
pub fn andthen(x0: Parser, x1: Parser) -> Parser {
    b::andthen(&x0, &x1)
}

/// `Lean.Parser.andthenFn`.
#[lean_obj::lean_export("Lean.Parser.andthenFn")]
pub fn andthen_fn(x0: Obj, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::andthen_fn(cl(x0), cl(x1), x2, x3)
}

/// `Lean.Parser.andthenInfo`.
#[lean_obj::lean_export("Lean.Parser.andthenInfo")]
pub fn andthen_info(x0: ParserInfo, x1: ParserInfo) -> ParserInfo {
    b::andthen_info(&x0, &x1)
}

/// `Lean.Parser.anyOfFn`.
#[lean_obj::lean_export("Lean.Parser.anyOfFn")]
pub fn any_of_fn(x0: List<Parser>, x1: ParserContext, x2: ParserState) -> ParserState {
    b::any_of_fn(&x0, &x1, x2)
}

/// The `atomic(p)` parser parses `p`, returns the same result as `p` and fails iff `p` fails,
/// but if `p` fails after consuming some tokens `atomic(p)` will fail without consuming tokens.
/// This is important for the `p <|> q` combinator, because it is not backtracking, and will fail if
/// `p` fails after consuming some tokens. To get backtracking behavior, use `atomic(p) <|> q` instead.
///
/// This parser has the same arity as `p` - it produces the same result as `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.atomic",
    lean_src = "Lean/Parser/Basic.lean:308",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.atomic")]
pub fn atomic(x0: Parser) -> Parser {
    b::atomic(x0)
}

/// `Lean.Parser.atomicFn`.
#[lean_obj::lean_export("Lean.Parser.atomicFn")]
pub fn atomic_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::atomic_fn(&cl(x0), &x1, x2)
}

/// `Lean.Parser.categoryParser`.
#[lean_obj::lean_export("Lean.Parser.categoryParser")]
pub fn category_parser(x0: Name, x1: Nat) -> Parser {
    b::category_parser(x0, x1)
}

/// `Lean.Parser.categoryParserFn`.
#[lean_obj::lean_export("Lean.Parser.categoryParserFn")]
pub fn category_parser_fn(x0: Name, x1: ParserContext, x2: ParserState) -> ParserState {
    b::category_parser_fn(&x0, &x1, x2)
}

/// `Lean.Parser.charLitFn`.
#[lean_obj::lean_export("Lean.Parser.charLitFn")]
pub fn char_lit_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::char_lit_fn(&x0, x1)
}

/// `Lean.Parser.checkLhsPrecFn`.
#[lean_obj::lean_export("Lean.Parser.checkLhsPrecFn", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
pub fn check_lhs_prec_fn(x0: &Nat, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::check_lhs_prec_fn(x0, x2)
}

/// `Lean.Parser.checkPrec`.
pub fn check_prec(x0: Nat) -> Parser {
    b::check_prec(x0)
}

/// `Lean.Parser.checkPrecFn`.
#[lean_obj::lean_export("Lean.Parser.checkPrecFn", boxed)]
pub fn check_prec_fn(x0: &Nat, x1: &ParserContext, x2: ParserState) -> ParserState {
    b::check_prec_fn(x0, x1, x2)
}

/// `Lean.Parser.checkStackTop`.
pub fn check_stack_top(x0: Obj, x1: LString) -> Parser {
    b::check_stack_top(cl(x0), x1)
}

/// `Lean.Parser.checkStackTopFn`.
#[lean_obj::lean_export("Lean.Parser.checkStackTopFn", boxed, red_arg(x0, x1, x3))]
pub fn check_stack_top_fn(
    x0: Obj,
    x1: LString,
    _x2: &ParserContext,
    x3: ParserState,
) -> ParserState {
    b::check_stack_top_fn(&cl(x0), x1, x3)
}

/// `Lean.Parser.checkTailLinebreak`.
pub fn check_tail_linebreak(x0: &Syntax) -> bool {
    b::check_tail_linebreak(x0)
}

/// `Lean.Parser.chFn`.
#[lean_obj::lean_export("Lean.Parser.chFn", boxed)]
pub fn ch_fn(x0: char, x1: bool, x2: ParserContext, x3: ParserState) -> ParserState {
    b::ch_fn(x0 as u32, x1, &x2, x3)
}

/// `Lean.Parser.dbgTraceStateFn`.
#[lean_obj::lean_export("Lean.Parser.dbgTraceStateFn")]
pub fn dbg_trace_state_fn(x0: LString, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::dbg_trace_state_fn(&x0, &cl(x1), &x2, x3)
}

/// `Lean.Parser.eoiFn`.
#[lean_obj::lean_export("Lean.Parser.eoiFn", boxed)]
pub fn eoi_fn(x0: &ParserContext, x1: ParserState) -> ParserState {
    b::eoi_fn(x0, x1)
}

/// Generate an error at the position saved with the `withPosition` combinator.
/// If `delta == true`, then it reports at saved position+1.
/// This useful to make sure a parser consumed at least one character.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.errorAtSavedPos",
    lean_src = "Lean/Parser/Basic.lean:155",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.errorAtSavedPos", boxed)]
pub fn error_at_saved_pos(x0: LString, x1: bool) -> Parser {
    b::error_at_saved_pos(x0, x1)
}

/// `Lean.Parser.errorAtSavedPosFn`.
#[lean_obj::lean_export("Lean.Parser.errorAtSavedPosFn", boxed)]
pub fn error_at_saved_pos_fn(
    x0: LString,
    x1: bool,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    b::error_at_saved_pos_fn(x0, x1, &x2, x3)
}

/// `Lean.Parser.fieldIdxFn`.
#[lean_obj::lean_export("Lean.Parser.fieldIdxFn")]
pub fn field_idx_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::field_idx_fn(&x0, x1)
}

/// `Lean.Parser.finishCommentBlock`.
pub fn finish_comment_block(x0: bool, x1: Nat, x2: &ParserContext, x3: ParserState) -> ParserState {
    b::finish_comment_block(x0, u(&x1), x2, x3)
}

/// `Lean.Parser.hexDigitFn`.
pub fn hex_digit_fn(x0: &ParserContext, x1: ParserState) -> ParserState {
    b::hex_digit_fn(x0, x1)
}

/// `Lean.Parser.hexnumFn`.
#[lean_obj::lean_export("Lean.Parser.hexnumFn")]
pub fn hexnum_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::hexnum_fn(&x0, x1)
}

/// `Lean.Parser.hygieneInfoFn`.
#[lean_obj::lean_export("Lean.Parser.hygieneInfoFn", boxed)]
pub fn hygiene_info_fn(x0: &ParserContext, x1: ParserState) -> ParserState {
    b::hygiene_info_fn(x0, x1)
}

/// `Lean.Parser.identEqFn`.
#[lean_obj::lean_export("Lean.Parser.identEqFn")]
pub fn ident_eq_fn(x0: Name, x1: ParserContext, x2: ParserState) -> ParserState {
    b::ident_eq_fn(&x0, &x1, x2)
}

/// `Lean.Parser.identFn`.
#[lean_obj::lean_export("Lean.Parser.identFn")]
pub fn ident_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::ident_fn(&x0, x1)
}

/// `Lean.Parser.incQuotDepth`.
pub fn inc_quot_depth(x0: Parser) -> Parser {
    b::inc_quot_depth(x0)
}

/// `Lean.Parser.indexed`.
pub fn indexed(
    x1: &Obj,
    x2: ParserContext,
    x3: ParserState,
    x4: LeadingIdentBehavior,
) -> Prod<ParserState, List<Obj>> {
    let (s, ps) = b::indexed(x1, &x2, x3, lib(x4));
    Prod::new(s, ps)
}

/// `Lean.Parser.leadingNode`.
#[lean_obj::lean_export("Lean.Parser.leadingNode")]
pub fn leading_node(x0: Name, x1: Nat, x2: Parser) -> Parser {
    b::leading_node(&x0, &x1, &x2)
}

/// `Lean.Parser.leadingParser`.
pub fn leading_parser(
    x0: Name,
    x1: PrattParsingTables,
    x2: LeadingIdentBehavior,
    x3: Obj,
    x4: ParserContext,
    x5: ParserState,
) -> ParserState {
    b::leading_parser(&x0, &x1, lib(x2), &cl(x3), &x4, x5)
}

/// `Lean.Parser.leadingParserAux`.
#[lean_obj::lean_export("Lean.Parser.leadingParserAux", boxed, repr(x2 = u8))]
pub fn leading_parser_aux(
    x0: Name,
    x1: PrattParsingTables,
    x2: LeadingIdentBehavior,
    x3: ParserContext,
    x4: ParserState,
) -> ParserState {
    b::leading_parser_aux(&x0, &x1, lib(x2), &x3, x4)
}

/// `lookahead(p)` runs `p` and fails if `p` does, but it produces no parse nodes and rewinds the
/// position to the original state on success. So for example `lookahead("=>")` will ensure that the
/// next token is `"=>"`, without actually consuming this token.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.lookahead",
    lean_src = "Lean/Parser/Basic.lean:392",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.lookahead")]
pub fn lookahead(x0: Parser) -> Parser {
    b::lookahead(x0)
}

/// `Lean.Parser.lookaheadFn`.
#[lean_obj::lean_export("Lean.Parser.lookaheadFn")]
pub fn lookahead_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::lookahead_fn(&cl(x0), &x1, x2)
}

/// `Lean.Parser.many1Fn`.
#[lean_obj::lean_export("Lean.Parser.many1Fn")]
pub fn many1_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::many1_fn(&cl(x0), &x1, x2)
}

/// `Lean.Parser.many1NoAntiquot`.
pub fn many1_no_antiquot(x0: Parser) -> Parser {
    b::many1_no_antiquot(x0)
}

/// `Lean.Parser.many1Unbox`.
#[lean_obj::lean_export("Lean.Parser.many1Unbox")]
pub fn many1_unbox(x0: Parser) -> Parser {
    b::many1_unbox(x0)
}

/// `Lean.Parser.manyAux`.
#[lean_obj::lean_export("Lean.Parser.manyAux")]
pub fn many_aux(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::many_aux(&cl(x0), &x1, x2)
}

/// `Lean.Parser.manyFn`.
#[lean_obj::lean_export("Lean.Parser.manyFn")]
pub fn many_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::many_fn(&cl(x0), &x1, x2)
}

/// `Lean.Parser.manyNoAntiquot`.
pub fn many_no_antiquot(x0: Parser) -> Parser {
    b::many_no_antiquot(&x0)
}

/// Define parser for `$e` (if `anonymous == true`) and `$e:name`.
/// `kind` is embedded in the antiquotation's kind, and checked at syntax `match` unless `isPseudoKind` is true.
/// Antiquotations can be escaped as in `$$e`, which produces the syntax tree for `$e`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.mkAntiquot",
    lean_src = "Lean/Parser/Basic.lean:1861",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.mkAntiquot", boxed)]
pub fn mk_antiquot(x0: LString, x1: Name, x2: bool, x3: bool) -> Parser {
    b::mk_antiquot(&x0, &x1, x2, x3)
}

/// Parse `$[p]suffix`, e.g. `$[p],*`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.mkAntiquotSplice",
    lean_src = "Lean/Parser/Basic.lean:1905",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.mkAntiquotSplice")]
pub fn mk_antiquot_splice(x0: Name, x1: Parser, x2: Parser) -> Parser {
    b::mk_antiquot_splice(&x0, &x1, &x2)
}

/// `Lean.Parser.mkAtomicInfo`.
#[lean_obj::lean_export("Lean.Parser.mkAtomicInfo")]
pub fn mk_atomic_info(x0: LString) -> ParserInfo {
    b::mk_atomic_info(x0.as_str())
}

/// `Lean.Parser.mkNodeToken`.
#[lean_obj::lean_export("Lean.Parser.mkNodeToken", boxed)]
pub fn mk_node_token(
    x0: Name,
    x1: PosRaw,
    x2: bool,
    x3: ParserContext,
    x4: ParserState,
) -> ParserState {
    b::mk_node_token(&x0, p(&x1), x2, &x3, x4)
}

/// `Lean.Parser.nameLitFn`.
#[lean_obj::lean_export("Lean.Parser.nameLitFn")]
pub fn name_lit_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::name_lit_fn(&x0, x1)
}

/// `Lean.Parser.node`.
#[lean_obj::lean_export("Lean.Parser.node")]
pub fn node(x0: Name, x1: Parser) -> Parser {
    b::node(&x0, &x1)
}

/// `Lean.Parser.nodeFn`.
#[lean_obj::lean_export("Lean.Parser.nodeFn")]
pub fn node_fn(x0: Name, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::node_fn(x0, cl(x1), x2, x3)
}

/// `Lean.Parser.nodeInfo`.
#[lean_obj::lean_export("Lean.Parser.nodeInfo")]
pub fn node_info(x0: Name, x1: ParserInfo) -> ParserInfo {
    b::node_info(&x0, &x1)
}

/// `Lean.Parser.nodeWithAntiquot`.
pub fn node_with_antiquot(x0: LString, x1: Name, x2: Parser, x3: bool) -> Parser {
    b::node_with_antiquot(&x0, &x1, &x2, x3)
}

/// `Lean.Parser.noFirstTokenInfo`.
pub fn no_first_token_info(x0: ParserInfo) -> ParserInfo {
    b::no_first_token_info(&x0)
}

/// `Lean.Parser.nonReservedSymbol`.
#[lean_obj::lean_export("Lean.Parser.nonReservedSymbol", boxed)]
pub fn non_reserved_symbol(x0: LString, x1: bool) -> Parser {
    b::non_reserved_symbol(&x0, x1)
}

/// `Lean.Parser.nonReservedSymbolFn`.
#[lean_obj::lean_export("Lean.Parser.nonReservedSymbolFn")]
pub fn non_reserved_symbol_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::non_reserved_symbol_fn(&x0, &x1, x2)
}

/// `notFollowedBy(p, "foo")` succeeds iff `p` fails;
/// if `p` succeeds then it fails with the message `"unexpected foo"`.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.notFollowedBy",
    lean_src = "Lean/Parser/Basic.lean:408",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.notFollowedBy")]
pub fn not_followed_by(x0: Parser, x1: LString) -> Parser {
    b::not_followed_by(&x0, x1)
}

/// `Lean.Parser.notFollowedByFn`.
#[lean_obj::lean_export("Lean.Parser.notFollowedByFn", boxed)]
pub fn not_followed_by_fn(
    x0: Obj,
    x1: &LString,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    b::not_followed_by_fn(&cl(x0), x1, &x2, x3)
}

/// `Lean.Parser.numLitFn`.
#[lean_obj::lean_export("Lean.Parser.numLitFn")]
pub fn num_lit_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::num_lit_fn(&x0, x1)
}

/// `Lean.Parser.optionalFn`.
#[lean_obj::lean_export("Lean.Parser.optionalFn")]
pub fn optional_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    b::optional_fn(cl(x0), x1, x2)
}

/// `Lean.Parser.optionalNoAntiquot`.
pub fn optional_no_antiquot(x0: Parser) -> Parser {
    b::optional_no_antiquot(&x0)
}

/// Run `p`, falling back to `q` if `p` failed without consuming any input.
///
/// NOTE: In order for the pretty printer to retrace an `orelse`, `p` must be a call to `node` or some other parser
/// producing a single node kind. Nested `orelse` calls are flattened for this, i.e. `(node k1 p1 <|> node k2 p2) <|> ...`
/// is fine as well.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.orelse",
    lean_src = "Lean/Parser/Basic.lean:284",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.orelse")]
pub fn orelse(x0: Parser, x1: Parser) -> Parser {
    b::orelse(&x0, &x1)
}

/// `Lean.Parser.orelseFn`.
#[lean_obj::lean_export("Lean.Parser.orelseFn")]
pub fn orelse_fn(x0: Obj, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::orelse_fn(cl(x0), cl(x1), x2, x3)
}

/// `Lean.Parser.orelseInfo`.
pub fn orelse_info(x0: ParserInfo, x1: ParserInfo) -> ParserInfo {
    b::orelse_info(&x0, &x1)
}

/// `Lean.Parser.rawCh`.
pub fn raw_ch(x0: char, x1: bool) -> Parser {
    b::raw_ch(x0 as u32, x1)
}

/// `Lean.Parser.rawFn`.
#[lean_obj::lean_export("Lean.Parser.rawFn", boxed)]
pub fn raw_fn(x0: Obj, x1: bool, x2: ParserContext, x3: ParserState) -> ParserState {
    b::raw_fn(&cl(x0), x1, &x2, x3)
}

/// `Lean.Parser.rawIdentFn`.
#[lean_obj::lean_export("Lean.Parser.rawIdentFn", boxed)]
pub fn raw_ident_fn(x0: bool, x1: ParserContext, x2: ParserState) -> ParserState {
    b::raw_ident_fn(x0, &x1, x2)
}

/// Recover from errors in `parser` using `handler` to consume input until a known-good state has appeared.
/// If `handler` fails itself, then no recovery is performed.
///
/// `handler` is run in the state immediately after the failure.
///
/// The interactions between <|> and `recover` are subtle, especially for syntactic
/// categories that admit user extension. Consider avoiding it in these cases.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.recover",
    lean_src = "Lean/Parser/Basic.lean:325",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.recover")]
pub fn recover(x0: Parser, x1: Parser) -> Parser {
    b::recover(&x0, x1)
}

/// Recover from errors in `parser` using `handler` to consume input until a known-good state has appeared.
/// If `handler` fails itself, then no recovery is performed.
///
/// `handler` is provided with information about the failing parser's effects , and it is run in the
/// state immediately after the failure.
///
/// The interactions between <|> and `recover'` are subtle, especially for syntactic
/// categories that admit user extension. Consider avoiding it in these cases.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.recover'",
    lean_src = "Lean/Parser/Basic.lean:349",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.recover'")]
pub fn recover_prime(x0: Parser, x1: Obj) -> Parser {
    b::recover_prime(&x0, cl(x1))
}

/// `Lean.Parser.recoverFn`.
#[lean_obj::lean_export("Lean.Parser.recoverFn")]
pub fn recover_fn(x0: Obj, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::recover_fn(&cl(x0), &cl(x1), &x2, x3)
}

/// `Lean.Parser.satisfyFn`.
#[lean_obj::lean_export("Lean.Parser.satisfyFn", boxed)]
pub fn satisfy_fn(x0: Obj, x1: LString, x2: &ParserContext, x3: ParserState) -> ParserState {
    let q = cl(x0);
    b::satisfy_fn(b::CharPred::Lean(&q), &x1, x2, x3)
}

/// `Lean.Parser.scientificLitFn`.
#[lean_obj::lean_export("Lean.Parser.scientificLitFn")]
pub fn scientific_lit_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::scientific_lit_fn(&x0, x1)
}

/// `Lean.Parser.sepBy`.
pub fn sep_by(x0: Parser, x1: LString, x2: Parser, x3: bool) -> Parser {
    b::sep_by(&x0, &x1, &x2, x3)
}

/// `Lean.Parser.sepBy1`.
pub fn sep_by1(x0: Parser, x1: LString, x2: Parser, x3: bool) -> Parser {
    b::sep_by1(&x0, &x1, &x2, x3)
}

/// `Lean.Parser.sepBy1Fn`.
#[lean_obj::lean_export("Lean.Parser.sepBy1Fn", boxed)]
pub fn sep_by1_fn(x0: bool, x1: Obj, x2: Obj, x3: ParserContext, x4: ParserState) -> ParserState {
    b::sep_by1_fn(x0, &cl(x1), &cl(x2), &x3, x4)
}

/// `Lean.Parser.sepBy1NoAntiquot`.
pub fn sep_by1_no_antiquot(x0: Parser, x1: Parser, x2: bool) -> Parser {
    b::sep_by1_no_antiquot(&x0, &x1, x2)
}

/// `Lean.Parser.sepByFn`.
#[lean_obj::lean_export("Lean.Parser.sepByFn", boxed)]
pub fn sep_by_fn(x0: bool, x1: Obj, x2: Obj, x3: ParserContext, x4: ParserState) -> ParserState {
    b::sep_by_fn(x0, &cl(x1), &cl(x2), &x3, x4)
}

/// `Lean.Parser.sepByNoAntiquot`.
pub fn sep_by_no_antiquot(x0: Parser, x1: Parser, x2: bool) -> Parser {
    b::sep_by_no_antiquot(&x0, &x1, x2)
}

/// `Lean.Parser.setExpected`.
pub fn set_expected(x0: List<LString>, x1: Parser) -> Parser {
    b::set_expected(x0, x1)
}

/// `Lean.Parser.setExpectedFn`.
#[lean_obj::lean_export("Lean.Parser.setExpectedFn")]
pub fn set_expected_fn(
    x0: List<LString>,
    x1: Obj,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    b::set_expected_fn(&x0, &cl(x1), &x2, x3)
}

/// `Lean.Parser.setLhsPrecFn`.
#[lean_obj::lean_export("Lean.Parser.setLhsPrecFn", boxed, red_arg(x0, x2))]
pub fn set_lhs_prec_fn(x0: Nat, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::set_lhs_prec_fn(x0, x2)
}

/// `Lean.Parser.strAux`.
pub fn str_aux(
    x0: &LString,
    x1: LString,
    x2: PosRaw,
    x3: &ParserContext,
    x4: ParserState,
) -> ParserState {
    b::str_aux(x0, &x1, p(&x2), x3, x4)
}

/// `Lean.Parser.strLitFn`.
#[lean_obj::lean_export("Lean.Parser.strLitFn")]
pub fn str_lit_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::str_lit_fn(&x0, x1)
}

/// `Lean.Parser.suppressInsideQuot`.
#[lean_obj::lean_export("Lean.Parser.suppressInsideQuot")]
pub fn suppress_inside_quot(x0: Parser) -> Parser {
    b::adapt_cacheable_context(imp::suppress_inside_quot_lam_0_pap(), x0)
}

/// `Lean.Parser.symbol`.
#[lean_obj::lean_export("Lean.Parser.symbol")]
pub fn symbol(x0: LString) -> Parser {
    b::symbol(&x0)
}

/// `Lean.Parser.symbolFn`.
#[lean_obj::lean_export("Lean.Parser.symbolFn")]
pub fn symbol_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::symbol_fn(&x0, &x1, x2)
}

/// `Lean.Parser.symbolInfo`.
#[lean_obj::lean_export("Lean.Parser.symbolInfo")]
pub fn symbol_info(x0: LString) -> ParserInfo {
    b::symbol_info(&x0)
}

/// `Lean.Parser.takeUntilFn`.
#[lean_obj::lean_export("Lean.Parser.takeUntilFn", boxed)]
pub fn take_until_fn(x0: Obj, x1: &ParserContext, x2: ParserState) -> ParserState {
    let q = cl(x0);
    b::take_until_fn(b::CharPred::Lean(&q), x1, x2)
}

/// `Lean.Parser.takeWhile1Fn`.
#[lean_obj::lean_export("Lean.Parser.takeWhile1Fn")]
pub fn take_while1_fn(x0: Obj, x1: LString, x2: ParserContext, x3: ParserState) -> ParserState {
    let q = cl(x0);
    b::take_while1_fn(b::CharPred::Lean(&q), &x1, &x2, x3)
}

/// `Lean.Parser.takeWhileFn`.
#[lean_obj::lean_export("Lean.Parser.takeWhileFn", boxed)]
pub fn take_while_fn(x0: Obj, x1: &ParserContext, x2: ParserState) -> ParserState {
    let q = cl(x0);
    b::take_while_fn(b::CharPred::Lean(&q), x1, x2)
}

/// `Lean.Parser.termParser`.
#[lean_obj::lean_export("Lean.Parser.termParser")]
pub fn term_parser(x0: Nat) -> Parser {
    b::term_parser(x0)
}

/// `Lean.Parser.tokenAntiquotFn`.
pub fn token_antiquot_fn(x0: ParserContext, x1: ParserState) -> ParserState {
    b::token_antiquot_fn(&x0, x1)
}

/// `Lean.Parser.tokenFn`.
pub fn token_fn(x0: List<LString>, x1: ParserContext, x2: ParserState) -> ParserState {
    b::token_fn(&x0, &x1, x2)
}

/// `Lean.Parser.tokenWithAntiquot`.
#[lean_obj::lean_export("Lean.Parser.tokenWithAntiquot")]
pub fn token_with_antiquot(x0: Parser) -> Parser {
    b::token_with_antiquot(x0)
}

/// `Lean.Parser.trailingNode`.
pub fn trailing_node(x0: Name, x1: Nat, x2: Nat, x3: Parser) -> Parser {
    b::trailing_node(&x0, &x1, &x2, &x3)
}

/// `Lean.Parser.trailingNodeFn`.
#[lean_obj::lean_export("Lean.Parser.trailingNodeFn")]
pub fn trailing_node_fn(x0: Name, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::trailing_node_fn(x0, cl(x1), x2, x3)
}

/// `Lean.Parser.unicodeSymbol sym asciiSym preserveForPP`.
#[lean_obj::lean_export("Lean.Parser.unicodeSymbol", boxed, red_arg(x0, x1))]
pub fn unicode_symbol(x0: LString, x1: LString, _x2: bool) -> Parser {
    b::unicode_symbol(&x0, &x1)
}

/// `Lean.Parser.unicodeSymbolFn`.
#[lean_obj::lean_export("Lean.Parser.unicodeSymbolFn")]
pub fn unicode_symbol_fn(
    x0: LString,
    x1: LString,
    x2: ParserContext,
    x3: ParserState,
) -> ParserState {
    b::unicode_symbol_fn(&x0, &x1, &x2, x3)
}

/// `Lean.Parser.unicodeSymbolInfo`.
#[lean_obj::lean_export("Lean.Parser.unicodeSymbolInfo")]
pub fn unicode_symbol_info(x0: LString, x1: LString) -> ParserInfo {
    b::unicode_symbol_info(&x0, &x1)
}

/// `Lean.Parser.whitespace`.
#[lean_obj::lean_export("Lean.Parser.whitespace")]
pub fn whitespace(x0: ParserContext, x1: ParserState) -> ParserState {
    b::whitespace(&x0, x1)
}

/// Optimized version of `mkAntiquot ... <|> p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withAntiquot",
    lean_src = "Lean/Parser/Basic.lean:1884",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withAntiquot")]
pub fn with_antiquot(x0: Parser, x1: Parser) -> Parser {
    b::with_antiquot(&x0, &x1)
}

/// Like `withAntiquot`, but uses `OrElseOnAntiquotBehavior.acceptLhs` instead of `.takeLongest`.
/// This means that when the antiquotation parser `antiquotP` succeeds, `p` is not tried.
/// This is useful when `p` has side effects on the parser stack that would not be undone by
/// backtracking.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withAntiquotAcceptLhs",
    lean_src = "Lean/Parser/Basic.lean:1895",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withAntiquotAcceptLhs")]
pub fn with_antiquot_accept_lhs(x0: Parser, x1: Parser) -> Parser {
    b::with_antiquot_accept_lhs(&x0, &x1)
}

/// `Lean.Parser.withAntiquotFn`.
#[lean_obj::lean_export("Lean.Parser.withAntiquotFn", boxed, repr(x2 = u8))]
pub fn with_antiquot_fn(
    x0: Obj,
    x1: Obj,
    x2: OrElseOnAntiquotBehavior,
    x3: ParserContext,
    x4: ParserState,
) -> ParserState {
    b::with_antiquot_fn(cl(x0), cl(x1), oeb(x2), x3, x4)
}

/// `<= v4.34` trampoline for `Lean.Parser.withAntiquotFn` (`isCatAntiquot : Bool`; spec 036 FR4).
#[allow(dead_code)]
pub(crate) fn with_antiquot_fn_v434(
    x0: Obj,
    x1: Obj,
    is_cat_antiquot: bool,
    x3: ParserContext,
    x4: ParserState,
) -> ParserState {
    let behavior = if is_cat_antiquot {
        OrElseOnAntiquotBehavior::AcceptLhs
    } else {
        OrElseOnAntiquotBehavior::TakeLongest
    };
    with_antiquot_fn(x0, x1, behavior, x3, x4)
}

/// `Lean.Parser.withAntiquotSpliceAndSuffix`.
#[lean_obj::lean_export("Lean.Parser.withAntiquotSpliceAndSuffix")]
pub fn with_antiquot_splice_and_suffix(x0: Name, x1: Parser, x2: Parser) -> Parser {
    b::with_antiquot_splice_and_suffix(&x0, &x1, &x2)
}

/// Parse `suffix` after an antiquotation, e.g. `$x,*`, and put both into a new node.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withAntiquotSuffixSplice",
    lean_src = "Lean/Parser/Basic.lean:1922",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withAntiquotSuffixSplice")]
pub fn with_antiquot_suffix_splice(x0: Name, x1: Parser, x2: Parser) -> Parser {
    b::with_antiquot_suffix_splice(&x0, &x1, &x2)
}

/// `withForbidden tk p` runs `p` with `tk` as a "forbidden token". This means that if the token
/// appears anywhere in `p` (unless it is nested in `withoutForbidden`), parsing will immediately
/// stop there, making `tk` effectively a lowest-precedence operator. This is used for parsers like
/// `for x in arr do ...`: `arr` is parsed as `withForbidden "do" term` because otherwise `arr do ...`
/// would be treated as an application.
///
/// This parser has the same arity as `p` - it just forwards the results of `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withForbidden",
    lean_src = "Lean/Parser/Basic.lean:1593",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withForbidden")]
pub fn with_forbidden(x0: LString, x1: Parser) -> Parser {
    b::with_forbidden(x0, x1)
}

/// `withForbiddens(tks, p)` runs `p` with every token in `tks` treated as forbidden, i.e. the
/// combined effect of nesting `withForbidden` for each token (see `withForbidden`). The tokens in
/// `tks` must be distinct.
///
/// This parser has the same arity as `p` - it just forwards the results of `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withForbiddens",
    lean_src = "Lean/Parser/Basic.lean:1614",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withForbiddens", erased = [2], red_arg(x0, x1))]
pub fn with_forbiddens(x0: LArray<LString>, x1: Parser) -> Parser {
    b::with_forbiddens(x0, x1)
}

/// `withoutForbidden(p)` runs `p` disabling the "forbidden token" (see `withForbidden`), if any.
/// This is usually used by bracketing constructs like `(...)` because there is no parsing ambiguity
/// inside these nested constructs.
///
/// This parser has the same arity as `p` - it just forwards the results of `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withoutForbidden",
    lean_src = "Lean/Parser/Basic.lean:1627",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withoutForbidden")]
pub fn without_forbidden(x0: Parser) -> Parser {
    b::without_forbidden(x0)
}

/// `Lean.Parser.withoutInfo`.
pub fn without_info(x0: Parser) -> Parser {
    b::without_info(&x0)
}

/// `withoutPosition(p)` runs `p` without the saved position, meaning that position-checking
/// parsers like `colGt` will have no effect. This is usually used by bracketing constructs like
/// `(...)` so that the user can locally override whitespace sensitivity.
///
/// This parser has the same arity as `p` - it just forwards the results of `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withoutPosition",
    lean_src = "Lean/Parser/Basic.lean:1583",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withoutPosition")]
pub fn without_position(x0: Parser) -> Parser {
    b::without_position(x0)
}

/// `withPosition(p)` runs `p` while setting the "saved position" to the current position.
/// This has no effect on its own, but various other parsers access this position to achieve some
/// composite effect:
///
/// * `colGt`, `colGe`, `colEq` compare the column of the saved position to the current position,
///   used to implement Python-style indentation sensitive blocks
/// * `lineEq` ensures that the current position is still on the same line as the saved position,
///   used to implement composite tokens
///
/// The saved position is only available in the read-only state, which is why this is a scoping parser:
/// after the `withPosition(..)` block the saved position will be restored to its original value.
///
/// This parser has the same arity as `p` - it just forwards the results of `p`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.withPosition",
    lean_src = "Lean/Parser/Basic.lean:1571",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.withPosition")]
pub fn with_position(x0: Parser) -> Parser {
    b::with_position(x0)
}

/// `Lean.Parser.withPositionAfterLinebreak`.
#[lean_obj::lean_export("Lean.Parser.withPositionAfterLinebreak")]
pub fn with_position_after_linebreak(x0: Parser) -> Parser {
    b::with_position_after_linebreak(x0)
}

/// `Lean.Parser.withResultOfFn`.
#[lean_obj::lean_export("Lean.Parser.withResultOfFn")]
pub fn with_result_of_fn(x0: Obj, x1: Obj, x2: ParserContext, x3: ParserState) -> ParserState {
    b::with_result_of_fn(&cl(x0), &cl(x1), &x2, x3)
}

// The position and whitespace checks and `error` (Basic.lean), listed after the parser batch.

/// The `colEq` parser ensures that the next token starts at exactly the column of the saved
/// position (see `withPosition`). This can be used to do whitespace sensitive syntax like
/// a `by` block or `do` block, where all the lines have to line up.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkColEq",
    lean_src = "Lean/Parser/Basic.lean:1493",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkColEq")]
pub fn check_col_eq(x0: LString) -> Parser {
    b::check_col_eq(x0)
}

/// `Lean.Parser.checkColEqFn`.
#[lean_obj::lean_export("Lean.Parser.checkColEqFn")]
pub fn check_col_eq_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::check_col_eq_fn(&x0, &x1, x2)
}

/// The `colGe` parser requires that the next token starts from at least the column of the saved
/// position (see `withPosition`), but allows it to be more indented.
/// This can be used for whitespace sensitive syntax to ensure that a block does not go outside a
/// certain indentation scope. For example it is used in the lean grammar for `else if`, to ensure
/// that the `else` is not less indented than the `if` it matches with.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkColGe",
    lean_src = "Lean/Parser/Basic.lean:1512",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkColGe")]
pub fn check_col_ge(x0: LString) -> Parser {
    b::check_col_ge(x0)
}

/// `Lean.Parser.checkColGeFn`.
#[lean_obj::lean_export("Lean.Parser.checkColGeFn")]
pub fn check_col_ge_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::check_col_ge_fn(&x0, &x1, x2)
}

/// The `colGt` parser requires that the next token starts a strictly greater column than the saved
/// position (see `withPosition`). This can be used for whitespace sensitive syntax for the arguments
/// to a tactic, to ensure that the following tactic is not interpreted as an argument.
/// ```
/// example (x : False) : False := by
///   revert x
///   exact id
/// ```
/// Here, the `revert` tactic is followed by a list of `colGt ident`, because otherwise it would
/// interpret `exact` as an identifier and try to revert a variable named `exact`.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkColGt",
    lean_src = "Lean/Parser/Basic.lean:1537",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkColGt")]
pub fn check_col_gt(x0: LString) -> Parser {
    b::check_col_gt(x0)
}

/// `Lean.Parser.checkColGtFn`.
#[lean_obj::lean_export("Lean.Parser.checkColGtFn")]
pub fn check_col_gt_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::check_col_gt_fn(&x0, &x1, x2)
}

/// The `lineEq` parser requires that the current token is on the same line as the saved position
/// (see `withPosition`). This can be used to ensure that composite tokens are not "broken up" across
/// different lines. For example, `else if` is parsed using `lineEq` to ensure that the two tokens
/// are on the same line.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkLineEq",
    lean_src = "Lean/Parser/Basic.lean:1555",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkLineEq")]
pub fn check_line_eq(x0: LString) -> Parser {
    b::check_line_eq(x0)
}

/// `Lean.Parser.checkLineEqFn`.
#[lean_obj::lean_export("Lean.Parser.checkLineEqFn")]
pub fn check_line_eq_fn(x0: LString, x1: ParserContext, x2: ParserState) -> ParserState {
    b::check_line_eq_fn(&x0, &x1, x2)
}

/// The `linebreak` parser requires that there is at least one line break at this location.
/// (The line break may be inside a comment.)
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkLinebreakBefore",
    lean_src = "Lean/Parser/Basic.lean:1201",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkLinebreakBefore")]
pub fn check_linebreak_before(x0: LString) -> Parser {
    b::check_linebreak_before(x0)
}

/// `Lean.Parser.checkLinebreakBeforeFn`.
#[lean_obj::lean_export("Lean.Parser.checkLinebreakBeforeFn", boxed, red_arg(x0, x2))]
pub fn check_linebreak_before_fn(x0: LString, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::check_linebreak_before_fn(&x0, x2)
}

/// The `noWs` parser requires that there is *no* whitespace between the preceding and following
/// parsers. For example, the parser `"foo" noWs "+"` parses `foo+` but not `foo +`.
///
/// This is almost the same as `"foo+"`, but using this parser will make `foo+` a token, which may cause
/// problems for the use of `"foo"` and `"+"` as separate tokens in other parsers.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkNoWsBefore",
    lean_src = "Lean/Parser/Basic.lean:1221",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkNoWsBefore")]
pub fn check_no_ws_before(x0: LString) -> Parser {
    b::check_no_ws_before(x0)
}

/// `Lean.Parser.checkNoWsBeforeFn`.
#[lean_obj::lean_export("Lean.Parser.checkNoWsBeforeFn", boxed, red_arg(x0, x2))]
pub fn check_no_ws_before_fn(x0: LString, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::check_no_ws_before_fn(&x0, x2)
}

/// The `ws` parser requires that there is some whitespace at this location.
/// For example, the parser `"foo" ws "+"` parses `foo +` or `foo/- -/+` but not `foo+`.
///
/// This parser has arity 0 - it does not capture anything.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkWsBefore",
    lean_src = "Lean/Parser/Basic.lean:1184",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkWsBefore")]
pub fn check_ws_before(x0: LString) -> Parser {
    b::check_ws_before(x0)
}

/// `Lean.Parser.checkWsBeforeFn`.
#[lean_obj::lean_export("Lean.Parser.checkWsBeforeFn", boxed, red_arg(x0, x2))]
pub fn check_ws_before_fn(x0: LString, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::check_ws_before_fn(&x0, x2)
}

/// `Lean.Parser.error`.
pub fn error(x0: LString) -> Parser {
    b::error(x0)
}

/// `Lean.Parser.errorFn`.
#[lean_obj::lean_export("Lean.Parser.errorFn", boxed, red_arg(x0, x2))]
pub fn error_fn(x0: LString, _x1: &ParserContext, x2: ParserState) -> ParserState {
    b::error_fn(x0, x2)
}

/// `instBEqCacheableParserContext._lam_0 tokBEq a b` (Parser/Types.lean:191): the instance's
/// closure, which FR46's generated constant applies to `BEq Token`, comparing as
/// [`inst_b_eq_cacheable_parser_context_unsafe_2`] does (tokens compared as strings).
#[lean_obj::lean_export("Lean.Parser.instBEqCacheableParserContext._lam_0", boxed)]
pub fn inst_b_eq_cacheable_parser_context_lam_0(_tok_beq: Obj, a: Obj, b: Obj) -> u8 {
    inst_b_eq_cacheable_parser_context_unsafe_2(
        CacheableParserContext::cast_ref(&a),
        CacheableParserContext::cast_ref(&b),
    ) as u8
}

/// `isHexDigit c` (private, Parser/Basic.lean:893): `0`–`9`, `a`–`f` or `A`–`F`.
pub fn is_hex_digit(c: char) -> bool {
    c.is_ascii_hexdigit()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_parser_instbeqcacheableparsercontext_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_instBEqCacheableParserContext___lam__0___boxed" / 3;
        pap fn p_l_lean_parser_instinhabitedparserfn_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Parser_instInhabitedParserFn___lam__0___boxed" / 2;
        pap fn p_l_lean_parser_instinhabitedparserinfo_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Parser_instInhabitedParserInfo_default___lam__0___boxed" / 1;
        pap fn p_l_lean_parser_instinhabitedparserinfo_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Parser_instInhabitedParserInfo_default___lam__1___boxed" / 1;
        pap fn p_l_string_deceq_boxed_0() -> lean_obj::closure::Closure = "l_String_decEq___boxed" / 2;
    }
    lean_obj::global! {
        pub static G_L_LEAN_INSTINHABITEDFILEMAP_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedFileMap_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.InputContext.endPos_valid._autoParam", module = "Lean.Parser.Types")] pub c_l_lean_parser_inputcontext_endpos_valid_autoparam "Lean.Parser.InputContext.endPos_valid._autoParam" = { c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_30() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_0 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_1 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_10 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_10" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_16" = {
        let x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_9();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_2 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_30 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_30" = {
        let v1421_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16();
        let v1420_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16();
        let v1419_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16();
        let v1418_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16();
        let v1415_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_16();
        let v1415_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let v1416_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1415_x_2.clone()).push(v1415_x_1.clone()));
        let v1414_x_1 = s("optConfig");
        let v1414_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_2();
        let v1414_x_3 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_1();
        let v1414_x_4 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_0();
        let v1416_x_2 = f_l_lean_name_mkstr4(v1414_x_4.clone(), v1414_x_3.clone(), v1414_x_2.clone(), v1414_x_1.clone());
        let v1416_x_3 = boxed(2);
        let v1417_x_1 = ctor(1, [v1416_x_3.clone(), v1416_x_2.clone(), v1416_x_1.clone()], 0).finish();
        let v1411_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_10();
        let v1412_x_1 = f_l_lean_mkatom(v1411_x_1.clone());
        let v1412_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let v1417_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1412_x_2.clone()).push(v1412_x_1.clone()));
        let v1418_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1417_x_2.clone()).push(v1417_x_1.clone()));
        let v1419_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1418_x_2.clone()).push(v1418_x_1.clone()));
        let v1420_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1419_x_2.clone()).push(v1419_x_1.clone()));
        let v1421_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1420_x_2.clone()).push(v1420_x_1.clone()));
        let v1422_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1421_x_2.clone()).push(v1421_x_1.clone()));
        let v1410_x_1 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_10();
        let v1410_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_2();
        let v1410_x_3 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_1();
        let v1410_x_4 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_0();
        let v1422_x_2 = f_l_lean_name_mkstr4(v1410_x_4.clone(), v1410_x_3.clone(), v1410_x_2.clone(), v1410_x_1.clone());
        let v1422_x_3 = boxed(2);
        let v1423_x_1 = ctor(1, [v1422_x_3.clone(), v1422_x_2.clone(), v1422_x_1.clone()], 0).finish();
        let v1423_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let v1424_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1423_x_2.clone()).push(v1423_x_1.clone()));
        let v1424_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_9();
        let v1424_x_3 = boxed(2);
        let v1425_x_1 = ctor(1, [v1424_x_3.clone(), v1424_x_2.clone(), v1424_x_1.clone()], 0).finish();
        let v1425_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let v1426_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1425_x_2.clone()).push(v1425_x_1.clone()));
        let v1431_x_1 = s("tacticSeq1Indented");
        let v1431_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_2();
        let v1431_x_3 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_1();
        let v1431_x_4 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_0();
        let v1426_x_2 = f_l_lean_name_mkstr4(v1431_x_4.clone(), v1431_x_3.clone(), v1431_x_2.clone(), v1431_x_1.clone());
        let v1426_x_3 = boxed(2);
        let v1427_x_1 = ctor(1, [v1426_x_3.clone(), v1426_x_2.clone(), v1426_x_1.clone()], 0).finish();
        let v1427_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1427_x_2.clone()).push(v1427_x_1.clone()));
        let v1429_x_1 = s("tacticSeq");
        let v1429_x_2 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_2();
        let v1429_x_3 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_1();
        let v1429_x_4 = c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v1429_x_4.clone(), v1429_x_3.clone(), v1429_x_2.clone(), v1429_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_5 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_9 "Lean.Parser.InputContext.endPos_valid._autoParam._closed_9" = {
        let x_1 = s("null");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.InputContext.mk._auto_1", module = "Lean.Parser.Types")] pub c_l_lean_parser_inputcontext_mk_auto_1 "Lean.Parser.InputContext.mk._auto_1" = { c_l_lean_parser_inputcontext_endpos_valid_autoparam_closed_30() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instBEqCacheableParserContext", module = "Lean.Parser.Types")] pub c_l_lean_parser_instbeqcacheableparsercontext "Lean.Parser.instBEqCacheableParserContext" = {
        let v1433_x_1 = obj(p_l_string_deceq_boxed_0());
        obj(p_l_lean_parser_instbeqcacheableparsercontext_lam_0_boxed_1(v1433_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedInputContext", module = "Lean.Parser.Types")] pub c_l_lean_parser_instinhabitedinputcontext "Lean.Parser.instInhabitedInputContext" = {
        let v1436_x_1 = nat(0);
        let v1436_x_2 = G_L_LEAN_INSTINHABITEDFILEMAP_DEFAULT.get().clone();
        let v1436_x_3 = s("");
        ctor(0, [v1436_x_3.clone(), v1436_x_3.clone(), v1436_x_2.clone(), v1436_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedParser", module = "Lean.Parser.Types")] pub c_l_lean_parser_instinhabitedparser "Lean.Parser.instInhabitedParser" = { c_l_lean_parser_instinhabitedparser_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedParser.default", module = "Lean.Parser.Types")] pub c_l_lean_parser_instinhabitedparser_default "Lean.Parser.instInhabitedParser.default" = {
        let v1437_x_1 = obj(p_l_lean_parser_instinhabitedparserfn_lam_0_boxed_0());
        let v1437_x_2 = c_l_lean_parser_instinhabitedparserinfo_default_closed_2();
        ctor(0, [v1437_x_2.clone(), v1437_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedParserInfo", module = "Lean.Parser.Types")] pub c_l_lean_parser_instinhabitedparserinfo "Lean.Parser.instInhabitedParserInfo" = { c_l_lean_parser_instinhabitedparserinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedParserInfo.default", module = "Lean.Parser.Types")] pub c_l_lean_parser_instinhabitedparserinfo_default "Lean.Parser.instInhabitedParserInfo.default" = { c_l_lean_parser_instinhabitedparserinfo_default_closed_2() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_instinhabitedparserinfo_default_closed_2 "Lean.Parser.instInhabitedParserInfo.default._closed_2" = {
        let x_1 = boxed(1);
        let x_2 = obj(p_l_lean_parser_instinhabitedparserinfo_default_lam_1_boxed_0());
        let x_3 = obj(p_l_lean_parser_instinhabitedparserinfo_default_lam_0_boxed_0());
        ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.instInhabitedPrattParsingTables", module = "Lean.Parser.Basic")] pub c_l_lean_parser_instinhabitedprattparsingtables "Lean.Parser.instInhabitedPrattParsingTables" = {
        let v1441_x_1 = boxed(0);
        let v1441_x_2 = boxed(1);
        ctor(0, [v1441_x_2.clone(), v1441_x_1.clone(), v1441_x_2.clone(), v1441_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_optionalfn_closed_1 "Lean.Parser.optionalFn._closed_1" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.withForbiddens._auto_1", module = "Lean.Parser.Basic")] pub c_l_lean_parser_withforbiddens_auto_1 "Lean.Parser.withForbiddens._auto_1" = {
        let v1501_x_1 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1501_x_2 = c_l_lean_parser_optionalfn_closed_1();
        let v1501_x_3 = boxed(2);
        let v1502_x_1 = ctor(1, [v1501_x_3.clone(), v1501_x_2.clone(), v1501_x_1.clone()], 0).finish();
        let v1502_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1503_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1502_x_2.clone()).push(v1502_x_1.clone()));
        let v1500_x_1 = s("optConfig");
        let v1500_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_0();
        let v1500_x_3 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_1();
        let v1500_x_4 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_0();
        let v1503_x_2 = f_l_lean_name_mkstr4(v1500_x_4.clone(), v1500_x_3.clone(), v1500_x_2.clone(), v1500_x_1.clone());
        let v1503_x_3 = boxed(2);
        let v1504_x_1 = ctor(1, [v1503_x_3.clone(), v1503_x_2.clone(), v1503_x_1.clone()], 0).finish();
        let v1516_x_1 = c_l_lean_parser_withforbiddens_auto_1_closed_6();
        let v1517_x_1 = f_l_lean_mkatom(v1516_x_1.clone());
        let v1517_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1504_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1517_x_2.clone()).push(v1517_x_1.clone()));
        let v1505_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1504_x_2.clone()).push(v1504_x_1.clone()));
        let v1515_x_1 = c_l_lean_parser_withforbiddens_auto_1_closed_6();
        let v1515_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_0();
        let v1515_x_3 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_1();
        let v1515_x_4 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_0();
        let v1505_x_2 = f_l_lean_name_mkstr4(v1515_x_4.clone(), v1515_x_3.clone(), v1515_x_2.clone(), v1515_x_1.clone());
        let v1505_x_3 = boxed(2);
        let v1506_x_1 = ctor(1, [v1505_x_3.clone(), v1505_x_2.clone(), v1505_x_1.clone()], 0).finish();
        let v1506_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1507_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1506_x_2.clone()).push(v1506_x_1.clone()));
        let v1507_x_2 = c_l_lean_parser_optionalfn_closed_1();
        let v1507_x_3 = boxed(2);
        let v1508_x_1 = ctor(1, [v1507_x_3.clone(), v1507_x_2.clone(), v1507_x_1.clone()], 0).finish();
        let v1508_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1510_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1508_x_2.clone()).push(v1508_x_1.clone()));
        let v1514_x_1 = s("tacticSeq1Indented");
        let v1514_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_0();
        let v1514_x_3 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_1();
        let v1514_x_4 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_0();
        let v1510_x_2 = f_l_lean_name_mkstr4(v1514_x_4.clone(), v1514_x_3.clone(), v1514_x_2.clone(), v1514_x_1.clone());
        let v1510_x_3 = boxed(2);
        let v1511_x_1 = ctor(1, [v1510_x_3.clone(), v1510_x_2.clone(), v1510_x_1.clone()], 0).finish();
        let v1511_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_3();
        let v1512_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1511_x_2.clone()).push(v1511_x_1.clone()));
        let v1509_x_1 = s("tacticSeq");
        let v1509_x_2 = c_l_lean_parser_withforbiddens_auto_1_closed_0();
        let v1509_x_3 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_1();
        let v1509_x_4 = c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_0();
        let v1512_x_2 = f_l_lean_name_mkstr4(v1509_x_4.clone(), v1509_x_3.clone(), v1509_x_2.clone(), v1509_x_1.clone());
        let v1512_x_3 = boxed(2);
        ctor(1, [v1512_x_3.clone(), v1512_x_2.clone(), v1512_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_withforbiddens_auto_1_closed_0 "Lean.Parser.withForbiddens._auto_1._closed_0" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_withforbiddens_auto_1_closed_3 "Lean.Parser.withForbiddens._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_withforbiddens_auto_1_closed_6 "Lean.Parser.withForbiddens._auto_1._closed_6" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_0 "_private.Lean.Parser.Basic.0.Lean.Parser.errorAtSavedPos._regBuiltin.Lean.Parser.errorAtSavedPos.docString_1._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_parser_basic_0_lean_parser_erroratsavedpos_regbuiltin_lean_parser_erroratsavedpos_docstring_1_closed_1 "_private.Lean.Parser.Basic.0.Lean.Parser.errorAtSavedPos._regBuiltin.Lean.Parser.errorAtSavedPos.docString_1._closed_1" = {
        s("Parser")
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "entries/derived.rs"]
pub mod derived;
