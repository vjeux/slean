//! Port of Lean v4.36.0's `src/Lean/Parser/Basic.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API and lean-types' views (SAFETY.md tier 3): the parser combinators,
//! the token functions, antiquotations, the longest-match combinator and the Pratt parser. The
//! closures are the ones compiled Lean builds (`imports`' `pap` forms over the same functions and
//! lambdas). It replaces the unsafe port in `crate::parser::basic` when its batch is switched on
//! (spec 004 FR3); its declarations wait in ports.pending.txt until then.

#![forbid(unsafe_code)]

use super::imports as imp;
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

// ---------------------------------------------------------------------------------------------
// Character classes (Init/Data/Char/Basic.lean, Init/Meta/Defs.lean)

#[inline]
pub fn is_whitespace(c: u32) -> bool {
    c == b' ' as u32 || c == b'\t' as u32 || c == b'\r' as u32 || c == b'\n' as u32
}
#[inline]
pub fn is_digit(c: u32) -> bool {
    (b'0' as u32..=b'9' as u32).contains(&c)
}
#[inline]
pub fn is_alpha(c: u32) -> bool {
    (b'A' as u32..=b'Z' as u32).contains(&c) || (b'a' as u32..=b'z' as u32).contains(&c)
}
#[inline]
pub fn is_alphanum(c: u32) -> bool {
    is_alpha(c) || is_digit(c)
}
/// `isLetterLike`.
pub fn is_letter_like(c: u32) -> bool {
    (0x3b1..=0x3c9).contains(&c) && c != 0x3bb
        || (0x391..=0x3A9).contains(&c) && c != 0x3A0 && c != 0x3A3
        || (0x3ca..=0x3fb).contains(&c)
        || (0x1f00..=0x1ffe).contains(&c)
        || (0x2100..=0x214f).contains(&c)
        || (0x1d49c..=0x1d59f).contains(&c)
        || (0x00c0..=0x00ff).contains(&c) && c != 0x00d7 && c != 0x00f7
        || (0x0100..=0x017f).contains(&c)
}
/// `isSubScriptAlnum`.
pub fn is_sub_script_alnum(c: u32) -> bool {
    (0x2080..=0x2089).contains(&c)
        || (0x2090..=0x209c).contains(&c)
        || (0x1d62..=0x1d6a).contains(&c)
        || c == 0x2c7c
}
/// `isIdFirst`.
#[inline]
pub fn is_id_first(c: u32) -> bool {
    is_alpha(c) || c == b'_' as u32 || is_letter_like(c)
}
/// `isIdRest`.
#[inline]
pub fn is_id_rest(c: u32) -> bool {
    is_alphanum(c)
        || c == b'_' as u32
        || c == b'\'' as u32
        || c == b'!' as u32
        || c == b'?' as u32
        || is_letter_like(c)
        || is_sub_script_alnum(c)
}
/// `isIdBeginEscape` (`«`).
#[inline]
pub fn is_id_begin_escape(c: u32) -> bool {
    c == 0xab
}
/// `isIdEndEscape` (`»`).
#[inline]
pub fn is_id_end_escape(c: u32) -> bool {
    c == 0xbb
}

/// A character predicate: a Rust test, or a Lean closure `Char → Bool`.
#[derive(Clone, Copy)]
pub enum CharPred<'a> {
    Rust(fn(u32) -> bool),
    Lean(&'a Closure),
}

impl CharPred<'_> {
    #[inline]
    pub fn test(&self, c: u32) -> bool {
        match self {
            CharPred::Rust(f) => f(c),
            CharPred::Lean(f) => f.apply1(Obj::boxed(c as usize)).unbox() != Some(0),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Small helpers

/// A list of strings.
pub fn list_of(items: &[&str]) -> List<LString> {
    List::from_vec(items.iter().map(|s| LString::new(s)).collect())
}

/// A `Name` literal.
pub fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `nullKind`.
pub fn null_kind() -> Name {
    lean_calls::init::prelude::NULL_KIND.get().clone()
}

/// `choiceKind`.
pub fn choice_kind() -> Name {
    lean_calls::init::prelude::CHOICE_KIND.get().clone()
}

/// `epsilonInfo`.
pub fn epsilon_info() -> ParserInfo {
    lean_calls::lean::parser::basic::EPSILON_INFO.get().clone()
}

/// The identity collectors of `epsilonInfo` (`id`, as compiled Lean's static closures).
fn id_tokens() -> Obj {
    epsilon_info().collect_tokens().clone()
}
fn id_kinds() -> Obj {
    epsilon_info().collect_kinds().clone()
}

/// `{ firstTokens }` with the identity collectors.
pub fn info_ft(first_tokens: FirstTokens) -> ParserInfo {
    ParserInfo::mk(id_tokens(), id_kinds(), first_tokens)
}

/// `{}`: `firstTokens := unknown`.
pub fn info_default() -> ParserInfo {
    info_ft(FirstTokens::unknown())
}

/// `{ fn }` with the default info.
pub fn parser_of(f: Closure) -> Parser {
    mk_parser(info_default(), f)
}

/// `{ info, fn }`.
pub fn mk_parser(info: ParserInfo, f: Closure) -> Parser {
    Parser::mk(info, f.into_obj())
}

/// A parser's function.
pub fn pfn(p: &Parser) -> Closure {
    Closure::from_obj(p.r#fn().clone())
}

/// `withFn f p`: `{ p with fn := f p.fn }`.
pub fn with_fn(f: impl FnOnce(Closure) -> Closure, p: Parser) -> Parser {
    let pf = pfn(&p);
    let info = p.info().clone();
    mk_parser(info, f(pf))
}

/// `p₁ >> p₂ >> … >> pₙ`: `>>` associates to the right, as Lean's `infixr`.
pub fn andthen_chain(mut ps: Vec<Parser>) -> Parser {
    let mut acc = ps.pop().expect("a nonempty chain");
    while let Some(p) = ps.pop() {
        acc = andthen(&p, &acc);
    }
    acc
}

// ---------------------------------------------------------------------------------------------
// Parser infos and basic combinators

/// `checkStackTopFn p msg c s`.
pub fn check_stack_top_fn(p: &Closure, msg: LString, s: ParserState) -> ParserState {
    let top = stack_back(s.stx_stack());
    if p.apply1(top.into_obj()).unbox() != Some(0) {
        s
    } else {
        mk_unexpected_error(s, msg, List::nil(), true)
    }
}

/// `checkStackTop p msg`.
pub fn check_stack_top(p: Closure, msg: LString) -> Parser {
    mk_parser(
        epsilon_info(),
        imp::check_stack_top_fn_pap(p.into_obj(), msg.into_obj()),
    )
}

/// `andthenFn p q c s`.
pub fn andthen_fn(p: &Closure, q: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let s = run(p, c, s);
    if has_error(&s) { s } else { run(q, c, s) }
}

/// `andthenInfo p q`: the collectors composed as compiled Lean's two lambdas (`q`'s first).
pub fn andthen_info(p: &ParserInfo, q: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        imp::andthen_info_lam_0_pap(
            q.collect_tokens().clone().into_obj(),
            p.collect_tokens().clone().into_obj(),
        )
        .into_obj(),
        imp::andthen_info_lam_1_pap(
            q.collect_kinds().clone().into_obj(),
            p.collect_kinds().clone().into_obj(),
        )
        .into_obj(),
        first_tokens_seq(p.first_tokens(), q.first_tokens()),
    )
}

/// `andthen p q`.
pub fn andthen(p: &Parser, q: &Parser) -> Parser {
    mk_parser(
        andthen_info(p.info(), q.info()),
        imp::andthen_fn_pap(p.r#fn().clone().into_obj(), q.r#fn().clone().into_obj()),
    )
}

/// `nodeFn n p c s`.
pub fn node_fn(n: &Name, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    mk_node(s, n.clone(), ini_sz)
}

/// `trailingNodeFn n p c s`.
pub fn trailing_node_fn(n: &Name, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    mk_trailing_node(s, n.clone(), ini_sz)
}

/// `nodeInfo n p`.
pub fn node_info(n: &Name, p: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        p.collect_tokens().clone(),
        imp::node_info_lam_0_pap(p.collect_kinds().clone().into_obj(), n.clone().into_obj())
            .into_obj(),
        p.first_tokens().clone(),
    )
}

/// `node n p`.
pub fn node(n: &Name, p: &Parser) -> Parser {
    mk_parser(
        node_info(n, p.info()),
        imp::node_fn_pap(n.clone().into_obj(), p.r#fn().clone().into_obj()),
    )
}

/// `errorFn msg c s`.
pub fn error_fn(msg: LString, s: ParserState) -> ParserState {
    mk_unexpected_error(s, msg, List::nil(), true)
}

/// `error msg`.
pub fn error(msg: LString) -> Parser {
    mk_parser(epsilon_info(), imp::error_fn_pap(msg.into_obj()))
}

/// `errorAtSavedPosFn msg delta c s`.
pub fn error_at_saved_pos_fn(
    msg: LString,
    delta: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    match cacheable_of(c).saved_pos_q().get() {
        None => s,
        Some(p) => {
            let p = pos_usize(p);
            let p = if delta { input_next(input_of(c), p) } else { p };
            mk_unexpected_error(set_pos(s, p), msg, List::nil(), true)
        }
    }
}

/// `errorAtSavedPos msg delta`.
pub fn error_at_saved_pos(msg: LString, delta: bool) -> Parser {
    parser_of(imp::error_at_saved_pos_fn_pap(
        msg.into_obj(),
        Obj::boxed(delta as usize),
    ))
}

const PREC_ERROR: &str =
    "unexpected token at this precedence level; consider parenthesizing the term";

fn nat_le(a: &Nat, b: &Nat) -> bool {
    match (a.to_small(), b.to_small()) {
        (Some(x), Some(y)) => x <= y,
        _ => slean_rt_std::nat::big_le(a, b),
    }
}

/// `checkPrecFn prec c s`.
pub fn check_prec_fn(prec: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    if nat_le(cacheable_of(c).prec(), prec) {
        s
    } else {
        mk_unexpected_error(s, LString::new(PREC_ERROR), List::nil(), true)
    }
}

/// `checkPrec prec`.
pub fn check_prec(prec: Nat) -> Parser {
    mk_parser(epsilon_info(), imp::check_prec_fn_pap(prec.into_obj()))
}

/// `checkLhsPrecFn prec c s`.
pub fn check_lhs_prec_fn(prec: &Nat, s: ParserState) -> ParserState {
    if nat_le(prec, s.lhs_prec()) {
        s
    } else {
        mk_unexpected_error(s, LString::new(PREC_ERROR), List::nil(), true)
    }
}

/// `checkLhsPrec prec`.
pub fn check_lhs_prec(prec: Nat) -> Parser {
    mk_parser(epsilon_info(), imp::check_lhs_prec_fn_pap(prec.into_obj()))
}

/// `setLhsPrecFn prec c s`.
pub fn set_lhs_prec_fn(prec: Nat, s: ParserState) -> ParserState {
    if has_error(&s) {
        s
    } else {
        s.with_lhs_prec(prec)
    }
}

/// `setLhsPrec prec`.
pub fn set_lhs_prec(prec: Nat) -> Parser {
    mk_parser(epsilon_info(), imp::set_lhs_prec_fn_pap(prec.into_obj()))
}

/// `adaptCacheableContext f p`.
pub fn adapt_cacheable_context(f: Closure, p: Parser) -> Parser {
    with_fn(
        |pf| imp::adapt_cacheable_context_fn_pap(f.into_obj(), pf.into_obj()),
        p,
    )
}

/// `addQuotDepth i p`: compiled Lean's lambda with the `Int` `i` fixed (boxed: `i ∈ {-1, 1}`).
fn add_quot_depth(i: i64, p: Parser) -> Parser {
    adapt_cacheable_context(
        imp::add_quot_depth_lam_0_pap(lean_obj::Int::from_i64(i).into_obj()),
        p,
    )
}

/// `incQuotDepth p`.
pub fn inc_quot_depth(p: Parser) -> Parser {
    add_quot_depth(1, p)
}

/// `decQuotDepth p`.
pub fn dec_quot_depth(p: Parser) -> Parser {
    add_quot_depth(-1, p)
}

/// `leadingNode n prec p`: `checkPrec prec >> node n p >> setLhsPrec prec`.
pub fn leading_node(n: &Name, prec: &Nat, p: &Parser) -> Parser {
    andthen_chain(vec![
        check_prec(prec.clone()),
        node(n, p),
        set_lhs_prec(prec.clone()),
    ])
}

/// `trailingNodeAux n p`.
pub fn trailing_node_aux(n: &Name, p: &Parser) -> Parser {
    mk_parser(
        node_info(n, p.info()),
        imp::trailing_node_fn_pap(n.clone().into_obj(), p.r#fn().clone().into_obj()),
    )
}

/// `trailingNode n prec lhsPrec p`.
pub fn trailing_node(n: &Name, prec: &Nat, lhs_prec: &Nat, p: &Parser) -> Parser {
    andthen_chain(vec![
        check_prec(prec.clone()),
        check_lhs_prec(lhs_prec.clone()),
        trailing_node_aux(n, p),
        set_lhs_prec(prec.clone()),
    ])
}

/// `mergeOrElseErrors s error1 iniPos mergeErrors`.
pub fn merge_or_else_errors(
    s: ParserState,
    error1: &Error,
    ini_pos: usize,
    merge_errors: bool,
) -> ParserState {
    let e2 = match s.error_msg().get() {
        Some(e2) if state_pos(&s) == ini_pos => e2.clone(),
        _ => return s,
    };
    let e = if merge_errors {
        error_merge(error1, &e2)
    } else {
        e2
    };
    set_error(s, e)
}

/// `OrElseOnAntiquotBehavior`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum OrElseOnAntiquotBehavior {
    AcceptLhs = 0,
    TakeLongest = 1,
    Merge = 2,
}

impl OrElseOnAntiquotBehavior {
    pub fn of(b: u8) -> Self {
        match b {
            0 => OrElseOnAntiquotBehavior::AcceptLhs,
            1 => OrElseOnAntiquotBehavior::TakeLongest,
            _ => OrElseOnAntiquotBehavior::Merge,
        }
    }
}

/// `stx.isAntiquots`.
pub fn is_antiquots(stx: &Syntax) -> bool {
    lean_calls::lean::syntax::is_antiquots(stx.clone())
}

/// `stx.isOfKind k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), k)
}

/// The arguments of a node (empty otherwise).
pub fn node_args(stx: &Syntax) -> lean_obj::LArray<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { args, .. } => args.clone(),
        _ => lean_obj::LArray::new(),
    }
}

/// `orelseFnCore p q antiquotBehavior c s`.
pub fn orelse_fn_core(
    p: &Closure,
    q: &Closure,
    behavior: OrElseOnAntiquotBehavior,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    if let Some(error_msg) = s.error_msg().get() {
        if state_pos(&s) == ini_pos {
            let error_msg = error_msg.clone();
            let s = run(q, c, restore(s, ini_sz, ini_pos));
            return merge_or_else_errors(s, &error_msg, ini_pos, true);
        }
        return s;
    }
    let p_back = stack_back(s.stx_stack());
    if behavior == OrElseOnAntiquotBehavior::AcceptLhs
        || state_stack_size(&s) != ini_sz + 1
        || !is_antiquots(&p_back)
    {
        return s;
    }
    let p_pos = state_pos(&s);
    let s = restore(s, ini_sz, ini_pos);
    let s = run(q, c, s);
    if has_error(&s) {
        return push_syntax(restore(s, ini_sz, p_pos), p_back);
    }
    // If `q` made more progress than `p`, we prefer its result.
    if state_pos(&s) > p_pos {
        return s;
    }
    if p_pos > state_pos(&s)
        || behavior != OrElseOnAntiquotBehavior::Merge
        || state_stack_size(&s) != ini_sz + 1
        || !is_antiquots(&stack_back(s.stx_stack()))
    {
        return push_syntax(restore(s, ini_sz, p_pos), p_back);
    }
    // Pop off result of `q`, push result(s) of `p` and `q` in that order, turn them into a choice node
    let q_back = stack_back(s.stx_stack());
    let mut s = pop_syntax(s);
    let choice = choice_kind();
    let push_antiquots = |stx: Syntax, mut s: ParserState| -> ParserState {
        if is_of_kind(&stx, &choice) {
            // Flatten existing choice node
            for a in node_args(&stx).iter() {
                s = push_syntax(s, a.clone());
            }
            s
        } else {
            push_syntax(s, stx)
        }
    };
    s = push_antiquots(p_back, s);
    s = push_antiquots(q_back, s);
    mk_node(s, choice, ini_sz)
}

/// `orelseFn p q c s`.
pub fn orelse_fn(p: &Closure, q: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    orelse_fn_core(p, q, OrElseOnAntiquotBehavior::Merge, c, s)
}

/// `orelseInfo p q`: composed as andthenInfo's (compiled Lean shares the lambdas).
pub fn orelse_info(p: &ParserInfo, q: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        imp::andthen_info_lam_0_pap(
            q.collect_tokens().clone().into_obj(),
            p.collect_tokens().clone().into_obj(),
        )
        .into_obj(),
        imp::andthen_info_lam_1_pap(
            q.collect_kinds().clone().into_obj(),
            p.collect_kinds().clone().into_obj(),
        )
        .into_obj(),
        first_tokens_merge(p.first_tokens(), q.first_tokens()),
    )
}

/// `orelse p q`.
pub fn orelse(p: &Parser, q: &Parser) -> Parser {
    mk_parser(
        orelse_info(p.info(), q.info()),
        imp::orelse_fn_pap(p.r#fn().clone().into_obj(), q.r#fn().clone().into_obj()),
    )
}

/// `noFirstTokenInfo info`.
pub fn no_first_token_info(i: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        i.collect_tokens().clone(),
        i.collect_kinds().clone(),
        FirstTokens::unknown(),
    )
}

/// `atomicFn p c s`.
pub fn atomic_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    if has_error(&s) {
        set_pos(s, ini_pos)
    } else {
        s
    }
}

/// `atomic p`.
pub fn atomic(p: Parser) -> Parser {
    with_fn(|f| imp::atomic_fn_pap(f.into_obj()), p)
}

/// `recoverFn p recover c s`.
pub fn recover_fn(
    p: &Closure,
    recover: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    use lean_types::lean::parser::basic::{RecoveryContext, RecoveryContextApi};
    let ini_pos = state_pos(&s);
    let ini_sz = stack_size(s.stx_stack());
    let s = run(p, c, s);
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let rc = RecoveryContext::mk(pos(ini_pos), Nat::small(ini_sz));
    let r = Closure::from_obj(recover.apply1(rc.into_obj()));
    let s2 = run(&r, c, s.clone().with_error_msg(LOption::none()));
    if has_error(&s2) {
        return s;
    }
    let entry = lean_types::Prod::new(
        s2.pos().clone(),
        lean_types::Prod::new(s2.stx_stack().clone(), msg),
    );
    let errs = s.recovered_errors().clone().push(entry);
    s.with_pos(s2.pos().clone())
        .with_error_msg(LOption::none())
        .with_stx_stack(s2.stx_stack().clone())
        .with_recovered_errors(errs)
}

/// `recover' parser handler`.
pub fn recover_prime(parser: &Parser, handler: Closure) -> Parser {
    let h = imp::recover_prime_lam_0_pap(handler.into_obj());
    mk_parser(
        parser.info().clone(),
        imp::recover_fn_pap(parser.r#fn().clone().into_obj(), h.into_obj()),
    )
}

/// `recover parser handler`: `recover' parser fun _ => handler`.
pub fn recover(parser: &Parser, handler: Parser) -> Parser {
    recover_prime(parser, imp::recover_lam_0_pap(handler.into_obj()))
}

/// `optionalFn p c s`.
pub fn optional_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    let s = if has_error(&s) && state_pos(&s) == ini_pos {
        restore(s, ini_sz, ini_pos)
    } else {
        s
    };
    mk_node(s, null_kind(), ini_sz)
}

/// `optionalInfo p`.
pub fn optional_info(p: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        p.collect_tokens().clone(),
        p.collect_kinds().clone(),
        first_tokens_to_optional(p.first_tokens()),
    )
}

/// `optionalNoAntiquot p`.
pub fn optional_no_antiquot(p: &Parser) -> Parser {
    mk_parser(
        optional_info(p.info()),
        imp::optional_fn_pap(p.r#fn().clone()),
    )
}

/// `lookaheadFn p c s`.
pub fn lookahead_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    if has_error(&s) {
        s
    } else {
        restore(s, ini_sz, ini_pos)
    }
}

/// `lookahead p`.
pub fn lookahead(p: Parser) -> Parser {
    with_fn(|f| imp::lookahead_fn_pap(f.into_obj()), p)
}

/// `notFollowedByFn p msg c s`.
pub fn not_followed_by_fn(
    p: &Closure,
    msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(p, c, s);
    if has_error(&s) {
        restore(s, ini_sz, ini_pos)
    } else {
        let s = restore(s, ini_sz, ini_pos);
        mk_unexpected_error(
            s,
            LString::new(&format!("unexpected {}", msg.as_str())),
            List::nil(),
            true,
        )
    }
}

/// `notFollowedBy p msg`.
pub fn not_followed_by(p: &Parser, msg: LString) -> Parser {
    parser_of(imp::not_followed_by_fn_pap(
        p.r#fn().clone(),
        msg.into_obj(),
    ))
}

/// `manyAux p c s`.
pub fn many_aux(p: &Closure, c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = state_pos(&s);
        s = run(p, c, s);
        if has_error(&s) {
            return if ini_pos == state_pos(&s) {
                restore(s, ini_sz, ini_pos)
            } else {
                s
            };
        }
        if ini_pos == state_pos(&s) {
            return mk_unexpected_error(
                s,
                LString::new(
                    "invalid 'many' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                true,
            );
        }
        if state_stack_size(&s) > ini_sz + 1 {
            s = mk_node(s, null_kind(), ini_sz);
        }
    }
}

/// `manyFn p c s`.
pub fn many_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = many_aux(p, c, s);
    mk_node(s, null_kind(), ini_sz)
}

/// `manyNoAntiquot p`.
pub fn many_no_antiquot(p: &Parser) -> Parser {
    mk_parser(
        no_first_token_info(p.info()),
        imp::many_fn_pap(p.r#fn().clone()),
    )
}

/// `many1Fn p c s`.
pub fn many1_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let s = run(p, c, s);
    let s = if has_error(&s) { s } else { many_aux(p, c, s) };
    mk_node(s, null_kind(), ini_sz)
}

/// `many1NoAntiquot p`.
pub fn many1_no_antiquot(p: Parser) -> Parser {
    with_fn(|f| imp::many1_fn_pap(f.into_obj()), p)
}

/// `sepByFnAux p sep allowTrailingSep iniSz pOpt c s`.
pub fn sep_by_fn_aux(
    p: &Closure,
    sep: &Closure,
    allow_trailing_sep: bool,
    ini_sz: usize,
    mut p_opt: bool,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    loop {
        let sz = state_stack_size(&s);
        let p0 = state_pos(&s);
        s = run(p, c, s);
        if has_error(&s) {
            if state_pos(&s) > p0 {
                return mk_node(s, null_kind(), ini_sz);
            } else if p_opt {
                s = restore(s, sz, p0);
                return mk_node(s, null_kind(), ini_sz);
            } else {
                // append `Syntax.missing` to make clear that List is incomplete
                s = push_syntax(s, Syntax::missing());
                return mk_node(s, null_kind(), ini_sz);
            }
        }
        if state_stack_size(&s) > sz + 1 {
            s = mk_node(s, null_kind(), sz);
        }
        let sz = state_stack_size(&s);
        let p1 = state_pos(&s);
        s = run(sep, c, s);
        if has_error(&s) {
            s = restore(s, sz, p1);
            return mk_node(s, null_kind(), ini_sz);
        }
        if state_stack_size(&s) > sz + 1 {
            s = mk_node(s, null_kind(), sz);
        }
        p_opt = allow_trailing_sep;
    }
}

/// `sepByFn allowTrailingSep p sep c s`.
pub fn sep_by_fn(
    allow_trailing_sep: bool,
    p: &Closure,
    sep: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    sep_by_fn_aux(p, sep, allow_trailing_sep, ini_sz, true, c, s)
}

/// `sepBy1Fn allowTrailingSep p sep c s`.
pub fn sep_by1_fn(
    allow_trailing_sep: bool,
    p: &Closure,
    sep: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    sep_by_fn_aux(p, sep, allow_trailing_sep, ini_sz, false, c, s)
}

/// The collectors of `p` and `sep` composed as compiled Lean's infos compose them.
fn composed(p: &ParserInfo, q: &ParserInfo, first_tokens: FirstTokens) -> ParserInfo {
    ParserInfo::mk(
        imp::andthen_info_lam_0_pap(
            q.collect_tokens().clone().into_obj(),
            p.collect_tokens().clone().into_obj(),
        )
        .into_obj(),
        imp::andthen_info_lam_1_pap(
            q.collect_kinds().clone().into_obj(),
            p.collect_kinds().clone().into_obj(),
        )
        .into_obj(),
        first_tokens,
    )
}

/// `sepByInfo p sep`.
pub fn sep_by_info(p: &ParserInfo, sep: &ParserInfo) -> ParserInfo {
    composed(p, sep, FirstTokens::unknown())
}

/// `sepBy1Info p sep`.
pub fn sep_by1_info(p: &ParserInfo, sep: &ParserInfo) -> ParserInfo {
    composed(p, sep, p.first_tokens().clone())
}

/// `sepByNoAntiquot p sep allowTrailingSep`.
pub fn sep_by_no_antiquot(p: &Parser, sep: &Parser, allow_trailing_sep: bool) -> Parser {
    mk_parser(
        sep_by_info(p.info(), sep.info()),
        imp::sep_by_fn_pap(
            Obj::boxed(allow_trailing_sep as usize),
            p.r#fn().clone(),
            sep.r#fn().clone(),
        ),
    )
}

/// `sepBy1NoAntiquot p sep allowTrailingSep`.
pub fn sep_by1_no_antiquot(p: &Parser, sep: &Parser, allow_trailing_sep: bool) -> Parser {
    mk_parser(
        sep_by1_info(p.info(), sep.info()),
        imp::sep_by1_fn_pap(
            Obj::boxed(allow_trailing_sep as usize),
            p.r#fn().clone(),
            sep.r#fn().clone(),
        ),
    )
}

/// `withResultOfFn p f c s`.
pub fn with_result_of_fn(
    p: &Closure,
    f: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = run(p, c, s);
    if has_error(&s) {
        return s;
    }
    let stx = stack_back(s.stx_stack());
    let r = Syntax::from_obj(f.apply1(stx.into_obj()));
    push_syntax(pop_syntax(s), r)
}

/// `withResultOfInfo p`.
pub fn with_result_of_info(p: &ParserInfo) -> ParserInfo {
    ParserInfo::mk(
        p.collect_tokens().clone(),
        p.collect_kinds().clone(),
        FirstTokens::unknown(),
    )
}

/// `withResultOf p f`.
pub fn with_result_of(p: &Parser, f: Closure) -> Parser {
    mk_parser(
        with_result_of_info(p.info()),
        imp::with_result_of_fn_pap(p.r#fn().clone(), f.into_obj()),
    )
}

/// `many1Unbox p`.
pub fn many1_unbox(p: Parser) -> Parser {
    with_result_of(&many1_no_antiquot(p), imp::many1_unbox_lam_0_pap())
}

// ---------------------------------------------------------------------------------------------
// Character-level parsers

/// Short forms of the input context's position functions on byte indices.
struct Ctx<'a>(&'a InputContext);

impl Ctx<'_> {
    #[inline]
    fn at_end(&self, i: usize) -> bool {
        input_at_end(self.0, i)
    }
    #[inline]
    fn get(&self, i: usize) -> u32 {
        input_get(self.0, i)
    }
    #[inline]
    fn next(&self, i: usize) -> usize {
        input_next(self.0, i)
    }
    fn extract(&self, b: usize, e: usize) -> LString {
        input_extract(self.0, b, e)
    }
}

fn cx(c: &ParserContext) -> Ctx<'_> {
    Ctx(input_of(c))
}

/// `satisfyFn p errorMsg c s`.
pub fn satisfy_fn(
    p: CharPred,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let (x, i) = (cx(c), state_pos(&s));
    if x.at_end(i) {
        mk_eoi_error(s, List::nil())
    } else if p.test(x.get(i)) {
        set_pos(s, x.next(i))
    } else {
        mk_unexpected_error(s, error_msg.clone(), List::nil(), true)
    }
}

/// `takeUntilFn p c s`.
pub fn take_until_fn(p: CharPred, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let mut i = state_pos(&s);
    let start = i;
    while !x.at_end(i) && !p.test(x.get(i)) {
        i = x.next(i);
    }
    if i == start { s } else { set_pos(s, i) }
}

/// `takeWhileFn p c s`.
pub fn take_while_fn(p: CharPred, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let mut i = state_pos(&s);
    let start = i;
    while !x.at_end(i) && p.test(x.get(i)) {
        i = x.next(i);
    }
    if i == start { s } else { set_pos(s, i) }
}

/// `takeWhile1Fn p errorMsg c s`.
pub fn take_while1_fn(
    p: CharPred,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = satisfy_fn(p, error_msg, c, s);
    if has_error(&s) {
        s
    } else {
        take_while_fn(p, c, s)
    }
}

/// `finishCommentBlock pushMissingOnError nesting c s`.
pub fn finish_comment_block(
    push_missing_on_error: bool,
    mut nesting: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let x = cx(c);
    let eoi = |s: ParserState| {
        mk_unexpected_error(
            s,
            LString::new("unterminated comment"),
            List::nil(),
            push_missing_on_error,
        )
    };
    let mut p = state_pos(&s);
    loop {
        if x.at_end(p) {
            return eoi(set_pos(s, p));
        }
        let curr = x.get(p);
        let i = x.next(p);
        if curr == b'-' as u32 {
            if x.at_end(i) {
                return eoi(set_pos(s, p));
            }
            if x.get(i) == b'/' as u32 {
                // "-/" end of comment
                if nesting == 1 {
                    return set_pos(s, x.next(i));
                }
                nesting -= 1;
                p = x.next(i);
            } else {
                p = i;
            }
        } else if curr == b'/' as u32 {
            if x.at_end(i) {
                return eoi(set_pos(s, p));
            }
            if x.get(i) == b'-' as u32 {
                nesting += 1;
                p = x.next(i);
            } else {
                p = i;
            }
        } else {
            p = i;
        }
    }
}

/// `whitespace c s`: consumes whitespace and comments.
pub fn whitespace(c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let mut i = state_pos(&s);
    let start = i;
    let mut s = s;
    loop {
        if x.at_end(i) {
            break;
        }
        let curr = x.get(i);
        if curr == b'\t' as u32 {
            return mk_unexpected_error(
                set_pos(s, i),
                LString::new("tabs are not allowed; please configure your editor to expand them"),
                List::nil(),
                false,
            );
        } else if curr == b'\r' as u32 {
            return mk_unexpected_error(
                set_pos(s, i),
                LString::new("isolated carriage returns are not allowed"),
                List::nil(),
                false,
            );
        } else if is_whitespace(curr) {
            i = x.next(i);
        } else if curr == b'-' as u32 {
            let j = x.next(i);
            if x.get(j) == b'-' as u32 {
                // `--` line comment: up to the newline, then more whitespace
                let mut k = x.next(j);
                while !x.at_end(k) && x.get(k) != b'\n' as u32 {
                    k = x.next(k);
                }
                i = k;
            } else {
                break;
            }
        } else if curr == b'/' as u32 {
            let j = x.next(i);
            if x.get(j) == b'-' as u32 {
                let k = x.next(j);
                let curr = x.get(k);
                if curr == b'-' as u32 || curr == b'!' as u32 {
                    break; // "/--" and "/-!" doc comment are actual tokens
                }
                s = finish_comment_block(false, 1, c, set_pos(s, x.next(k)));
                if has_error(&s) {
                    return s;
                }
                i = state_pos(&s);
            } else {
                break;
            }
        } else {
            break;
        }
    }
    if i == start { s } else { set_pos(s, i) }
}

/// The atom of `[startPos, stopPos)` with its whitespace (`rawAux`'s and `mkNodeToken`'s info).
fn original_info(
    c: &ParserContext,
    start_pos: usize,
    stop_pos: usize,
    trailing_stop: usize,
    val: &LString,
) -> lean_types::init::prelude::SourceInfo {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi};
    let ic = input_of(c);
    let end = start_pos + val.as_bytes().len();
    SourceInfo::original(
        mk_empty_substring_at(ic, start_pos),
        pos(start_pos),
        input_substring(ic, stop_pos, trailing_stop),
        pos(end),
    )
}

/// `rawAux startPos trailingWs c s`.
fn raw_aux(start_pos: usize, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let stop_pos = state_pos(&s);
    let val = cx(c).extract(start_pos, stop_pos);
    let s = if trailing_ws { whitespace(c, s) } else { s };
    let info = original_info(c, start_pos, stop_pos, state_pos(&s), &val);
    push_syntax(s, Syntax::atom(info, val))
}

/// `rawFn p trailingWs c s`.
pub fn raw_fn(p: &Closure, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let start_pos = state_pos(&s);
    let s = run(p, c, s);
    if has_error(&s) {
        s
    } else {
        raw_aux(start_pos, trailing_ws, c, s)
    }
}

/// `chFn c trailingWs ctx s`: `rawFn (satisfyFn (· = c) ("'" ++ toString c ++ "'")) trailingWs`.
pub fn ch_fn(ch: u32, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let msg = LString::new(&format!("'{}'", char::from_u32(ch).unwrap_or('A')));
    let sat = imp::satisfy_fn_pap(
        imp::ch_fn_lam_0_pap(Obj::boxed(ch as usize)).into_obj(),
        msg.into_obj(),
    );
    raw_fn(&sat, trailing_ws, c, s)
}

/// `rawCh ch trailingWs`.
pub fn raw_ch(ch: u32, trailing_ws: bool) -> Parser {
    parser_of(imp::ch_fn_pap(
        Obj::boxed(ch as usize),
        Obj::boxed(trailing_ws as usize),
    ))
}

/// `hexDigitFn c s`.
pub fn hex_digit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let (x, i) = (cx(c), state_pos(&s));
    if x.at_end(i) {
        return mk_eoi_error(s, List::nil());
    }
    let curr = x.get(i);
    let i = x.next(i);
    if is_hex_digit(curr) {
        set_pos(s, i)
    } else {
        mk_unexpected_error(
            s,
            LString::new("invalid hexadecimal numeral"),
            List::nil(),
            true,
        )
    }
}

/// `stringGapFn seenNewline c s`.
pub fn string_gap_fn(mut seen_newline: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let mut i = state_pos(&s);
    let start = i;
    let at = |s: ParserState, i: usize| if i == start { s } else { set_pos(s, i) };
    loop {
        if x.at_end(i) {
            return at(s, i); // let strLitFnAux handle the EOI error if !seenNewline
        }
        let curr = x.get(i);
        if curr == b'\n' as u32 {
            if seen_newline {
                // Having more than one newline in a string gap is visually confusing
                return mk_unexpected_error(
                    at(s, i),
                    LString::new("unexpected additional newline in string gap"),
                    List::nil(),
                    true,
                );
            }
            seen_newline = true;
            i = x.next(i);
        } else if is_whitespace(curr) {
            i = x.next(i);
        } else if seen_newline {
            return at(s, i);
        } else {
            return mk_unexpected_error(
                at(s, i),
                LString::new("expecting newline in string gap"),
                List::nil(),
                true,
            );
        }
    }
}

/// Runs `hexDigitFn` `n` times (`andthenFn hexDigitFn ...`).
fn hex_digits(n: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    for _ in 0..n {
        s = hex_digit_fn(c, s);
        if has_error(&s) {
            break;
        }
    }
    s
}

/// `quotedCharCoreFn isQuotable inString c s`.
pub fn quoted_char_core_fn(
    is_quotable: CharPred,
    in_string: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let (x, i) = (cx(c), state_pos(&s));
    if x.at_end(i) {
        return mk_eoi_error(s, List::nil());
    }
    let curr = x.get(i);
    if is_quotable.test(curr) {
        set_pos(s, x.next(i))
    } else if curr == b'x' as u32 {
        hex_digits(2, c, set_pos(s, x.next(i)))
    } else if curr == b'u' as u32 {
        hex_digits(4, c, set_pos(s, x.next(i)))
    } else if in_string && curr == b'\n' as u32 {
        string_gap_fn(false, c, s)
    } else {
        mk_unexpected_error(
            s,
            LString::new("invalid escape sequence"),
            List::nil(),
            true,
        )
    }
}

/// `isQuotableCharDefault c`.
pub fn is_quotable_char_default(c: u32) -> bool {
    c == b'\\' as u32
        || c == b'"' as u32
        || c == b'\'' as u32
        || c == b'r' as u32
        || c == b'n' as u32
        || c == b't' as u32
}

/// `quotedCharFn c s`.
pub fn quoted_char_fn(c: &ParserContext, s: ParserState) -> ParserState {
    quoted_char_core_fn(CharPred::Rust(is_quotable_char_default), false, c, s)
}

/// `quotedStringFn c s`.
pub fn quoted_string_fn(c: &ParserContext, s: ParserState) -> ParserState {
    quoted_char_core_fn(CharPred::Rust(is_quotable_char_default), true, c, s)
}

/// `mkNodeToken n startPos includeWhitespace c s`.
pub fn mk_node_token(
    n: &Name,
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    if has_error(&s) {
        return s;
    }
    let stop_pos = state_pos(&s);
    let val = cx(c).extract(start_pos, stop_pos);
    let s = if include_whitespace {
        whitespace(c, s)
    } else {
        s
    };
    let info = original_info(c, start_pos, stop_pos, state_pos(&s), &val);
    let lit = lean_calls::init::meta::defs::mk_lit(n.clone(), val, info);
    push_syntax(s, lean_types::init::prelude::TSyntaxApi::raw(&lit).clone())
}

fn char_lit_kind() -> Name {
    lean_calls::init::prelude::CHAR_LIT_KIND.get().clone()
}
fn str_lit_kind() -> Name {
    lean_calls::init::prelude::STR_LIT_KIND.get().clone()
}
fn num_lit_kind() -> Name {
    lean_calls::init::prelude::NUM_LIT_KIND.get().clone()
}
fn scientific_lit_kind() -> Name {
    lean_calls::init::prelude::SCIENTIFIC_LIT_KIND.get().clone()
}

/// `charLitFnAux startPos c s`.
pub fn char_lit_fn_aux(start_pos: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let i = state_pos(&s);
    if x.at_end(i) {
        return mk_eoi_error(s, List::nil());
    }
    let curr = x.get(i);
    let s = set_pos(s, x.next(i));
    let s = if curr == b'\\' as u32 {
        quoted_char_fn(c, s)
    } else {
        s
    };
    if has_error(&s) {
        return s;
    }
    let i = state_pos(&s);
    let curr = x.get(i);
    let s = set_pos(s, x.next(i));
    if curr == b'\'' as u32 {
        mk_node_token(&char_lit_kind(), start_pos, true, c, s)
    } else {
        mk_unexpected_error(
            s,
            LString::new("missing end of character literal"),
            List::nil(),
            true,
        )
    }
}

/// `strLitFnAux startPos includeWhitespace c s`.
pub fn str_lit_fn_aux(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let x = cx(c);
    loop {
        let i = state_pos(&s);
        if x.at_end(i) {
            return mk_unexpected_error_at(s, "unterminated string literal", start_pos);
        }
        let curr = x.get(i);
        s = set_pos(s, x.next(i));
        if curr == b'"' as u32 {
            return mk_node_token(&str_lit_kind(), start_pos, include_whitespace, c, s);
        } else if curr == b'\\' as u32 {
            s = quoted_string_fn(c, s);
            if has_error(&s) {
                return s;
            }
        }
    }
}

/// `isRawStrLitStart c i`.
pub fn is_raw_str_lit_start(c: &ParserContext, mut i: usize) -> bool {
    let x = cx(c);
    loop {
        if x.at_end(i) {
            return false;
        }
        let curr = x.get(i);
        if curr == b'#' as u32 {
            i = x.next(i);
        } else {
            return curr == b'"' as u32;
        }
    }
}

/// `rawStrLitFnAux startPos c s`.
pub fn raw_str_lit_fn_aux(start_pos: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    let x = cx(c);
    let error_unterminated =
        |s: ParserState| mk_unexpected_error_at(s, "unterminated raw string literal", start_pos);
    let str_kind = str_lit_kind();
    // initState
    let mut num = 0usize;
    loop {
        let i = state_pos(&s);
        if x.at_end(i) {
            return error_unterminated(s);
        }
        let curr = x.get(i);
        s = set_pos(s, x.next(i));
        if curr == b'#' as u32 {
            num += 1;
        } else if curr == b'"' as u32 {
            break;
        } else {
            // This should not occur, since we assume `isRawStrLitStart` succeeded.
            return error_unterminated(s);
        }
    }
    // normalState / closingState
    let mut closing: Option<usize> = None;
    loop {
        let i = state_pos(&s);
        if x.at_end(i) {
            return error_unterminated(s);
        }
        let curr = x.get(i);
        s = set_pos(s, x.next(i));
        match closing {
            None => {
                if curr == b'"' as u32 {
                    if num == 0 {
                        return mk_node_token(&str_kind, start_pos, true, c, s);
                    }
                    closing = Some(0);
                }
            }
            Some(closing_num) => {
                if curr == b'#' as u32 {
                    if closing_num + 1 == num {
                        return mk_node_token(&str_kind, start_pos, true, c, s);
                    }
                    closing = Some(closing_num + 1);
                } else if curr == b'"' as u32 {
                    closing = Some(0);
                } else {
                    closing = None;
                }
            }
        }
    }
}

/// `takeDigitsFn isDigit expecting needDigit c s`.
pub fn take_digits_fn(
    is_digit: CharPred,
    expecting: &str,
    mut need_digit: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let x = cx(c);
    let mut i = state_pos(&s);
    let start = i;
    let at = |s: ParserState, i: usize| if i == start { s } else { set_pos(s, i) };
    loop {
        if x.at_end(i) {
            return if need_digit {
                mk_eoi_error(at(s, i), list_of(&[expecting]))
            } else {
                at(s, i)
            };
        }
        let curr = x.get(i);
        if curr == b'_' as u32 {
            need_digit = true;
            i = x.next(i);
        } else if is_digit.test(curr) {
            need_digit = false;
            i = x.next(i);
        } else if need_digit {
            return mk_unexpected_error(
                at(s, i),
                LString::new("unexpected character"),
                list_of(&[expecting]),
                true,
            );
        } else {
            return at(s, i);
        }
    }
}

fn decimal_digits(c: &ParserContext, s: ParserState) -> ParserState {
    take_digits_fn(CharPred::Rust(is_digit), "decimal number", false, c, s)
}

/// `decimalNumberFn startPos includeWhitespace c s`.
pub fn decimal_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let x = cx(c);
    let s = decimal_digits(c, s);
    let i = state_pos(&s);
    if x.at_end(i) {
        return mk_node_token(&num_lit_kind(), start_pos, true, c, s);
    }
    let curr = x.get(i);
    let j = x.next(i);
    if !x.at_end(j) && curr == b'.' as u32 && x.get(j) == b'.' as u32 {
        return mk_node_token(&num_lit_kind(), start_pos, include_whitespace, c, s);
    }
    if !(curr == b'.' as u32 || curr == b'e' as u32 || curr == b'E' as u32) {
        return mk_node_token(&num_lit_kind(), start_pos, include_whitespace, c, s);
    }
    // parseScientific: parseOptDot
    let (s, has_bare_dot) = {
        let i = state_pos(&s);
        if x.get(i) == b'.' as u32 {
            let i = x.next(i);
            if is_digit(x.get(i)) {
                (decimal_digits(c, set_pos(s, i)), false)
            } else {
                (set_pos(s, i), true)
            }
        } else {
            (s, false)
        }
    };
    // parseOptExp
    let s = if x.at_end(state_pos(&s)) {
        s
    } else {
        let i = state_pos(&s);
        let curr = x.get(i);
        if curr == b'e' as u32 || curr == b'E' as u32 {
            let i = x.next(i);
            let i = if x.get(i) == b'-' as u32 || x.get(i) == b'+' as u32 {
                x.next(i)
            } else {
                i
            };
            if is_digit(x.get(i)) {
                decimal_digits(c, set_pos(s, i))
            } else {
                mk_unexpected_error(
                    s,
                    LString::new("missing exponent digits in scientific literal"),
                    List::nil(),
                    true,
                )
            }
        } else if has_bare_dot && (is_id_first(curr) || is_id_begin_escape(curr)) {
            mk_unexpected_error(
                set_pos(s, start_pos),
                LString::new(
                    "unexpected identifier after decimal point; consider parenthesizing the number",
                ),
                List::nil(),
                true,
            )
        } else {
            s
        }
    };
    mk_node_token(&scientific_lit_kind(), start_pos, include_whitespace, c, s)
}

fn is_bin_digit(c: u32) -> bool {
    c == b'0' as u32 || c == b'1' as u32
}
fn is_octal_digit(c: u32) -> bool {
    (b'0' as u32..=b'7' as u32).contains(&c)
}
fn is_hex_digit(c: u32) -> bool {
    is_digit(c)
        || (b'a' as u32..=b'f' as u32).contains(&c)
        || (b'A' as u32..=b'F' as u32).contains(&c)
}

/// `binNumberFn startPos includeWhitespace c s`.
pub fn bin_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = take_digits_fn(CharPred::Rust(is_bin_digit), "binary number", true, c, s);
    mk_node_token(&num_lit_kind(), start_pos, include_whitespace, c, s)
}

/// `octalNumberFn startPos includeWhitespace c s`.
pub fn octal_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = take_digits_fn(CharPred::Rust(is_octal_digit), "octal number", true, c, s);
    mk_node_token(&num_lit_kind(), start_pos, include_whitespace, c, s)
}

/// `hexNumberFn startPos includeWhitespace kind c s`.
pub fn hex_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    kind: &Name,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = take_digits_fn(
        CharPred::Rust(is_hex_digit),
        "hexadecimal number",
        true,
        c,
        s,
    );
    mk_node_token(kind, start_pos, include_whitespace, c, s)
}
