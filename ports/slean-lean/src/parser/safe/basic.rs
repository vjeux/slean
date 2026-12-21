//! Port of Lean v4.36.0's `src/Lean/Parser/Basic.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API and lean-types' views (SAFETY.md tier 3): the parser combinators,
//! the token functions, antiquotations, the longest-match combinator and the Pratt parser. The
//! closures are the ones compiled Lean builds (`imports`' `pap` forms over the same functions and
//! lambdas). It replaces the unsafe port in `crate::parser::parser::basic` when its batch is switched on
//! (spec 004); its declarations wait as `# pending` lines of ports.txt until then.

#![forbid(unsafe_code)]

use super::imports as imp;
use super::types::*;
pub use crate::core::rt::names::name;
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

/// `nullKind`.
pub fn null_kind() -> Name {
    slean_init::lean_globals::init::prelude::NULL_KIND
        .get()
        .clone()
}

/// `choiceKind`.
pub fn choice_kind() -> Name {
    slean_init::lean_globals::init::prelude::CHOICE_KIND
        .get()
        .clone()
}

/// `epsilonInfo`.
pub fn epsilon_info() -> ParserInfo {
    crate::lean_globals::lean::parser::basic::EPSILON_INFO
        .get()
        .clone()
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
        _ => slean_rt::nat::big_le(a, b),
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
    crate::data::vocab::syntax::is_antiquots(stx.clone())
}

/// `stx.isOfKind k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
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
/// `whitespace c s`: skips spaces, newlines, `--` line comments and nested `/- ... -/` block
/// comments, rejecting tabs and isolated carriage returns.
pub fn whitespace(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input_of(c);
    let x = Ctx(ic);
    let bytes = ic.input_string().as_bytes();
    let end = pos_usize(ic.end_pos()).min(bytes.len());
    let mut i = state_pos(&s);
    let start = i;
    let mut s = s;
    loop {
        // Fast ASCII scan over spaces, newlines, and `-- ... \n` line comments.
        while i < end {
            match bytes[i] {
                b' ' | b'\n' => i += 1,
                b'-' if i + 1 < end && bytes[i + 1] == b'-' => {
                    i += 2;
                    while i < end && bytes[i] != b'\n' {
                        i += 1;
                    }
                }
                _ => break,
            }
        }
        if i >= end {
            break;
        }
        let b = bytes[i];
        if b < 0x80 {
            if b == b'\t' {
                return mk_unexpected_error(
                    set_pos(s, i),
                    LString::new(
                        "tabs are not allowed; please configure your editor to expand them",
                    ),
                    List::nil(),
                    false,
                );
            } else if b == b'\r' {
                return mk_unexpected_error(
                    set_pos(s, i),
                    LString::new("isolated carriage returns are not allowed"),
                    List::nil(),
                    false,
                );
            } else if b == b'/' && i + 1 < end && bytes[i + 1] == b'-' {
                let k = i + 2;
                let curr = if k < end { bytes[k] } else { b'A' };
                if curr == b'-' || curr == b'!' {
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
            let curr = x.get(i);
            if is_whitespace(curr) {
                i = x.next(i);
            } else {
                break;
            }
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
pub fn raw_aux(
    start_pos: usize,
    trailing_ws: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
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
    let lit = slean_init::core_data::init::meta::defs::syntax_mk_lit(n.clone(), val, info);
    push_syntax(s, lean_types::init::prelude::TSyntaxApi::raw(&lit).clone())
}

fn char_lit_kind() -> Name {
    slean_init::lean_globals::init::prelude::CHAR_LIT_KIND
        .get()
        .clone()
}
fn str_lit_kind() -> Name {
    slean_init::lean_globals::init::prelude::STR_LIT_KIND
        .get()
        .clone()
}
fn num_lit_kind() -> Name {
    slean_init::lean_globals::init::prelude::NUM_LIT_KIND
        .get()
        .clone()
}
fn scientific_lit_kind() -> Name {
    slean_init::lean_globals::init::prelude::SCIENTIFIC_LIT_KIND
        .get()
        .clone()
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
    mut include_whitespace: bool,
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
            // the recursion after an escape drops the flag (to its default, true)
            include_whitespace = true;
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

/// `numberFnAux includeWhitespace c s`.
pub fn number_fn_aux(include_whitespace: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let start_pos = state_pos(&s);
    if x.at_end(start_pos) {
        return mk_eoi_error(s, List::nil());
    }
    let curr = x.get(start_pos);
    if curr == b'0' as u32 {
        let i = x.next(start_pos);
        let curr = x.get(i);
        if curr == b'b' as u32 || curr == b'B' as u32 {
            bin_number_fn(start_pos, include_whitespace, c, set_pos(s, x.next(i)))
        } else if curr == b'o' as u32 || curr == b'O' as u32 {
            octal_number_fn(start_pos, include_whitespace, c, set_pos(s, x.next(i)))
        } else if curr == b'x' as u32 || curr == b'X' as u32 {
            hex_number_fn(
                start_pos,
                include_whitespace,
                &num_lit_kind(),
                c,
                set_pos(s, x.next(i)),
            )
        } else {
            decimal_number_fn(start_pos, include_whitespace, c, set_pos(s, i))
        }
    } else if is_digit(curr) {
        decimal_number_fn(
            start_pos,
            include_whitespace,
            c,
            set_pos(s, x.next(start_pos)),
        )
    } else {
        mk_error(s, "numeral")
    }
}

// ---------------------------------------------------------------------------------------------
// Identifiers and tokens

use lean_types::init::prelude::{
    SourceInfo, SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi, SyntaxView,
};

/// `Syntax.ident info rawVal val []` (`mkIdent`).
pub fn mk_ident(info: SourceInfo, raw_val: SubstringRaw, val: Name) -> Syntax {
    Syntax::ident(info, raw_val, val, List::nil())
}

/// An identifier's info, raw value and name.
pub fn ident_view(stx: &Syntax) -> Option<(&SourceInfo, &SubstringRaw, &Name)> {
    match stx.view() {
        SyntaxView::Ident {
            info, raw_val, val, ..
        } => Some((info, raw_val, val)),
        _ => None,
    }
}

/// `ss.toString`.
pub fn substring_to_str(ss: &SubstringRaw) -> LString {
    slean_rt::string::utf8_extract(
        ss.str(),
        ss.start_pos().byte_idx(),
        ss.stop_pos().byte_idx(),
    )
}

/// `isIdCont c s`.
pub fn is_id_cont(c: &ParserContext, s: &ParserState) -> bool {
    let x = cx(c);
    let i = state_pos(s);
    if x.get(i) != b'.' as u32 {
        return false;
    }
    let i = x.next(i);
    if x.at_end(i) {
        return false;
    }
    let curr = x.get(i);
    is_id_first(curr) || is_id_begin_escape(curr)
}

/// `isToken idStartPos idStopPos tk`.
fn is_token(id_start_pos: usize, id_stop_pos: usize, tk: &LOption<LString>) -> bool {
    match tk.get() {
        None => false,
        // if a token is both a symbol and a valid identifier (i.e. a keyword),
        // we want it to be recognized as a symbol
        Some(tk) => tk.as_bytes().len() >= id_stop_pos.saturating_sub(id_start_pos),
    }
}

fn forbidden_contains(c: &ParserContext, tk: &str) -> bool {
    cacheable_of(c)
        .forbidden_tks()
        .iter()
        .any(|t| t.as_str() == tk)
}

/// `mkTokenAndFixPos startPos tk c s`.
pub fn mk_token_and_fix_pos(
    start_pos: usize,
    tk: &LOption<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    match tk.get() {
        None => mk_error_at(s, "token", start_pos, None),
        Some(tk) => {
            if forbidden_contains(c, tk.as_str()) {
                return mk_error_at(s, "forbidden token", start_pos, None);
            }
            let ic = input_of(c);
            let leading = mk_empty_substring_at(ic, start_pos);
            let stop_pos = start_pos + tk.as_bytes().len();
            let s = set_pos(s, stop_pos);
            let s = whitespace(c, s);
            let trailing = input_substring(ic, stop_pos, state_pos(&s));
            let atom = Syntax::atom(
                SourceInfo::original(leading, pos(start_pos), trailing, pos(stop_pos)),
                tk.clone(),
            );
            push_syntax(s, atom)
        }
    }
}

/// `mkIdResult startPos tk val includeWhitespace c s`.
pub fn mk_id_result(
    start_pos: usize,
    tk: &LOption<LString>,
    val: Name,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop_pos = state_pos(&s);
    if is_token(start_pos, stop_pos, tk) {
        return mk_token_and_fix_pos(start_pos, tk, c, s);
    }
    let ic = input_of(c);
    let raw_val = input_substring(ic, start_pos, stop_pos);
    let s = if include_whitespace {
        whitespace(c, s)
    } else {
        s
    };
    let leading = mk_empty_substring_at(ic, start_pos);
    let trailing = input_substring(ic, stop_pos, state_pos(&s));
    let info = SourceInfo::original(leading, pos(start_pos), trailing, pos(stop_pos));
    push_syntax(s, mk_ident(info, raw_val, val))
}

/// `identFnAux startPos tk r includeWhitespace c s`.
pub fn ident_fn_aux(
    start_pos: usize,
    tk: &LOption<LString>,
    mut r: Name,
    include_whitespace: bool,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let x = cx(c);
    loop {
        let i = state_pos(&s);
        if x.at_end(i) {
            return mk_eoi_error(s, List::nil());
        }
        let curr = x.get(i);
        if is_id_begin_escape(curr) {
            let start_part = x.next(i);
            s = take_until_fn(CharPred::Rust(is_id_end_escape), c, set_pos(s, start_part));
            if x.at_end(state_pos(&s)) {
                return mk_unexpected_error_at(s, "unterminated identifier escape", start_part);
            }
            let stop_part = state_pos(&s);
            s = set_pos(s, x.next(stop_part));
            r = Name::str(r, x.extract(start_part, stop_part));
            if is_id_cont(c, &s) {
                let p = state_pos(&s);
                s = set_pos(s, x.next(p));
            } else {
                return mk_id_result(start_pos, tk, r, include_whitespace, c, s);
            }
        } else if is_id_first(curr) {
            let start_part = i;
            s = take_while_fn(CharPred::Rust(is_id_rest), c, set_pos(s, x.next(i)));
            let stop_part = state_pos(&s);
            r = Name::str(r, x.extract(start_part, stop_part));
            if is_id_cont(c, &s) {
                let p = state_pos(&s);
                s = set_pos(s, x.next(p));
            } else {
                return mk_id_result(start_pos, tk, r, include_whitespace, c, s);
            }
        } else {
            return mk_token_and_fix_pos(start_pos, tk, c, s);
        }
    }
}

/// `nameLitAux startPos c s`.
fn name_lit_aux(start_pos: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let s = ident_fn_aux(
        start_pos,
        &LOption::none(),
        Name::anonymous(),
        true,
        c,
        set_pos(s, x.next(start_pos)),
    );
    if has_error(&s) {
        return s;
    }
    let stx = stack_back(s.stx_stack());
    match ident_view(&stx) {
        Some((info, raw_str, _)) => {
            let lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                substring_to_str(raw_str),
                info.clone(),
            );
            push_syntax(
                pop_syntax(s),
                lean_types::init::prelude::TSyntaxApi::raw(&lit).clone(),
            )
        }
        None => mk_error(s, "invalid Name literal"),
    }
}

/// `tokenFnAux c s`.
fn token_fn_aux(c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let i = state_pos(&s);
    let curr = x.get(i);
    let get_next = |i: usize| x.get(x.next(i));
    if curr == b'"' as u32 {
        str_lit_fn_aux(i, true, c, set_pos(s, x.next(i)))
    } else if curr == b'\'' as u32 && get_next(i) != b'\'' as u32 {
        char_lit_fn_aux(i, c, set_pos(s, x.next(i)))
    } else if is_digit(curr) {
        number_fn_aux(true, c, s)
    } else if curr == b'`' as u32 && {
        let n = get_next(i);
        is_id_first(n) || is_id_begin_escape(n)
    } {
        name_lit_aux(i, c, s)
    } else if curr == b'r' as u32 && is_raw_str_lit_start(c, x.next(i)) {
        raw_str_lit_fn_aux(i, c, set_pos(s, x.next(i)))
    } else {
        let ic = input_of(c);
        let tk: lean_types::Option<lean_obj::LString> =
            lean_obj::retype(crate::data::data::trie::match_prefix_bytes(
                ic.input_string().as_bytes(),
                lean_obj::retype_ref(c.to_parser_context_core().tokens()),
                i,
                pos_usize(ic.end_pos()),
            ));
        ident_fn_aux(i, &tk, Name::anonymous(), true, c, s)
    }
}

/// `updateTokenCache startPos s`.
fn update_token_cache(start_pos: usize, s: ParserState) -> ParserState {
    // do not cache token parsing errors, which are rare and usually fatal and thus not worth an extra field in `TokenCache`
    if has_error(&s) || state_stack_size(&s) == 0 {
        return s;
    }
    let tk = stack_back(s.stx_stack());
    let entry = TokenCacheEntry::mk(pos(start_pos), s.pos().clone(), tk);
    crate::parser::safe::types::modify_cache(s, |cm| {
        cm.set(
            crate::parser::safe::types::TOKEN_CACHE_FIELD,
            entry.into_obj(),
        )
    })
}

/// `tokenFn expected c s`.
pub fn token_fn(expected: &List<LString>, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if cx(c).at_end(i) {
        return mk_eoi_error(s, expected.clone());
    }
    let hit = {
        let tkc = s.cache().token_cache();
        (pos_usize(tkc.start_pos()) == i).then(|| (tkc.token().clone(), tkc.stop_pos().clone()))
    };
    if let Some((tok, stop_pos)) = hit {
        push_syntax_and_set_pos(s, tok, stop_pos)
    } else {
        let s = token_fn_aux(c, s);
        update_token_cache(i, s)
    }
}

/// `peekTokenAux c s`: the state and `.ok stx` or `.error s'`.
pub fn peek_token_aux(
    c: &ParserContext,
    s: ParserState,
) -> (ParserState, Result<Syntax, ParserState>) {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = token_fn(&List::nil(), c, s);
    if has_error(&s) {
        (restore(s.clone(), ini_sz, ini_pos), Err(s))
    } else {
        let stx = stack_back(s.stx_stack());
        (restore(s, ini_sz, ini_pos), Ok(stx))
    }
}

/// `peekToken c s`.
pub fn peek_token(c: &ParserContext, s: ParserState) -> (ParserState, Result<Syntax, ParserState>) {
    let hit = {
        let tkc = s.cache().token_cache();
        (pos_usize(tkc.start_pos()) == state_pos(&s)).then(|| tkc.token().clone())
    };
    if let Some(tok) = hit {
        (s, Ok(tok))
    } else {
        peek_token_aux(c, s)
    }
}

/// `(s, r)` as Lean's `ParserState × Except ParserState Syntax`.
pub fn peek_result(
    r: (ParserState, Result<Syntax, ParserState>),
) -> lean_types::Prod<ParserState, lean_types::init::prelude::Except<ParserState, Syntax>> {
    use lean_types::init::prelude::{Except, ExceptApi};
    // not a Lean exception: the parser's own result.
    let e = match r.1 {
        Ok(stx) => Except::ok(stx),
        Err(s) => Except::error(s),
    };
    lean_types::Prod::new(r.0, e)
}

/// `rawIdentFn includeWhitespace c s`.
pub fn raw_ident_fn(include_whitespace: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let i = state_pos(&s);
    if cx(c).at_end(i) {
        mk_eoi_error(s, List::nil())
    } else {
        ident_fn_aux(
            i,
            &LOption::none(),
            Name::anonymous(),
            include_whitespace,
            c,
            s,
        )
    }
}

/// The symbol test of `satisfySymbolFn`.
pub enum SymPred<'a> {
    Eq(&'a str),
    Eq2(&'a str, &'a str),
    Lean(&'a Closure),
}

impl SymPred<'_> {
    fn test(&self, sym: &LString) -> bool {
        match self {
            SymPred::Eq(a) => sym.as_str() == *a,
            SymPred::Eq2(a, b) => sym.as_str() == *a || sym.as_str() == *b,
            SymPred::Lean(f) => f.apply1(sym.clone().into_obj()).unbox() != Some(0),
        }
    }
}

/// `satisfySymbolFn p expected c s`.
pub fn satisfy_symbol_fn(
    p: SymPred,
    expected: &List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = state_pos(&s);
    let s = token_fn(expected, c, s);
    if has_error(&s) {
        return s;
    }
    if let SyntaxView::Atom { val, .. } = stack_back(s.stx_stack()).view()
        && p.test(val)
    {
        return s;
    }
    // this is a very hot `mkUnexpectedTokenErrors` call, so explicitly pass `iniPos`
    mk_unexpected_token_errors(s, expected.clone(), ini_pos)
}

/// `symbolFnAux sym errorMsg c s`.
pub fn symbol_fn_aux(
    sym: &LString,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    satisfy_symbol_fn(
        SymPred::Eq(sym.as_str()),
        &List::from_vec(vec![error_msg.clone()]),
        c,
        s,
    )
}

/// `symbolFn sym c s`: `symbolFnAux sym ("'" ++ sym ++ "'")`.
pub fn symbol_fn(sym: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let (_, expected) = expected_of(sym.as_str(), None);
    satisfy_symbol_fn(SymPred::Eq(sym.as_str()), &expected, c, s)
}

/// `symbolInfo sym`: compiled Lean's lambda consing `sym` onto the tokens.
pub fn symbol_info(sym: &LString) -> ParserInfo {
    ParserInfo::mk(
        imp::symbol_info_lam_0_pap(sym.clone().into_obj()).into_obj(),
        id_kinds(),
        FirstTokens::tokens(List::from_vec(vec![sym.clone()])),
    )
}

fn quoted(sym: &str) -> LString {
    LString::new(&format!("'{sym}'"))
}

/// spec 023 FR87: what `symbolFn`, `nonReservedSymbolFn` and `unicodeSymbolFn` expect at every
/// call (`"'" ++ sym ++ "'"` and its one-element list; for a unicode symbol, the one element
/// `"'" ++ sym ++ "', '" ++ asciiSym ++ "'"`):
/// compiled Lean appends the strings and conses the list anew each time, here a tenth of the
/// parser's instructions in a file (the formatting, the allocations and their release). They are
/// made once per symbol on each thread, persistent, and a call charges the heartbeats making them
/// charged (spec 001 FR5), so counts stay those of making them.
struct Expected {
    quoted: LString,
    list: List<LString>,
    heartbeats: u64,
}

/// One thread's [`Expected`]s, by the symbols' contents (a symbol's string may be freed and its
/// address reused). Never dropped: its objects are persistent, and a thread's exit must not
/// release Lean objects.
type ExpectedMemo =
    std::mem::ManuallyDrop<rustc_hash::FxHashMap<u64, Vec<(Box<str>, Option<Box<str>>, Expected)>>>;

thread_local! {
    static EXPECTED: std::cell::RefCell<ExpectedMemo> = Default::default();
}

/// The quoted symbol and the expected list of `sym` (with `ascii`, a unicode symbol's).
fn expected_of(sym: &str, ascii: Option<&str>) -> (LString, List<LString>) {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    sym.hash(&mut h);
    ascii.hash(&mut h);
    let key = h.finish();
    let hit = EXPECTED.with(|m| {
        m.borrow().get(&key).and_then(|b| {
            b.iter()
                .find(|(s, a, _)| &**s == sym && a.as_deref() == ascii)
                .map(|(_, _, e)| (e.quoted.clone(), e.list.clone(), e.heartbeats))
        })
    });
    if let Some((quoted, list, heartbeats)) = hit {
        slean_leanobj::abi::add_heartbeats(heartbeats);
        return (quoted, list);
    }
    let hb0 = slean_leanobj::abi::heartbeats();
    let q = quoted(sym);
    let list = match ascii {
        None => List::from_vec(vec![q.clone()]),
        Some(a) => List::from_vec(vec![LString::new(&format!("'{sym}', '{a}'"))]),
    };
    let heartbeats = slean_leanobj::abi::heartbeats().wrapping_sub(hb0);
    list.as_obj().mark_persistent();
    let e = Expected {
        quoted: q.clone(),
        list: list.clone(),
        heartbeats,
    };
    EXPECTED.with(|m| {
        m.borrow_mut()
            .entry(key)
            .or_default()
            .push((sym.into(), ascii.map(Into::into), e))
    });
    (q, list)
}

/// `sym.trimAscii.copy`.
pub fn trim_ascii(sym: &LString) -> LString {
    let t = sym
        .as_str()
        .trim_matches(|ch: char| ch.is_ascii_whitespace());
    if t.len() == sym.as_str().len() {
        sym.clone()
    } else {
        LString::new(t)
    }
}

/// `symbolNoAntiquot sym`.
pub fn symbol_no_antiquot(sym: &LString) -> Parser {
    let sym = trim_ascii(sym);
    mk_parser(symbol_info(&sym), imp::symbol_fn_pap(sym.into_obj()))
}

/// `nonReservedSymbolFnAux sym errorMsg c s`.
pub fn non_reserved_symbol_fn_aux(
    sym: &LString,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    non_reserved_symbol_fn_with(
        sym,
        error_msg,
        &List::from_vec(vec![error_msg.clone()]),
        c,
        s,
    )
}

/// `nonReservedSymbolFnAux sym errorMsg c s`, `[errorMsg]` given.
fn non_reserved_symbol_fn_with(
    sym: &LString,
    error_msg: &LString,
    expected: &List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = token_fn(expected, c, s);
    if has_error(&s) {
        return s;
    }
    let back = stack_back(s.stx_stack());
    match back.view() {
        SyntaxView::Atom { val, .. } if val.as_str() == sym.as_str() => return s,
        SyntaxView::Ident { info, raw_val, .. } => {
            if substring_to_str(raw_val).as_str() == sym.as_str() {
                let atom = Syntax::atom(info.clone(), sym.clone());
                return push_syntax(pop_syntax(s), atom);
            }
        }
        _ => {}
    }
    mk_unexpected_token_error(s, error_msg.as_str(), 0)
}

/// `nonReservedSymbolFn sym c s`.
pub fn non_reserved_symbol_fn(sym: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let (quoted, expected) = expected_of(sym.as_str(), None);
    non_reserved_symbol_fn_with(sym, &quoted, &expected, c, s)
}

/// `nonReservedSymbolInfo sym includeIdent`.
pub fn non_reserved_symbol_info(sym: &LString, include_ident: bool) -> ParserInfo {
    let toks = if include_ident {
        vec![sym.clone(), LString::new("ident")]
    } else {
        vec![sym.clone()]
    };
    info_ft(FirstTokens::tokens(List::from_vec(toks)))
}

/// `nonReservedSymbolNoAntiquot sym includeIdent`.
pub fn non_reserved_symbol_no_antiquot(sym: &LString, include_ident: bool) -> Parser {
    let sym = trim_ascii(sym);
    mk_parser(
        non_reserved_symbol_info(&sym, include_ident),
        imp::non_reserved_symbol_fn_pap(sym.into_obj()),
    )
}

/// `strAux sym errorMsg j c s`.
pub fn str_aux(
    sym: &LString,
    error_msg: &LString,
    mut j: usize,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let x = cx(c);
    let bytes = sym.as_str();
    loop {
        if j >= bytes.len() {
            return s;
        }
        let i = state_pos(&s);
        if x.at_end(i) {
            return mk_error(s, error_msg.as_str());
        }
        let ch = bytes[j..].chars().next().map(|ch| ch as u32).unwrap_or(65);
        if ch != x.get(i) {
            return mk_error(s, error_msg.as_str());
        }
        j += char::from_u32(ch).map(|ch| ch.len_utf8()).unwrap_or(1);
        s = set_pos(s, x.next(i));
    }
}

/// `pickNonNone stack`.
fn pick_non_none(stack: &SyntaxStack) -> Syntax {
    let n = stack_size(stack);
    for i in (0..n).rev() {
        let stx = stack_get(stack, i);
        if !slean_init::core_data::init::meta::defs::syntax_is_none(&stx) {
            return stx;
        }
    }
    Syntax::missing()
}

/// The trailing whitespace of `prev`'s tail info, if `original`.
fn tail_trailing(prev: &Syntax) -> Option<SubstringRaw> {
    let info = slean_init::core_data::init::meta::defs::syntax_get_tail_info(prev);
    match info.view() {
        SourceInfoView::Original { trailing, .. } => Some(trailing.clone()),
        _ => None,
    }
}

/// `checkTailWs prev`.
pub fn check_tail_ws(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| pos_usize(t.stop_pos()) > pos_usize(t.start_pos()))
}

/// `checkWsBeforeFn errorMsg c s`.
pub fn check_ws_before_fn(error_msg: &LString, s: ParserState) -> ParserState {
    let prev = pick_non_none(s.stx_stack());
    if check_tail_ws(&prev) {
        s
    } else {
        mk_error(s, error_msg.as_str())
    }
}

/// `checkWsBefore errorMsg`.
pub fn check_ws_before(error_msg: LString) -> Parser {
    mk_parser(
        epsilon_info(),
        imp::check_ws_before_fn_pap(error_msg.into_obj()),
    )
}

/// `checkTailLinebreak prev`.
pub fn check_tail_linebreak(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| {
        let s = t.str().as_bytes();
        let (a, b) = (
            pos_usize(t.start_pos()).min(s.len()),
            pos_usize(t.stop_pos()).min(s.len()),
        );
        a < b && s[a..b].contains(&b'\n')
    })
}

/// `checkLinebreakBeforeFn errorMsg c s`.
pub fn check_linebreak_before_fn(error_msg: &LString, s: ParserState) -> ParserState {
    let prev = stack_back(s.stx_stack());
    if check_tail_linebreak(&prev) {
        s
    } else {
        mk_error(s, error_msg.as_str())
    }
}

/// `checkLinebreakBefore errorMsg`.
pub fn check_linebreak_before(error_msg: LString) -> Parser {
    mk_parser(
        epsilon_info(),
        imp::check_linebreak_before_fn_pap(error_msg.into_obj()),
    )
}

/// `checkTailNoWs prev`.
pub fn check_tail_no_ws(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| pos_usize(t.stop_pos()) == pos_usize(t.start_pos()))
}

/// `checkNoWsBeforeFn errorMsg c s`.
pub fn check_no_ws_before_fn(error_msg: &LString, s: ParserState) -> ParserState {
    let prev = pick_non_none(s.stx_stack());
    if check_tail_no_ws(&prev) {
        s
    } else {
        mk_error(s, error_msg.as_str())
    }
}

/// `checkNoWsBefore errorMsg`.
pub fn check_no_ws_before(error_msg: LString) -> Parser {
    mk_parser(
        epsilon_info(),
        imp::check_no_ws_before_fn_pap(error_msg.into_obj()),
    )
}

/// `unicodeSymbolFnAux sym asciiSym expected c s`.
pub fn unicode_symbol_fn_aux(
    sym: &LString,
    ascii_sym: &LString,
    expected: &List<LString>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    satisfy_symbol_fn(
        SymPred::Eq2(sym.as_str(), ascii_sym.as_str()),
        expected,
        c,
        s,
    )
}

/// `unicodeSymbolFn sym asciiSym c s`: expecting `'sym', 'asciiSym'`, one element (an error then
/// reads `expected '↦', '=>'`, not `expected '=>' or '↦'`).
pub fn unicode_symbol_fn(
    sym: &LString,
    ascii_sym: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let (_, expected) = expected_of(sym.as_str(), Some(ascii_sym.as_str()));
    unicode_symbol_fn_aux(sym, ascii_sym, &expected, c, s)
}

/// `unicodeSymbolInfo sym asciiSym`: compiled Lean's lambda, `asciiSym` fixed first.
pub fn unicode_symbol_info(sym: &LString, ascii_sym: &LString) -> ParserInfo {
    ParserInfo::mk(
        imp::unicode_symbol_info_lam_0_pap(ascii_sym.clone().into_obj(), sym.clone().into_obj())
            .into_obj(),
        id_kinds(),
        FirstTokens::tokens(List::from_vec(vec![sym.clone(), ascii_sym.clone()])),
    )
}

/// `unicodeSymbolNoAntiquot sym asciiSym`.
pub fn unicode_symbol_no_antiquot(sym: &LString, ascii_sym: &LString) -> Parser {
    let (sym, ascii_sym) = (trim_ascii(sym), trim_ascii(ascii_sym));
    mk_parser(
        unicode_symbol_info(&sym, &ascii_sym),
        imp::unicode_symbol_fn_pap(sym.into_obj(), ascii_sym.into_obj()),
    )
}

/// `mkAtomicInfo k`.
pub fn mk_atomic_info(k: &str) -> ParserInfo {
    info_ft(FirstTokens::tokens(list_of(&[k])))
}

/// `expectTokenFn k desc c s`.
pub fn expect_token_fn(k: &Name, desc: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    let s = token_fn(&List::from_vec(vec![desc.clone()]), c, s);
    if !has_error(&s) && !is_of_kind(&stack_back(s.stx_stack()), k) {
        mk_unexpected_token_error(s, desc.as_str(), 0)
    } else {
        s
    }
}

/// `numLitFn c s`.
pub fn num_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(&num_lit_kind(), &LString::new("numeral"), c, s)
}

/// `hexnumFn c s`.
pub fn hexnum_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let p = state_pos(&s);
    let k = slean_init::lean_globals::init::prelude::HEXNUM_KIND
        .get()
        .clone();
    hex_number_fn(p, true, &k, c, s)
}

/// `scientificLitFn c s`.
pub fn scientific_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(
        &scientific_lit_kind(),
        &LString::new("scientific number"),
        c,
        s,
    )
}

/// `strLitFn c s`.
pub fn str_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(&str_lit_kind(), &LString::new("string literal"), c, s)
}

/// `charLitFn c s`.
pub fn char_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(&char_lit_kind(), &LString::new("character literal"), c, s)
}

/// `nameLitFn c s`.
pub fn name_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let k = slean_init::lean_globals::init::prelude::NAME_LIT_KIND
        .get()
        .clone();
    expect_token_fn(&k, &LString::new("Name literal"), c, s)
}

/// `identFn c s`.
pub fn ident_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ident = slean_init::lean_globals::init::prelude::IDENT_KIND
        .get()
        .clone();
    let desc = LString::new("identifier");
    let no_forbidden = cacheable_of(c).forbidden_tks().is_empty();
    if no_forbidden {
        return expect_token_fn(&ident, &desc, c, s);
    }
    // A forbidden token used as an identifier (e.g. a non-reserved clause keyword like
    // `invariant`) stops the enclosing term, mirroring `mkTokenAndFixPos`.
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = expect_token_fn(&ident, &desc, c, s);
    if has_error(&s) {
        return s;
    }
    let back = stack_back(s.stx_stack());
    match ident_view(&back) {
        Some((_, raw_val, _)) if forbidden_contains(c, substring_to_str(raw_val).as_str()) => {
            mk_error_at(s, "forbidden token", ini_pos, Some(ini_sz))
        }
        _ => s,
    }
}

/// `identEqFn id c s`.
pub fn ident_eq_fn(id: &Name, c: &ParserContext, s: ParserState) -> ParserState {
    let s = token_fn(&list_of(&["identifier"]), c, s);
    if has_error(&s) {
        return s;
    }
    let back = stack_back(s.stx_stack());
    match ident_view(&back) {
        Some((_, _, val)) => {
            if val != id {
                let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                    id.clone(),
                    true,
                );
                mk_unexpected_token_error(s, &format!("identifier '{}'", name.as_str()), 0)
            } else {
                s
            }
        }
        None => mk_unexpected_token_error(s, "identifier", 0),
    }
}

/// `hygieneInfoFn c s`.
pub fn hygiene_info_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ic = input_of(c);
    let finish = |p: lean_types::init::prelude::PosRaw,
                  str: SubstringRaw,
                  trailing: SubstringRaw,
                  s: ParserState| {
        // Builds an actual hygieneInfo node from empty string `str` and trailing whitespace `trailing`.
        let info = SourceInfo::original(str.clone(), p.clone(), trailing, p);
        let ident = mk_ident(info, str, Name::anonymous());
        let k = slean_init::lean_globals::init::prelude::HYGIENE_INFO_KIND
            .get()
            .clone();
        let stx = Syntax::node(SourceInfo::none(), k, lean_obj::LArray::new().push(ident));
        push_syntax(s, stx)
    };
    if state_stack_size(&s) != 0 {
        let prev = stack_back(s.stx_stack());
        let tail = slean_init::core_data::init::meta::defs::syntax_get_tail_info(&prev);
        if let SourceInfoView::Original {
            leading,
            pos: p,
            trailing,
            end_pos,
        } = tail.view()
        {
            let str = mk_empty_substring_at(ic, pos_usize(end_pos));
            // steal the trailing whitespace from the last node and use it for this node
            let new_info =
                SourceInfo::original(leading.clone(), p.clone(), str.clone(), end_pos.clone());
            let prev2 = slean_init::core_data::init::meta::defs::syntax_set_tail_info(
                prev.clone(),
                new_info,
            );
            let (end_pos, trailing) = (end_pos.clone(), trailing.clone());
            let s = push_syntax(pop_syntax(s), prev2);
            return finish(end_pos, str, trailing, s);
        }
    }
    // The stack can be empty if this is either the first token, or if we are in a fresh cache.
    // In that case we just put the hygieneInfo at the current location.
    let str = mk_empty_substring_at(ic, state_pos(&s));
    let p = s.pos().clone();
    finish(p, str.clone(), str, s)
}

// ---------------------------------------------------------------------------------------------
// Longest match

/// `ParserState.keepTop s startStackSize`.
fn keep_top(s: ParserState, start_stack_size: usize) -> ParserState {
    let node = stack_back(s.stx_stack());
    push_syntax(shrink_stack(s, start_stack_size), node)
}

/// `ParserState.keepNewError s oldStackSize`.
pub fn keep_new_error(s: ParserState, old_stack_size: usize) -> ParserState {
    keep_top(s, old_stack_size)
}

/// `ParserState.keepPrevError s oldStackSize oldStopPos oldError oldLhsPrec`.
pub fn keep_prev_error(
    s: ParserState,
    old_stack_size: usize,
    old_stop_pos: lean_types::init::prelude::PosRaw,
    old_error: LOption<Error>,
    old_lhs_prec: Nat,
) -> ParserState {
    shrink_stack(s, old_stack_size)
        .with_lhs_prec(old_lhs_prec)
        .with_pos(old_stop_pos)
        .with_error_msg(old_error)
}

/// `ParserState.mergeErrors s oldStackSize oldError`.
pub fn merge_errors(s: ParserState, old_stack_size: usize, old_error: &Error) -> ParserState {
    let Some(err) = s.error_msg().get().cloned() else {
        return s;
    };
    let new_error = if ::lean_types::lean::parser::types::lean_parser_inst_beq_error_beq::<
        crate::data::derive_rt::Rt,
    >(old_error, &err)
    {
        err
    } else {
        error_merge(old_error, &err)
    };
    set_error(shrink_stack(s, old_stack_size), new_error)
}

/// `ParserState.keepLatest s startStackSize`.
pub fn keep_latest(s: ParserState, start_stack_size: usize) -> ParserState {
    keep_top(s, start_stack_size).with_error_msg(LOption::none())
}

/// `invalidLongestMatchParser s`.
pub fn invalid_longest_match_parser(s: ParserState) -> ParserState {
    mk_error(
        s,
        "longestMatch parsers must generate exactly one Syntax node",
    )
}

/// `runLongestMatchParser left? startLhsPrec p c s`.
pub fn run_longest_match_parser(
    left: Option<&Syntax>,
    start_lhs_prec: &Nat,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let lhs = if left.is_some() {
        start_lhs_prec.clone()
    } else {
        Nat::small(MAX_PREC)
    };
    let mut s = s.with_lhs_prec(lhs);
    let start_size = state_stack_size(&s);
    if let Some(left) = left {
        s = push_syntax(s, left.clone());
    }
    s = run(p, c, s);
    // stack contains `[..., result ]`
    if state_stack_size(&s) == start_size + 1 {
        s // success or error with the expected number of nodes
    } else if has_error(&s) {
        // error with an unexpected number of nodes.
        push_syntax(shrink_stack(s, start_size), Syntax::missing())
    } else {
        // parser succeeded with incorrect number of nodes
        invalid_longest_match_parser(s)
    }
}

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `longestMatchStep left? startSize startLhsPrec startPos prevPrio prio p c s`.
#[allow(clippy::too_many_arguments)]
pub fn longest_match_step(
    left: Option<&Syntax>,
    start_size: usize,
    start_lhs_prec: &Nat,
    start_pos: usize,
    prev_prio: &Nat,
    prio: &Nat,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> (ParserState, Nat) {
    let score = |s: &ParserState, prio: &Nat| {
        (
            state_pos(s),
            if has_error(s) { 0 } else { 1 },
            nat_usize(prio),
        )
    };
    let previous_score = score(&s, prev_prio);
    let prev_error_msg = s.error_msg().clone();
    let prev_stop_pos = s.pos().clone();
    let prev_size = state_stack_size(&s);
    let prev_lhs_prec = s.lhs_prec().clone();
    let s = restore(s, prev_size, start_pos);
    let s = run_longest_match_parser(left, start_lhs_prec, p, c, s);
    match previous_score.cmp(&score(&s, prio)) {
        core::cmp::Ordering::Less => (keep_new_error(s, start_size), prio.clone()),
        core::cmp::Ordering::Greater => (
            keep_prev_error(s, prev_size, prev_stop_pos, prev_error_msg, prev_lhs_prec),
            prev_prio.clone(),
        ),
        core::cmp::Ordering::Equal => match prev_error_msg.get() {
            None => {
                // it is not clear what the precedence of a choice node should be, so we conservatively take the minimum
                let m = if nat_le(s.lhs_prec(), &prev_lhs_prec) {
                    s.lhs_prec().clone()
                } else {
                    prev_lhs_prec
                };
                (s.with_lhs_prec(m), prio.clone())
            }
            Some(old_error) => (merge_errors(s, prev_size, old_error), prio.clone()),
        },
    }
}

/// `longestMatchMkResult startSize s`.
pub fn longest_match_mk_result(start_size: usize, s: ParserState) -> ParserState {
    if state_stack_size(&s) > start_size + 1 {
        mk_node(s, choice_kind(), start_size)
    } else {
        s
    }
}

/// `longestMatchFnAux left? startSize startLhsPrec startPos prevPrio ps c s`.
#[allow(clippy::too_many_arguments)]
pub fn longest_match_fn_aux(
    left: Option<&Syntax>,
    start_size: usize,
    start_lhs_prec: &Nat,
    start_pos: usize,
    prev_prio: &Nat,
    ps: &[&lean_types::Prod<Parser, Nat>],
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let mut prev_prio = prev_prio.clone();
    for p in ps {
        let (s2, pp) = longest_match_step(
            left,
            start_size,
            start_lhs_prec,
            start_pos,
            &prev_prio,
            p.snd(),
            &pfn(p.fst()),
            c,
            s,
        );
        s = s2;
        prev_prio = pp;
    }
    longest_match_mk_result(start_size, s)
}

/// `longestMatchFn left? ps c s`.
pub fn longest_match_fn(
    left: Option<&Syntax>,
    ps: &List<lean_types::Prod<Parser, Nat>>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ps: Vec<&lean_types::Prod<Parser, Nat>> = ps.iter().collect();
    match ps.as_slice() {
        [] => mk_error(s, "longestMatch: empty list"),
        [p] => {
            let lhs = s.lhs_prec().clone();
            run_longest_match_parser(left, &lhs, &pfn(p.fst()), c, s)
        }
        [p, rest @ ..] => {
            let start_size = state_stack_size(&s);
            let start_lhs_prec = s.lhs_prec().clone();
            let start_pos = state_pos(&s);
            let s = run_longest_match_parser(left, &start_lhs_prec, &pfn(p.fst()), c, s);
            longest_match_fn_aux(
                left,
                start_size,
                &start_lhs_prec,
                start_pos,
                p.snd(),
                rest,
                c,
                s,
            )
        }
    }
}

/// `anyOfFn ps c s`.
pub fn any_of_fn(ps: &List<Parser>, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::containers::ListView;
    match ps.view() {
        ListView::Nil => mk_error(s, "anyOf: empty list"),
        ListView::Cons { head, tail } => match tail.view() {
            ListView::Nil => run(&pfn(head), c, s),
            ListView::Cons { .. } => {
                let q = imp::any_of_fn_pap(tail.clone().into_obj());
                orelse_fn(&pfn(head), &q, c, s)
            }
        },
    }
}

// ---------------------------------------------------------------------------------------------
// Positions and forbidden tokens

/// `(line, column)` of `c.fileMap.toPosition p`.
fn to_position(c: &ParserContext, p: &lean_types::init::prelude::PosRaw) -> (usize, usize) {
    use lean_types::lean::data::position::PositionApi;
    let position = crate::data::data::position::to_position(input_of(c).file_map().clone(), p);
    (nat_usize(position.line()), nat_usize(position.column()))
}

/// The checks of `checkColEqFn`, `checkColGeFn`, `checkColGtFn` and `checkLineEqFn`.
#[derive(Clone, Copy)]
enum PosCheck {
    ColEq,
    ColGe,
    ColGt,
    LineEq,
}

fn check_pos_fn(
    check: PosCheck,
    error_msg: &LString,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let Some(saved) = cacheable_of(c).saved_pos_q().get() else {
        return s;
    };
    let (sl, sc) = to_position(c, saved);
    let (l, col) = to_position(c, s.pos());
    let ok = match check {
        PosCheck::ColEq => col == sc,
        PosCheck::ColGe => col >= sc,
        PosCheck::ColGt => col > sc,
        PosCheck::LineEq => l == sl,
    };
    if ok {
        s
    } else {
        mk_error(s, error_msg.as_str())
    }
}

/// `checkColEqFn errorMsg c s`.
pub fn check_col_eq_fn(error_msg: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColEq, error_msg, c, s)
}

/// `checkColGeFn errorMsg c s`.
pub fn check_col_ge_fn(error_msg: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColGe, error_msg, c, s)
}

/// `checkColGtFn errorMsg c s`.
pub fn check_col_gt_fn(error_msg: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColGt, error_msg, c, s)
}

/// `checkLineEqFn errorMsg c s`.
pub fn check_line_eq_fn(error_msg: &LString, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::LineEq, error_msg, c, s)
}

/// `checkColEq errorMsg`.
pub fn check_col_eq(error_msg: LString) -> Parser {
    parser_of(imp::check_col_eq_fn_pap(error_msg.into_obj()))
}

/// `checkColGe errorMsg`.
pub fn check_col_ge(error_msg: LString) -> Parser {
    mk_parser(
        epsilon_info(),
        imp::check_col_ge_fn_pap(error_msg.into_obj()),
    )
}

/// `checkColGt errorMsg`.
pub fn check_col_gt(error_msg: LString) -> Parser {
    parser_of(imp::check_col_gt_fn_pap(error_msg.into_obj()))
}

/// `checkLineEq errorMsg`.
pub fn check_line_eq(error_msg: LString) -> Parser {
    parser_of(imp::check_line_eq_fn_pap(error_msg.into_obj()))
}

/// `withPosition p`: compiled Lean's lambda over `p.fn`.
pub fn with_position(p: Parser) -> Parser {
    with_fn(|f| imp::with_position_lam_1_pap(f.into_obj()), p)
}

/// `withPositionAfterLinebreak p`: compiled Lean's lambda over `p.fn`.
pub fn with_position_after_linebreak(p: Parser) -> Parser {
    with_fn(
        |f| imp::with_position_after_linebreak_lam_1_pap(f.into_obj()),
        p,
    )
}

/// `withoutPosition p`.
pub fn without_position(p: Parser) -> Parser {
    adapt_cacheable_context(imp::without_position_lam_0_pap(), p)
}

/// `withForbidden tk p`.
pub fn with_forbidden(tk: LString, p: Parser) -> Parser {
    adapt_cacheable_context(imp::with_forbidden_lam_0_pap(tk.into_obj()), p)
}

/// `withForbiddens tks p`.
pub fn with_forbiddens(tks: lean_obj::LArray<LString>, p: Parser) -> Parser {
    adapt_cacheable_context(imp::with_forbiddens_red_arg_lam_0_pap(tks.into_obj()), p)
}

/// `withoutForbidden p`.
pub fn without_forbidden(p: Parser) -> Parser {
    adapt_cacheable_context(imp::without_forbidden_lam_0_pap(), p)
}

/// `eoiFn c s`.
pub fn eoi_fn(c: &ParserContext, s: ParserState) -> ParserState {
    if cx(c).at_end(state_pos(&s)) {
        s
    } else {
        mk_error(s, "expected end of file")
    }
}

// ---------------------------------------------------------------------------------------------
// Token maps, Pratt parsing tables and categories

/// A `TokenMap α`: `Std.TreeMap Name (List α) Name.quickCmp`.
type TokenMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, List<Obj>>;

/// `map.get? k`.
fn token_map_get<'a>(map: &'a TokenMap, k: &Name) -> Option<&'a List<Obj>> {
    use slean_rt::containers::tree_map::TreeMapExt;
    map.get(slean_rt::containers::name::quick_cmp, k)
}

/// `LeadingIdentBehavior`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum LeadingIdentBehavior {
    Default = 0,
    Symbol = 1,
    Both = 2,
}

impl LeadingIdentBehavior {
    pub fn of(b: u8) -> Self {
        match b {
            0 => LeadingIdentBehavior::Default,
            1 => LeadingIdentBehavior::Symbol,
            _ => LeadingIdentBehavior::Both,
        }
    }
}

/// `indexed map c s behavior`.
pub fn indexed(
    map: &Obj,
    c: &ParserContext,
    s: ParserState,
    behavior: LeadingIdentBehavior,
) -> (ParserState, List<Obj>) {
    let map = TokenMap::from_obj(map.clone());
    let (s, stx) = peek_token(c, s);
    let ident = slean_init::lean_globals::init::prelude::IDENT_KIND
        .get()
        .clone();
    let found =
        |n: &Name| -> List<Obj> { token_map_get(&map, n).cloned().unwrap_or_else(List::nil) };
    // not a Lean exception: the parser's own result.
    match stx {
        Err(s2) => (s2, List::nil()),
        Ok(stx) => match stx.view() {
            SyntaxView::Atom { val, .. } => {
                let n = Name::str(Name::anonymous(), val.clone());
                (s, found(&n))
            }
            SyntaxView::Ident { val, .. } => match behavior {
                LeadingIdentBehavior::Default => (s, found(&ident)),
                LeadingIdentBehavior::Symbol => match token_map_get(&map, val) {
                    Some(vs) => (s, vs.clone()),
                    None => (s, found(&ident)),
                },
                LeadingIdentBehavior::Both => match token_map_get(&map, val) {
                    Some(vs) => {
                        if *val == ident {
                            (s, vs.clone()) // avoid running the same parsers twice
                        } else {
                            match token_map_get(&map, &ident) {
                                Some(vs2) => {
                                    let all: Vec<Obj> =
                                        vs.iter().chain(vs2.iter()).cloned().collect();
                                    (s, List::from_vec(all))
                                }
                                None => (s, vs.clone()),
                            }
                        }
                    }
                    None => (s, found(&ident)),
                },
            },
            SyntaxView::Node { kind: k, .. } => (s, found(k)),
            SyntaxView::Missing => (s, List::nil()),
        },
    }
}

/// `categoryParserFn catName ctx s`: the function registered in `categoryParserFnExtension`.
pub fn category_parser_fn(cat_name: &Name, c: &ParserContext, s: ParserState) -> ParserState {
    use lean_types::lean::environment::EnvExtensionApi;
    let ext = crate::lean_globals::lean::parser::basic::CATEGORY_PARSER_FN_EXTENSION.get();
    let env = c
        .to_parser_context_core()
        .to_parser_module_context()
        .env()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0));
    let f: Obj = crate::env::environment::get_state_unsafe(
        &inhabited,
        ext,
        env,
        ext.async_mode(),
        Name::anonymous(),
    );
    let f = Closure::from_obj(f);
    ParserState::from_obj(f.apply3(
        cat_name.clone().into_obj(),
        c.clone().into_obj(),
        s.into_obj(),
    ))
}

/// `categoryParser catName prec`, built as Lean's compiled code builds it:
/// `adaptCacheableContextFn ({ · with prec }) (withCacheFn catName (categoryParserFn catName))`.
pub fn category_parser(cat_name: Name, prec: Nat) -> Parser {
    let with_prec = imp::category_parser_lam_0_pap(prec.into_obj());
    let run = imp::category_parser_fn_pap(cat_name.clone().into_obj());
    let cached = imp::with_cache_fn_pap(cat_name.into_obj(), run.into_obj());
    parser_of(imp::adapt_cacheable_context_fn_pap(
        with_prec.into_obj(),
        cached.into_obj(),
    ))
}

/// `termParser prec`.
pub fn term_parser(prec: Nat) -> Parser {
    category_parser(name(&["term"]), prec)
}

// ---------------------------------------------------------------------------------------------
// Antiquotations

/// `checkNoImmediateColon`'s function.
pub fn check_no_immediate_colon_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let prev = stack_back(s.stx_stack());
    if check_tail_no_ws(&prev) {
        let (x, i) = (cx(c), state_pos(&s));
        if !x.at_end(i) && x.get(i) == b':' as u32 {
            return mk_unexpected_error(s, LString::new("unexpected ':'"), List::nil(), true);
        }
    }
    s
}

/// `setExpectedFn expected p c s`.
pub fn set_expected_fn(
    expected: &List<LString>,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = run(p, c, s);
    match s.error_msg().get() {
        Some(msg) => {
            let e = msg.clone().with_expected(expected.clone());
            set_error(s, e)
        }
        None => s,
    }
}

/// `setExpected expected p`.
pub fn set_expected(expected: List<LString>, p: Parser) -> Parser {
    with_fn(
        |f| imp::set_expected_fn_pap(expected.into_obj(), f.into_obj()),
        p,
    )
}

/// `pushNone`'s function.
pub fn push_none_fn(s: ParserState) -> ParserState {
    let none = slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::new());
    push_syntax(s, none)
}

/// The `antiquotExpr` parser.
fn antiquot_expr() -> Parser {
    crate::lean_globals::lean::parser::basic::ANTIQUOT_EXPR
        .get()
        .clone()
}

/// `checkNoWsBefore >> symbolNoAntiquot "%" >> symbolNoAntiquot "$" >> checkNoWsBefore >> antiquotExpr`.
fn token_antiquot_parser() -> Parser {
    let ws = || check_no_ws_before(LString::new("no space before"));
    andthen_chain(vec![
        ws(),
        symbol_no_antiquot(&LString::new("%")),
        symbol_no_antiquot(&LString::new("$")),
        ws(),
        antiquot_expr(),
    ])
}

/// `tokenAntiquotFn c s`.
pub fn token_antiquot_fn(c: &ParserContext, s: ParserState) -> ParserState {
    if has_error(&s) {
        return s;
    }
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(&pfn(&token_antiquot_parser()), c, s);
    if has_error(&s) {
        return restore(s, ini_sz, ini_pos);
    }
    mk_node(s, name(&["token_antiquot"]), ini_sz - 1)
}

/// `tokenWithAntiquot p`: compiled Lean's lambda over `p.fn`.
pub fn token_with_antiquot(p: Parser) -> Parser {
    with_fn(|f| imp::token_with_antiquot_lam_0_pap(f.into_obj()), p)
}

/// `symbol sym`.
pub fn symbol(sym: &LString) -> Parser {
    token_with_antiquot(symbol_no_antiquot(sym))
}

/// `nonReservedSymbol sym includeIdent`.
pub fn non_reserved_symbol(sym: &LString, include_ident: bool) -> Parser {
    token_with_antiquot(non_reserved_symbol_no_antiquot(sym, include_ident))
}

/// `unicodeSymbol sym asciiSym`.
pub fn unicode_symbol(sym: &LString, ascii_sym: &LString) -> Parser {
    token_with_antiquot(unicode_symbol_no_antiquot(sym, ascii_sym))
}

/// `name₁ ++ name₂`.
fn name_append(a: Name, b: Name) -> Name {
    slean_init::core_data::init::prelude::name_append(a, b)
}

/// `setExpected [] "$" >> manyNoAntiquot (checkNoWsBefore "" >> "$") >> checkNoWsBefore "no space
/// before spliced term"`, as its three parsers (the chain they start continues after them).
fn antiquot_prefix() -> Vec<Parser> {
    let dollar = symbol(&LString::new("$"));
    vec![
        set_expected(List::nil(), dollar.clone()),
        many_no_antiquot(&andthen(&check_no_ws_before(LString::new("")), &dollar)),
        check_no_ws_before(LString::new("no space before spliced term")),
    ]
}

/// `mkAntiquot name kind anonymous isPseudoKind`.
pub fn mk_antiquot(nm: &LString, kind: &Name, anonymous: bool, is_pseudo_kind: bool) -> Parser {
    let mut k = kind.clone();
    if is_pseudo_kind {
        k = name_append(k, name(&["pseudo"]));
    }
    let k = name_append(k, name(&["antiquot"]));
    let name_p = andthen_chain(vec![
        check_no_ws_before(LString::new(&format!("no space before ':{}'", nm.as_str()))),
        symbol(&LString::new(":")),
        non_reserved_symbol(nm, false),
    ]);
    let name_p = node(&name(&["antiquotName"]), &name_p);
    // if parsing the kind fails and `anonymous` is true, check that we're not ignoring a different
    // antiquotation kind via `noImmediateColon`
    let name_p = if anonymous {
        let cnic = crate::lean_globals::lean::parser::basic::CHECK_NO_IMMEDIATE_COLON
            .get()
            .clone();
        let push_none = crate::lean_globals::lean::parser::basic::PUSH_NONE
            .get()
            .clone();
        orelse(&name_p, &andthen(&cnic, &push_none))
    } else {
        name_p
    };
    // antiquotations are not part of the "standard" syntax, so hide "expected '$'" on error
    let mut parts = antiquot_prefix();
    parts.extend([antiquot_expr(), name_p]);
    let body = andthen_chain(parts);
    leading_node(&k, &Nat::small(MAX_PREC), &atomic(body))
}

/// `withAntiquotFn antiquotP p antiquotBehavior c s`.
pub fn with_antiquot_fn(
    antiquot_p: &Closure,
    p: &Closure,
    behavior: OrElseOnAntiquotBehavior,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    // fast check that is false in most cases
    if cx(c).get(state_pos(&s)) == b'$' as u32 {
        // `antiquotBehavior` should not be `.merge`: antiquotation choice nodes are not useful here as
        // `antiquotP` is the strictly more general antiquotation than any in `p`.
        orelse_fn_core(antiquot_p, p, behavior, c, s)
    } else {
        run(p, c, s)
    }
}

fn with_antiquot_behavior(
    antiquot_p: &Parser,
    p: &Parser,
    behavior: OrElseOnAntiquotBehavior,
) -> Parser {
    mk_parser(
        orelse_info(antiquot_p.info(), p.info()),
        imp::with_antiquot_fn_pap(
            antiquot_p.r#fn().clone(),
            p.r#fn().clone(),
            Obj::boxed(behavior as usize),
        ),
    )
}

/// `withAntiquot antiquotP p`.
pub fn with_antiquot(antiquot_p: &Parser, p: &Parser) -> Parser {
    with_antiquot_behavior(antiquot_p, p, OrElseOnAntiquotBehavior::TakeLongest)
}

/// `withAntiquotAcceptLhs antiquotP p`.
pub fn with_antiquot_accept_lhs(antiquot_p: &Parser, p: &Parser) -> Parser {
    with_antiquot_behavior(antiquot_p, p, OrElseOnAntiquotBehavior::AcceptLhs)
}

/// `withoutInfo p`.
pub fn without_info(p: &Parser) -> Parser {
    parser_of(pfn(p))
}

/// `mkAntiquotSplice kind p suffix`.
pub fn mk_antiquot_splice(kind: &Name, p: &Parser, suffix: &Parser) -> Parser {
    let k = name_append(kind.clone(), name(&["antiquot_scope"]));
    let mut parts = antiquot_prefix();
    parts.extend([
        symbol(&LString::new("[")),
        node(&null_kind(), p),
        symbol(&LString::new("]")),
        suffix.clone(),
    ]);
    let a = andthen_chain(parts);
    leading_node(&k, &Nat::small(MAX_PREC), &atomic(a))
}

/// `withAntiquotSuffixSpliceFn kind suffix c s`.
pub fn with_antiquot_suffix_splice_fn(
    kind: &Name,
    suffix: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let s = run(suffix, c, s);
    if has_error(&s) {
        return restore(s, ini_sz, ini_pos);
    }
    let n = state_stack_size(&s);
    mk_node(
        s,
        name_append(kind.clone(), name(&["antiquot_suffix_splice"])),
        n.saturating_sub(2),
    )
}

/// `withAntiquotSuffixSplice kind p suffix`: compiled Lean's lambda over `p.fn`, the kind and the
/// suffix's function.
pub fn with_antiquot_suffix_splice(kind: &Name, p: &Parser, suffix: &Parser) -> Parser {
    mk_parser(
        andthen_info(p.info(), suffix.info()),
        imp::with_antiquot_suffix_splice_lam_0_pap(
            p.r#fn().clone(),
            kind.clone().into_obj(),
            suffix.r#fn().clone(),
        ),
    )
}

/// `withAntiquotSpliceAndSuffix kind p suffix`.
pub fn with_antiquot_splice_and_suffix(kind: &Name, p: &Parser, suffix: &Parser) -> Parser {
    // prevent `p`'s info from being collected twice
    with_antiquot(
        &mk_antiquot_splice(kind, &without_info(p), suffix),
        &with_antiquot_suffix_splice(kind, p, suffix),
    )
}

/// `nodeWithAntiquot name kind p anonymous`.
pub fn node_with_antiquot(nm: &LString, kind: &Name, p: &Parser, anonymous: bool) -> Parser {
    with_antiquot(&mk_antiquot(nm, kind, anonymous, false), &node(kind, p))
}

/// `sepByElemParser p sep`.
pub fn sep_by_elem_parser(p: &Parser, sep: &LString) -> Parser {
    let suffix = symbol(&LString::new(&format!("{}*", trim_ascii(sep).as_str())));
    with_antiquot_splice_and_suffix(&name(&["sepBy"]), p, &suffix)
}

/// `sepBy p sep psep allowTrailingSep`.
pub fn sep_by(p: &Parser, sep: &LString, psep: &Parser, allow_trailing_sep: bool) -> Parser {
    sep_by_no_antiquot(&sep_by_elem_parser(p, sep), psep, allow_trailing_sep)
}

/// `sepBy1 p sep psep allowTrailingSep`.
pub fn sep_by1(p: &Parser, sep: &LString, psep: &Parser, allow_trailing_sep: bool) -> Parser {
    sep_by1_no_antiquot(&sep_by_elem_parser(p, sep), psep, allow_trailing_sep)
}

// ---------------------------------------------------------------------------------------------
// The Pratt parser

/// `mkResult s iniSz`.
fn mk_result(s: ParserState, ini_sz: usize) -> ParserState {
    if state_stack_size(&s) == ini_sz + 1 {
        s
    } else {
        mk_node(s, null_kind(), ini_sz)
    }
}

use lean_types::lean::parser::basic::{PrattParsingTables, PrattParsingTablesApi};

/// The `Parser × Nat` list of `indexed`'s result, typed.
fn as_parser_list(l: List<Obj>) -> List<lean_types::Prod<Parser, Nat>> {
    List::from_obj(l.into_obj())
}

fn append<T: Value + Clone>(a: &List<T>, b: &List<T>) -> List<T> {
    if b.iter().next().is_none() {
        return a.clone();
    }
    List::from_vec(a.iter().chain(b.iter()).cloned().collect())
}

/// Fast-path `Name.toString` for single-segment unescaped ASCII category names (`term`, `doElem`,
/// `tactic`, `command`, `level`, `stx`, ...) so speculative backtracking misses in
/// `leading_parser_aux` skip `escape_part_opt` and string allocation.
#[inline]
fn simple_category_label(kind: &Name) -> Option<LString> {
    if let lean_types::init::prelude::NameView::Str { pre, str } = kind.view()
        && matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous)
    {
        let bs = str.as_bytes();
        if !bs.is_empty()
            && bs[0].is_ascii_alphabetic()
            && bs.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Some(str.clone());
        }
    }
    None
}

/// `leadingParserAux kind tables behavior c s`.
pub fn leading_parser_aux(
    kind: &Name,
    tables: &PrattParsingTables,
    behavior: LeadingIdentBehavior,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = state_stack_size(&s);
    let (s, ps) = indexed(tables.leading_table(), c, s, behavior);
    if has_error(&s) {
        return s;
    }
    let ps = append(tables.leading_parsers(), &as_parser_list(ps));
    if ps.iter().next().is_none() {
        // if there are no applicable parsers, consume the leading token and flag it as unexpected at this position
        let k = simple_category_label(kind).unwrap_or_else(|| {
            slean_init::core_data::init::data::to_string::name::name_to_string(kind.clone(), true)
        });
        let s = token_fn(&List::from_vec(vec![k.clone()]), c, s);
        if has_error(&s) {
            return s;
        }
        return mk_unexpected_token_error(s, k.as_str(), 0);
    }
    let s = longest_match_fn(None, &ps, c, s);
    mk_result(s, ini_sz)
}

/// `leadingParser kind tables behavior antiquotParser c s`.
pub fn leading_parser(
    kind: &Name,
    tables: &PrattParsingTables,
    behavior: LeadingIdentBehavior,
    antiquot_parser: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    // Do not backtrack into the category after a category antiquotation, as that would run *all*
    // parsers of the category, and trailing parsers will later be applied anyway.
    if cx(c).get(state_pos(&s)) == b'$' as u32 {
        let aux = imp::leading_parser_aux_pap(
            kind.clone().into_obj(),
            tables.clone().into_obj(),
            Obj::boxed(behavior as usize),
        );
        orelse_fn_core(
            antiquot_parser,
            &aux,
            OrElseOnAntiquotBehavior::AcceptLhs,
            c,
            s,
        )
    } else {
        leading_parser_aux(kind, tables, behavior, c, s)
    }
}

/// `trailingLoopStep tables left ps c s`.
pub fn trailing_loop_step(
    tables: &PrattParsingTables,
    left: &Syntax,
    ps: List<lean_types::Prod<Parser, Nat>>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    longest_match_fn(Some(left), &append(&ps, tables.trailing_parsers()), c, s)
}

/// `trailingLoop tables c s`.
pub fn trailing_loop(
    tables: &PrattParsingTables,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    loop {
        let ini_sz = state_stack_size(&s);
        let ini_pos = state_pos(&s);
        let (s1, ps) = indexed(tables.trailing_table(), c, s, LeadingIdentBehavior::Default);
        if has_error(&s1) {
            // Discard token parse errors and break the trailing loop instead.
            // The error will be flagged when the next leading position is parsed, unless the token
            // is in fact valid there (e.g. EOI at command level, no-longer forbidden token)
            return restore(s1, ini_sz, ini_pos);
        }
        if ps.iter().next().is_none() && tables.trailing_parsers().iter().next().is_none() {
            return s1; // no available trailing parser
        }
        let left = stack_back(s1.stx_stack());
        let s2 = pop_syntax(s1);
        let s3 = trailing_loop_step(tables, &left, as_parser_list(ps), c, s2);
        if has_error(&s3) {
            // Discard non-consuming parse errors and break the trailing loop instead, restoring `left`.
            // This is necessary for fallback parsers like `app` that pretend to be always applicable.
            return if state_pos(&s3) == ini_pos {
                push_syntax(restore(s3, ini_sz - 1, ini_pos), left)
            } else {
                s3
            };
        }
        s = s3;
    }
}

/// `prattParser kind tables behavior antiquotParser c s`.
pub fn pratt_parser(
    kind: &Name,
    tables: &PrattParsingTables,
    behavior: LeadingIdentBehavior,
    antiquot_parser: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = leading_parser(kind, tables, behavior, antiquot_parser, c, s);
    if has_error(&s) {
        s
    } else {
        trailing_loop(tables, c, s)
    }
}

/// `fieldIdxFn c s`.
pub fn field_idx_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let x = cx(c);
    let init_stack_sz = state_stack_size(&s);
    let ini_pos = state_pos(&s);
    let curr = x.get(ini_pos);
    if is_digit(curr) && curr != b'0' as u32 {
        let s = take_while_fn(CharPred::Rust(is_digit), c, s);
        let k = slean_init::lean_globals::init::prelude::FIELD_IDX_KIND
            .get()
            .clone();
        mk_node_token(&k, ini_pos, true, c, s)
    } else {
        mk_error_at(s, "field index", ini_pos, Some(init_stack_sz))
    }
}

/// `TokenMap.insert map k v`: `v` consed onto `k`'s parsers.
pub fn token_map_insert(map: Obj, k: Name, v: Obj) -> Obj {
    use slean_rt::containers::tree_map::TreeMapExt;
    let map = TokenMap::from_obj(map);
    let vs = match token_map_get(&map, &k) {
        None => List::from_vec(vec![v]),
        Some(vs) => List::cons(v, vs.clone()),
    };
    map.insert(slean_rt::containers::name::quick_cmp, k, vs)
        .into_obj()
}

/// `dbgTraceStateFn label p c s`: runs `p` and traces its position, error and output.
pub fn dbg_trace_state_fn(
    label: &LString,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let sz = state_stack_size(&s);
    let s2 = run(p, c, s);
    let err = match s2.error_msg().get() {
        None => "none".to_string(),
        Some(e) => format!("(some {})", error_to_string(e)),
    };
    let out: Vec<String> = stack_extract(s2.stx_stack(), sz, state_stack_size(&s2))
        .iter()
        .map(|stx| {
            let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                stx.clone(),
                LOption::none(),
                false,
            );
            let st = slean_init::core_data::init::data::format::basic::pretty(
                f,
                &Nat::small(120),
                Nat::small(0),
                Nat::small(0),
            );
            st.as_str().to_string()
        })
        .collect();
    eprintln!(
        "{}\n  pos: {}\n  err: {}\n  out: #[{}]",
        label.as_str(),
        state_pos(&s2),
        err,
        out.join(", ")
    );
    s2
}
