//! Port of Lean v4.36.0's `src/Lean/Parser/Types.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on lean-obj's safe API and lean-types' views (SAFETY.md tier 3): the parser state and its
//! operations, syntax stacks, errors, first-token sets and the parser cache. It replaces the
//! unsafe port in `crate::parser::parser::types` when its batch is switched on (spec 004); its
//! declarations wait as `# pending` lines of ports.txt until then.

#![forbid(unsafe_code)]

use lean_obj::Value as _;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, PosRaw, SourceInfo, Syntax};
use lean_types::lean::parser::types::{
    ParserCacheApi, ParserCacheEntryApi, ParserCacheKeyApi, SyntaxStackApi, TokenCacheEntryApi, *,
};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::lean_text::Text;
use slean_base::number::Cut;

// ---------------------------------------------------------------------------------------------
// Positions

/// A position past the end of every input, which a state made by hand can hold: a larger one is
/// read as this.
const PAST_EVERY_END: usize = usize::MAX >> 1;

/// From here on a place may have been counted on or back from [`PAST_EVERY_END`].
const MAY_BE_CUT: usize = PAST_EVERY_END - (1 << 32);

/// A byte position, to read a text there.
#[inline]
pub fn pos_usize(p: &PosRaw) -> usize {
    pos_usize_of(p.byte_idx())
}

/// The position `n`, a place that was found in a text. One that isn't in any was cut by [`pos_usize`] and stands for another
/// number (spec 002 FR35): what a parser goes back to, or gives as a place, it keeps as the state has it.
#[inline]
pub fn pos(n: usize) -> PosRaw {
    assert!(
        n < MAY_BE_CUT,
        "a parser gives back a place past every text that it doesn't have"
    );
    PosRaw::mk(Nat::small(n))
}

/// `maxPrec`.
pub const MAX_PREC: usize = 1024;
/// `argPrec`.
pub const ARG_PREC: usize = 1023;
/// `leadPrec`.
pub const LEAD_PREC: usize = 1022;
/// `minPrec`.
pub const MIN_PREC: usize = 10;

// ---------------------------------------------------------------------------------------------
// InputContext

/// The input's text, whose tokens [`slean_base::lean_text`] finds.
#[inline]
pub fn input_text(c: &InputContext) -> Text<'_> {
    // (cut as the places are that it's compared with, [`pos_usize`])
    Text::up_to(c.input_string().as_str(), pos_usize(c.end_pos()).into())
}

/// `c.atEnd p`.
pub fn input_at_end(c: &InputContext, p: usize) -> bool {
    input_text(c).at_end(p)
}

/// `c.get p`.
#[inline]
pub fn input_get(c: &InputContext, p: usize) -> u32 {
    input_text(c).get(p).into()
}

/// `c.next p`.
#[inline]
pub fn input_next(c: &InputContext, p: usize) -> usize {
    input_text(c).next(p)
}

/// `c.prev p`.
pub fn input_prev(c: &InputContext, p: usize) -> usize {
    pos_usize_of(&slean_rt::string::utf8_prev(
        c.input_string(),
        &Nat::small(p),
    ))
}

#[inline]
fn pos_usize_of(n: &Nat) -> usize {
    n.to_small()
        .map_or(PAST_EVERY_END, |n| n.min(PAST_EVERY_END))
}

/// `c.extract b e`.
pub fn input_extract(c: &InputContext, b: &PosRaw, e: &PosRaw) -> LString {
    slean_rt::string::utf8_extract(c.input_string(), b.byte_idx(), e.byte_idx())
}

/// `p + n`: the place `n` bytes on.
#[inline]
pub fn pos_add(p: &PosRaw, n: usize) -> PosRaw {
    PosRaw::mk(p.byte_idx().add(&Nat::small(n)))
}

// ---------------------------------------------------------------------------------------------
// Error

/// `expectedToString`.
fn expected_to_string(es: &[LString]) -> String {
    match es {
        [] => String::new(),
        [e] => e.as_str().to_string(),
        [e1, e2] => format!("{} or {}", e1.as_str(), e2.as_str()),
        [e, rest @ ..] => format!("{}, {}", e.as_str(), expected_to_string(rest)),
    }
}

/// `Error.toString e`.
pub fn error_to_string(e: &Error) -> String {
    let mut parts: Vec<String> = Vec::new();
    if !e.unexpected().as_str().is_empty() {
        parts.push(e.unexpected().as_str().to_string());
    }
    let mut expected: Vec<LString> = e.expected().iter().cloned().collect();
    if !expected.is_empty() {
        // `qsort (· < ·)` then `eraseReps`: byte order, adjacent duplicates removed
        slean_base::sort::qsort(&mut expected, |a, b| a.as_bytes() < b.as_bytes());
        expected.dedup_by(|a, b| a.as_bytes() == b.as_bytes());
        parts.push(format!("expected {}", expected_to_string(&expected)));
    }
    parts.join("; ")
}

/// `Error.merge e₁ e₂`.
pub fn error_merge(e1: &Error, e2: &Error) -> Error {
    let unexpected = if e2.unexpected().as_str().is_empty() {
        e1.unexpected().clone()
    } else {
        e2.unexpected().clone()
    };
    // `e₁.expected ++ e₂.expected` (`List.appendTR`, `reverseAux e₁.reverse e₂`): `e₁`'s cells
    // copied onto `e₂`'s list, which is shared, not copied (spec 023 FR88). Compiled Lean makes as
    // many cells: `reverse` copies `e₁`, and `reverseAux` reuses those (they are its own).
    let first: Vec<&LString> = e1.expected().iter().collect();
    let mut expected = e2.expected().clone();
    for x in first.iter().rev() {
        expected = List::cons((*x).clone(), expected);
    }
    Error::mk(e2.unexpected_tk().clone(), unexpected, expected)
}

/// `{ expected := es }`.
pub fn error_expected(es: List<LString>) -> Error {
    Error::mk(Syntax::missing(), LString::new(""), es)
}

/// `{ unexpected := msg, expected := es }`.
pub fn error_unexpected(msg: LString, es: List<LString>) -> Error {
    Error::mk(Syntax::missing(), msg, es)
}

// ---------------------------------------------------------------------------------------------
// SyntaxStack

/// The accessible size of a stack (`size`).
pub fn stack_size(st: &SyntaxStack) -> usize {
    st.raw().len() - drop_of(st)
}

/// (`drop` may be any number: a stack is a structure that Lean code can make)
fn drop_of(st: &SyntaxStack) -> Cut {
    st.drop().cut()
}

/// `SyntaxStack.empty`: a persistent empty syntax stack (never freed, no reference counting).
static EMPTY_STACK: lean_obj::LeanLazy<SyntaxStack> =
    lean_obj::LeanLazy::new(|| SyntaxStack::mk(LArray::new(), Nat::small(0)));
/// The persistent empty parser cache: `withResetCacheFn`'s `{}` and the take-out placeholder of a
/// cache insert (the first insert into it copies it, as into compiled code's `{}` closed term).
static EMPTY_PARSER_CACHE: lean_obj::LeanLazy<
    lean_types::lean_std::data::hash_map::basic::HashMap<ParserCacheKey, ParserCacheEntry>,
> = lean_obj::LeanLazy::new(|| {
    use slean_rt::containers::hash_map::HashMapExt;
    HashMapExt::empty()
});

pub fn stack_empty() -> SyntaxStack {
    EMPTY_STACK.get().clone()
}

/// `stack.shrink n`: keeps the first `drop + n` elements.
pub fn stack_shrink(st: SyntaxStack, n: impl Into<Cut>) -> SyntaxStack {
    let size = st.raw().len();
    let keep = n.into() + drop_of(&st).min(size);
    if keep >= size {
        return st;
    }
    let keep = keep.min(size);
    modify_raw(st, |mut raw| {
        {
            let mut m = raw.make_mut();
            while m.len() > keep {
                m.pop();
            }
        }
        raw
    })
}

/// `stack.push a`.
pub fn stack_push(st: SyntaxStack, a: Syntax) -> SyntaxStack {
    modify_raw(st, |raw| raw.push(a))
}

/// `stack.pop`: the last accessible element removed, if any.
pub fn stack_pop(st: SyntaxStack) -> SyntaxStack {
    if stack_size(&st) == 0 {
        return st;
    }
    modify_raw(st, |mut raw| {
        raw.make_mut().pop();
        raw
    })
}

/// `stack.back`: the last accessible element; Lean's panic on an empty stack, `missing`.
pub fn stack_back(st: &SyntaxStack) -> Syntax {
    if stack_size(st) > 0
        && let Some(last) = st.raw().get(st.raw().len() - 1)
    {
        return last.clone();
    }
    inaccessible("back", 305)
}

/// `stack.get! i`.
pub fn stack_get(st: &SyntaxStack, i: usize) -> Syntax {
    if let Some(stx) = (drop_of(st) + i).of(st.raw().as_slice()) {
        return stx.clone();
    }
    inaccessible("get!", 311)
}

/// `panic! "SyntaxStack.{what}: element is inaccessible"`.
#[cold]
fn inaccessible(what: &str, line: u64) -> Syntax {
    crate::data::panic::panic_with_pos(
        Syntax::missing(),
        "Lean.Parser.Types",
        &format!("Lean.Parser.SyntaxStack.{what}"),
        line,
        4,
        &format!("SyntaxStack.{what}: element is inaccessible"),
    )
}

/// `stack.extract start stop`.
#[inline]
pub fn stack_extract(st: &SyntaxStack, start: usize, stop: usize) -> LArray<Syntax> {
    let (drop, all) = (drop_of(st), st.raw().as_slice());
    let b = (drop + start).min(all.len());
    let e = (drop + stop).min(all.len());
    LArray::from_slice(&all[b..e.max(b)])
}

// ---------------------------------------------------------------------------------------------
// ParserState

/// `s.hasError`.
#[inline]
pub fn has_error(s: &ParserState) -> bool {
    s.error_msg().get().is_some()
}

/// `s.stackSize`.
pub fn state_stack_size(s: &ParserState) -> usize {
    stack_size(s.stx_stack())
}

/// `s.pos` as a byte index, to read the text there.
#[inline]
pub fn state_pos(s: &ParserState) -> usize {
    pos_usize(s.pos())
}

/// `s.pos == p`.
#[inline]
pub fn is_at(s: &ParserState, p: &PosRaw) -> bool {
    s.pos().byte_idx() == p.byte_idx()
}

/// `ParserState`'s object fields, in its constructor's order, and `SyntaxStack.raw`'s and
/// `ParserCache`'s.
const STX_STACK_FIELD: usize = 0;
const LHS_PREC_FIELD: usize = 1;
const POS_FIELD: usize = 2;
const CACHE_FIELD: usize = 3;
const ERROR_MSG_FIELD: usize = 4;
const RAW_FIELD: usize = 0;
pub(crate) const TOKEN_CACHE_FIELD: usize = 0;
const PARSER_CACHE_FIELD: usize = 1;

/// `{ s with … }` as one constructor update: `f` sets `s`'s fields in place (`s` copied first
/// when shared), as compiled code's reset/reuse does.
fn update(s: ParserState, f: impl FnOnce(&mut lean_obj::CtorMut<'_>)) -> ParserState {
    let mut o = s.into_obj();
    f(&mut o.make_mut().expect("a ParserState"));
    ParserState::from_obj(o)
}

/// The stack taken out of a state being updated (left `box(0)` until set back), so nothing else
/// references an exclusive stack while it is updated.
fn take_stack(m: &mut lean_obj::CtorMut<'_>) -> SyntaxStack {
    SyntaxStack::from_obj(m.take(STX_STACK_FIELD))
}

/// `f` over `s`'s syntax stack, updated in place.
fn modify_stack(s: ParserState, f: impl FnOnce(SyntaxStack) -> SyntaxStack) -> ParserState {
    update(s, |m| {
        let st = take_stack(m);
        m.set(STX_STACK_FIELD, f(st).into_obj());
    })
}

/// `{ s with cache := … }`: `f` updates `s`'s cache in place (taken out of `s` likewise, so an
/// exclusive cache is not copied).
pub(crate) fn modify_cache(
    s: ParserState,
    f: impl FnOnce(&mut lean_obj::CtorMut<'_>),
) -> ParserState {
    update(s, |m| {
        let mut cache = m.take(CACHE_FIELD);
        f(&mut cache.make_mut().expect("a ParserCache"));
        m.set(CACHE_FIELD, cache);
    })
}

/// `f` over the stack's array, updated in place likewise.
fn modify_raw(st: SyntaxStack, f: impl FnOnce(LArray<Syntax>) -> LArray<Syntax>) -> SyntaxStack {
    let mut o = st.into_obj();
    {
        let mut m = o.make_mut().expect("a SyntaxStack");
        let raw = LArray::<Syntax>::from_obj(m.take(RAW_FIELD));
        m.set(RAW_FIELD, f(raw).into_obj());
    }
    SyntaxStack::from_obj(o)
}

/// `s.restore iniStackSz iniPos`.
#[inline]
pub fn restore(s: ParserState, ini_stack_sz: impl Into<Cut>, ini_pos: PosRaw) -> ParserState {
    update(s, |m| {
        let st = take_stack(m);
        m.set(STX_STACK_FIELD, stack_shrink(st, ini_stack_sz).into_obj());
        m.set(ERROR_MSG_FIELD, LOption::<Error>::none().into_obj());
        m.set(POS_FIELD, ini_pos.into_obj());
    })
}

/// `s.setPos p`, for a place in the text ([`pos`]).
#[inline]
pub fn set_pos(s: ParserState, p: usize) -> ParserState {
    s.with_pos(pos(p))
}

/// `s.setPos p` for the place `p` that a parser came to from the state's own, which stays the number that it is where the parser
/// went nowhere: a state past the text is at its end.
#[inline]
pub fn come_to(s: ParserState, p: usize) -> ParserState {
    if p == state_pos(&s) { s } else { set_pos(s, p) }
}

/// `s.pushSyntax n`.
pub fn push_syntax(s: ParserState, n: Syntax) -> ParserState {
    modify_stack(s, |st| stack_push(st, n))
}

/// `{ s.pushSyntax n with pos := stop_pos }` in a single `ParserState` update.
#[inline]
pub fn push_syntax_and_set_pos(s: ParserState, n: Syntax, stop_pos: PosRaw) -> ParserState {
    update(s, |m| {
        let st = take_stack(m);
        m.set(STX_STACK_FIELD, stack_push(st, n).into_obj());
        m.set(POS_FIELD, stop_pos.into_obj());
    })
}

/// `s.popSyntax`.
pub fn pop_syntax(s: ParserState) -> ParserState {
    modify_stack(s, stack_pop)
}

/// `s.shrinkStack iniStackSz`.
pub fn shrink_stack(s: ParserState, ini_stack_sz: usize) -> ParserState {
    modify_stack(s, |st| stack_shrink(st, ini_stack_sz))
}

/// `s.next c p`.
pub fn next(s: ParserState, c: &InputContext, p: usize) -> ParserState {
    set_pos(s, input_next(c, p))
}

/// `s.mkNode k iniStackSz`.
pub fn mk_node(s: ParserState, k: Name, ini_stack_sz: usize) -> ParserState {
    let size = state_stack_size(&s);
    if has_error(&s) && size == ini_stack_sz {
        return push_syntax(s, Syntax::missing());
    }
    let args = stack_extract(s.stx_stack(), ini_stack_sz, size);
    let node = Syntax::node(SourceInfo::none(), k, args);
    modify_stack(s, |st| stack_push(stack_shrink(st, ini_stack_sz), node))
}

/// `s.mkTrailingNode k iniStackSz`.
pub fn mk_trailing_node(s: ParserState, k: Name, ini_stack_sz: usize) -> ParserState {
    let size = state_stack_size(&s);
    // (a trailing parser called by hand can have no left-hand side below it)
    let first = ini_stack_sz.saturating_sub(1);
    let args = stack_extract(s.stx_stack(), first, size);
    let node = Syntax::node(SourceInfo::none(), k, args);
    modify_stack(s, |st| stack_push(stack_shrink(st, first), node))
}

/// `s.setError e`.
pub fn set_error(s: ParserState, e: Error) -> ParserState {
    s.with_error_msg(LOption::some(e))
}

/// `s.mkError msg`.
pub fn mk_error(s: ParserState, msg: &str) -> ParserState {
    let s = set_error(s, error_expected(List::from_vec(vec![LString::new(msg)])));
    push_syntax(s, Syntax::missing())
}

/// `s.mkUnexpectedError msg expected pushMissing`.
pub fn mk_unexpected_error(
    s: ParserState,
    msg: LString,
    expected: List<LString>,
    push_missing: bool,
) -> ParserState {
    let s = set_error(s, error_unexpected(msg, expected));
    if push_missing {
        push_syntax(s, Syntax::missing())
    } else {
        s
    }
}

/// `s.mkEOIError expected`.
pub fn mk_eoi_error(s: ParserState, expected: List<LString>) -> ParserState {
    mk_unexpected_error(s, LString::new("unexpected end of input"), expected, true)
}

/// `s.mkErrorsAt ex pos initStackSz?`.
pub fn mk_errors_at(
    s: ParserState,
    ex: List<LString>,
    p: PosRaw,
    init_stack_sz: Option<usize>,
) -> ParserState {
    let mut s = s.with_pos(p);
    if let Some(sz) = init_stack_sz {
        s = shrink_stack(s, sz);
    }
    let s = set_error(s, error_expected(ex));
    push_syntax(s, Syntax::missing())
}

/// `s.mkErrorAt msg pos initStackSz?`.
pub fn mk_error_at(
    s: ParserState,
    msg: &str,
    p: PosRaw,
    init_stack_sz: Option<usize>,
) -> ParserState {
    mk_errors_at(s, List::from_vec(vec![LString::new(msg)]), p, init_stack_sz)
}

/// `s.mkUnexpectedTokenErrors ex iniPos`: where the token is, unless the caller knows (`iniPos > 0`).
pub fn mk_unexpected_token_errors(
    s: ParserState,
    ex: List<LString>,
    ini_pos: Option<PosRaw>,
) -> ParserState {
    let tk = stack_back(s.stx_stack());
    let p = ini_pos
        .filter(|p| !p.byte_idx().is_zero())
        .unwrap_or_else(|| {
            // `tk.getPos?.get!`
            slean_init::core_data::init::prelude::syntax_pos(&tk, false)
                .cloned()
                .unwrap_or_else(|| crate::data::panic::option_get_bang_none(pos(0)))
        });
    let s = s.with_pos(p);
    let s = set_error(s, Error::mk(tk, LString::new(""), ex));
    push_syntax(pop_syntax(s), Syntax::missing())
}

/// `s.mkUnexpectedTokenError msg iniPos`.
pub fn mk_unexpected_token_error(
    s: ParserState,
    msg: &str,
    ini_pos: Option<PosRaw>,
) -> ParserState {
    mk_unexpected_token_errors(s, List::from_vec(vec![LString::new(msg)]), ini_pos)
}

/// `s.mkUnexpectedErrorAt msg pos`.
pub fn mk_unexpected_error_at(s: ParserState, msg: &str, p: PosRaw) -> ParserState {
    mk_unexpected_error(s.with_pos(p), LString::new(msg), List::nil(), true)
}

/// The recovered errors then the current one, as `(position, error)` (`allErrors`, without the
/// stacks the message does not use).
pub fn all_errors(s: &ParserState) -> Vec<(PosRaw, Error)> {
    let mut v: Vec<(PosRaw, Error)> = s
        .recovered_errors()
        .iter()
        .map(|e: &Prod<PosRaw, Prod<SyntaxStack, Error>>| (e.fst().clone(), e.snd().snd().clone()))
        .collect();
    if let Some(e) = s.error_msg().get() {
        v.push((s.pos().clone(), e.clone()));
    }
    v
}

// ---------------------------------------------------------------------------------------------
// FirstTokens

fn tokens_of(t: &FirstTokens) -> Vec<LString> {
    match t.view() {
        FirstTokensView::Tokens { a0 } | FirstTokensView::OptTokens { a0 } => {
            a0.iter().cloned().collect()
        }
        _ => Vec::new(),
    }
}

fn concat(a: &FirstTokens, b: &FirstTokens) -> List<LString> {
    let mut v = tokens_of(a);
    v.extend(tokens_of(b));
    List::from_vec(v)
}

/// `FirstTokens.seq`.
pub fn first_tokens_seq(a: &FirstTokens, b: &FirstTokens) -> FirstTokens {
    use FirstTokensView as V;
    match (a.view(), b.view()) {
        (V::Epsilon, _) => b.clone(),
        (V::OptTokens { .. }, V::OptTokens { .. }) => FirstTokens::opt_tokens(concat(a, b)),
        (V::OptTokens { .. }, V::Tokens { .. }) => FirstTokens::tokens(concat(a, b)),
        (V::OptTokens { .. }, V::Unknown) => FirstTokens::unknown(),
        _ => a.clone(),
    }
}

/// `FirstTokens.toOptional`.
pub fn first_tokens_to_optional(a: &FirstTokens) -> FirstTokens {
    match a.view() {
        FirstTokensView::Tokens { a0 } => FirstTokens::opt_tokens(a0.clone()),
        _ => a.clone(),
    }
}

/// `FirstTokens.merge`.
pub fn first_tokens_merge(a: &FirstTokens, b: &FirstTokens) -> FirstTokens {
    use FirstTokensView as V;
    match (a.view(), b.view()) {
        (V::Epsilon, _) => first_tokens_to_optional(b),
        (_, V::Epsilon) => first_tokens_to_optional(a),
        (V::Tokens { .. }, V::Tokens { .. }) => FirstTokens::tokens(concat(a, b)),
        (V::OptTokens { .. } | V::Tokens { .. }, V::OptTokens { .. } | V::Tokens { .. }) => {
            FirstTokens::opt_tokens(concat(a, b))
        }
        _ => FirstTokens::unknown(),
    }
}

/// `FirstTokens.toStr`.
pub fn first_tokens_to_str(a: &FirstTokens) -> String {
    let list = |l: &List<LString>| {
        let v: Vec<&str> = l.iter().map(|s| s.as_str()).collect();
        format!("[{}]", v.join(", "))
    };
    match a.view() {
        FirstTokensView::Epsilon => "epsilon".into(),
        FirstTokensView::Unknown => "unknown".into(),
        FirstTokensView::Tokens { a0 } => list(a0),
        FirstTokensView::OptTokens { a0 } => format!("?{}", list(a0)),
    }
}

// ---------------------------------------------------------------------------------------------
// The parser cache

// ---------------------------------------------------------------------------------------------
// Running parser functions

/// The input context of a parser context.
pub fn input_of(c: &ParserContext) -> &InputContext {
    c.to_parser_context_core().to_input_context()
}

/// The cacheable part of a parser context.
pub fn cacheable_of(c: &ParserContext) -> &CacheableParserContext {
    c.to_parser_context_core().to_cacheable_parser_context()
}

/// A `ParserFn` that a combinator calls and doesn't keep: Lean's closure, or a function in Rust, which may have Lean values of its own
/// where no closure of Lean's may (spec 003 FR13).
pub trait ParserFn {
    fn parse(&self, c: &ParserContext, s: ParserState) -> ParserState;
}

impl ParserFn for lean_obj::closure::Closure {
    fn parse(&self, c: &ParserContext, s: ParserState) -> ParserState {
        run(self, c, s)
    }
}

impl<F: Fn(&ParserContext, ParserState) -> ParserState> ParserFn for F {
    fn parse(&self, c: &ParserContext, s: ParserState) -> ParserState {
        self(c, s)
    }
}

/// `p c s` for a `ParserFn` closure.
pub fn run(p: &lean_obj::closure::Closure, c: &ParserContext, s: ParserState) -> ParserState {
    ParserState::from_obj(p.apply2(c.clone().into_obj(), s.into_obj()))
}

/// spec 023 FR91: `p c s`, `p` and `c` handed on (no reference count changes around the call).
#[inline]
pub fn run_owned(p: lean_obj::closure::Closure, c: ParserContext, s: ParserState) -> ParserState {
    ParserState::from_obj(p.into_apply2(c.into_obj(), s.into_obj()))
}

/// `{ c with toCacheableParserContext := cc }`.
pub fn with_cacheable(c: &ParserContext, cc: CacheableParserContext) -> ParserContext {
    let core = c.to_parser_context_core().clone();
    ParserContext::mk(core.with_to_cacheable_parser_context(cc))
}

/// `adaptCacheableContextFn f p c s`. `f` is released before `p` runs, as compiled Lean's
/// `lean_apply_1` consumes it: `withPosition`'s `f` captures the state (for its position), and
/// alive during `p` it would share the state, so that each push and parser-cache insert of `p`
/// copied the whole syntax stack and cache (a list of n structure instances parsed in O(n²)).
#[lean_obj::lean_export("Lean.Parser.adaptCacheableContextFn")]
pub fn adapt_cacheable_context_fn(
    f: lean_obj::closure::Closure,
    p: lean_obj::closure::Closure,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let cc = CacheableParserContext::from_obj(
        f.clone().into_apply1(cacheable_of(&c).clone().into_obj()),
    );
    drop(f);
    run_owned(p, with_cacheable(&c, cc), s)
}

/// `{ s with stxStack.drop := d }`.
fn with_drop(s: ParserState, d: Nat) -> ParserState {
    modify_stack(s, |st| st.with_drop(d))
}

/// `withStackDrop drop p c s`, `p` applied to `c` by the caller's closure.
pub fn with_stack_drop(
    drop: Nat,
    p: impl FnOnce(ParserState) -> ParserState,
    s: ParserState,
) -> ParserState {
    // (the number itself, which any program can put there, and not `drop_of`: it is put back)
    let init_drop = s.stx_stack().drop().clone();
    let s = p(with_drop(s, drop));
    with_drop(s, init_drop)
}

/// `withResetCacheFn p c s`.
pub fn with_reset_cache_fn(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    with_stack_drop(
        Nat::small(0),
        |s| {
            let mut saved = None;
            let s = modify_cache(s, |cm| {
                saved = Some(cm.take(PARSER_CACHE_FIELD));
                cm.set(
                    PARSER_CACHE_FIELD,
                    EMPTY_PARSER_CACHE.get().clone().into_obj(),
                );
            });
            let s = p(c, s);
            modify_cache(s, |cm| {
                cm.set(PARSER_CACHE_FIELD, saved.expect("the saved parser cache"))
            })
        },
        s,
    )
}

/// `adaptUncacheableContextFn f p c s`. `f` is released before `p` runs, as in
/// `adaptCacheableContextFn`.
pub fn adapt_uncacheable_context_fn(
    f: lean_obj::closure::Closure,
    p: &lean_obj::closure::Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    with_reset_cache_fn(
        move |c, s| {
            // The adapted context's environment belongs to the parser (e.g. withNamespaces' scoped
            // entries for `open … in` inside a term): its changes are no command's writes, so they
            // are not recorded (spec 031 FR95).
            let core = slean_record::unrecorded(|| {
                ParserContextCore::from_obj(
                    f.into_apply1(c.to_parser_context_core().clone().into_obj()),
                )
            });
            run(p, &ParserContext::mk(core), s)
        },
        c,
        s,
    )
}

/// `withCacheFn parserName p c s`, `p` and `c` handed on as compiled Lean hands them on.
#[lean_obj::lean_export("Lean.Parser.withCacheFn")]
pub fn with_cache_fn(
    parser_name: Name,
    p: lean_obj::closure::Closure,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    use slean_rt::containers::hash_map::HashMapExt;
    let key = ParserCacheKey::mk(cacheable_of(&c).clone(), parser_name, s.pos().clone());
    if let Some(r) = s.cache().parser_cache().get(&key) {
        let r = r.clone();
        return update(s, |m| {
            let st = take_stack(m);
            m.set(STX_STACK_FIELD, stack_push(st, r.stx().clone()).into_obj());
            m.set(LHS_PREC_FIELD, r.lhs_prec().clone().into_obj());
            m.set(POS_FIELD, r.new_pos().clone().into_obj());
            m.set(ERROR_MSG_FIELD, r.error_msg().clone().into_obj());
        });
    }
    let init_stack_sz = s.stx_stack().raw().len();
    let s = update(s, |m| {
        m.set(LHS_PREC_FIELD, Nat::small(0).into_obj());
        m.set(ERROR_MSG_FIELD, LOption::<Error>::none().into_obj());
    });
    // (Lean panics where the stack didn't grow by one and goes on: nothing uses the panic's value, so its compiled code leaves
    // the panic out)
    let s = with_stack_drop(Nat::small(init_stack_sz), |s| run_owned(p, c, s), s);
    let entry = ParserCacheEntry::mk(
        stack_back(s.stx_stack()),
        s.lhs_prec().clone(),
        s.pos().clone(),
        s.error_msg().clone(),
    );
    modify_cache(s, |cm| {
        let pc = <lean_types::lean_std::data::hash_map::basic::HashMap<
            ParserCacheKey,
            ParserCacheEntry,
        > as lean_obj::Value>::from_obj(cm.take(PARSER_CACHE_FIELD));
        cm.set(PARSER_CACHE_FIELD, pc.insert(key, entry).into_obj());
    })
}

/// `s.toErrorMsg ctx`.
pub fn to_error_msg(ctx: &InputContext, s: &ParserState) -> LString {
    let mut out = String::new();
    for (p, err) in all_errors(s) {
        if !out.is_empty() {
            out.push('\n');
        }
        let position = crate::data::data::position::to_position(ctx.file_map().clone(), &p);
        let msg = crate::data::vocab::message_format::mk_error_string_with_pos(
            ctx.file_name().clone(),
            position,
            &LString::new(&error_to_string(&err)),
            LOption::none(),
            &LOption::none(),
            LOption::none(),
        );
        out.push_str(msg.as_str());
    }
    LString::new(&out)
}

/// `initCacheForInput input`.
pub fn init_cache_for_input(input: &LString) -> ParserCache {
    let size = input.as_bytes().len();
    ParserCache::mk(
        TokenCacheEntry::mk(pos(size + 1), pos(0), Syntax::missing()),
        EMPTY_PARSER_CACHE.get().clone(),
    )
}

/// `c.substring b e`: `{ str := c.inputString, startPos := b, stopPos := min e c.endPos }`.
#[inline]
pub fn input_substring(
    c: &InputContext,
    b: &PosRaw,
    e: &PosRaw,
) -> lean_types::init::prelude::SubstringRaw {
    let stop = e.byte_idx().min(c.end_pos().byte_idx()).clone();
    lean_types::init::prelude::SubstringRaw::mk(
        c.input_string().clone(),
        b.clone(),
        PosRaw::mk(stop),
    )
}

/// `c.mkEmptySubstringAt p`: `c.substring p p`.
#[inline]
pub fn mk_empty_substring_at(
    c: &InputContext,
    p: &PosRaw,
) -> lean_types::init::prelude::SubstringRaw {
    input_substring(c, p, p)
}
