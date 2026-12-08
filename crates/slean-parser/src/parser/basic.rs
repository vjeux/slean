//! Port of Lean v4.36.0's `src/Lean/Parser/Basic.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the basic parser combinators, the token functions (whitespace and comments, identifiers,
//! numbers, strings, symbols), antiquotations, the longest-match combinator and the Pratt parser.
//! Definitions in the source's order; the C entry points compiled Lean calls follow each
//! definition (`l_Lean_Parser_<name>`, with Lean's borrowing), closures use their owned forms.

use crate::ext::*;
use crate::parser::types::*;
use lean_abi::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoView, SubstringRaw, Syntax, SyntaxView,
};
use lean_abi::lean::parser::types::*;
use lean_abi::{Array, Closure, Handle, List, Nat, Option as LOption, Str};
use slean_rt::lean::*;

pub(crate) const MODULE: &str = "Lean.Parser.Basic";

unsafe extern "C" {
    fn l_Lean_Syntax_getTailInfo(stx: O) -> O;
    fn l_Lean_Syntax_setTailInfo(stx: O, info: O) -> O;
    fn l_Lean_Syntax_isAntiquots(stx: O) -> u8;
    fn l_Lean_Syntax_isOfKind(stx: O, k: O) -> u8;
    fn l_Lean_Syntax_isNone(stx: O) -> u8;
    fn l_Lean_Syntax_getArgs(stx: O) -> O;
    fn l_Lean_Syntax_getNumArgs(stx: O) -> O;
    fn l_Lean_Syntax_getArg(stx: O, i: O) -> O;
    fn l_Lean_Syntax_mkLit(kind: O, val: O, info: O) -> O;
    fn l_Lean_Syntax_mkNameLit(val: O, info: O) -> O;
    fn l_Lean_Data_Trie_matchPrefix___redArg(s: O, t: O, i: O, end_byte: O) -> O;
    fn l_Lean_FileMap_toPosition(fmap: O, p: O) -> O;
    fn l_Lean_Syntax_formatStx(stx: O, max_depth: O, show_info: u8) -> O;
    fn l_Lean_Name_toString(n: O, escape: u8) -> O;
    fn l_Lean_mkNullNode(args: O) -> O;
    fn l_Lean_Name_append(a: O, b: O) -> O;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
        inh: O,
        ext: O,
        env: O,
        async_mode: O,
        async_decl: O,
        allow_imported: u8,
    ) -> O;
    fn l_Lean_registerEnvExtension___redArg(
        mk_initial: O,
        replay: O,
        async_mode: O,
        subscribe: O,
        force_once: u8,
        keep: u8,
    ) -> O;
    fn lean_dbg_trace(msg: O, f: O) -> O;
    static l_Lean_numLitKind: O;
    static l_Lean_strLitKind: O;
    static l_Lean_charLitKind: O;
    static l_Lean_nameLitKind: O;
    static l_Lean_scientificLitKind: O;
    static l_Lean_identKind: O;
    static l_Lean_choiceKind: O;
    static l_Lean_nullKind: O;
    static l_Lean_hexnumKind: O;
    static l_Lean_fieldIdxKind: O;
    static l_Lean_hygieneInfoKind: O;
}

/// A global `Name` constant, borrowed.
fn kref(g: *const O) -> &'static Name {
    unsafe { &*(g as *const Name) }
}

/// A borrowed global Name constant as an owned `Name`.
fn kind(g: O) -> Name {
    unsafe { borrowed(g) }
}

fn list_of(items: &[&str]) -> List<Str> {
    List::from_vec(items.iter().map(|s| Str::new(s)).collect())
}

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
    fn test(&self, c: u32) -> bool {
        match self {
            CharPred::Rust(f) => f(c),
            CharPred::Lean(f) => unsafe {
                lean_unbox(lean_apply_1((*f).clone().into_raw(), lean_box_uint32(c))) != 0
            },
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Positions in the context

/// Short forms of the input context's position functions on byte indices.
trait Ctx {
    fn at_end_u(&self, i: usize) -> bool;
    fn get_u(&self, i: usize) -> u32;
    fn next_u(&self, i: usize) -> usize;
    fn extract_u(&self, b: usize, e: usize) -> Str;
    fn substring_u(&self, b: usize, e: usize) -> SubstringRaw;
}

impl Ctx for ParserContext {
    #[inline]
    fn at_end_u(&self, i: usize) -> bool {
        i >= self.input().end_pos().val()
    }
    #[inline]
    fn get_u(&self, i: usize) -> u32 {
        unsafe { lean_string_utf8_get(self.input().input_string().as_raw(), lean_box(i)) }
    }
    #[inline]
    fn next_u(&self, i: usize) -> usize {
        unsafe {
            lean_unbox(lean_string_utf8_next(
                self.input().input_string().as_raw(),
                lean_box(i),
            ))
        }
    }
    fn extract_u(&self, b: usize, e: usize) -> Str {
        unsafe {
            Str::from_raw(lean_string_utf8_extract(
                self.input().input_string().as_raw(),
                lean_box(b),
                lean_box(e),
            ))
        }
    }
    fn substring_u(&self, b: usize, e: usize) -> SubstringRaw {
        self.input().substring(pos(b), pos(e))
    }
}

/// `c.mkEmptySubstringAt p`.
pub fn mk_empty_substring_at(c: &ParserContext, p: usize) -> SubstringRaw {
    c.substring_u(p, p)
}

trait StateU {
    fn set_pos_u(self, i: usize) -> Self;
}

impl StateU for ParserState {
    #[inline]
    fn set_pos_u(self, i: usize) -> ParserState {
        self.with_pos(pos(i))
    }
}

// ---------------------------------------------------------------------------------------------
// Parser infos and basic combinators

/// `fun x => x`, the default `collectTokens`/`collectKinds`.
unsafe extern "C" fn id_fn(x: O) -> O {
    x
}

/// `f ∘ g` applied to `x` (all owned).
/// `f ∘ g` applied: `g`, then `f`, fixed in that order (Lean's `andthenInfo._lam_0`/`_lam_1`).
unsafe extern "C" fn comp_fn(g: O, f: O, x: O) -> O {
    unsafe { lean_apply_1(f, lean_apply_1(g, x)) }
}

fn id_closure() -> Closure {
    closure(id_fn as *const (), 1, vec![])
}

/// `f ∘ g` as Lean's compiled infos build it: a closure fixing `g` first, then `f`.
fn comp(f: &Closure, g: &Closure) -> Closure {
    closure(
        comp_fn as *const (),
        3,
        vec![g.clone().into_raw(), f.clone().into_raw()],
    )
}

/// `{ collectTokens, collectKinds, firstTokens }`.
fn info(collect_tokens: Closure, collect_kinds: Closure, first_tokens: FirstTokens) -> ParserInfo {
    ParserInfo::mk(collect_tokens, collect_kinds, first_tokens)
}

/// `{ firstTokens }` with identity token and kind collectors.
fn info_ft(first_tokens: FirstTokens) -> ParserInfo {
    info(id_closure(), id_closure(), first_tokens)
}

/// `{}`: `firstTokens := unknown`.
fn info_default() -> ParserInfo {
    info_ft(FirstTokens::unknown())
}

/// `{ fn }` with the default info.
fn parser_of(f: Closure) -> Parser {
    Parser::mk(info_default(), f)
}

/// `dbgTraceStateFn label p c s`.
pub fn dbg_trace_state_fn(
    label: &Str,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let sz = s.stx_stack().size();
    let s2 = p.run(c, s);
    let err = match s2.error_msg().get() {
        None => "none".to_string(),
        Some(e) => format!("(some {})", e.to_lean_string()),
    };
    let out: Vec<String> = s2
        .stx_stack()
        .extract(sz, s2.stx_stack().size())
        .iter()
        .map(|stx| unsafe {
            let f = l_Lean_Syntax_formatStx(stx.clone().into_raw(), lean_box(0), 0);
            let st = Str::from_raw(l_Std_Format_pretty(
                f,
                lean_box(DEF_WIDTH),
                lean_box(0),
                lean_box(0),
            ));
            st.as_str().to_string()
        })
        .collect();
    let msg = format!(
        "{}\n  pos: {}\n  err: {}\n  out: #[{}]",
        label.as_str(),
        s2.pos().val(),
        err,
        out.join(", ")
    );
    unsafe {
        let r = lean_dbg_trace(
            Str::new(&msg).into_raw(),
            closure(dbg_unit as *const (), 1, vec![]).into_raw(),
        );
        lean_dec(r);
    }
    s2
}

unsafe extern "C" fn dbg_unit(_u: O) -> O {
    lean_box(0)
}

/// `Std.Format.defWidth`.
const DEF_WIDTH: usize = 120;

unsafe extern "C" {
    fn l_Std_Format_pretty(f: O, width: O, indent: O, column: O) -> O;
}

unsafe extern "C" fn dbg_trace_state_fn_c(label: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (label, p, c) = (
            Str::from_raw(label),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        dbg_trace_state_fn(&label, &p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `dbgTraceState label p`.
pub fn dbg_trace_state(label: Str, p: Parser) -> Parser {
    with_fn(
        |f| {
            parser_fn(
                dbg_trace_state_fn_c as *const (),
                vec![label.into_raw(), f.into_raw()],
            )
        },
        p,
    )
}

/// `epsilonInfo`.
pub fn epsilon_info() -> ParserInfo {
    unsafe { borrowed(l_Lean_Parser_epsilonInfo) }
}

/// `checkStackTopFn p msg c s`.
pub fn check_stack_top_fn(p: &Closure, msg: Str, s: ParserState) -> ParserState {
    let top = s.stx_stack().back();
    let ok = unsafe { lean_unbox(lean_apply_1(p.clone().into_raw(), top.into_raw())) != 0 };
    if ok {
        s
    } else {
        s.mk_unexpected_error(msg, List::nil(), true)
    }
}

unsafe extern "C" fn check_stack_top_fn_c(p: O, msg: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        let p = Closure::from_raw(p);
        check_stack_top_fn(&p, Str::from_raw(msg), ParserState::from_raw(s)).into_raw()
    }
}

/// `checkStackTop p msg`.
pub fn check_stack_top(p: Closure, msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(
            check_stack_top_fn_c as *const (),
            vec![p.into_raw(), msg.into_raw()],
        ),
    )
}

/// `andthenFn p q c s`.
#[inline]
pub fn andthen_fn(p: &Closure, q: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let s = p.run(c, s);
    if s.has_error() { s } else { q.run(c, s) }
}

unsafe extern "C" fn andthen_fn_c(p: O, q: O, c: O, s: O) -> O {
    unsafe {
        let (p, q, c) = (
            Closure::from_raw(p),
            Closure::from_raw(q),
            ParserContext::from_raw(c),
        );
        andthen_fn(&p, &q, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `andthenFn p q` as a `ParserFn`.
pub fn andthen_fn_of(p: Closure, q: Closure) -> Closure {
    parser_fn(andthen_fn_c as *const (), vec![p.into_raw(), q.into_raw()])
}

/// `andthenInfo p q`.
pub fn andthen_info(p: &ParserInfo, q: &ParserInfo) -> ParserInfo {
    info(
        comp(p.collect_tokens(), q.collect_tokens()),
        comp(p.collect_kinds(), q.collect_kinds()),
        p.first_tokens().clone().seq(q.first_tokens().clone()),
    )
}

/// `andthen p q`.
pub fn andthen(p: &Parser, q: &Parser) -> Parser {
    Parser::mk(
        andthen_info(p.info(), q.info()),
        andthen_fn_of(p.r#fn().clone(), q.r#fn().clone()),
    )
}

/// `nodeFn n p c s`.
pub fn node_fn(n: &Name, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let s = p.run(c, s);
    s.mk_node(n.clone(), ini_sz)
}

unsafe extern "C" fn node_fn_c(n: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (n, p, c) = (
            Name::from_raw(n),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        node_fn(&n, &p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `trailingNodeFn n p c s`.
pub fn trailing_node_fn(n: &Name, p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let s = p.run(c, s);
    s.mk_trailing_node(n.clone(), ini_sz)
}

unsafe extern "C" fn trailing_node_fn_c(n: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (n, p, c) = (
            Name::from_raw(n),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        trailing_node_fn(&n, &p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `nodeInfo`'s `collectKinds`: `fun s => (p.collectKinds s).insert n` (all owned).
unsafe extern "C" fn node_info_kinds(f: O, n: O, s: O) -> O {
    unsafe { syntax_node_kind_set_insert(lean_apply_1(f, s), Name::from_raw(n)) }
}

/// `nodeInfo n p`.
pub fn node_info(n: &Name, p: &ParserInfo) -> ParserInfo {
    info(
        p.collect_tokens().clone(),
        closure(
            node_info_kinds as *const (),
            3,
            vec![p.collect_kinds().clone().into_raw(), n.clone().into_raw()],
        ),
        p.first_tokens().clone(),
    )
}

/// `node n p`.
pub fn node(n: &Name, p: &Parser) -> Parser {
    Parser::mk(
        node_info(n, p.info()),
        parser_fn(
            node_fn_c as *const (),
            vec![n.clone().into_raw(), p.r#fn().clone().into_raw()],
        ),
    )
}

/// `errorFn msg c s`.
pub fn error_fn(msg: Str, s: ParserState) -> ParserState {
    s.mk_unexpected_error(msg, List::nil(), true)
}

unsafe extern "C" fn error_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        error_fn(Str::from_raw(msg), ParserState::from_raw(s)).into_raw()
    }
}

/// `error msg`.
pub fn error(msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(error_fn_c as *const (), vec![msg.into_raw()]),
    )
}

/// `errorAtSavedPosFn msg delta c s`.
pub fn error_at_saved_pos_fn(
    msg: Str,
    delta: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    match c.cacheable().saved_pos_q().get() {
        None => s,
        Some(p) => {
            let p = if delta { c.input().next(p) } else { p.clone() };
            s.mk_unexpected_error_at(msg, p)
        }
    }
}

unsafe extern "C" fn error_at_saved_pos_fn_c(msg: O, delta: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        error_at_saved_pos_fn(
            Str::from_raw(msg),
            lean_unbox(delta) != 0,
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

/// `errorAtSavedPos msg delta`.
pub fn error_at_saved_pos(msg: Str, delta: bool) -> Parser {
    parser_of(parser_fn(
        error_at_saved_pos_fn_c as *const (),
        vec![msg.into_raw(), lean_box(delta as usize)],
    ))
}

const PREC_ERROR: &str =
    "unexpected token at this precedence level; consider parenthesizing the term";

/// `checkPrecFn prec c s`.
pub fn check_prec_fn(prec: &Nat, c: &ParserContext, s: ParserState) -> ParserState {
    if c.prec().nat_le(prec) {
        s
    } else {
        s.mk_unexpected_error(Str::new(PREC_ERROR), List::nil(), true)
    }
}

unsafe extern "C" fn check_prec_fn_c(prec: O, c: O, s: O) -> O {
    unsafe {
        let (prec, c) = (Nat::from_raw(prec), ParserContext::from_raw(c));
        check_prec_fn(&prec, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `checkPrec prec`.
pub fn check_prec(prec: Nat) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(check_prec_fn_c as *const (), vec![prec.into_raw()]),
    )
}

/// `checkLhsPrecFn prec c s`.
pub fn check_lhs_prec_fn(prec: &Nat, s: ParserState) -> ParserState {
    if prec.nat_le(s.lhs_prec()) {
        s
    } else {
        s.mk_unexpected_error(Str::new(PREC_ERROR), List::nil(), true)
    }
}

unsafe extern "C" fn check_lhs_prec_fn_c(prec: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        let prec = Nat::from_raw(prec);
        check_lhs_prec_fn(&prec, ParserState::from_raw(s)).into_raw()
    }
}

/// `checkLhsPrec prec`.
pub fn check_lhs_prec(prec: Nat) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(check_lhs_prec_fn_c as *const (), vec![prec.into_raw()]),
    )
}

/// `setLhsPrecFn prec c s`.
pub fn set_lhs_prec_fn(prec: Nat, s: ParserState) -> ParserState {
    if s.has_error() {
        s
    } else {
        s.with_lhs_prec(prec)
    }
}

unsafe extern "C" fn set_lhs_prec_fn_c(prec: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        set_lhs_prec_fn(Nat::from_raw(prec), ParserState::from_raw(s)).into_raw()
    }
}

/// `setLhsPrec prec`.
pub fn set_lhs_prec(prec: Nat) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(set_lhs_prec_fn_c as *const (), vec![prec.into_raw()]),
    )
}

/// `addQuotDepth i`'s context update: `{ c with quotDepth := c.quotDepth + i |>.toNat }`.
unsafe extern "C" fn add_quot_depth_fn(delta: O, cc: O) -> O {
    unsafe {
        let cc = CacheableParserContext::from_raw(cc);
        // `delta` is the `Int` `i` (boxed: `i ∈ {-1, 1}`), as Lean's `addQuotDepth._lam_0` fixes it
        let d = lean_scalar_to_int64(delta) as isize;
        let q = cc.quot_depth().val() as isize + d;
        cc.with_quot_depth(nat(q.max(0) as usize)).into_raw()
    }
}

/// `addQuotDepth i p`.
fn add_quot_depth(i: isize, p: Parser) -> Parser {
    adapt_cacheable_context(
        closure(
            add_quot_depth_fn as *const (),
            2,
            vec![lean_box(i as usize)], // the small `Int` i, boxed as lean_int64_to_int does
        ),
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

unsafe extern "C" fn suppress_inside_quot_ctx(cc: O) -> O {
    unsafe {
        let cc = CacheableParserContext::from_raw(cc);
        if cc.quot_depth().val() == 0 {
            cc.with_suppress_inside_quot(true).into_raw()
        } else {
            cc.into_raw()
        }
    }
}

/// `suppressInsideQuot p`.
pub fn suppress_inside_quot(p: Parser) -> Parser {
    adapt_cacheable_context(closure(suppress_inside_quot_ctx as *const (), 1, vec![]), p)
}

/// `leadingNode n prec p`: `checkPrec prec >> node n p >> setLhsPrec prec`.
pub fn leading_node(n: &Name, prec: &Nat, p: &Parser) -> Parser {
    andthen_chain(vec![
        check_prec(prec.clone()),
        node(n, p),
        set_lhs_prec(prec.clone()),
    ])
}

/// `p₁ >> p₂ >> … >> pₙ`: `>>` associates to the right, as Lean's `infixr`.
fn andthen_chain(mut ps: Vec<Parser>) -> Parser {
    let mut acc = ps.pop().expect("a nonempty chain");
    while let Some(p) = ps.pop() {
        acc = andthen(&p, &acc);
    }
    acc
}

/// `trailingNodeAux n p`.
pub fn trailing_node_aux(n: &Name, p: &Parser) -> Parser {
    Parser::mk(
        node_info(n, p.info()),
        parser_fn(
            trailing_node_fn_c as *const (),
            vec![n.clone().into_raw(), p.r#fn().clone().into_raw()],
        ),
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
    ini_pos: &PosRaw,
    merge_errors: bool,
) -> ParserState {
    let e2 = match s.error_msg().get() {
        Some(e2) if s.pos().nat_eq(ini_pos) => e2.clone(),
        _ => return s,
    };
    let e = if merge_errors { error1.merge(&e2) } else { e2 };
    s.with_error_msg(LOption::some(e))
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
    fn of(b: u8) -> Self {
        match b {
            0 => OrElseOnAntiquotBehavior::AcceptLhs,
            1 => OrElseOnAntiquotBehavior::TakeLongest,
            _ => OrElseOnAntiquotBehavior::Merge,
        }
    }
}

fn is_antiquots(stx: &Syntax) -> bool {
    unsafe { l_Lean_Syntax_isAntiquots(stx.clone().into_raw()) != 0 }
}

fn is_of_kind(stx: &Syntax, k: O) -> bool {
    unsafe { l_Lean_Syntax_isOfKind(stx.clone().into_raw(), k) != 0 }
}

/// `orelseFnCore p q antiquotBehavior c s`.
pub fn orelse_fn_core(
    p: &Closure,
    q: &Closure,
    behavior: OrElseOnAntiquotBehavior,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = p.run(c, s);
    if let Some(error_msg) = s.error_msg().get() {
        if s.pos().nat_eq(&ini_pos) {
            let error_msg = error_msg.clone();
            let s = q.run(c, s.restore(ini_sz, ini_pos.clone()));
            return merge_or_else_errors(s, &error_msg, &ini_pos, true);
        }
        return s;
    }
    let p_back = s.stx_stack().back();
    if behavior == OrElseOnAntiquotBehavior::AcceptLhs
        || s.stack_size() != ini_sz + 1
        || !is_antiquots(&p_back)
    {
        return s;
    }
    let p_pos = s.pos().clone();
    let s = s.restore(ini_sz, ini_pos);
    let s = q.run(c, s);
    if s.has_error() {
        return s.restore(ini_sz, p_pos).push_syntax(p_back);
    }
    // If `q` made more progress than `p`, we prefer its result.
    if !s.pos().nat_le(&p_pos) {
        return s;
    }
    if !p_pos.nat_le(s.pos())
        || behavior != OrElseOnAntiquotBehavior::Merge
        || s.stack_size() != ini_sz + 1
        || !is_antiquots(&s.stx_stack().back())
    {
        return s.restore(ini_sz, p_pos).push_syntax(p_back);
    }
    // Pop off result of `q`, push result(s) of `p` and `q` in that order, turn them into a choice node
    let q_back = s.stx_stack().back();
    let mut s = s.pop_syntax();
    let push_antiquots = |stx: Syntax, s: ParserState| -> ParserState {
        if is_of_kind(&stx, unsafe { l_Lean_choiceKind }) {
            // Flatten existing choice node
            let args = unsafe { Array::<Syntax>::from_raw(l_Lean_Syntax_getArgs(stx.as_raw())) };
            s.map_stack(|st| st.append(&args))
        } else {
            s.push_syntax(stx)
        }
    };
    s = push_antiquots(p_back, s);
    s = push_antiquots(q_back, s);
    s.mk_node(kind(unsafe { l_Lean_choiceKind }), ini_sz)
}

unsafe extern "C" fn orelse_fn_core_c(p: O, q: O, behavior: O, c: O, s: O) -> O {
    unsafe {
        let (p, q, c) = (
            Closure::from_raw(p),
            Closure::from_raw(q),
            ParserContext::from_raw(c),
        );
        orelse_fn_core(
            &p,
            &q,
            OrElseOnAntiquotBehavior::of(lean_unbox(behavior) as u8),
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

/// `orelseFn p q c s`.
pub fn orelse_fn(p: &Closure, q: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    orelse_fn_core(p, q, OrElseOnAntiquotBehavior::Merge, c, s)
}

unsafe extern "C" fn orelse_fn_c(p: O, q: O, c: O, s: O) -> O {
    unsafe {
        let (p, q, c) = (
            Closure::from_raw(p),
            Closure::from_raw(q),
            ParserContext::from_raw(c),
        );
        orelse_fn(&p, &q, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `orelseInfo p q`.
pub fn orelse_info(p: &ParserInfo, q: &ParserInfo) -> ParserInfo {
    info(
        comp(p.collect_tokens(), q.collect_tokens()),
        comp(p.collect_kinds(), q.collect_kinds()),
        p.first_tokens().clone().merge(q.first_tokens().clone()),
    )
}

/// `orelse p q`.
pub fn orelse(p: &Parser, q: &Parser) -> Parser {
    Parser::mk(
        orelse_info(p.info(), q.info()),
        parser_fn(
            orelse_fn_c as *const (),
            vec![p.r#fn().clone().into_raw(), q.r#fn().clone().into_raw()],
        ),
    )
}

/// `noFirstTokenInfo info`.
pub fn no_first_token_info(i: &ParserInfo) -> ParserInfo {
    info(
        i.collect_tokens().clone(),
        i.collect_kinds().clone(),
        FirstTokens::unknown(),
    )
}

/// `atomicFn p c s`.
pub fn atomic_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_pos = s.pos().clone();
    let s = p.run(c, s);
    if s.has_error() {
        s.with_pos(ini_pos)
    } else {
        s
    }
}

unsafe extern "C" fn atomic_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        atomic_fn(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `atomic p`.
pub fn atomic(p: Parser) -> Parser {
    with_fn(
        |f| parser_fn(atomic_fn_c as *const (), vec![f.into_raw()]),
        p,
    )
}

/// `RecoveryContext.mk initialPos initialSize`.
fn recovery_context(initial_pos: PosRaw, initial_size: usize) -> O {
    unsafe {
        let o = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(o, 0, initial_pos.into_raw());
        lean_ctor_set(o, 1, lean_box(initial_size));
        o
    }
}

/// `recoverFn p recover c s`.
pub fn recover_fn(
    p: &Closure,
    recover: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let ini_sz = s.stx_stack().size();
    let s = p.run(c, s);
    let Some(msg) = s.error_msg().get().cloned() else {
        return s;
    };
    let rc = recovery_context(ini_pos, ini_sz);
    let r: Closure = unsafe { Closure::from_raw(lean_apply_1(recover.clone().into_raw(), rc)) };
    let s2 = r.run(c, s.clone().with_error_msg(LOption::none()));
    if s2.has_error() {
        return s;
    }
    let entry = lean_abi::Prod::new(
        s2.pos().clone(),
        lean_abi::Prod::new(s2.stx_stack().clone(), msg),
    );
    let errs = s.recovered_errors().clone().push(entry);
    s.with_pos(s2.pos().clone())
        .with_error_msg(LOption::none())
        .with_stx_stack(s2.stx_stack().clone())
        .with_recovered_errors(errs)
}

unsafe extern "C" fn recover_fn_c(p: O, recover: O, c: O, s: O) -> O {
    unsafe {
        let (p, r, c) = (
            Closure::from_raw(p),
            Closure::from_raw(recover),
            ParserContext::from_raw(c),
        );
        recover_fn(&p, &r, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `recover'`'s handler wrapper `fun s => (handler s).fn` as Lean's `recover'._lam_0` (arity 4:
/// `handler`, the recovery context, then the parser context and state; owned).
unsafe extern "C" fn recover_handler_fn(handler: O, rc: O, c: O, s: O) -> O {
    unsafe {
        let p = Parser::from_raw(lean_apply_1(handler, rc));
        lean_apply_2(p.r#fn().clone().into_raw(), c, s)
    }
}

/// `recover' parser handler`.
pub fn recover_prime(parser: &Parser, handler: Closure) -> Parser {
    let h = closure(recover_handler_fn as *const (), 4, vec![handler.into_raw()]);
    Parser::mk(
        parser.info().clone(),
        parser_fn(
            recover_fn_c as *const (),
            vec![parser.r#fn().clone().into_raw(), h.into_raw()],
        ),
    )
}

unsafe extern "C" fn const_fn(x: O, _y: O) -> O {
    unsafe {
        lean_dec(_y);
        x
    }
}

/// `recover parser handler`: `recover' parser fun _ => handler`.
pub fn recover(parser: &Parser, handler: Parser) -> Parser {
    recover_prime(
        parser,
        closure(const_fn as *const (), 2, vec![handler.into_raw()]),
    )
}

/// `optionalFn p c s`.
pub fn optional_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = p.run(c, s);
    let s = if s.has_error() && s.pos().nat_eq(&ini_pos) {
        s.restore(ini_sz, ini_pos)
    } else {
        s
    };
    s.mk_node(kind(unsafe { l_Lean_nullKind }), ini_sz)
}

unsafe extern "C" fn optional_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        optional_fn(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `optionalInfo p`.
pub fn optional_info(p: &ParserInfo) -> ParserInfo {
    info(
        p.collect_tokens().clone(),
        p.collect_kinds().clone(),
        p.first_tokens().clone().to_optional(),
    )
}

/// `optionalNoAntiquot p`.
pub fn optional_no_antiquot(p: &Parser) -> Parser {
    Parser::mk(
        optional_info(p.info()),
        parser_fn(
            optional_fn_c as *const (),
            vec![p.r#fn().clone().into_raw()],
        ),
    )
}

/// `lookaheadFn p c s`.
pub fn lookahead_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = p.run(c, s);
    if s.has_error() {
        s
    } else {
        s.restore(ini_sz, ini_pos)
    }
}

unsafe extern "C" fn lookahead_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        lookahead_fn(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `lookahead p`.
pub fn lookahead(p: Parser) -> Parser {
    with_fn(
        |f| parser_fn(lookahead_fn_c as *const (), vec![f.into_raw()]),
        p,
    )
}

/// `notFollowedByFn p msg c s`.
pub fn not_followed_by_fn(
    p: &Closure,
    msg: &Str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = p.run(c, s);
    if s.has_error() {
        s.restore(ini_sz, ini_pos)
    } else {
        let s = s.restore(ini_sz, ini_pos);
        s.mk_unexpected_error(
            Str::new(&format!("unexpected {}", msg.as_str())),
            List::nil(),
            true,
        )
    }
}

unsafe extern "C" fn not_followed_by_fn_c(p: O, msg: O, c: O, s: O) -> O {
    unsafe {
        let (p, msg, c) = (
            Closure::from_raw(p),
            Str::from_raw(msg),
            ParserContext::from_raw(c),
        );
        not_followed_by_fn(&p, &msg, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `notFollowedBy p msg`.
pub fn not_followed_by(p: &Parser, msg: Str) -> Parser {
    parser_of(parser_fn(
        not_followed_by_fn_c as *const (),
        vec![p.r#fn().clone().into_raw(), msg.into_raw()],
    ))
}

/// `manyAux p c s`.
pub fn many_aux(p: &Closure, c: &ParserContext, mut s: ParserState) -> ParserState {
    loop {
        let ini_sz = s.stack_size();
        let ini_pos = s.pos().clone();
        s = p.run(c, s);
        if s.has_error() {
            return if ini_pos.nat_eq(s.pos()) {
                s.restore(ini_sz, ini_pos)
            } else {
                s
            };
        }
        if ini_pos.nat_eq(s.pos()) {
            return s.mk_unexpected_error(
                Str::new(
                    "invalid 'many' parser combinator application, parser did not consume anything",
                ),
                List::nil(),
                true,
            );
        }
        if s.stack_size() > ini_sz + 1 {
            s = s.mk_node(kind(unsafe { l_Lean_nullKind }), ini_sz);
        }
    }
}

unsafe extern "C" fn many_aux_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        many_aux(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `manyFn p c s`.
pub fn many_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let s = many_aux(p, c, s);
    s.mk_node(kind(unsafe { l_Lean_nullKind }), ini_sz)
}

unsafe extern "C" fn many_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        many_fn(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `manyNoAntiquot p`.
pub fn many_no_antiquot(p: &Parser) -> Parser {
    Parser::mk(
        no_first_token_info(p.info()),
        parser_fn(many_fn_c as *const (), vec![p.r#fn().clone().into_raw()]),
    )
}

/// `many1Fn p c s`.
pub fn many1_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let ini_sz = s.stack_size();
    let s = p.run(c, s);
    let s = if s.has_error() { s } else { many_aux(p, c, s) };
    s.mk_node(kind(unsafe { l_Lean_nullKind }), ini_sz)
}

unsafe extern "C" fn many1_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        many1_fn(&p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `many1NoAntiquot p`.
pub fn many1_no_antiquot(p: Parser) -> Parser {
    with_fn(
        |f| parser_fn(many1_fn_c as *const (), vec![f.into_raw()]),
        p,
    )
}

/// `sepByFnAux p sep allowTrailingSep iniSz pOpt c s`.
fn sep_by_fn_aux(
    p: &Closure,
    sep: &Closure,
    allow_trailing_sep: bool,
    ini_sz: usize,
    mut p_opt: bool,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let null = || kind(unsafe { l_Lean_nullKind });
    loop {
        let sz = s.stack_size();
        let p0 = s.pos().clone();
        s = p.run(c, s);
        if s.has_error() {
            if !s.pos().nat_le(&p0) {
                return s.mk_node(null(), ini_sz);
            } else if p_opt {
                s = s.restore(sz, p0);
                return s.mk_node(null(), ini_sz);
            } else {
                // append `Syntax.missing` to make clear that List is incomplete
                s = s.push_syntax(Syntax::missing());
                return s.mk_node(null(), ini_sz);
            }
        }
        if s.stack_size() > sz + 1 {
            s = s.mk_node(null(), sz);
        }
        let sz = s.stack_size();
        let p1 = s.pos().clone();
        s = sep.run(c, s);
        if s.has_error() {
            s = s.restore(sz, p1);
            return s.mk_node(null(), ini_sz);
        }
        if s.stack_size() > sz + 1 {
            s = s.mk_node(null(), sz);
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
    let ini_sz = s.stack_size();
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
    let ini_sz = s.stack_size();
    sep_by_fn_aux(p, sep, allow_trailing_sep, ini_sz, false, c, s)
}

unsafe extern "C" fn sep_by_fn_c(allow: O, p: O, sep: O, c: O, s: O) -> O {
    unsafe {
        let (p, sep, c) = (
            Closure::from_raw(p),
            Closure::from_raw(sep),
            ParserContext::from_raw(c),
        );
        sep_by_fn(
            lean_unbox(allow) != 0,
            &p,
            &sep,
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

unsafe extern "C" fn sep_by1_fn_c(allow: O, p: O, sep: O, c: O, s: O) -> O {
    unsafe {
        let (p, sep, c) = (
            Closure::from_raw(p),
            Closure::from_raw(sep),
            ParserContext::from_raw(c),
        );
        sep_by1_fn(
            lean_unbox(allow) != 0,
            &p,
            &sep,
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

/// `sepByInfo p sep`.
pub fn sep_by_info(p: &ParserInfo, sep: &ParserInfo) -> ParserInfo {
    info(
        comp(p.collect_tokens(), sep.collect_tokens()),
        comp(p.collect_kinds(), sep.collect_kinds()),
        FirstTokens::unknown(),
    )
}

/// `sepBy1Info p sep`.
pub fn sep_by1_info(p: &ParserInfo, sep: &ParserInfo) -> ParserInfo {
    info(
        comp(p.collect_tokens(), sep.collect_tokens()),
        comp(p.collect_kinds(), sep.collect_kinds()),
        p.first_tokens().clone(),
    )
}

/// `sepByNoAntiquot p sep allowTrailingSep`.
pub fn sep_by_no_antiquot(p: &Parser, sep: &Parser, allow_trailing_sep: bool) -> Parser {
    Parser::mk(
        sep_by_info(p.info(), sep.info()),
        parser_fn(
            sep_by_fn_c as *const (),
            vec![
                lean_box(allow_trailing_sep as usize),
                p.r#fn().clone().into_raw(),
                sep.r#fn().clone().into_raw(),
            ],
        ),
    )
}

/// `sepBy1NoAntiquot p sep allowTrailingSep`.
pub fn sep_by1_no_antiquot(p: &Parser, sep: &Parser, allow_trailing_sep: bool) -> Parser {
    Parser::mk(
        sep_by1_info(p.info(), sep.info()),
        parser_fn(
            sep_by1_fn_c as *const (),
            vec![
                lean_box(allow_trailing_sep as usize),
                p.r#fn().clone().into_raw(),
                sep.r#fn().clone().into_raw(),
            ],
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
    let s = p.run(c, s);
    if s.has_error() {
        return s;
    }
    let stx = s.stx_stack().back();
    let r = unsafe { Syntax::from_raw(lean_apply_1(f.clone().into_raw(), stx.into_raw())) };
    s.pop_syntax().push_syntax(r)
}

unsafe extern "C" fn with_result_of_fn_c(p: O, f: O, c: O, s: O) -> O {
    unsafe {
        let (p, f, c) = (
            Closure::from_raw(p),
            Closure::from_raw(f),
            ParserContext::from_raw(c),
        );
        with_result_of_fn(&p, &f, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withResultOfInfo p`.
pub fn with_result_of_info(p: &ParserInfo) -> ParserInfo {
    info(
        p.collect_tokens().clone(),
        p.collect_kinds().clone(),
        FirstTokens::unknown(),
    )
}

/// `withResultOf p f`.
pub fn with_result_of(p: &Parser, f: Closure) -> Parser {
    Parser::mk(
        with_result_of_info(p.info()),
        parser_fn(
            with_result_of_fn_c as *const (),
            vec![p.r#fn().clone().into_raw(), f.into_raw()],
        ),
    )
}

/// `many1Unbox`'s result function: `fun stx => if stx.getNumArgs == 1 then stx.getArg 0 else stx`.
unsafe extern "C" fn many1_unbox_fn(stx: O) -> O {
    unsafe {
        let n = l_Lean_Syntax_getNumArgs(stx);
        if lean_is_scalar(n) && lean_unbox(n) == 1 {
            let r = l_Lean_Syntax_getArg(stx, lean_box(0));
            lean_dec(stx);
            r
        } else {
            lean_dec(n);
            stx
        }
    }
}

/// `many1Unbox p`.
pub fn many1_unbox(p: Parser) -> Parser {
    with_result_of(
        &many1_no_antiquot(p),
        closure(many1_unbox_fn as *const (), 1, vec![]),
    )
}

// ---------------------------------------------------------------------------------------------
// Character-level parsers

/// `satisfyFn p errorMsg c s`.
pub fn satisfy_fn(p: CharPred, error_msg: &Str, c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    if c.at_end_u(i) {
        s.mk_eoi_error(List::nil())
    } else if p.test(c.get_u(i)) {
        s.set_pos_u(c.next_u(i))
    } else {
        s.mk_unexpected_error(error_msg.clone(), List::nil(), true)
    }
}

unsafe extern "C" fn satisfy_fn_c(p: O, msg: O, c: O, s: O) -> O {
    unsafe {
        let (p, msg, c) = (
            Closure::from_raw(p),
            Str::from_raw(msg),
            ParserContext::from_raw(c),
        );
        satisfy_fn(CharPred::Lean(&p), &msg, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `takeUntilFn p c s`.
pub fn take_until_fn(p: CharPred, c: &ParserContext, s: ParserState) -> ParserState {
    let mut i = s.pos_val();
    let start = i;
    while !c.at_end_u(i) && !p.test(c.get_u(i)) {
        i = c.next_u(i);
    }
    if i == start { s } else { s.set_pos_u(i) }
}

/// `takeWhileFn p c s`.
pub fn take_while_fn(p: CharPred, c: &ParserContext, s: ParserState) -> ParserState {
    let mut i = s.pos_val();
    let start = i;
    while !c.at_end_u(i) && p.test(c.get_u(i)) {
        i = c.next_u(i);
    }
    if i == start { s } else { s.set_pos_u(i) }
}

/// `takeWhile1Fn p errorMsg c s`.
pub fn take_while1_fn(
    p: CharPred,
    error_msg: &Str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = satisfy_fn(p, error_msg, c, s);
    if s.has_error() {
        s
    } else {
        take_while_fn(p, c, s)
    }
}

unsafe extern "C" fn take_while1_fn_c(p: O, msg: O, c: O, s: O) -> O {
    unsafe {
        let (p, msg, c) = (
            Closure::from_raw(p),
            Str::from_raw(msg),
            ParserContext::from_raw(c),
        );
        take_while1_fn(CharPred::Lean(&p), &msg, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `finishCommentBlock pushMissingOnError nesting c s`.
pub fn finish_comment_block(
    push_missing_on_error: bool,
    mut nesting: usize,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let eoi = |s: ParserState| {
        s.mk_unexpected_error(
            Str::new("unterminated comment"),
            List::nil(),
            push_missing_on_error,
        )
    };
    let mut p = s.pos_val();
    loop {
        if c.at_end_u(p) {
            return eoi(s.set_pos_u(p));
        }
        let curr = c.get_u(p);
        let i = c.next_u(p);
        if curr == b'-' as u32 {
            if c.at_end_u(i) {
                return eoi(s.set_pos_u(p));
            }
            if c.get_u(i) == b'/' as u32 {
                // "-/" end of comment
                if nesting == 1 {
                    return s.set_pos_u(c.next_u(i));
                }
                nesting -= 1;
                p = c.next_u(i);
            } else {
                p = i;
            }
        } else if curr == b'/' as u32 {
            if c.at_end_u(i) {
                return eoi(s.set_pos_u(p));
            }
            if c.get_u(i) == b'-' as u32 {
                nesting += 1;
                p = c.next_u(i);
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
    let mut i = s.pos_val();
    let start = i;
    let mut s = s;
    loop {
        if c.at_end_u(i) {
            break;
        }
        let curr = c.get_u(i);
        if curr == b'\t' as u32 {
            return s.set_pos_u(i).mk_unexpected_error(
                Str::new("tabs are not allowed; please configure your editor to expand them"),
                List::nil(),
                false,
            );
        } else if curr == b'\r' as u32 {
            return s.set_pos_u(i).mk_unexpected_error(
                Str::new("isolated carriage returns are not allowed"),
                List::nil(),
                false,
            );
        } else if is_whitespace(curr) {
            i = c.next_u(i);
        } else if curr == b'-' as u32 {
            let j = c.next_u(i);
            if c.get_u(j) == b'-' as u32 {
                // `--` line comment: up to the newline, then more whitespace
                let mut k = c.next_u(j);
                while !c.at_end_u(k) && c.get_u(k) != b'\n' as u32 {
                    k = c.next_u(k);
                }
                i = k;
            } else {
                break;
            }
        } else if curr == b'/' as u32 {
            let j = c.next_u(i);
            if c.get_u(j) == b'-' as u32 {
                let k = c.next_u(j);
                let curr = c.get_u(k);
                if curr == b'-' as u32 || curr == b'!' as u32 {
                    break; // "/--" and "/-!" doc comment are actual tokens
                }
                s = finish_comment_block(false, 1, c, s.set_pos_u(c.next_u(k)));
                if s.has_error() {
                    return s;
                }
                i = s.pos_val();
            } else {
                break;
            }
        } else {
            break;
        }
    }
    if i == start { s } else { s.set_pos_u(i) }
}

/// The `whitespace` parser function as a closure.
unsafe extern "C" fn whitespace_c(c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        whitespace(&c, ParserState::from_raw(s)).into_raw()
    }
}

/// `rawAux startPos trailingWs c s`.
fn raw_aux(start_pos: usize, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let stop_pos = s.pos_val();
    let leading = mk_empty_substring_at(c, start_pos);
    let val = c.extract_u(start_pos, stop_pos);
    let end = start_pos + unsafe { lean_string_size(val.as_raw()) - 1 };
    if trailing_ws {
        let s = whitespace(c, s);
        let trailing = c.substring_u(stop_pos, s.pos_val());
        let atom = Syntax::atom(
            SourceInfo::original(leading, pos(start_pos), trailing, pos(end)),
            val,
        );
        s.push_syntax(atom)
    } else {
        let trailing = mk_empty_substring_at(c, stop_pos);
        let atom = Syntax::atom(
            SourceInfo::original(leading, pos(start_pos), trailing, pos(end)),
            val,
        );
        s.push_syntax(atom)
    }
}

/// `rawFn p trailingWs c s`.
pub fn raw_fn(p: &Closure, trailing_ws: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let start_pos = s.pos_val();
    let s = p.run(c, s);
    if s.has_error() {
        s
    } else {
        raw_aux(start_pos, trailing_ws, c, s)
    }
}

unsafe extern "C" fn raw_fn_c(p: O, trailing_ws: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        raw_fn(
            &p,
            lean_unbox(trailing_ws) != 0,
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

/// `chFn c trailingWs`'s character test `fun d => c == d`.
unsafe extern "C" fn ch_eq(ch: O, d: O) -> O {
    lean_box((lean_unbox(ch) as u32 == lean_unbox(d) as u32) as usize)
}

/// `chFn ch trailingWs` as a `ParserFn`.
/// `chFn c trailingWs` as a `ParserFn`: Lean's closure over `chFn`'s boxed form (which builds the
/// predicate and the message on each call), with both fixed, boxed.
pub fn ch_fn_of(ch: u32, trailing_ws: bool) -> Closure {
    parser_fn(
        l_Lean_Parser_chFn___boxed as *const (),
        vec![lean_box(ch as usize), lean_box(trailing_ws as usize)],
    )
}

/// `rawCh ch trailingWs`.
pub fn raw_ch(ch: u32, trailing_ws: bool) -> Parser {
    parser_of(ch_fn_of(ch, trailing_ws))
}

/// `hexDigitFn c s`.
pub fn hex_digit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    if c.at_end_u(i) {
        return s.mk_eoi_error(List::nil());
    }
    let curr = c.get_u(i);
    let i = c.next_u(i);
    if is_digit(curr)
        || (b'a' as u32..=b'f' as u32).contains(&curr)
        || (b'A' as u32..=b'F' as u32).contains(&curr)
    {
        s.set_pos_u(i)
    } else {
        s.mk_unexpected_error(Str::new("invalid hexadecimal numeral"), List::nil(), true)
    }
}

/// `stringGapFn seenNewline c s`.
pub fn string_gap_fn(mut seen_newline: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let mut i = s.pos_val();
    let start = i;
    let at = |s: ParserState, i: usize| if i == start { s } else { s.set_pos_u(i) };
    loop {
        if c.at_end_u(i) {
            return at(s, i); // let strLitFnAux handle the EOI error if !seenNewline
        }
        let curr = c.get_u(i);
        if curr == b'\n' as u32 {
            if seen_newline {
                // Having more than one newline in a string gap is visually confusing
                return at(s, i).mk_unexpected_error(
                    Str::new("unexpected additional newline in string gap"),
                    List::nil(),
                    true,
                );
            }
            seen_newline = true;
            i = c.next_u(i);
        } else if is_whitespace(curr) {
            i = c.next_u(i);
        } else if seen_newline {
            return at(s, i);
        } else {
            return at(s, i).mk_unexpected_error(
                Str::new("expecting newline in string gap"),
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
        if s.has_error() {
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
    let i = s.pos_val();
    if c.at_end_u(i) {
        return s.mk_eoi_error(List::nil());
    }
    let curr = c.get_u(i);
    if is_quotable.test(curr) {
        s.set_pos_u(c.next_u(i))
    } else if curr == b'x' as u32 {
        hex_digits(2, c, s.set_pos_u(c.next_u(i)))
    } else if curr == b'u' as u32 {
        hex_digits(4, c, s.set_pos_u(c.next_u(i)))
    } else if in_string && curr == b'\n' as u32 {
        string_gap_fn(false, c, s)
    } else {
        s.mk_unexpected_error(Str::new("invalid escape sequence"), List::nil(), true)
    }
}

unsafe extern "C" fn quoted_char_core_fn_c(q: O, in_string: O, c: O, s: O) -> O {
    unsafe {
        let (q, c) = (Closure::from_raw(q), ParserContext::from_raw(c));
        quoted_char_core_fn(
            CharPred::Lean(&q),
            lean_unbox(in_string) != 0,
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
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
    if s.has_error() {
        return s;
    }
    let stop_pos = s.pos_val();
    let leading = mk_empty_substring_at(c, start_pos);
    let val = c.extract_u(start_pos, stop_pos);
    let s = if include_whitespace {
        whitespace(c, s)
    } else {
        s
    };
    let trailing = c.substring_u(stop_pos, s.pos_val());
    let info = SourceInfo::original(leading, pos(start_pos), trailing, pos(stop_pos));
    let lit = unsafe {
        Syntax::from_raw(l_Lean_Syntax_mkLit(
            n.clone().into_raw(),
            val.into_raw(),
            info.into_raw(),
        ))
    };
    s.push_syntax(lit)
}

/// `charLitFnAux startPos c s`.
pub fn char_lit_fn_aux(start_pos: usize, c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    if c.at_end_u(i) {
        return s.mk_eoi_error(List::nil());
    }
    let curr = c.get_u(i);
    let s = s.set_pos_u(c.next_u(i));
    let s = if curr == b'\\' as u32 {
        quoted_char_fn(c, s)
    } else {
        s
    };
    if s.has_error() {
        return s;
    }
    let i = s.pos_val();
    let curr = c.get_u(i);
    let s = s.set_pos_u(c.next_u(i));
    if curr == b'\'' as u32 {
        mk_node_token(kref(&raw const l_Lean_charLitKind), start_pos, true, c, s)
    } else {
        s.mk_unexpected_error(
            Str::new("missing end of character literal"),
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
    loop {
        let i = s.pos_val();
        if c.at_end_u(i) {
            return s
                .mk_unexpected_error_at(Str::new("unterminated string literal"), pos(start_pos));
        }
        let curr = c.get_u(i);
        s = s.set_pos_u(c.next_u(i));
        if curr == b'"' as u32 {
            return mk_node_token(
                kref(&raw const l_Lean_strLitKind),
                start_pos,
                include_whitespace,
                c,
                s,
            );
        } else if curr == b'\\' as u32 {
            s = quoted_string_fn(c, s);
            if s.has_error() {
                return s;
            }
        }
    }
}

/// `isRawStrLitStart c i`.
pub fn is_raw_str_lit_start(c: &ParserContext, mut i: usize) -> bool {
    loop {
        if c.at_end_u(i) {
            return false;
        }
        let curr = c.get_u(i);
        if curr == b'#' as u32 {
            i = c.next_u(i);
        } else {
            return curr == b'"' as u32;
        }
    }
}

/// `rawStrLitFnAux startPos c s`.
pub fn raw_str_lit_fn_aux(start_pos: usize, c: &ParserContext, mut s: ParserState) -> ParserState {
    let error_unterminated = |s: ParserState| {
        s.mk_unexpected_error_at(Str::new("unterminated raw string literal"), pos(start_pos))
    };
    let str_kind = kref(&raw const l_Lean_strLitKind);
    // initState
    let mut num = 0usize;
    loop {
        let i = s.pos_val();
        if c.at_end_u(i) {
            return error_unterminated(s);
        }
        let curr = c.get_u(i);
        s = s.set_pos_u(c.next_u(i));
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
    let mut closing: core::option::Option<usize> = None;
    loop {
        let i = s.pos_val();
        if c.at_end_u(i) {
            return error_unterminated(s);
        }
        let curr = c.get_u(i);
        s = s.set_pos_u(c.next_u(i));
        match closing {
            None => {
                if curr == b'"' as u32 {
                    if num == 0 {
                        return mk_node_token(str_kind, start_pos, true, c, s);
                    }
                    closing = Some(0);
                }
            }
            Some(closing_num) => {
                if curr == b'#' as u32 {
                    if closing_num + 1 == num {
                        return mk_node_token(str_kind, start_pos, true, c, s);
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
    expecting: &Str,
    mut need_digit: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let mut i = s.pos_val();
    let start = i;
    let at = |s: ParserState, i: usize| if i == start { s } else { s.set_pos_u(i) };
    loop {
        if c.at_end_u(i) {
            return if need_digit {
                at(s, i).mk_eoi_error(List::from_vec(vec![expecting.clone()]))
            } else {
                at(s, i)
            };
        }
        let curr = c.get_u(i);
        if curr == b'_' as u32 {
            need_digit = true;
            i = c.next_u(i);
        } else if is_digit.test(curr) {
            need_digit = false;
            i = c.next_u(i);
        } else if need_digit {
            return at(s, i).mk_unexpected_error(
                Str::new("unexpected character"),
                List::from_vec(vec![expecting.clone()]),
                true,
            );
        } else {
            return at(s, i);
        }
    }
}

fn decimal_digits(c: &ParserContext, s: ParserState) -> ParserState {
    take_digits_fn(
        CharPred::Rust(is_digit),
        &Str::new("decimal number"),
        false,
        c,
        s,
    )
}

/// `decimalNumberFn startPos includeWhitespace c s`.
pub fn decimal_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let num_kind = kref(&raw const l_Lean_numLitKind);
    let s = decimal_digits(c, s);
    let i = s.pos_val();
    if c.at_end_u(i) {
        return mk_node_token(num_kind, start_pos, true, c, s);
    }
    let curr = c.get_u(i);
    let j = c.next_u(i);
    if !c.at_end_u(j) && curr == b'.' as u32 && c.get_u(j) == b'.' as u32 {
        return mk_node_token(num_kind, start_pos, include_whitespace, c, s);
    }
    if !(curr == b'.' as u32 || curr == b'e' as u32 || curr == b'E' as u32) {
        return mk_node_token(num_kind, start_pos, include_whitespace, c, s);
    }
    // parseScientific: parseOptDot
    let (s, has_bare_dot) = {
        let i = s.pos_val();
        if c.get_u(i) == b'.' as u32 {
            let i = c.next_u(i);
            if is_digit(c.get_u(i)) {
                (decimal_digits(c, s.set_pos_u(i)), false)
            } else {
                (s.set_pos_u(i), true)
            }
        } else {
            (s, false)
        }
    };
    // parseOptExp
    let s = if c.at_end_u(s.pos_val()) {
        s
    } else {
        let i = s.pos_val();
        let curr = c.get_u(i);
        if curr == b'e' as u32 || curr == b'E' as u32 {
            let i = c.next_u(i);
            let i = if c.get_u(i) == b'-' as u32 || c.get_u(i) == b'+' as u32 {
                c.next_u(i)
            } else {
                i
            };
            if is_digit(c.get_u(i)) {
                decimal_digits(c, s.set_pos_u(i))
            } else {
                s.mk_unexpected_error(
                    Str::new("missing exponent digits in scientific literal"),
                    List::nil(),
                    true,
                )
            }
        } else if has_bare_dot && (is_id_first(curr) || is_id_begin_escape(curr)) {
            s.set_pos_u(start_pos).mk_unexpected_error(
                Str::new(
                    "unexpected identifier after decimal point; consider parenthesizing the number",
                ),
                List::nil(),
                true,
            )
        } else {
            s
        }
    };
    mk_node_token(
        kref(&raw const l_Lean_scientificLitKind),
        start_pos,
        include_whitespace,
        c,
        s,
    )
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
    let s = take_digits_fn(
        CharPred::Rust(is_bin_digit),
        &Str::new("binary number"),
        true,
        c,
        s,
    );
    mk_node_token(
        kref(&raw const l_Lean_numLitKind),
        start_pos,
        include_whitespace,
        c,
        s,
    )
}

/// `octalNumberFn startPos includeWhitespace c s`.
pub fn octal_number_fn(
    start_pos: usize,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = take_digits_fn(
        CharPred::Rust(is_octal_digit),
        &Str::new("octal number"),
        true,
        c,
        s,
    );
    mk_node_token(
        kref(&raw const l_Lean_numLitKind),
        start_pos,
        include_whitespace,
        c,
        s,
    )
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
        &Str::new("hexadecimal number"),
        true,
        c,
        s,
    );
    mk_node_token(kind, start_pos, include_whitespace, c, s)
}

/// `numberFnAux includeWhitespace c s`.
pub fn number_fn_aux(include_whitespace: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let start_pos = s.pos_val();
    if c.at_end_u(start_pos) {
        return s.mk_eoi_error(List::nil());
    }
    let curr = c.get_u(start_pos);
    if curr == b'0' as u32 {
        let i = c.next_u(start_pos);
        let curr = c.get_u(i);
        if curr == b'b' as u32 || curr == b'B' as u32 {
            bin_number_fn(start_pos, include_whitespace, c, s.set_pos_u(c.next_u(i)))
        } else if curr == b'o' as u32 || curr == b'O' as u32 {
            octal_number_fn(start_pos, include_whitespace, c, s.set_pos_u(c.next_u(i)))
        } else if curr == b'x' as u32 || curr == b'X' as u32 {
            hex_number_fn(
                start_pos,
                include_whitespace,
                kref(&raw const l_Lean_numLitKind),
                c,
                s.set_pos_u(c.next_u(i)),
            )
        } else {
            decimal_number_fn(start_pos, include_whitespace, c, s.set_pos_u(i))
        }
    } else if is_digit(curr) {
        decimal_number_fn(
            start_pos,
            include_whitespace,
            c,
            s.set_pos_u(c.next_u(start_pos)),
        )
    } else {
        s.mk_error(Str::new("numeral"))
    }
}

// ---------------------------------------------------------------------------------------------
// Identifiers and tokens

/// `isIdCont c s`.
pub fn is_id_cont(c: &ParserContext, s: &ParserState) -> bool {
    let i = s.pos_val();
    if c.get_u(i) != b'.' as u32 {
        return false;
    }
    let i = c.next_u(i);
    if c.at_end_u(i) {
        return false;
    }
    let curr = c.get_u(i);
    is_id_first(curr) || is_id_begin_escape(curr)
}

/// `isToken idStartPos idStopPos tk`.
fn is_token(id_start_pos: usize, id_stop_pos: usize, tk: &LOption<Str>) -> bool {
    match tk.get() {
        None => false,
        // if a token is both a symbol and a valid identifier (i.e. a keyword),
        // we want it to be recognized as a symbol
        Some(tk) => tk.as_str().len() >= id_stop_pos.saturating_sub(id_start_pos),
    }
}

fn forbidden_contains(c: &ParserContext, tk: &str) -> bool {
    c.cacheable()
        .forbidden_tks()
        .iter()
        .any(|t| t.as_str() == tk)
}

/// `mkTokenAndFixPos startPos tk c s`.
pub fn mk_token_and_fix_pos(
    start_pos: usize,
    tk: &LOption<Str>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    match tk.get() {
        None => s.mk_error_at(Str::new("token"), pos(start_pos), None),
        Some(tk) => {
            if forbidden_contains(c, tk.as_str()) {
                return s.mk_error_at(Str::new("forbidden token"), pos(start_pos), None);
            }
            let leading = mk_empty_substring_at(c, start_pos);
            let stop_pos = start_pos + tk.as_str().len();
            let s = s.set_pos_u(stop_pos);
            let s = whitespace(c, s);
            let trailing = c.substring_u(stop_pos, s.pos_val());
            let atom = Syntax::atom(
                SourceInfo::original(leading, pos(start_pos), trailing, pos(stop_pos)),
                tk.clone(),
            );
            s.push_syntax(atom)
        }
    }
}

/// `mkIdResult startPos tk val includeWhitespace c s`.
pub fn mk_id_result(
    start_pos: usize,
    tk: &LOption<Str>,
    val: Name,
    include_whitespace: bool,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let stop_pos = s.pos_val();
    if is_token(start_pos, stop_pos, tk) {
        return mk_token_and_fix_pos(start_pos, tk, c, s);
    }
    let raw_val = c.substring_u(start_pos, stop_pos);
    let s = if include_whitespace {
        whitespace(c, s)
    } else {
        s
    };
    let leading = mk_empty_substring_at(c, start_pos);
    let trailing = c.substring_u(stop_pos, s.pos_val());
    let info = SourceInfo::original(leading, pos(start_pos), trailing, pos(stop_pos));
    s.push_syntax(mk_ident(info, raw_val, val))
}

/// `identFnAux startPos tk r includeWhitespace c s`.
pub fn ident_fn_aux(
    start_pos: usize,
    tk: &LOption<Str>,
    mut r: Name,
    include_whitespace: bool,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    loop {
        let i = s.pos_val();
        if c.at_end_u(i) {
            return s.mk_eoi_error(List::nil());
        }
        let curr = c.get_u(i);
        if is_id_begin_escape(curr) {
            let start_part = c.next_u(i);
            s = take_until_fn(CharPred::Rust(is_id_end_escape), c, s.set_pos_u(start_part));
            if c.at_end_u(s.pos_val()) {
                return s.mk_unexpected_error_at(
                    Str::new("unterminated identifier escape"),
                    pos(start_part),
                );
            }
            let stop_part = s.pos_val();
            s = s.set_pos_u(c.next_u(stop_part));
            r = Name::str(r, c.extract_u(start_part, stop_part));
            if is_id_cont(c, &s) {
                let p = s.pos_val();
                s = s.set_pos_u(c.next_u(p));
            } else {
                return mk_id_result(start_pos, tk, r, include_whitespace, c, s);
            }
        } else if is_id_first(curr) {
            let start_part = i;
            s = take_while_fn(CharPred::Rust(is_id_rest), c, s.set_pos_u(c.next_u(i)));
            let stop_part = s.pos_val();
            r = Name::str(r, c.extract_u(start_part, stop_part));
            if is_id_cont(c, &s) {
                let p = s.pos_val();
                s = s.set_pos_u(c.next_u(p));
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
    let s = ident_fn_aux(
        start_pos,
        &LOption::none(),
        Name::anonymous(),
        true,
        c,
        s.set_pos_u(c.next_u(start_pos)),
    );
    if s.has_error() {
        return s;
    }
    let stx = s.stx_stack().back();
    match ident_view(&stx) {
        Some((info, raw_str, _)) => {
            let lit = unsafe {
                Syntax::from_raw(l_Lean_Syntax_mkNameLit(
                    substring_to_str(raw_str).into_raw(),
                    info.clone().into_raw(),
                ))
            };
            s.pop_syntax().push_syntax(lit)
        }
        None => s.mk_error(Str::new("invalid Name literal")),
    }
}

/// `tokenFnAux c s`.
fn token_fn_aux(c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    let curr = c.get_u(i);
    let get_next = |i: usize| c.get_u(c.next_u(i));
    if curr == b'"' as u32 {
        str_lit_fn_aux(i, true, c, s.set_pos_u(c.next_u(i)))
    } else if curr == b'\'' as u32 && get_next(i) != b'\'' as u32 {
        char_lit_fn_aux(i, c, s.set_pos_u(c.next_u(i)))
    } else if is_digit(curr) {
        number_fn_aux(true, c, s)
    } else if curr == b'`' as u32 && {
        let n = get_next(i);
        is_id_first(n) || is_id_begin_escape(n)
    } {
        name_lit_aux(i, c, s)
    } else if curr == b'r' as u32 && is_raw_str_lit_start(c, c.next_u(i)) {
        raw_str_lit_fn_aux(i, c, s.set_pos_u(c.next_u(i)))
    } else {
        let tk = unsafe {
            let ic = c.input();
            LOption::<Str>::from_raw(l_Lean_Data_Trie_matchPrefix___redArg(
                ic.input_string().as_raw(),
                c.to_parser_context_core().tokens().as_raw(),
                lean_box(i),
                ic.end_pos().as_raw(),
            ))
        };
        ident_fn_aux(i, &tk, Name::anonymous(), true, c, s)
    }
}

/// `updateTokenCache startPos s`.
fn update_token_cache(start_pos: usize, s: ParserState) -> ParserState {
    // do not cache token parsing errors, which are rare and usually fatal and thus not worth an extra field in `TokenCache`
    if s.has_error() || s.stx_stack().size() == 0 {
        return s;
    }
    let tk = s.stx_stack().back();
    let entry = TokenCacheEntry::mk(pos(start_pos), s.pos().clone(), tk);
    let cache = s.cache().clone().with_token_cache(entry);
    s.with_cache(cache)
}

/// `tokenFn expected c s`.
pub fn token_fn(expected: &List<Str>, c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    if c.at_end_u(i) {
        return s.mk_eoi_error(expected.clone());
    }
    let tkc = s.cache().token_cache();
    if tkc.start_pos().val() == i {
        let (tk, stop) = (tkc.token().clone(), tkc.stop_pos().clone());
        s.push_syntax(tk).with_pos(stop)
    } else {
        let s = token_fn_aux(c, s);
        update_token_cache(i, s)
    }
}

unsafe extern "C" fn token_fn_c(expected: O, c: O, s: O) -> O {
    unsafe {
        let (e, c) = (List::<Str>::from_raw(expected), ParserContext::from_raw(c));
        token_fn(&e, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `peekTokenAux c s`: the state and `.ok stx` or `.error s'`.
pub fn peek_token_aux(
    c: &ParserContext,
    s: ParserState,
) -> (ParserState, Result<Syntax, ParserState>) {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = token_fn(&List::nil(), c, s);
    if s.has_error() {
        (s.clone().restore(ini_sz, ini_pos), Err(s))
    } else {
        let stx = s.stx_stack().back();
        (s.restore(ini_sz, ini_pos), Ok(stx))
    }
}

/// `peekToken c s`.
pub fn peek_token(c: &ParserContext, s: ParserState) -> (ParserState, Result<Syntax, ParserState>) {
    let tkc = s.cache().token_cache();
    if tkc.start_pos().nat_eq(s.pos()) {
        let tk = tkc.token().clone();
        (s, Ok(tk))
    } else {
        peek_token_aux(c, s)
    }
}

/// `(s, r)` as Lean's `ParserState × Except ParserState Syntax`.
fn peek_result(r: (ParserState, Result<Syntax, ParserState>)) -> O {
    unsafe {
        let e = match r.1 {
            Ok(stx) => {
                let o = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(o, 0, stx.into_raw());
                o
            }
            Err(s) => {
                let o = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(o, 0, s.into_raw());
                o
            }
        };
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, r.0.into_raw());
        lean_ctor_set(p, 1, e);
        p
    }
}

/// `rawIdentFn includeWhitespace c s`.
pub fn raw_ident_fn(include_whitespace: bool, c: &ParserContext, s: ParserState) -> ParserState {
    let i = s.pos_val();
    if c.at_end_u(i) {
        s.mk_eoi_error(List::nil())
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

unsafe extern "C" fn raw_ident_fn_c(ws: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        raw_ident_fn(lean_unbox(ws) != 0, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// The symbol test of `satisfySymbolFn`.
pub enum SymPred<'a> {
    Eq(&'a str),
    Eq2(&'a str, &'a str),
    Lean(&'a Closure),
}

impl SymPred<'_> {
    fn test(&self, sym: &Str) -> bool {
        match self {
            SymPred::Eq(a) => sym.as_str() == *a,
            SymPred::Eq2(a, b) => sym.as_str() == *a || sym.as_str() == *b,
            SymPred::Lean(f) => unsafe {
                lean_unbox(lean_apply_1(
                    (*f).clone().into_raw(),
                    sym.clone().into_raw(),
                )) != 0
            },
        }
    }
}

/// `satisfySymbolFn p expected c s`.
pub fn satisfy_symbol_fn(
    p: SymPred,
    expected: &List<Str>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_pos = s.pos().clone();
    let s = token_fn(expected, c, s);
    if s.has_error() {
        return s;
    }
    if let SyntaxView::Atom { val, .. } = s.stx_stack().back().view()
        && p.test(val)
    {
        return s;
    }
    // this is a very hot `mkUnexpectedTokenErrors` call, so explicitly pass `iniPos`
    s.mk_unexpected_token_errors(expected.clone(), ini_pos)
}

unsafe extern "C" fn satisfy_symbol_fn_c(p: O, expected: O, c: O, s: O) -> O {
    unsafe {
        let (p, e, c) = (
            Closure::from_raw(p),
            List::<Str>::from_raw(expected),
            ParserContext::from_raw(c),
        );
        satisfy_symbol_fn(SymPred::Lean(&p), &e, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `symbolFnAux sym errorMsg c s`.
pub fn symbol_fn_aux(sym: &Str, error_msg: &Str, c: &ParserContext, s: ParserState) -> ParserState {
    satisfy_symbol_fn(
        SymPred::Eq(sym.as_str()),
        &List::from_vec(vec![error_msg.clone()]),
        c,
        s,
    )
}

unsafe extern "C" fn symbol_fn_aux_c(sym: O, msg: O, c: O, s: O) -> O {
    unsafe {
        let (sym, msg, c) = (
            Str::from_raw(sym),
            Str::from_raw(msg),
            ParserContext::from_raw(c),
        );
        symbol_fn_aux(&sym, &msg, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `fun tks => sym :: tks` (owned).
unsafe extern "C" fn cons_token(sym: O, tks: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(o, 0, sym);
        lean_ctor_set(o, 1, tks);
        o
    }
}

/// `fun tks => sym :: asciiSym :: tks` (owned).
/// `fun tks => sym :: asciiSym :: tks` with `asciiSym` fixed first, as Lean's
/// `unicodeSymbolInfo._lam_0` (owned).
unsafe extern "C" fn cons_token2(ascii: O, sym: O, tks: O) -> O {
    unsafe { cons_token(sym, cons_token(ascii, tks)) }
}

/// `symbolInfo sym`.
pub fn symbol_info(sym: &Str) -> ParserInfo {
    info(
        closure(cons_token as *const (), 2, vec![sym.clone().into_raw()]),
        id_closure(),
        FirstTokens::tokens(List::from_vec(vec![sym.clone()])),
    )
}

fn quoted(sym: &str) -> Str {
    Str::new(&format!("'{sym}'"))
}

/// `symbolFn sym` as a `ParserFn`: Lean's closure, `symbolFn` (which builds its error message on
/// each call) with `sym` fixed.
pub fn symbol_fn_of(sym: &Str) -> Closure {
    parser_fn(
        l_Lean_Parser_symbolFn as *const (),
        vec![sym.clone().into_raw()],
    )
}

/// `sym.trimAscii.copy`.
fn trim_ascii(sym: &Str) -> Str {
    let t = sym
        .as_str()
        .trim_matches(|ch: char| ch.is_ascii_whitespace());
    if t.len() == sym.as_str().len() {
        sym.clone()
    } else {
        Str::new(t)
    }
}

/// `symbolNoAntiquot sym`.
pub fn symbol_no_antiquot(sym: &Str) -> Parser {
    let sym = trim_ascii(sym);
    Parser::mk(symbol_info(&sym), symbol_fn_of(&sym))
}

/// `nonReservedSymbolFnAux sym errorMsg c s`.
pub fn non_reserved_symbol_fn_aux(
    sym: &Str,
    error_msg: &Str,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = token_fn(&List::from_vec(vec![error_msg.clone()]), c, s);
    if s.has_error() {
        return s;
    }
    let back = s.stx_stack().back();
    match back.view() {
        SyntaxView::Atom { val, .. } if val.as_str() == sym.as_str() => return s,
        SyntaxView::Ident { .. } => {
            if let Some((info, raw_val, _)) = ident_view(&back)
                && substring_to_str(raw_val).as_str() == sym.as_str()
            {
                let atom = Syntax::atom(info.clone(), sym.clone());
                return s.pop_syntax().push_syntax(atom);
            }
        }
        _ => {}
    }
    let ini = pos(0);
    s.mk_unexpected_token_error(error_msg.clone(), ini)
}

unsafe extern "C" fn non_reserved_symbol_fn_aux_c(sym: O, msg: O, c: O, s: O) -> O {
    unsafe {
        let (sym, msg, c) = (
            Str::from_raw(sym),
            Str::from_raw(msg),
            ParserContext::from_raw(c),
        );
        non_reserved_symbol_fn_aux(&sym, &msg, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `nonReservedSymbolFn sym` as a `ParserFn`.
/// `nonReservedSymbolFn sym` as a `ParserFn`: Lean's closure, with `sym` fixed.
pub fn non_reserved_symbol_fn_of(sym: &Str) -> Closure {
    parser_fn(
        l_Lean_Parser_nonReservedSymbolFn as *const (),
        vec![sym.clone().into_raw()],
    )
}

/// `nonReservedSymbolInfo sym includeIdent`.
pub fn non_reserved_symbol_info(sym: &Str, include_ident: bool) -> ParserInfo {
    let toks = if include_ident {
        vec![sym.clone(), Str::new("ident")]
    } else {
        vec![sym.clone()]
    };
    info_ft(FirstTokens::tokens(List::from_vec(toks)))
}

/// `nonReservedSymbolNoAntiquot sym includeIdent`.
pub fn non_reserved_symbol_no_antiquot(sym: &Str, include_ident: bool) -> Parser {
    let sym = trim_ascii(sym);
    Parser::mk(
        non_reserved_symbol_info(&sym, include_ident),
        non_reserved_symbol_fn_of(&sym),
    )
}

/// `strAux sym errorMsg j c s`.
pub fn str_aux(
    sym: &Str,
    error_msg: &Str,
    mut j: usize,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let bytes = sym.as_str();
    loop {
        if j >= bytes.len() {
            return s;
        }
        let i = s.pos_val();
        if c.at_end_u(i) {
            return s.mk_error(error_msg.clone());
        }
        let ch = bytes[j..].chars().next().map(|ch| ch as u32).unwrap_or(65);
        if ch != c.get_u(i) {
            return s.mk_error(error_msg.clone());
        }
        j += char::from_u32(ch).map(|ch| ch.len_utf8()).unwrap_or(1);
        s = s.set_pos_u(c.next_u(i));
    }
}

/// `pickNonNone stack`.
fn pick_non_none(stack: &SyntaxStack) -> Syntax {
    let d = stack.drop().val();
    let raw = stack.raw();
    for i in (d..raw.len()).rev() {
        let stx = raw.at(i);
        if unsafe { l_Lean_Syntax_isNone(stx.as_raw()) } == 0 {
            return stx.clone();
        }
    }
    Syntax::missing()
}

/// The trailing whitespace of the tail info, if `original`: `(startPos, stopPos)` and the cell.
fn tail_trailing(prev: &Syntax) -> core::option::Option<SubstringRaw> {
    let info = unsafe { SourceInfo::from_raw(l_Lean_Syntax_getTailInfo(prev.as_raw())) };
    match info.view() {
        SourceInfoView::Original { trailing, .. } => Some(trailing.clone()),
        _ => None,
    }
}

/// `checkTailWs prev`.
pub fn check_tail_ws(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| !t.stop_pos().nat_le(t.start_pos()))
}

/// `checkWsBeforeFn errorMsg c s`.
pub fn check_ws_before_fn(error_msg: Str, s: ParserState) -> ParserState {
    let prev = pick_non_none(s.stx_stack());
    if check_tail_ws(&prev) {
        s
    } else {
        s.mk_error(error_msg)
    }
}

unsafe extern "C" fn check_ws_before_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        check_ws_before_fn(Str::from_raw(msg), ParserState::from_raw(s)).into_raw()
    }
}

/// `checkWsBefore errorMsg`.
pub fn check_ws_before(error_msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(
            check_ws_before_fn_c as *const (),
            vec![error_msg.into_raw()],
        ),
    )
}

/// `checkTailLinebreak prev`.
pub fn check_tail_linebreak(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| {
        let s = t.str().as_str();
        let (a, b) = (
            t.start_pos().val().min(s.len()),
            t.stop_pos().val().min(s.len()),
        );
        a < b && s.as_bytes()[a..b].contains(&b'\n')
    })
}

/// `checkLinebreakBeforeFn errorMsg c s`.
pub fn check_linebreak_before_fn(error_msg: Str, s: ParserState) -> ParserState {
    let prev = s.stx_stack().back();
    if check_tail_linebreak(&prev) {
        s
    } else {
        s.mk_error(error_msg)
    }
}

unsafe extern "C" fn check_linebreak_before_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        check_linebreak_before_fn(Str::from_raw(msg), ParserState::from_raw(s)).into_raw()
    }
}

/// `checkLinebreakBefore errorMsg`.
pub fn check_linebreak_before(error_msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(
            check_linebreak_before_fn_c as *const (),
            vec![error_msg.into_raw()],
        ),
    )
}

/// `checkTailNoWs prev`.
pub fn check_tail_no_ws(prev: &Syntax) -> bool {
    tail_trailing(prev).is_some_and(|t| t.stop_pos().nat_eq(t.start_pos()))
}

/// `checkNoWsBeforeFn errorMsg c s`.
pub fn check_no_ws_before_fn(error_msg: Str, s: ParserState) -> ParserState {
    let prev = pick_non_none(s.stx_stack());
    if check_tail_no_ws(&prev) {
        s
    } else {
        s.mk_error(error_msg)
    }
}

unsafe extern "C" fn check_no_ws_before_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        check_no_ws_before_fn(Str::from_raw(msg), ParserState::from_raw(s)).into_raw()
    }
}

/// `checkNoWsBefore errorMsg`.
pub fn check_no_ws_before(error_msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(
            check_no_ws_before_fn_c as *const (),
            vec![error_msg.into_raw()],
        ),
    )
}

/// `unicodeSymbolFnAux sym asciiSym expected c s`.
pub fn unicode_symbol_fn_aux(
    sym: &Str,
    ascii_sym: &Str,
    expected: &List<Str>,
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

unsafe extern "C" fn unicode_symbol_fn_aux_c(sym: O, ascii: O, expected: O, c: O, s: O) -> O {
    unsafe {
        let (sym, ascii, e, c) = (
            Str::from_raw(sym),
            Str::from_raw(ascii),
            List::<Str>::from_raw(expected),
            ParserContext::from_raw(c),
        );
        unicode_symbol_fn_aux(&sym, &ascii, &e, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `unicodeSymbolInfo sym asciiSym`.
pub fn unicode_symbol_info(sym: &Str, ascii_sym: &Str) -> ParserInfo {
    info(
        closure(
            cons_token2 as *const (),
            3,
            vec![ascii_sym.clone().into_raw(), sym.clone().into_raw()],
        ),
        id_closure(),
        FirstTokens::tokens(List::from_vec(vec![sym.clone(), ascii_sym.clone()])),
    )
}

/// `unicodeSymbolFn sym asciiSym` as a `ParserFn`.
/// `unicodeSymbolFn sym asciiSym` as a `ParserFn`: Lean's closure (which builds the expected
/// list on each call), with both fixed.
pub fn unicode_symbol_fn_of(sym: &Str, ascii_sym: &Str) -> Closure {
    parser_fn(
        l_Lean_Parser_unicodeSymbolFn as *const (),
        vec![sym.clone().into_raw(), ascii_sym.clone().into_raw()],
    )
}

/// `unicodeSymbolNoAntiquot sym asciiSym preserveForPP`.
pub fn unicode_symbol_no_antiquot(sym: &Str, ascii_sym: &Str) -> Parser {
    let (sym, ascii_sym) = (trim_ascii(sym), trim_ascii(ascii_sym));
    Parser::mk(
        unicode_symbol_info(&sym, &ascii_sym),
        unicode_symbol_fn_of(&sym, &ascii_sym),
    )
}

/// `mkAtomicInfo k`.
pub fn mk_atomic_info(k: &str) -> ParserInfo {
    info_ft(FirstTokens::tokens(list_of(&[k])))
}

/// `expectTokenFn k desc c s`.
pub fn expect_token_fn(k: O, desc: &Str, c: &ParserContext, s: ParserState) -> ParserState {
    let s = token_fn(&List::from_vec(vec![desc.clone()]), c, s);
    if !s.has_error() && !is_of_kind(&s.stx_stack().back(), k) {
        let ini = pos(0);
        s.mk_unexpected_token_error(desc.clone(), ini)
    } else {
        s
    }
}

/// `numLitFn c s`.
pub fn num_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(unsafe { l_Lean_numLitKind }, &Str::new("numeral"), c, s)
}

/// `hexnumFn c s`.
pub fn hexnum_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let p = s.pos_val();
    hex_number_fn(p, true, kref(&raw const l_Lean_hexnumKind), c, s)
}

/// `scientificLitFn c s`.
pub fn scientific_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(
        unsafe { l_Lean_scientificLitKind },
        &Str::new("scientific number"),
        c,
        s,
    )
}

/// `strLitFn c s`.
pub fn str_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(
        unsafe { l_Lean_strLitKind },
        &Str::new("string literal"),
        c,
        s,
    )
}

/// `charLitFn c s`.
pub fn char_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(
        unsafe { l_Lean_charLitKind },
        &Str::new("character literal"),
        c,
        s,
    )
}

/// `nameLitFn c s`.
pub fn name_lit_fn(c: &ParserContext, s: ParserState) -> ParserState {
    expect_token_fn(
        unsafe { l_Lean_nameLitKind },
        &Str::new("Name literal"),
        c,
        s,
    )
}

/// `identFn c s`.
pub fn ident_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let ident = unsafe { l_Lean_identKind };
    let desc = Str::new("identifier");
    if c.cacheable().forbidden_tks().is_empty() {
        return expect_token_fn(ident, &desc, c, s);
    }
    // A forbidden token used as an identifier (e.g. a non-reserved clause keyword like
    // `invariant`) stops the enclosing term, mirroring `mkTokenAndFixPos`.
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = expect_token_fn(ident, &desc, c, s);
    if s.has_error() {
        return s;
    }
    let back = s.stx_stack().back();
    match ident_view(&back) {
        Some((_, raw_val, _)) if forbidden_contains(c, substring_to_str(raw_val).as_str()) => {
            s.mk_error_at(Str::new("forbidden token"), ini_pos, Some(ini_sz))
        }
        _ => s,
    }
}

/// `identEqFn id c s`.
pub fn ident_eq_fn(id: &Name, c: &ParserContext, s: ParserState) -> ParserState {
    let s = token_fn(&list_of(&["identifier"]), c, s);
    if s.has_error() {
        return s;
    }
    let back = s.stx_stack().back();
    match ident_view(&back) {
        Some((_, _, val)) => {
            if !val.name_eq(id) {
                let name = unsafe { Str::from_raw(l_Lean_Name_toString(id.clone().into_raw(), 1)) };
                s.mk_unexpected_token_error(
                    Str::new(&format!("identifier '{}'", name.as_str())),
                    pos(0),
                )
            } else {
                s
            }
        }
        None => s.mk_unexpected_token_error(Str::new("identifier"), pos(0)),
    }
}

unsafe extern "C" fn ident_eq_fn_c(id: O, c: O, s: O) -> O {
    unsafe {
        let (id, c) = (Name::from_raw(id), ParserContext::from_raw(c));
        ident_eq_fn(&id, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `hygieneInfoFn c s`.
pub fn hygiene_info_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let finish = |p: PosRaw, str: SubstringRaw, trailing: SubstringRaw, s: ParserState| {
        // Builds an actual hygieneInfo node from empty string `str` and trailing whitespace `trailing`.
        let info = SourceInfo::original(str.clone(), p.clone(), trailing, p);
        let ident = mk_ident(info, str, Name::anonymous());
        let stx = Syntax::node(
            SourceInfo::none(),
            kind(unsafe { l_Lean_hygieneInfoKind }),
            Array::from_vec(vec![ident]),
        );
        s.push_syntax(stx)
    };
    if s.stx_stack().size() != 0 {
        let prev = s.stx_stack().back();
        let tail = unsafe { SourceInfo::from_raw(l_Lean_Syntax_getTailInfo(prev.as_raw())) };
        if let SourceInfoView::Original {
            leading,
            pos: p,
            trailing,
            end_pos,
        } = tail.view()
        {
            let str = mk_empty_substring_at(c, end_pos.val());
            // steal the trailing whitespace from the last node and use it for this node
            let new_info =
                SourceInfo::original(leading.clone(), p.clone(), str.clone(), end_pos.clone());
            let prev2 = unsafe {
                Syntax::from_raw(l_Lean_Syntax_setTailInfo(
                    prev.clone().into_raw(),
                    new_info.into_raw(),
                ))
            };
            let s = s.pop_syntax().push_syntax(prev2);
            return finish(end_pos.clone(), str, trailing.clone(), s);
        }
    }
    // The stack can be empty if this is either the first token, or if we are in a fresh cache.
    // In that case we just put the hygieneInfo at the current location.
    let str = mk_empty_substring_at(c, s.pos_val());
    let p = s.pos().clone();
    finish(p, str.clone(), str, s)
}

// ---------------------------------------------------------------------------------------------
// Longest match

/// `ParserState.keepTop s startStackSize`.
fn keep_top(s: SyntaxStack, start_stack_size: usize) -> SyntaxStack {
    let node = s.back();
    s.shrink(start_stack_size).push(node)
}

/// `ParserState.keepNewError s oldStackSize`.
pub fn keep_new_error(s: ParserState, old_stack_size: usize) -> ParserState {
    s.map_stack(|st| keep_top(st, old_stack_size))
}

/// `ParserState.keepPrevError s oldStackSize oldStopPos oldError oldLhsPrec`.
pub fn keep_prev_error(
    s: ParserState,
    old_stack_size: usize,
    old_stop_pos: PosRaw,
    old_error: LOption<Error>,
    old_lhs_prec: Nat,
) -> ParserState {
    s.map_stack(|st| st.shrink(old_stack_size))
        .with_lhs_prec(old_lhs_prec)
        .with_pos(old_stop_pos)
        .with_error_msg(old_error)
}

/// `ParserState.mergeErrors s oldStackSize oldError`.
pub fn merge_errors(s: ParserState, old_stack_size: usize, old_error: &Error) -> ParserState {
    let Some(err) = s.error_msg().get().cloned() else {
        return s;
    };
    let new_error = if old_error.beq(&err) {
        err
    } else {
        old_error.merge(&err)
    };
    s.map_stack(|st| st.shrink(old_stack_size))
        .with_error_msg(LOption::some(new_error))
}

/// `ParserState.keepLatest s startStackSize`.
pub fn keep_latest(s: ParserState, start_stack_size: usize) -> ParserState {
    s.map_stack(|st| keep_top(st, start_stack_size))
        .with_error_msg(LOption::none())
}

/// `invalidLongestMatchParser s`.
pub fn invalid_longest_match_parser(s: ParserState) -> ParserState {
    s.mk_error(Str::new(
        "longestMatch parsers must generate exactly one Syntax node",
    ))
}

/// `runLongestMatchParser left? startLhsPrec p c s`.
pub fn run_longest_match_parser(
    left: core::option::Option<&Syntax>,
    start_lhs_prec: &Nat,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let lhs = if left.is_some() {
        start_lhs_prec.clone()
    } else {
        nat(MAX_PREC)
    };
    let mut s = s.with_lhs_prec(lhs);
    let start_size = s.stack_size();
    if let Some(left) = left {
        s = s.push_syntax(left.clone());
    }
    s = p.run(c, s);
    // stack contains `[..., result ]`
    if s.stack_size() == start_size + 1 {
        s // success or error with the expected number of nodes
    } else if s.has_error() {
        // error with an unexpected number of nodes.
        s.shrink_stack(start_size).push_syntax(Syntax::missing())
    } else {
        // parser succeeded with incorrect number of nodes
        invalid_longest_match_parser(s)
    }
}

/// `longestMatchStep left? startSize startLhsPrec startPos prevPrio prio p c s`.
#[allow(clippy::too_many_arguments)]
pub fn longest_match_step(
    left: core::option::Option<&Syntax>,
    start_size: usize,
    start_lhs_prec: &Nat,
    start_pos: &PosRaw,
    prev_prio: &Nat,
    prio: &Nat,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> (ParserState, Nat) {
    let score =
        |s: &ParserState, prio: &Nat| (s.pos_val(), if s.has_error() { 0 } else { 1 }, prio.val());
    let previous_score = score(&s, prev_prio);
    let prev_error_msg = s.error_msg().clone();
    let prev_stop_pos = s.pos().clone();
    let prev_size = s.stack_size();
    let prev_lhs_prec = s.lhs_prec().clone();
    let s = s.restore(prev_size, start_pos.clone());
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
                let m = if s.lhs_prec().nat_le(&prev_lhs_prec) {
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
    if s.stack_size() > start_size + 1 {
        s.mk_node(kind(unsafe { l_Lean_choiceKind }), start_size)
    } else {
        s
    }
}

/// The parsers of a `List (Parser × Nat)`, borrowed.
fn parser_prios(ps: &List<lean_abi::Prod<Parser, Nat>>) -> Vec<&lean_abi::Prod<Parser, Nat>> {
    ps.iter().collect()
}

/// `longestMatchFnAux left? startSize startLhsPrec startPos prevPrio ps c s`.
#[allow(clippy::too_many_arguments)]
pub fn longest_match_fn_aux(
    left: core::option::Option<&Syntax>,
    start_size: usize,
    start_lhs_prec: &Nat,
    start_pos: &PosRaw,
    prev_prio: &Nat,
    ps: &[&lean_abi::Prod<Parser, Nat>],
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
            p.fst().r#fn(),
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
    left: core::option::Option<&Syntax>,
    ps: &List<lean_abi::Prod<Parser, Nat>>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ps = parser_prios(ps);
    match ps.as_slice() {
        [] => s.mk_error(Str::new("longestMatch: empty list")),
        [p] => {
            let lhs = s.lhs_prec().clone();
            run_longest_match_parser(left, &lhs, p.fst().r#fn(), c, s)
        }
        [p, rest @ ..] => {
            let start_size = s.stack_size();
            let start_lhs_prec = s.lhs_prec().clone();
            let start_pos = s.pos().clone();
            let s = run_longest_match_parser(left, &start_lhs_prec, p.fst().r#fn(), c, s);
            longest_match_fn_aux(
                left,
                start_size,
                &start_lhs_prec,
                &start_pos,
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
    match ps.view() {
        None => s.mk_error(Str::new("anyOf: empty list")),
        Some((p, rest)) if rest.is_nil() => p.r#fn().run(c, s),
        Some((p, rest)) => {
            let q = parser_fn(any_of_fn_c as *const (), vec![rest.clone().into_raw()]);
            orelse_fn(p.r#fn(), &q, c, s)
        }
    }
}

unsafe extern "C" fn any_of_fn_c(ps: O, c: O, s: O) -> O {
    unsafe {
        let (ps, c) = (List::<Parser>::from_raw(ps), ParserContext::from_raw(c));
        any_of_fn(&ps, &c, ParserState::from_raw(s)).into_raw()
    }
}

// ---------------------------------------------------------------------------------------------
// Positions and forbidden tokens

/// `(line, column)` of `c.fileMap.toPosition p`.
fn to_position(c: &ParserContext, p: &PosRaw) -> (usize, usize) {
    unsafe {
        let pos = l_Lean_FileMap_toPosition(c.input().file_map().clone().into_raw(), p.as_raw());
        let r = (
            lean_unbox(lean_ctor_get(pos, 0)),
            lean_unbox(lean_ctor_get(pos, 1)),
        );
        lean_dec(pos);
        r
    }
}

/// The checks of `checkColEqFn`, `checkColGeFn`, `checkColGtFn` and `checkLineEqFn`.
#[derive(Clone, Copy)]
enum PosCheck {
    ColEq,
    ColGe,
    ColGt,
    LineEq,
}

fn check_pos_fn(check: PosCheck, error_msg: Str, c: &ParserContext, s: ParserState) -> ParserState {
    let Some(saved) = c.cacheable().saved_pos_q().get() else {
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
    if ok { s } else { s.mk_error(error_msg) }
}

/// `checkColEqFn errorMsg c s`.
pub fn check_col_eq_fn(error_msg: Str, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColEq, error_msg, c, s)
}
/// `checkColGeFn errorMsg c s`.
pub fn check_col_ge_fn(error_msg: Str, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColGe, error_msg, c, s)
}
/// `checkColGtFn errorMsg c s`.
pub fn check_col_gt_fn(error_msg: Str, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::ColGt, error_msg, c, s)
}
/// `checkLineEqFn errorMsg c s`.
pub fn check_line_eq_fn(error_msg: Str, c: &ParserContext, s: ParserState) -> ParserState {
    check_pos_fn(PosCheck::LineEq, error_msg, c, s)
}

unsafe extern "C" fn check_col_eq_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        check_col_eq_fn(Str::from_raw(msg), &c, ParserState::from_raw(s)).into_raw()
    }
}
unsafe extern "C" fn check_col_ge_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        check_col_ge_fn(Str::from_raw(msg), &c, ParserState::from_raw(s)).into_raw()
    }
}
unsafe extern "C" fn check_col_gt_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        check_col_gt_fn(Str::from_raw(msg), &c, ParserState::from_raw(s)).into_raw()
    }
}
unsafe extern "C" fn check_line_eq_fn_c(msg: O, c: O, s: O) -> O {
    unsafe {
        let c = ParserContext::from_raw(c);
        check_line_eq_fn(Str::from_raw(msg), &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `checkColEq errorMsg`.
pub fn check_col_eq(error_msg: Str) -> Parser {
    parser_of(parser_fn(
        check_col_eq_fn_c as *const (),
        vec![error_msg.into_raw()],
    ))
}
/// `checkColGe errorMsg`.
pub fn check_col_ge(error_msg: Str) -> Parser {
    Parser::mk(
        epsilon_info(),
        parser_fn(check_col_ge_fn_c as *const (), vec![error_msg.into_raw()]),
    )
}
/// `checkColGt errorMsg`.
pub fn check_col_gt(error_msg: Str) -> Parser {
    parser_of(parser_fn(
        check_col_gt_fn_c as *const (),
        vec![error_msg.into_raw()],
    ))
}
/// `checkLineEq errorMsg`.
pub fn check_line_eq(error_msg: Str) -> Parser {
    parser_of(parser_fn(
        check_line_eq_fn_c as *const (),
        vec![error_msg.into_raw()],
    ))
}

/// `{ c with savedPos? := pos }`.
fn with_saved_pos(cc: CacheableParserContext, p: LOption<PosRaw>) -> CacheableParserContext {
    cc.with_saved_pos_q(p)
}

/// `withPosition`'s function: `adaptCacheableContextFn ({ · with savedPos? := s.pos }) f c s`.
pub fn with_position_fn(f: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let cc = with_saved_pos(c.cacheable().clone(), LOption::some(s.pos().clone()));
    f.run(&c.clone().with_cacheable(cc), s)
}

unsafe extern "C" fn with_position_fn_c(f: O, c: O, s: O) -> O {
    unsafe {
        let (f, c) = (Closure::from_raw(f), ParserContext::from_raw(c));
        with_position_fn(&f, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withPosition p`.
pub fn with_position(p: Parser) -> Parser {
    with_fn(
        |f| parser_fn(with_position_fn_c as *const (), vec![f.into_raw()]),
        p,
    )
}

/// `withPositionAfterLinebreak`'s function.
pub fn with_position_after_linebreak_fn(
    f: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let prev = s.stx_stack().back();
    if check_tail_linebreak(&prev) {
        let cc = with_saved_pos(c.cacheable().clone(), LOption::some(s.pos().clone()));
        f.run(&c.clone().with_cacheable(cc), s)
    } else {
        f.run(c, s)
    }
}

unsafe extern "C" fn with_position_after_linebreak_fn_c(f: O, c: O, s: O) -> O {
    unsafe {
        let (f, c) = (Closure::from_raw(f), ParserContext::from_raw(c));
        with_position_after_linebreak_fn(&f, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withPositionAfterLinebreak p`.
pub fn with_position_after_linebreak(p: Parser) -> Parser {
    with_fn(
        |f| {
            parser_fn(
                with_position_after_linebreak_fn_c as *const (),
                vec![f.into_raw()],
            )
        },
        p,
    )
}

unsafe extern "C" fn without_position_ctx(cc: O) -> O {
    unsafe { with_saved_pos(CacheableParserContext::from_raw(cc), LOption::none()).into_raw() }
}

/// `withoutPosition p`.
pub fn without_position(p: Parser) -> Parser {
    adapt_cacheable_context(closure(without_position_ctx as *const (), 1, vec![]), p)
}

unsafe extern "C" fn with_forbidden_ctx(tk: O, cc: O) -> O {
    unsafe {
        let (tk, cc) = (Str::from_raw(tk), CacheableParserContext::from_raw(cc));
        if cc.forbidden_tks().iter().any(|t| t.as_str() == tk.as_str()) {
            cc.into_raw()
        } else {
            let tks = cc.forbidden_tks().clone().push(tk);
            cc.with_forbidden_tks(tks).into_raw()
        }
    }
}

/// `withForbidden tk p`.
pub fn with_forbidden(tk: Str, p: Parser) -> Parser {
    adapt_cacheable_context(
        closure(with_forbidden_ctx as *const (), 2, vec![tk.into_raw()]),
        p,
    )
}

/// `mergeForbiddenTks init tks`: appends the tokens from `tks` missing from `init`.
fn merge_forbidden_tks(init: Array<Str>, tks: &Array<Str>) -> Array<Str> {
    let size = init.len();
    let mut ts = init;
    for tk in tks.iter() {
        let found = (0..size).any(|i| ts.at(i).as_str() == tk.as_str());
        if !found {
            ts = ts.push(tk.clone());
        }
    }
    ts
}

unsafe extern "C" fn with_forbiddens_ctx(tks: O, cc: O) -> O {
    unsafe {
        let (tks, cc) = (
            Array::<Str>::from_raw(tks),
            CacheableParserContext::from_raw(cc),
        );
        if cc.forbidden_tks().is_empty() {
            cc.with_forbidden_tks(tks).into_raw()
        } else {
            let merged = merge_forbidden_tks(cc.forbidden_tks().clone(), &tks);
            cc.with_forbidden_tks(merged).into_raw()
        }
    }
}

/// `withForbiddens tks p`.
pub fn with_forbiddens(tks: Array<Str>, p: Parser) -> Parser {
    adapt_cacheable_context(
        closure(with_forbiddens_ctx as *const (), 2, vec![tks.into_raw()]),
        p,
    )
}

unsafe extern "C" fn without_forbidden_ctx(cc: O) -> O {
    unsafe {
        CacheableParserContext::from_raw(cc)
            .with_forbidden_tks(Array::empty())
            .into_raw()
    }
}

/// `withoutForbidden p`.
pub fn without_forbidden(p: Parser) -> Parser {
    adapt_cacheable_context(closure(without_forbidden_ctx as *const (), 1, vec![]), p)
}

/// `eoiFn c s`.
pub fn eoi_fn(c: &ParserContext, s: ParserState) -> ParserState {
    if c.at_end_u(s.pos_val()) {
        s
    } else {
        s.mk_error(Str::new("expected end of file"))
    }
}

// ---------------------------------------------------------------------------------------------
// Token maps, Pratt parsing tables and categories

unsafe fn quick_cmp(a: O, b: O) -> core::cmp::Ordering {
    unsafe { slean_core::name::quick_cmp(a, b) }
}

/// `map.get? k` (all borrowed).
fn token_map_get(map: O, k: O) -> core::option::Option<O> {
    unsafe { slean_core::std_data::tree_map::get(quick_cmp, map, k) }
}

/// `TokenMap.insert map k v` (all owned).
pub unsafe fn token_map_insert(map: O, k: O, v: O) -> O {
    unsafe {
        let vs = match token_map_get(map, k) {
            None => lean_box(0),
            Some(vs) => {
                lean_inc(vs);
                vs
            }
        };
        slean_core::std_data::tree_map::insert(quick_cmp, k, cons_token(v, vs), map)
    }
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
    map: O,
    c: &ParserContext,
    s: ParserState,
    behavior: LeadingIdentBehavior,
) -> (ParserState, List<lean_abi::Obj>) {
    let (s, stx) = peek_token(c, s);
    let ident = unsafe { l_Lean_identKind };
    let found = |n: O| -> List<lean_abi::Obj> {
        match token_map_get(map, n) {
            Some(vs) => unsafe { borrowed(vs) },
            None => List::nil(),
        }
    };
    match stx {
        Err(s2) => (s2, List::nil()),
        Ok(stx) => match stx.view() {
            SyntaxView::Atom { val, .. } => {
                let n = Name::anonymous().mk_str(val.as_str());
                (s, found(n.as_raw()))
            }
            SyntaxView::Ident { val, .. } => match behavior {
                LeadingIdentBehavior::Default => (s, found(ident)),
                LeadingIdentBehavior::Symbol => match token_map_get(map, val.as_raw()) {
                    Some(vs) => (s, unsafe { borrowed(vs) }),
                    None => (s, found(ident)),
                },
                LeadingIdentBehavior::Both => match token_map_get(map, val.as_raw()) {
                    Some(vs) => {
                        let vs: List<lean_abi::Obj> = unsafe { borrowed(vs) };
                        if val.name_eq(&kind(ident)) {
                            (s, vs) // avoid running the same parsers twice
                        } else {
                            match token_map_get(map, ident) {
                                Some(vs2) => (s, vs.append(unsafe { borrowed(vs2) })),
                                None => (s, vs),
                            }
                        }
                    }
                    None => (s, found(ident)),
                },
            },
            SyntaxView::Node { kind: k, .. } => (s, found(k.as_raw())),
            SyntaxView::Missing => (s, List::nil()),
        },
    }
}

/// `categoryParserFn catName ctx s`.
pub fn category_parser_fn(cat_name: &Name, c: &ParserContext, s: ParserState) -> ParserState {
    unsafe {
        let ext = l_Lean_Parser_categoryParserFnExtension;
        let env = c.module().env().clone().into_raw();
        let async_mode = lean_ctor_get(ext, 2);
        let f = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
            l_Lean_Parser_categoryParserFn___closed__1,
            ext,
            env,
            async_mode,
            lean_box(0),
            0,
        );
        ParserState::from_raw(lean_apply_3(
            f,
            cat_name.clone().into_raw(),
            c.clone().into_raw(),
            s.into_raw(),
        ))
    }
}

unsafe extern "C" {
    /// `fun c => { c with prec }` (compiled Lean's lambda of `categoryParser`).
    fn l_Lean_Parser_categoryParser___lam__0(prec: O, cc: O) -> O;
}

/// `categoryParser catName prec`, built as Lean's compiled code builds it:
/// `adaptCacheableContextFn ({ · with prec }) (withCacheFn catName (categoryParserFn catName))`.
pub fn category_parser(cat_name: Name, prec: Nat) -> Parser {
    let with_prec = closure(
        l_Lean_Parser_categoryParser___lam__0 as *const (),
        2,
        vec![prec.into_raw()],
    );
    let run = parser_fn(
        l_Lean_Parser_categoryParserFn as *const (),
        vec![cat_name.clone().into_raw()],
    );
    let cached = parser_fn(
        crate::parser::types::l_Lean_Parser_withCacheFn as *const (),
        vec![cat_name.into_raw(), run.into_raw()],
    );
    parser_of(parser_fn(
        crate::parser::types::l_Lean_Parser_adaptCacheableContextFn as *const (),
        vec![with_prec.into_raw(), cached.into_raw()],
    ))
}

/// `termParser prec`.
pub fn term_parser(prec: Nat) -> Parser {
    category_parser(Name::of(&["term"]), prec)
}

// ---------------------------------------------------------------------------------------------
// Antiquotations

/// `checkNoImmediateColon`'s function.
pub fn check_no_immediate_colon_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let prev = s.stx_stack().back();
    if check_tail_no_ws(&prev) {
        let i = s.pos_val();
        if !c.at_end_u(i) && c.get_u(i) == b':' as u32 {
            return s.mk_unexpected_error(Str::new("unexpected ':'"), List::nil(), true);
        }
    }
    s
}

/// `setExpectedFn expected p c s`.
pub fn set_expected_fn(
    expected: &List<Str>,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = p.run(c, s);
    match s.error_msg().get() {
        Some(msg) => {
            let e = msg.clone().with_expected(expected.clone());
            s.with_error_msg(LOption::some(e))
        }
        None => s,
    }
}

unsafe extern "C" fn set_expected_fn_c(expected: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (e, p, c) = (
            List::<Str>::from_raw(expected),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        set_expected_fn(&e, &p, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `setExpected expected p`.
pub fn set_expected(expected: List<Str>, p: Parser) -> Parser {
    with_fn(
        |f| {
            parser_fn(
                set_expected_fn_c as *const (),
                vec![expected.into_raw(), f.into_raw()],
            )
        },
        p,
    )
}

/// `pushNone`'s function.
pub fn push_none_fn(s: ParserState) -> ParserState {
    let none = unsafe { Syntax::from_raw(l_Lean_mkNullNode(lean_mk_empty_array())) };
    s.push_syntax(none)
}

/// `antiquotNestedExpr`.
fn mk_antiquot_nested_expr() -> Parser {
    let p = andthen_chain(vec![
        symbol_no_antiquot(&Str::new("(")),
        dec_quot_depth(term_parser(nat(0))),
        symbol_no_antiquot(&Str::new(")")),
    ]);
    node(&Name::of(&["antiquotNestedExpr"]), &p)
}

/// `antiquotExpr`.
fn mk_antiquot_expr() -> Parser {
    let ident: Parser = unsafe { borrowed(l_Lean_Parser_identNoAntiquot) };
    let nested: Parser = unsafe { borrowed(l_Lean_Parser_antiquotNestedExpr) };
    orelse(
        &ident,
        &orelse(&symbol_no_antiquot(&Str::new("_")), &nested),
    )
}

/// `checkNoWsBefore >> symbolNoAntiquot "%" >> symbolNoAntiquot "$" >> checkNoWsBefore >> antiquotExpr`.
fn token_antiquot_parser() -> Parser {
    let ws = || check_no_ws_before(Str::new("no space before"));
    let antiquot_expr: Parser = unsafe { borrowed(l_Lean_Parser_antiquotExpr) };
    andthen_chain(vec![
        ws(),
        symbol_no_antiquot(&Str::new("%")),
        symbol_no_antiquot(&Str::new("$")),
        ws(),
        antiquot_expr,
    ])
}

/// `tokenAntiquotFn c s`.
pub fn token_antiquot_fn(c: &ParserContext, s: ParserState) -> ParserState {
    if s.has_error() {
        return s;
    }
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = token_antiquot_parser().r#fn().run(c, s);
    if s.has_error() {
        return s.restore(ini_sz, ini_pos);
    }
    s.mk_node(Name::of(&["token_antiquot"]), ini_sz - 1)
}

/// `tokenWithAntiquot`'s function.
pub fn token_with_antiquot_fn(f: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let s = f.run(c, s);
    // fast check that is false in most cases
    if c.get_u(s.pos_val()) == b'%' as u32 {
        token_antiquot_fn(c, s)
    } else {
        s
    }
}

unsafe extern "C" fn token_with_antiquot_fn_c(f: O, c: O, s: O) -> O {
    unsafe {
        let (f, c) = (Closure::from_raw(f), ParserContext::from_raw(c));
        token_with_antiquot_fn(&f, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `tokenWithAntiquot p`.
pub fn token_with_antiquot(p: Parser) -> Parser {
    with_fn(
        |f| parser_fn(token_with_antiquot_fn_c as *const (), vec![f.into_raw()]),
        p,
    )
}

/// `symbol sym`.
pub fn symbol(sym: &Str) -> Parser {
    token_with_antiquot(symbol_no_antiquot(sym))
}

/// `nonReservedSymbol sym includeIdent`.
pub fn non_reserved_symbol(sym: &Str, include_ident: bool) -> Parser {
    token_with_antiquot(non_reserved_symbol_no_antiquot(sym, include_ident))
}

/// `unicodeSymbol sym asciiSym preserveForPP`.
pub fn unicode_symbol(sym: &Str, ascii_sym: &Str) -> Parser {
    token_with_antiquot(unicode_symbol_no_antiquot(sym, ascii_sym))
}

/// `name₁ ++ name₂`.
fn name_append(a: Name, b: Name) -> Name {
    unsafe { Name::from_raw(l_Lean_Name_append(a.into_raw(), b.into_raw())) }
}

/// `setExpected [] "$" >> manyNoAntiquot (checkNoWsBefore "" >> "$") >> checkNoWsBefore "no space before spliced term"`.
/// `setExpected [] "$" >> manyNoAntiquot (checkNoWsBefore "" >> "$") >> checkNoWsBefore "no space before
/// spliced term"`, as its three parsers (the chain they start continues after them).
fn antiquot_prefix() -> Vec<Parser> {
    let dollar = symbol(&Str::new("$"));
    vec![
        set_expected(List::nil(), dollar.clone()),
        many_no_antiquot(&andthen(&check_no_ws_before(Str::new("")), &dollar)),
        check_no_ws_before(Str::new("no space before spliced term")),
    ]
}

/// `mkAntiquot name kind anonymous isPseudoKind`.
pub fn mk_antiquot(name: &Str, kind: &Name, anonymous: bool, is_pseudo_kind: bool) -> Parser {
    let mut k = kind.clone();
    if is_pseudo_kind {
        k = name_append(k, Name::of(&["pseudo"]));
    }
    let k = name_append(k, Name::of(&["antiquot"]));
    let name_p = andthen_chain(vec![
        check_no_ws_before(Str::new(&format!("no space before ':{}'", name.as_str()))),
        symbol(&Str::new(":")),
        non_reserved_symbol(name, false),
    ]);
    let name_p = node(&Name::of(&["antiquotName"]), &name_p);
    // if parsing the kind fails and `anonymous` is true, check that we're not ignoring a different
    // antiquotation kind via `noImmediateColon`
    let name_p = if anonymous {
        let cnic: Parser = unsafe { borrowed(l_Lean_Parser_checkNoImmediateColon) };
        let push_none: Parser = unsafe { borrowed(l_Lean_Parser_pushNone) };
        orelse(&name_p, &andthen(&cnic, &push_none))
    } else {
        name_p
    };
    // antiquotations are not part of the "standard" syntax, so hide "expected '$'" on error
    let antiquot_expr: Parser = unsafe { borrowed(l_Lean_Parser_antiquotExpr) };
    let mut parts = antiquot_prefix();
    parts.extend([antiquot_expr, name_p]);
    let body = andthen_chain(parts);
    leading_node(&k, &nat(MAX_PREC), &atomic(body))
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
    if c.get_u(s.pos_val()) == b'$' as u32 {
        // `antiquotBehavior` should not be `.merge`: antiquotation choice nodes are not useful here as
        // `antiquotP` is the strictly more general antiquotation than any in `p`.
        orelse_fn_core(antiquot_p, p, behavior, c, s)
    } else {
        p.run(c, s)
    }
}

unsafe extern "C" fn with_antiquot_fn_c(ap: O, p: O, behavior: O, c: O, s: O) -> O {
    unsafe {
        let (ap, p, c) = (
            Closure::from_raw(ap),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        with_antiquot_fn(
            &ap,
            &p,
            OrElseOnAntiquotBehavior::of(lean_unbox(behavior) as u8),
            &c,
            ParserState::from_raw(s),
        )
        .into_raw()
    }
}

fn with_antiquot_behavior(
    antiquot_p: &Parser,
    p: &Parser,
    behavior: OrElseOnAntiquotBehavior,
) -> Parser {
    Parser::mk(
        orelse_info(antiquot_p.info(), p.info()),
        parser_fn(
            with_antiquot_fn_c as *const (),
            vec![
                antiquot_p.r#fn().clone().into_raw(),
                p.r#fn().clone().into_raw(),
                lean_box(behavior as usize),
            ],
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
    parser_of(p.r#fn().clone())
}

/// `mkAntiquotSplice kind p suffix`.
pub fn mk_antiquot_splice(kind: &Name, p: &Parser, suffix: &Parser) -> Parser {
    let k = name_append(kind.clone(), Name::of(&["antiquot_scope"]));
    let mut parts = antiquot_prefix();
    parts.extend([
        symbol(&Str::new("[")),
        node(&self::kind(unsafe { l_Lean_nullKind }), p),
        symbol(&Str::new("]")),
        suffix.clone(),
    ]);
    let a = andthen_chain(parts);
    leading_node(&k, &nat(MAX_PREC), &atomic(a))
}

/// `withAntiquotSuffixSpliceFn kind suffix c s`.
fn with_antiquot_suffix_splice_fn(
    kind: &Name,
    suffix: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let ini_sz = s.stack_size();
    let ini_pos = s.pos().clone();
    let s = suffix.run(c, s);
    if s.has_error() {
        return s.restore(ini_sz, ini_pos);
    }
    let n = s.stx_stack().size();
    s.mk_node(
        name_append(kind.clone(), Name::of(&["antiquot_suffix_splice"])),
        n.saturating_sub(2),
    )
}

/// `withAntiquotSuffixSplice kind p suffix`'s function.
fn with_antiquot_suffix_splice_run(
    kind: &Name,
    p: &Closure,
    suffix: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = p.run(c, s);
    // fast check that is false in most cases
    if !s.has_error() && is_antiquots(&s.stx_stack().back()) {
        with_antiquot_suffix_splice_fn(kind, suffix, c, s)
    } else {
        s
    }
}

/// Lean's `withAntiquotSuffixSplice._lam_0`: `p`'s function, the kind, then the suffix's function fixed.
unsafe extern "C" fn with_antiquot_suffix_splice_run_c(p: O, kind: O, suffix: O, c: O, s: O) -> O {
    unsafe {
        let (k, p, suffix, c) = (
            Name::from_raw(kind),
            Closure::from_raw(p),
            Closure::from_raw(suffix),
            ParserContext::from_raw(c),
        );
        with_antiquot_suffix_splice_run(&k, &p, &suffix, &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withAntiquotSuffixSplice kind p suffix`.
pub fn with_antiquot_suffix_splice(kind: &Name, p: &Parser, suffix: &Parser) -> Parser {
    Parser::mk(
        andthen_info(p.info(), suffix.info()),
        parser_fn(
            with_antiquot_suffix_splice_run_c as *const (),
            vec![
                p.r#fn().clone().into_raw(),
                kind.clone().into_raw(),
                suffix.r#fn().clone().into_raw(),
            ],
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
pub fn node_with_antiquot(name: &Str, kind: &Name, p: &Parser, anonymous: bool) -> Parser {
    with_antiquot(&mk_antiquot(name, kind, anonymous, false), &node(kind, p))
}

/// `sepByElemParser p sep`.
pub fn sep_by_elem_parser(p: &Parser, sep: &Str) -> Parser {
    let suffix = symbol(&Str::new(&format!("{}*", trim_ascii(sep).as_str())));
    with_antiquot_splice_and_suffix(&Name::of(&["sepBy"]), p, &suffix)
}

/// `sepBy p sep psep allowTrailingSep`.
pub fn sep_by(p: &Parser, sep: &Str, psep: &Parser, allow_trailing_sep: bool) -> Parser {
    sep_by_no_antiquot(&sep_by_elem_parser(p, sep), psep, allow_trailing_sep)
}

/// `sepBy1 p sep psep allowTrailingSep`.
pub fn sep_by1(p: &Parser, sep: &Str, psep: &Parser, allow_trailing_sep: bool) -> Parser {
    sep_by1_no_antiquot(&sep_by_elem_parser(p, sep), psep, allow_trailing_sep)
}

/// `mkResult s iniSz`.
fn mk_result(s: ParserState, ini_sz: usize) -> ParserState {
    if s.stack_size() == ini_sz + 1 {
        s
    } else {
        s.mk_node(kind(unsafe { l_Lean_nullKind }), ini_sz)
    }
}

/// The fields of `PrattParsingTables` (borrowed).
struct Tables<'a> {
    leading_table: O,
    leading_parsers: &'a List<lean_abi::Prod<Parser, Nat>>,
    trailing_table: O,
    trailing_parsers: &'a List<lean_abi::Prod<Parser, Nat>>,
}

fn tables_of(t: O) -> Tables<'static> {
    unsafe {
        let f = lean_ctor_obj_cptr(t) as *const O;
        Tables {
            leading_table: *f,
            leading_parsers: view(&*f.add(1)),
            trailing_table: *f.add(2),
            trailing_parsers: view(&*f.add(3)),
        }
    }
}

/// `toString kind` of a `Name`.
fn name_to_string(n: &Name) -> Str {
    unsafe { Str::from_raw(l_Lean_Name_toString(n.clone().into_raw(), 1)) }
}

/// The `Parser × Nat` list of `indexed`'s result, typed.
fn as_parser_list(l: List<lean_abi::Obj>) -> List<lean_abi::Prod<Parser, Nat>> {
    unsafe { List::from_raw(l.into_raw()) }
}

/// `leadingParserAux kind tables behavior c s`.
pub fn leading_parser_aux(
    kind: &Name,
    tables: O,
    behavior: LeadingIdentBehavior,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let t = tables_of(tables);
    let ini_sz = s.stack_size();
    let (s, ps) = indexed(t.leading_table, c, s, behavior);
    if s.has_error() {
        return s;
    }
    let ps = t.leading_parsers.clone().append(as_parser_list(ps));
    if ps.is_nil() {
        // if there are no applicable parsers, consume the leading token and flag it as unexpected at this position
        let k = name_to_string(kind);
        let s = token_fn(&List::from_vec(vec![k.clone()]), c, s);
        if s.has_error() {
            return s;
        }
        return s.mk_unexpected_token_error(k, pos(0));
    }
    let s = longest_match_fn(None, &ps, c, s);
    mk_result(s, ini_sz)
}

unsafe extern "C" fn leading_parser_aux_c(kind: O, tables: O, behavior: O, c: O, s: O) -> O {
    unsafe {
        let (k, c) = (Name::from_raw(kind), ParserContext::from_raw(c));
        let r = leading_parser_aux(
            &k,
            tables,
            LeadingIdentBehavior::of(lean_unbox(behavior) as u8),
            &c,
            ParserState::from_raw(s),
        );
        lean_dec(tables);
        r.into_raw()
    }
}

/// `leadingParser kind tables behavior antiquotParser c s`.
pub unsafe fn leading_parser(
    kind: &Name,
    tables: O,
    behavior: LeadingIdentBehavior,
    antiquot_parser: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    // Do not backtrack into the category after a category antiquotation, as that would run *all*
    // parsers of the category, and trailing parsers will later be applied anyway.
    if c.get_u(s.pos_val()) == b'$' as u32 {
        let aux = unsafe {
            lean_inc(tables);
            parser_fn(
                leading_parser_aux_c as *const (),
                vec![kind.clone().into_raw(), tables, lean_box(behavior as usize)],
            )
        };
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
    tables: O,
    left: &Syntax,
    ps: List<lean_abi::Prod<Parser, Nat>>,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let t = tables_of(tables);
    longest_match_fn(Some(left), &ps.append(t.trailing_parsers.clone()), c, s)
}

/// `trailingLoop tables c s`.
pub fn trailing_loop(tables: O, c: &ParserContext, mut s: ParserState) -> ParserState {
    let t = tables_of(tables);
    loop {
        let ini_sz = s.stack_size();
        let ini_pos = s.pos().clone();
        let (s1, ps) = indexed(t.trailing_table, c, s, LeadingIdentBehavior::Default);
        if s1.has_error() {
            // Discard token parse errors and break the trailing loop instead.
            // The error will be flagged when the next leading position is parsed, unless the token
            // is in fact valid there (e.g. EOI at command level, no-longer forbidden token)
            return s1.restore(ini_sz, ini_pos);
        }
        if ps.is_nil() && t.trailing_parsers.is_nil() {
            return s1; // no available trailing parser
        }
        let left = s1.stx_stack().back();
        let s2 = s1.pop_syntax();
        let s3 = trailing_loop_step(tables, &left, as_parser_list(ps), c, s2);
        if s3.has_error() {
            // Discard non-consuming parse errors and break the trailing loop instead, restoring `left`.
            // This is necessary for fallback parsers like `app` that pretend to be always applicable.
            return if s3.pos().nat_eq(&ini_pos) {
                s3.restore(ini_sz - 1, ini_pos).push_syntax(left)
            } else {
                s3
            };
        }
        s = s3;
    }
}

/// `prattParser kind tables behavior antiquotParser c s`.
pub unsafe fn pratt_parser(
    kind: &Name,
    tables: O,
    behavior: LeadingIdentBehavior,
    antiquot_parser: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let s = unsafe { leading_parser(kind, tables, behavior, antiquot_parser, c, s) };
    if s.has_error() {
        s
    } else {
        trailing_loop(tables, c, s)
    }
}

/// `fieldIdxFn c s`.
pub fn field_idx_fn(c: &ParserContext, s: ParserState) -> ParserState {
    let init_stack_sz = s.stack_size();
    let ini_pos = s.pos_val();
    let curr = c.get_u(ini_pos);
    if is_digit(curr) && curr != b'0' as u32 {
        let s = take_while_fn(CharPred::Rust(is_digit), c, s);
        mk_node_token(kref(&raw const l_Lean_fieldIdxKind), ini_pos, true, c, s)
    } else {
        s.mk_error_at(Str::new("field index"), pos(ini_pos), Some(init_stack_sz))
    }
}

// ---------------------------------------------------------------------------------------------
// Syntax.foldArgsM / foldArgs / forArgsM

/// `s.foldArgsM f b` in the monad of `bind`/`pure` (`inst` the `Monad` instance).
pub unsafe fn fold_args_m(inst: O, s: O, f: O, b: O) -> O {
    unsafe {
        let args = l_Lean_Syntax_getArgs(s);
        let r = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(
            inst,
            flip_closure(f),
            args,
            lean_box(0),
            lean_box(lean_array_size(args)),
            b,
        );
        lean_dec(args);
        r
    }
}

unsafe extern "C" {
    fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(
        inst: O,
        f: O,
        arr: O,
        i: O,
        stop: O,
        b: O,
    ) -> O;
}

/// `flip f` (owned `f`).
unsafe fn flip_closure(f: O) -> O {
    closure(flip_fn as *const (), 3, vec![f]).into_raw()
}

unsafe extern "C" fn flip_fn(f: O, b: O, a: O) -> O {
    unsafe { lean_apply_2(f, a, b) }
}

// ---------------------------------------------------------------------------------------------
// C entry points (to be generated: PORT-DESIGN.md, `calls`)

/// An entry point compiled Lean code calls: Lean's original when the port is off, else `$body`.
macro_rules! entry {
    // `O` is forwarded as the token itself: slean_leanobj::entry! picks its object arm (results
    // compared by value in check mode) by matching it, which a captured `$r:ty` never does.
    ($name:literal, fn $sym:ident($($a:ident : $t:ty),*) -> O, owned [$($o:ident),*], $body:expr) => {
        slean_leanobj::entry!(MODULE, $name, fn $sym($($a: $t),*) -> O, owned [$($o),*], $body);
    };
    ($name:literal, fn $sym:ident($($a:ident : $t:ty),*) -> $r:ty, owned [$($o:ident),*], $body:expr) => {
        slean_leanobj::entry!(MODULE, $name, fn $sym($($a: $t),*) -> $r, owned [$($o),*], $body);
    };
}

/// A `_boxed` wrapper: owned boxed arguments; `$b` are released after the call, scalar results
/// boxed with `$boxr`.
macro_rules! boxed {
    ($boxed:ident = $call:expr; [$($a:ident),*] release [$($bor:ident),*] $(| $boxr:path)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O),*) -> O {
            unsafe {
                let r = $call;
                $(lean_dec($bor);)*
                $( let r = $boxr(r as _); )?
                r
            }
        }
    };
}

fn box_u8(v: u8) -> O {
    lean_box(v as usize)
}
fn ub(o: O) -> u8 {
    lean_unbox(o) as u8
}
#[inline(always)]
unsafe fn own<T: Handle>(o: O) -> T {
    unsafe { T::from_raw(o) }
}
#[inline(always)]
unsafe fn bor<T: Handle>(o: &O) -> &T {
    unsafe { view(o) }
}
fn st(o: O) -> ParserState {
    unsafe { ParserState::from_raw(o) }
}
fn ctx(o: O) -> ParserContext {
    unsafe { ParserContext::from_raw(o) }
}
fn usz(o: O) -> usize {
    unsafe { view::<Nat>(&o).val() }
}

/// `elim`/`ctorElim` of an enumeration: `motive`-erased, returns the (borrowed) minor premise.
unsafe fn elim_minor(h: O) -> O {
    unsafe {
        lean_inc(h);
        h
    }
}

macro_rules! enum_elims {
    ($($elim:ident, $elim_b:ident, $red:ident, $red_b:ident;)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $elim(_m: O, _t: u8, _h: O, k: O) -> O { unsafe { elim_minor(k) } }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $elim_b(m: O, t: O, h: O, k: O) -> O {
            unsafe { let r = elim_minor(k); lean_dec(m); lean_dec(t); lean_dec(h); lean_dec(k); r }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red(k: O) -> O { unsafe { elim_minor(k) } }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red_b(k: O) -> O { k }
    )*};
}

enum_elims! {
    l_Lean_Parser_LeadingIdentBehavior_both_elim, l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed, l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg, l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed;
    l_Lean_Parser_LeadingIdentBehavior_default_elim, l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed, l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg, l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed;
    l_Lean_Parser_LeadingIdentBehavior_symbol_elim, l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed, l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg, l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed;
    l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim, l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___boxed, l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg, l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg___boxed;
    l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim, l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___boxed, l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg, l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg___boxed;
    l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim, l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___boxed, l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg, l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg___boxed;
}

/// `ctorElim` (`motive`, `ctorIdx`, `t`, `h`, `k`): returns `k` (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_LeadingIdentBehavior_ctorElim(
    _m: O,
    _i: O,
    _t: u8,
    _h: O,
    k: O,
) -> O {
    unsafe { elim_minor(k) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed(
    m: O,
    i: O,
    t: O,
    h: O,
    k: O,
) -> O {
    unsafe {
        let r = elim_minor(k);
        for x in [m, i, t, h, k] {
            lean_dec(x);
        }
        r
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(k: O) -> O {
    unsafe { elim_minor(k) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed(k: O) -> O {
    k
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(
    _m: O,
    _i: O,
    _t: u8,
    _h: O,
    k: O,
) -> O {
    unsafe { elim_minor(k) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___boxed(
    m: O,
    i: O,
    t: O,
    h: O,
    k: O,
) -> O {
    unsafe {
        let r = elim_minor(k);
        for x in [m, i, t, h, k] {
            lean_dec(x);
        }
        r
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(k: O) -> O {
    unsafe { elim_minor(k) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg___boxed(
    k: O,
) -> O {
    k
}

entry!("Lean.Parser.ParserContext.mkEmptySubstringAt", fn l_Lean_Parser_ParserContext_mkEmptySubstringAt(c: O, p: O) -> O, owned [p],
    { let p = own::<PosRaw>(p); mk_empty_substring_at(bor(&c), p.val()).into_raw() });
boxed!(l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed = l_Lean_Parser_ParserContext_mkEmptySubstringAt(c, p); [c, p] release [c]);

entry!("Lean.Parser.ParserState.keepLatest", fn l_Lean_Parser_ParserState_keepLatest(s: O, n: O) -> O, owned [s],
    keep_latest(st(s), usz(n)).into_raw());
boxed!(l_Lean_Parser_ParserState_keepLatest___boxed = l_Lean_Parser_ParserState_keepLatest(s, n); [s, n] release [n]);
entry!("Lean.Parser.ParserState.replaceLongest", fn l_Lean_Parser_ParserState_replaceLongest(s: O, n: O) -> O, owned [s],
    keep_latest(st(s), usz(n)).into_raw());
boxed!(l_Lean_Parser_ParserState_replaceLongest___boxed = l_Lean_Parser_ParserState_replaceLongest(s, n); [s, n] release [n]);
entry!("Lean.Parser.ParserState.keepNewError", fn l_Lean_Parser_ParserState_keepNewError(s: O, n: O) -> O, owned [s],
    keep_new_error(st(s), usz(n)).into_raw());
boxed!(l_Lean_Parser_ParserState_keepNewError___boxed = l_Lean_Parser_ParserState_keepNewError(s, n); [s, n] release [n]);
entry!("Lean.Parser.ParserState.keepPrevError", fn l_Lean_Parser_ParserState_keepPrevError(s: O, n: O, p: O, e: O, l: O) -> O, owned [s, p, e, l],
    keep_prev_error(st(s), usz(n), own(p), own(e), own(l)).into_raw());
boxed!(l_Lean_Parser_ParserState_keepPrevError___boxed = l_Lean_Parser_ParserState_keepPrevError(s, n, p, e, l); [s, n, p, e, l] release [n]);
entry!("Lean.Parser.ParserState.keepTop", fn l_Lean_Parser_ParserState_keepTop(s: O, n: O) -> O, owned [s],
    keep_top(own(s), usz(n)).into_raw());
boxed!(l_Lean_Parser_ParserState_keepTop___boxed = l_Lean_Parser_ParserState_keepTop(s, n); [s, n] release [n]);
entry!("Lean.Parser.ParserState.mergeErrors", fn l_Lean_Parser_ParserState_mergeErrors(s: O, n: O, e: O) -> O, owned [s, e],
    { let e = own::<Error>(e); merge_errors(st(s), usz(n), &e).into_raw() });
boxed!(l_Lean_Parser_ParserState_mergeErrors___boxed = l_Lean_Parser_ParserState_mergeErrors(s, n, e); [s, n, e] release [n]);

entry!("Lean.Parser.TokenMap.insert", fn l_Lean_Parser_TokenMap_insert(_a: O, m: O, k: O, v: O) -> O, owned [m, k, v],
    token_map_insert(m, k, v));
entry!("Lean.Parser.TokenMap.insert._redArg", fn l_Lean_Parser_TokenMap_insert___redArg(m: O, k: O, v: O) -> O, owned [m, k, v],
    token_map_insert(m, k, v));
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instEmptyCollection(_a: O) -> O {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instEmptyCollection___redArg() -> O {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed(u: O) -> O {
    unsafe { lean_dec(u) };
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instInhabited(_a: O) -> O {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instInhabited___redArg() -> O {
    lean_box(1)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instInhabited___redArg___boxed(u: O) -> O {
    unsafe { lean_dec(u) };
    lean_box(1)
}

unsafe extern "C" {
    fn l_Std_DTreeMap_Internal_Impl_forInStep___redArg(inst: O, f: O, init: O, t: O) -> O;
}

/// `fun k v acc => f (k, v) acc` (owned).
unsafe extern "C" fn for_in_pair(f: O, k: O, v: O, acc: O) -> O {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, k);
        lean_ctor_set(p, 1, v);
        lean_apply_2(f, p, acc)
    }
}

/// `fun step => pure step.value` (owned).
unsafe extern "C" fn for_in_value(pure: O, step: O) -> O {
    unsafe {
        let a = lean_ctor_get(step, 0);
        lean_inc(a);
        lean_dec(step);
        lean_apply_2(pure, lean_box(0), a)
    }
}

/// The `ForIn` instance's `forIn` (`Std.TreeMap`'s, over `Name × List α`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1(
    _m: O,
    _a: O,
    inst: O,
    _b: O,
    t: O,
    init: O,
    f: O,
) -> O {
    unsafe {
        let bind = lean_ctor_get(inst, 1);
        lean_inc(bind);
        let pure = lean_ctor_get(lean_ctor_get(inst, 0), 1);
        lean_inc(pure);
        let g = closure(for_in_pair as *const (), 4, vec![f]).into_raw();
        let x = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(inst, g, init, t);
        let k = closure(for_in_value as *const (), 2, vec![pure]).into_raw();
        lean_apply_4(bind, lean_box(0), lean_box(0), x, k)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(
    inst: O,
) -> O {
    closure(
        l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1 as *const (),
        7,
        vec![lean_box(0), lean_box(0), inst],
    )
    .into_raw()
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_TokenMap_instForInProdNameListOfMonad(
    _a: O,
    _b: O,
    inst: O,
) -> O {
    unsafe { l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(inst) }
}

entry!("Lean.Parser.andthen", fn l_Lean_Parser_andthen(p: O, q: O) -> O, owned [p, q],
    { let (p, q) = (own::<Parser>(p), own::<Parser>(q)); andthen(&p, &q).into_raw() });
entry!("Lean.Parser.andthenFn", fn l_Lean_Parser_andthenFn(p: O, q: O, c: O, s: O) -> O, owned [p, q, c, s],
    andthen_fn_c(p, q, c, s));
entry!("Lean.Parser.andthenInfo", fn l_Lean_Parser_andthenInfo(p: O, q: O) -> O, owned [p, q],
    { let (p, q) = (own::<ParserInfo>(p), own::<ParserInfo>(q)); andthen_info(&p, &q).into_raw() });
entry!("Lean.Parser.anyOfFn", fn l_Lean_Parser_anyOfFn(ps: O, c: O, s: O) -> O, owned [ps, c, s], any_of_fn_c(ps, c, s));
entry!("Lean.Parser.atomic", fn l_Lean_Parser_atomic(p: O) -> O, owned [p], atomic(own(p)).into_raw());
entry!("Lean.Parser.atomicFn", fn l_Lean_Parser_atomicFn(p: O, c: O, s: O) -> O, owned [p, c, s], atomic_fn_c(p, c, s));
entry!("Lean.Parser.binNumberFn", fn l_Lean_Parser_binNumberFn(sp: O, ws: u8, c: O, s: O) -> O, owned [sp, c, s],
    { let c = ctx(c); let r = bin_number_fn(usz(sp), ws != 0, &c, st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_binNumberFn___boxed = l_Lean_Parser_binNumberFn(sp, ub(ws), c, s); [sp, ws, c, s] release []);
entry!("Lean.Parser.categoryParser", fn l_Lean_Parser_categoryParser(n: O, p: O) -> O, owned [n, p],
    category_parser(own(n), own(p)).into_raw());
entry!("Lean.Parser.categoryParserFn", fn l_Lean_Parser_categoryParserFn(n: O, c: O, s: O) -> O, owned [n, c, s],
    { let (n, c) = (own::<Name>(n), ctx(c)); category_parser_fn(&n, &c, st(s)).into_raw() });
entry!("Lean.Parser.chFn", fn l_Lean_Parser_chFn(ch: u32, ws: u8, c: O, s: O) -> O, owned [c, s],
{
    // the predicate and the message are built on each call, as Lean's chFn does
    let msg = format!("'{}'", char::from_u32(ch).unwrap_or('A'));
    let pred = closure(ch_eq as *const (), 2, vec![lean_box(ch as usize)]);
    let sat = parser_fn(satisfy_fn_c as *const (), vec![pred.into_raw(), Str::new(&msg).into_raw()]);
    raw_fn_c(sat.into_raw(), lean_box(ws as usize), c, s)
});
boxed!(l_Lean_Parser_chFn___boxed = l_Lean_Parser_chFn(lean_unbox_uint32(ch), ub(ws), c, s); [ch, ws, c, s] release []);
entry!("Lean.Parser.charLitFn", fn l_Lean_Parser_charLitFn(c: O, s: O) -> O, owned [c, s], char_lit_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.charLitFnAux", fn l_Lean_Parser_charLitFnAux(sp: O, c: O, s: O) -> O, owned [sp, c, s],
    { let r = char_lit_fn_aux(usz(sp), &ctx(c), st(s)); lean_dec(sp); r.into_raw() });

macro_rules! str_parser_entry {
    ($name:literal, $sym:ident, $f:ident) => {
        entry!($name, fn $sym(msg: O) -> O, owned [msg], $f(own(msg)).into_raw());
    };
}
macro_rules! str_fn_entry {
    ($name:literal, $sym:ident, $c:ident) => {
        entry!($name, fn $sym(msg: O, c: O, s: O) -> O, owned [msg, c, s], $c(msg, c, s));
    };
}

str_parser_entry!(
    "Lean.Parser.checkColEq",
    l_Lean_Parser_checkColEq,
    check_col_eq
);
str_fn_entry!(
    "Lean.Parser.checkColEqFn",
    l_Lean_Parser_checkColEqFn,
    check_col_eq_fn_c
);
str_parser_entry!(
    "Lean.Parser.checkColGe",
    l_Lean_Parser_checkColGe,
    check_col_ge
);
str_fn_entry!(
    "Lean.Parser.checkColGeFn",
    l_Lean_Parser_checkColGeFn,
    check_col_ge_fn_c
);
str_parser_entry!(
    "Lean.Parser.checkColGt",
    l_Lean_Parser_checkColGt,
    check_col_gt
);
str_fn_entry!(
    "Lean.Parser.checkColGtFn",
    l_Lean_Parser_checkColGtFn,
    check_col_gt_fn_c
);
str_parser_entry!(
    "Lean.Parser.checkLineEq",
    l_Lean_Parser_checkLineEq,
    check_line_eq
);
str_fn_entry!(
    "Lean.Parser.checkLineEqFn",
    l_Lean_Parser_checkLineEqFn,
    check_line_eq_fn_c
);
str_parser_entry!(
    "Lean.Parser.checkWsBefore",
    l_Lean_Parser_checkWsBefore,
    check_ws_before
);
str_parser_entry!(
    "Lean.Parser.checkNoWsBefore",
    l_Lean_Parser_checkNoWsBefore,
    check_no_ws_before
);
str_parser_entry!(
    "Lean.Parser.checkLinebreakBefore",
    l_Lean_Parser_checkLinebreakBefore,
    check_linebreak_before
);
str_parser_entry!("Lean.Parser.error", l_Lean_Parser_error, error);

/// `xxxFn (errorMsg) : ParserFn` taking `c` borrowed, with the `_boxed` and `_redArg` forms.
macro_rules! msg_fn_entries {
    ($name:literal, $sym:ident, $boxed:ident, $red:ident, $f:ident) => {
        entry!($name, fn $sym(msg: O, _c: O, s: O) -> O, owned [msg, s], $f(own(msg), st(s)).into_raw());
        boxed!($boxed = $sym(msg, c, s); [msg, c, s] release [c]);
        entry!($name, fn $red(msg: O, s: O) -> O, owned [msg, s], $f(own(msg), st(s)).into_raw());
    };
}
msg_fn_entries!(
    "Lean.Parser.checkWsBeforeFn",
    l_Lean_Parser_checkWsBeforeFn,
    l_Lean_Parser_checkWsBeforeFn___boxed,
    l_Lean_Parser_checkWsBeforeFn___redArg,
    check_ws_before_fn
);
msg_fn_entries!(
    "Lean.Parser.checkNoWsBeforeFn",
    l_Lean_Parser_checkNoWsBeforeFn,
    l_Lean_Parser_checkNoWsBeforeFn___boxed,
    l_Lean_Parser_checkNoWsBeforeFn___redArg,
    check_no_ws_before_fn
);
msg_fn_entries!(
    "Lean.Parser.checkLinebreakBeforeFn",
    l_Lean_Parser_checkLinebreakBeforeFn,
    l_Lean_Parser_checkLinebreakBeforeFn___boxed,
    l_Lean_Parser_checkLinebreakBeforeFn___redArg,
    check_linebreak_before_fn
);
msg_fn_entries!(
    "Lean.Parser.errorFn",
    l_Lean_Parser_errorFn,
    l_Lean_Parser_errorFn___boxed,
    l_Lean_Parser_errorFn___redArg,
    error_fn
);

entry!("Lean.Parser.checkLhsPrec", fn l_Lean_Parser_checkLhsPrec(p: O) -> O, owned [p], check_lhs_prec(own(p)).into_raw());
entry!("Lean.Parser.checkLhsPrecFn", fn l_Lean_Parser_checkLhsPrecFn(p: O, _c: O, s: O) -> O, owned [s],
    check_lhs_prec_fn(bor(&p), st(s)).into_raw());
boxed!(l_Lean_Parser_checkLhsPrecFn___boxed = l_Lean_Parser_checkLhsPrecFn(p, c, s); [p, c, s] release [p, c]);
entry!("Lean.Parser.checkLhsPrecFn._redArg", fn l_Lean_Parser_checkLhsPrecFn___redArg(p: O, s: O) -> O, owned [s],
    check_lhs_prec_fn(bor(&p), st(s)).into_raw());
boxed!(l_Lean_Parser_checkLhsPrecFn___redArg___boxed = l_Lean_Parser_checkLhsPrecFn___redArg(p, s); [p, s] release [p]);
entry!("Lean.Parser.checkPrec", fn l_Lean_Parser_checkPrec(p: O) -> O, owned [p], check_prec(own(p)).into_raw());
entry!("Lean.Parser.checkPrecFn", fn l_Lean_Parser_checkPrecFn(p: O, c: O, s: O) -> O, owned [s],
    check_prec_fn(bor(&p), bor(&c), st(s)).into_raw());
boxed!(l_Lean_Parser_checkPrecFn___boxed = l_Lean_Parser_checkPrecFn(p, c, s); [p, c, s] release [p, c]);
entry!("Lean.Parser.checkStackTop", fn l_Lean_Parser_checkStackTop(p: O, msg: O) -> O, owned [p, msg],
    check_stack_top(own(p), own(msg)).into_raw());
entry!("Lean.Parser.checkStackTopFn", fn l_Lean_Parser_checkStackTopFn(p: O, msg: O, _c: O, s: O) -> O, owned [p, msg, s],
    { let p = own::<Closure>(p); check_stack_top_fn(&p, own(msg), st(s)).into_raw() });
boxed!(l_Lean_Parser_checkStackTopFn___boxed = l_Lean_Parser_checkStackTopFn(p, msg, c, s); [p, msg, c, s] release [c]);
entry!("Lean.Parser.checkStackTopFn._redArg", fn l_Lean_Parser_checkStackTopFn___redArg(p: O, msg: O, s: O) -> O, owned [p, msg, s],
    { let p = own::<Closure>(p); check_stack_top_fn(&p, own(msg), st(s)).into_raw() });
entry!("Lean.Parser.checkTailLinebreak", fn l_Lean_Parser_checkTailLinebreak(x: O) -> u8, owned [], check_tail_linebreak(bor(&x)) as u8);
boxed!(l_Lean_Parser_checkTailLinebreak___boxed = l_Lean_Parser_checkTailLinebreak(x); [x] release [x] | box_u8);
entry!("Lean.Parser.checkTailNoWs", fn l_Lean_Parser_checkTailNoWs(x: O) -> u8, owned [], check_tail_no_ws(bor(&x)) as u8);
boxed!(l_Lean_Parser_checkTailNoWs___boxed = l_Lean_Parser_checkTailNoWs(x); [x] release [x] | box_u8);
entry!("Lean.Parser.checkTailWs", fn l_Lean_Parser_checkTailWs(x: O) -> u8, owned [], check_tail_ws(bor(&x)) as u8);
boxed!(l_Lean_Parser_checkTailWs___boxed = l_Lean_Parser_checkTailWs(x); [x] release [x] | box_u8);
entry!("Lean.Parser.dbgTraceState", fn l_Lean_Parser_dbgTraceState(l: O, p: O) -> O, owned [l, p], dbg_trace_state(own(l), own(p)).into_raw());
entry!("Lean.Parser.dbgTraceStateFn", fn l_Lean_Parser_dbgTraceStateFn(l: O, p: O, c: O, s: O) -> O, owned [l, p, c, s],
    dbg_trace_state_fn_c(l, p, c, s));
entry!("Lean.Parser.decQuotDepth", fn l_Lean_Parser_decQuotDepth(p: O) -> O, owned [p], dec_quot_depth(own(p)).into_raw());
entry!("Lean.Parser.incQuotDepth", fn l_Lean_Parser_incQuotDepth(p: O) -> O, owned [p], inc_quot_depth(own(p)).into_raw());
entry!("Lean.Parser.decimalNumberFn", fn l_Lean_Parser_decimalNumberFn(sp: O, ws: u8, c: O, s: O) -> O, owned [sp, c, s],
    { let r = decimal_number_fn(usz(sp), ws != 0, &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_decimalNumberFn___boxed = l_Lean_Parser_decimalNumberFn(sp, ub(ws), c, s); [sp, ws, c, s] release []);
entry!("Lean.Parser.eoiFn", fn l_Lean_Parser_eoiFn(c: O, s: O) -> O, owned [s], eoi_fn(bor(&c), st(s)).into_raw());
boxed!(l_Lean_Parser_eoiFn___boxed = l_Lean_Parser_eoiFn(c, s); [c, s] release [c]);
entry!("Lean.Parser.errorAtSavedPos", fn l_Lean_Parser_errorAtSavedPos(msg: O, d: u8) -> O, owned [msg],
    error_at_saved_pos(own(msg), d != 0).into_raw());
boxed!(l_Lean_Parser_errorAtSavedPos___boxed = l_Lean_Parser_errorAtSavedPos(msg, ub(d)); [msg, d] release []);
entry!("Lean.Parser.errorAtSavedPosFn", fn l_Lean_Parser_errorAtSavedPosFn(msg: O, d: u8, c: O, s: O) -> O, owned [msg, c, s],
    error_at_saved_pos_fn(own(msg), d != 0, &ctx(c), st(s)).into_raw());
boxed!(l_Lean_Parser_errorAtSavedPosFn___boxed = l_Lean_Parser_errorAtSavedPosFn(msg, ub(d), c, s); [msg, d, c, s] release []);
entry!("Lean.Parser.expectTokenFn", fn l_Lean_Parser_expectTokenFn(k: O, d: O, c: O, s: O) -> O, owned [d, c, s],
    { let d = own::<Str>(d); expect_token_fn(k, &d, &ctx(c), st(s)).into_raw() });
boxed!(l_Lean_Parser_expectTokenFn___boxed = l_Lean_Parser_expectTokenFn(k, d, c, s); [k, d, c, s] release [k]);
entry!("Lean.Parser.fieldIdxFn", fn l_Lean_Parser_fieldIdxFn(c: O, s: O) -> O, owned [c, s], field_idx_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.finishCommentBlock", fn l_Lean_Parser_finishCommentBlock(pm: u8, n: O, c: O, s: O) -> O, owned [n, s],
    { let r = finish_comment_block(pm != 0, usz(n), bor(&c), st(s)); lean_dec(n); r.into_raw() });
boxed!(l_Lean_Parser_finishCommentBlock___boxed = l_Lean_Parser_finishCommentBlock(ub(pm), n, c, s); [pm, n, c, s] release [c]);
entry!("Lean.Parser.hexDigitFn", fn l_Lean_Parser_hexDigitFn(c: O, s: O) -> O, owned [s], hex_digit_fn(bor(&c), st(s)).into_raw());
boxed!(l_Lean_Parser_hexDigitFn___boxed = l_Lean_Parser_hexDigitFn(c, s); [c, s] release [c]);
entry!("Lean.Parser.hexNumberFn", fn l_Lean_Parser_hexNumberFn(sp: O, ws: u8, k: O, c: O, s: O) -> O, owned [sp, k, c, s],
    { let r = hex_number_fn(usz(sp), ws != 0, bor(&k), &ctx(c), st(s)); lean_dec(sp); lean_dec(k); r.into_raw() });
boxed!(l_Lean_Parser_hexNumberFn___boxed = l_Lean_Parser_hexNumberFn(sp, ub(ws), k, c, s); [sp, ws, k, c, s] release []);
entry!("Lean.Parser.hexnumFn", fn l_Lean_Parser_hexnumFn(c: O, s: O) -> O, owned [c, s], hexnum_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.hygieneInfoFn", fn l_Lean_Parser_hygieneInfoFn(c: O, s: O) -> O, owned [s], hygiene_info_fn(bor(&c), st(s)).into_raw());
boxed!(l_Lean_Parser_hygieneInfoFn___boxed = l_Lean_Parser_hygieneInfoFn(c, s); [c, s] release [c]);
entry!("Lean.Parser.identEq", fn l_Lean_Parser_identEq(id: O) -> O, owned [id],
    Parser::mk(mk_atomic_info("ident"), parser_fn(ident_eq_fn_c as *const (), vec![id])).into_raw());
entry!("Lean.Parser.identEqFn", fn l_Lean_Parser_identEqFn(id: O, c: O, s: O) -> O, owned [id, c, s], ident_eq_fn_c(id, c, s));
entry!("Lean.Parser.identFn", fn l_Lean_Parser_identFn(c: O, s: O) -> O, owned [c, s], ident_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.identFnAux", fn l_Lean_Parser_identFnAux(sp: O, tk: O, r: O, ws: u8, c: O, s: O) -> O, owned [sp, r, c, s],
    { let x = ident_fn_aux(usz(sp), bor(&tk), own(r), ws != 0, &ctx(c), st(s)); lean_dec(sp); x.into_raw() });
boxed!(l_Lean_Parser_identFnAux___boxed = l_Lean_Parser_identFnAux(sp, tk, r, ub(ws), c, s); [sp, tk, r, ws, c, s] release [tk]);

/// `(s, list)` as a Lean pair.
fn pair(a: O, b: O) -> O {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, a);
        lean_ctor_set(p, 1, b);
        p
    }
}
entry!("Lean.Parser.indexed", fn l_Lean_Parser_indexed(_a: O, m: O, c: O, s: O, b: u8) -> O, owned [c, s],
    { let (s, l) = indexed(m, &ctx(c), st(s), LeadingIdentBehavior::of(b)); pair(s.into_raw(), l.into_raw()) });
boxed!(l_Lean_Parser_indexed___boxed = l_Lean_Parser_indexed(a, m, c, s, ub(b)); [a, m, c, s, b] release [m]);
entry!("Lean.Parser.indexed._redArg", fn l_Lean_Parser_indexed___redArg(m: O, c: O, s: O, b: u8) -> O, owned [c, s],
    { let (s, l) = indexed(m, &ctx(c), st(s), LeadingIdentBehavior::of(b)); pair(s.into_raw(), l.into_raw()) });
boxed!(l_Lean_Parser_indexed___redArg___boxed = l_Lean_Parser_indexed___redArg(m, c, s, ub(b)); [m, c, s, b] release [m]);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instBEqLeadingIdentBehavior_beq(a: u8, b: u8) -> u8 {
    (a == b) as u8
}
boxed!(l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed = l_Lean_Parser_instBEqLeadingIdentBehavior_beq(ub(a), ub(b)); [a, b] release [] | box_u8);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(a: u8, b: u8) -> u8 {
    (a == b) as u8
}
boxed!(l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(ub(a), ub(b)); [a, b] release [] | box_u8);

/// The derived `BEq`/`DecidableEq RecoveryContext` (both borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instBEqRecoveryContext_beq(a: O, b: O) -> u8 {
    unsafe {
        (lean_nat_dec_eq(lean_ctor_get(a, 0), lean_ctor_get(b, 0)) != 0
            && lean_nat_dec_eq(lean_ctor_get(a, 1), lean_ctor_get(b, 1)) != 0) as u8
    }
}
boxed!(l_Lean_Parser_instBEqRecoveryContext_beq___boxed = l_Lean_Parser_instBEqRecoveryContext_beq(a, b); [a, b] release [a, b] | box_u8);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instDecidableEqRecoveryContext(a: O, b: O) -> u8 {
    unsafe { l_Lean_Parser_instBEqRecoveryContext_beq(a, b) }
}
boxed!(l_Lean_Parser_instDecidableEqRecoveryContext___boxed = l_Lean_Parser_instDecidableEqRecoveryContext(a, b); [a, b] release [a, b] | box_u8);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instDecidableEqRecoveryContext_decEq(a: O, b: O) -> u8 {
    unsafe { l_Lean_Parser_instBEqRecoveryContext_beq(a, b) }
}
boxed!(l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(a, b); [a, b] release [a, b] | box_u8);

// `Std.Format` constructors.
fn fmt_text(s: &str) -> O {
    unsafe {
        let o = lean_alloc_ctor(3, 1, 0);
        lean_ctor_set(o, 0, Str::new(s).into_raw());
        o
    }
}
fn fmt_text_o(s: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(3, 1, 0);
        lean_ctor_set(o, 0, s);
        o
    }
}
fn fmt_append(a: O, b: O) -> O {
    pair_tag(5, a, b)
}
fn fmt_nest(n: usize, f: O) -> O {
    pair_tag(4, unsafe { lean_nat_to_int(lean_box(n)) }, f)
}
fn fmt_group(f: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(6, 1, 1);
        lean_ctor_set(o, 0, f);
        lean_ctor_set_uint8(o, 8, 0);
        o
    }
}
fn pair_tag(tag: u32, a: O, b: O) -> O {
    unsafe {
        let o = lean_alloc_ctor(tag, 2, 0);
        lean_ctor_set(o, 0, a);
        lean_ctor_set(o, 1, b);
        o
    }
}

unsafe extern "C" {
    fn l_Repr_addAppParen(f: O, prec: O) -> O;
    fn l_Nat_reprFast(n: O) -> O;
}

/// The derived `Repr LeadingIdentBehavior` (`prec` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instReprLeadingIdentBehavior_repr(x: u8, prec: O) -> O {
    unsafe {
        let name = match x {
            0 => "Lean.Parser.LeadingIdentBehavior.default",
            1 => "Lean.Parser.LeadingIdentBehavior.symbol",
            _ => "Lean.Parser.LeadingIdentBehavior.both",
        };
        let n = if lean_nat_dec_le(lean_box(1024), prec) != 0 {
            1
        } else {
            2
        };
        lean_inc(prec);
        l_Repr_addAppParen(fmt_group(fmt_nest(n, fmt_text(name))), prec)
    }
}
boxed!(l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed = l_Lean_Parser_instReprLeadingIdentBehavior_repr(ub(x), p); [x, p] release [p]);

/// The derived `Repr RecoveryContext`: `{ initialPos := { byteIdx := n }, initialSize := m }`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instReprRecoveryContext_repr___redArg(x: O) -> O {
    unsafe {
        let (p, sz) = (lean_ctor_get(x, 0), lean_ctor_get(x, 1));
        lean_inc(p);
        lean_inc(sz);
        lean_dec(x);
        let pos = fmt_append(
            fmt_append(fmt_text("{ byteIdx := "), fmt_text_o(l_Nat_reprFast(p))),
            fmt_text(" }"),
        );
        let f = fmt_append(
            fmt_append(lean_box(0), fmt_text("initialPos")),
            fmt_text(" := "),
        );
        let f = fmt_append(f, fmt_group(fmt_nest(14, pos)));
        let f = fmt_append(
            fmt_append(fmt_append(f, fmt_text(",")), lean_box(1)),
            fmt_text("initialSize"),
        );
        let f = fmt_append(
            fmt_append(f, fmt_text(" := ")),
            fmt_group(fmt_nest(15, fmt_text_o(l_Nat_reprFast(sz)))),
        );
        fmt_group(fmt_nest(
            2,
            fmt_append(fmt_append(fmt_text("{ "), f), fmt_text(" }")),
        ))
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instReprRecoveryContext_repr(x: O, _prec: O) -> O {
    unsafe { l_Lean_Parser_instReprRecoveryContext_repr___redArg(x) }
}
boxed!(l_Lean_Parser_instReprRecoveryContext_repr___boxed = l_Lean_Parser_instReprRecoveryContext_repr(x, p); [x, p] release [p]);

entry!("Lean.Parser.invalidLongestMatchParser", fn l_Lean_Parser_invalidLongestMatchParser(s: O) -> O, owned [s],
    invalid_longest_match_parser(st(s)).into_raw());
entry!("Lean.Parser.isIdCont", fn l_Lean_Parser_isIdCont(c: O, s: O) -> u8, owned [], is_id_cont(bor(&c), bor(&s)) as u8);
boxed!(l_Lean_Parser_isIdCont___boxed = l_Lean_Parser_isIdCont(c, s); [c, s] release [c, s] | box_u8);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_isQuotableCharDefault(c: u32) -> u8 {
    is_quotable_char_default(c) as u8
}
boxed!(l_Lean_Parser_isQuotableCharDefault___boxed = l_Lean_Parser_isQuotableCharDefault(lean_unbox_uint32(c)); [c] release [] | box_u8);
entry!("Lean.Parser.isRawStrLitStart", fn l_Lean_Parser_isRawStrLitStart(c: O, i: O) -> u8, owned [i],
    { let r = is_raw_str_lit_start(bor(&c), usz(i)) as u8; lean_dec(i); r });
boxed!(l_Lean_Parser_isRawStrLitStart___boxed = l_Lean_Parser_isRawStrLitStart(c, i); [c, i] release [c] | box_u8);
entry!("Lean.Parser.leadingNode", fn l_Lean_Parser_leadingNode(n: O, prec: O, p: O) -> O, owned [n, prec, p],
    { let (n, prec, p) = (own::<Name>(n), own::<Nat>(prec), own::<Parser>(p)); leading_node(&n, &prec, &p).into_raw() });
entry!("Lean.Parser.leadingParser", fn l_Lean_Parser_leadingParser(k: O, t: O, b: u8, a: O, c: O, s: O) -> O, owned [k, t, a, c, s],
    { let (k, a, c) = (own::<Name>(k), own::<Closure>(a), ctx(c)); let r = leading_parser(&k, t, LeadingIdentBehavior::of(b), &a, &c, st(s)); lean_dec(t); r.into_raw() });
entry!("Lean.Parser.leadingParserAux", fn l_Lean_Parser_leadingParserAux(k: O, t: O, b: u8, c: O, s: O) -> O, owned [k, t, c, s],
    leading_parser_aux_c(k, t, lean_box(b as usize), c, s));
boxed!(l_Lean_Parser_leadingParserAux___boxed = l_Lean_Parser_leadingParserAux(k, t, ub(b), c, s); [k, t, b, c, s] release []);

fn opt_syntax(o: &O) -> core::option::Option<&Syntax> {
    unsafe { bor::<LOption<Syntax>>(o).get() }
}

entry!("Lean.Parser.longestMatchFn", fn l_Lean_Parser_longestMatchFn(l: O, ps: O, c: O, s: O) -> O, owned [l, ps, c, s],
    { let (lo, ps) = (own::<LOption<Syntax>>(l), own::<List<lean_abi::Prod<Parser, Nat>>>(ps)); longest_match_fn(lo.get(), &ps, &ctx(c), st(s)).into_raw() });
entry!("Lean.Parser.longestMatchFnAux", fn l_Lean_Parser_longestMatchFnAux(l: O, ss: O, slp: O, sp: O, pp: O, ps: O, c: O, s: O) -> O, owned [l, slp, sp, pp, ps, c, s],
{
    let (slp, sp, pp) = (own::<Nat>(slp), own::<PosRaw>(sp), own::<Nat>(pp));
    let ps = own::<List<lean_abi::Prod<Parser, Nat>>>(ps);
    let v: Vec<&lean_abi::Prod<Parser, Nat>> = ps.iter().collect();
    let r = longest_match_fn_aux(opt_syntax(&l), usz(ss), &slp, &sp, &pp, &v, &ctx(c), st(s));
    lean_dec(l);
    r.into_raw()
});
boxed!(l_Lean_Parser_longestMatchFnAux___boxed = l_Lean_Parser_longestMatchFnAux(l, ss, slp, sp, pp, ps, c, s); [l, ss, slp, sp, pp, ps, c, s] release [ss]);
entry!("Lean.Parser.longestMatchMkResult", fn l_Lean_Parser_longestMatchMkResult(ss: O, s: O) -> O, owned [s], longest_match_mk_result(usz(ss), st(s)).into_raw());
boxed!(l_Lean_Parser_longestMatchMkResult___boxed = l_Lean_Parser_longestMatchMkResult(ss, s); [ss, s] release [ss]);
entry!("Lean.Parser.longestMatchStep", fn l_Lean_Parser_longestMatchStep(l: O, ss: O, slp: O, sp: O, pp: O, prio: O, p: O, c: O, s: O) -> O, owned [l, slp, sp, pp, prio, p, c, s],
{
    let (slp, sp, pp, prio, p) = (own::<Nat>(slp), own::<PosRaw>(sp), own::<Nat>(pp), own::<Nat>(prio), own::<Closure>(p));
    let (s, n) = longest_match_step(opt_syntax(&l), usz(ss), &slp, &sp, &pp, &prio, &p, &ctx(c), st(s));
    lean_dec(l);
    pair(s.into_raw(), n.into_raw())
});
boxed!(l_Lean_Parser_longestMatchStep___boxed = l_Lean_Parser_longestMatchStep(l, ss, slp, sp, pp, prio, p, c, s); [l, ss, slp, sp, pp, prio, p, c, s] release [ss]);
entry!("Lean.Parser.lookahead", fn l_Lean_Parser_lookahead(p: O) -> O, owned [p], lookahead(own(p)).into_raw());
entry!("Lean.Parser.lookaheadFn", fn l_Lean_Parser_lookaheadFn(p: O, c: O, s: O) -> O, owned [p, c, s], lookahead_fn_c(p, c, s));
entry!("Lean.Parser.many1Fn", fn l_Lean_Parser_many1Fn(p: O, c: O, s: O) -> O, owned [p, c, s], many1_fn_c(p, c, s));
entry!("Lean.Parser.many1NoAntiquot", fn l_Lean_Parser_many1NoAntiquot(p: O) -> O, owned [p], many1_no_antiquot(own(p)).into_raw());
entry!("Lean.Parser.many1Unbox", fn l_Lean_Parser_many1Unbox(p: O) -> O, owned [p], many1_unbox(own(p)).into_raw());
entry!("Lean.Parser.manyAux", fn l_Lean_Parser_manyAux(p: O, c: O, s: O) -> O, owned [p, c, s], many_aux_c(p, c, s));
entry!("Lean.Parser.manyFn", fn l_Lean_Parser_manyFn(p: O, c: O, s: O) -> O, owned [p, c, s], many_fn_c(p, c, s));
entry!("Lean.Parser.manyNoAntiquot", fn l_Lean_Parser_manyNoAntiquot(p: O) -> O, owned [p], { let p = own::<Parser>(p); many_no_antiquot(&p).into_raw() });
entry!("Lean.Parser.mergeOrElseErrors", fn l_Lean_Parser_mergeOrElseErrors(s: O, e: O, ip: O, m: u8) -> O, owned [s, e],
    { let e = own::<Error>(e); merge_or_else_errors(st(s), &e, bor(&ip), m != 0).into_raw() });
boxed!(l_Lean_Parser_mergeOrElseErrors___boxed = l_Lean_Parser_mergeOrElseErrors(s, e, ip, ub(m)); [s, e, ip, m] release [ip]);
entry!("Lean.Parser.mkAntiquot", fn l_Lean_Parser_mkAntiquot(n: O, k: O, a: u8, ps: u8) -> O, owned [n, k],
    { let (n, k) = (own::<Str>(n), own::<Name>(k)); mk_antiquot(&n, &k, a != 0, ps != 0).into_raw() });
boxed!(l_Lean_Parser_mkAntiquot___boxed = l_Lean_Parser_mkAntiquot(n, k, ub(a), ub(ps)); [n, k, a, ps] release []);
entry!("Lean.Parser.mkAntiquotSplice", fn l_Lean_Parser_mkAntiquotSplice(k: O, p: O, x: O) -> O, owned [k, p, x],
    { let (k, p, x) = (own::<Name>(k), own::<Parser>(p), own::<Parser>(x)); mk_antiquot_splice(&k, &p, &x).into_raw() });
entry!("Lean.Parser.mkAtomicInfo", fn l_Lean_Parser_mkAtomicInfo(k: O) -> O, owned [k], { let k = own::<Str>(k); mk_atomic_info(k.as_str()).into_raw() });
entry!("Lean.Parser.mkIdResult", fn l_Lean_Parser_mkIdResult(sp: O, tk: O, v: O, ws: u8, c: O, s: O) -> O, owned [sp, v, c, s],
    { let r = mk_id_result(usz(sp), bor(&tk), own(v), ws != 0, &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_mkIdResult___boxed = l_Lean_Parser_mkIdResult(sp, tk, v, ub(ws), c, s); [sp, tk, v, ws, c, s] release [tk]);
entry!("Lean.Parser.mkNodeToken", fn l_Lean_Parser_mkNodeToken(n: O, sp: O, ws: u8, c: O, s: O) -> O, owned [n, sp, c, s],
    { let r = mk_node_token(bor(&n), usz(sp), ws != 0, &ctx(c), st(s)); lean_dec(n); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_mkNodeToken___boxed = l_Lean_Parser_mkNodeToken(n, sp, ub(ws), c, s); [n, sp, ws, c, s] release []);
entry!("Lean.Parser.mkTokenAndFixPos", fn l_Lean_Parser_mkTokenAndFixPos(sp: O, tk: O, c: O, s: O) -> O, owned [sp, c, s],
    { let r = mk_token_and_fix_pos(usz(sp), bor(&tk), &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_mkTokenAndFixPos___boxed = l_Lean_Parser_mkTokenAndFixPos(sp, tk, c, s); [sp, tk, c, s] release [tk]);
entry!("Lean.Parser.nameLitFn", fn l_Lean_Parser_nameLitFn(c: O, s: O) -> O, owned [c, s], name_lit_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.noFirstTokenInfo", fn l_Lean_Parser_noFirstTokenInfo(i: O) -> O, owned [i], { let i = own::<ParserInfo>(i); no_first_token_info(&i).into_raw() });
entry!("Lean.Parser.node", fn l_Lean_Parser_node(n: O, p: O) -> O, owned [n, p], { let (n, p) = (own::<Name>(n), own::<Parser>(p)); node(&n, &p).into_raw() });
entry!("Lean.Parser.nodeFn", fn l_Lean_Parser_nodeFn(n: O, p: O, c: O, s: O) -> O, owned [n, p, c, s], node_fn_c(n, p, c, s));
entry!("Lean.Parser.nodeInfo", fn l_Lean_Parser_nodeInfo(n: O, p: O) -> O, owned [n, p], { let (n, p) = (own::<Name>(n), own::<ParserInfo>(p)); node_info(&n, &p).into_raw() });
entry!("Lean.Parser.nodeWithAntiquot", fn l_Lean_Parser_nodeWithAntiquot(n: O, k: O, p: O, a: u8) -> O, owned [n, k, p],
    { let (n, k, p) = (own::<Str>(n), own::<Name>(k), own::<Parser>(p)); node_with_antiquot(&n, &k, &p, a != 0).into_raw() });
boxed!(l_Lean_Parser_nodeWithAntiquot___boxed = l_Lean_Parser_nodeWithAntiquot(n, k, p, ub(a)); [n, k, p, a] release []);
entry!("Lean.Parser.nonReservedSymbol", fn l_Lean_Parser_nonReservedSymbol(sym: O, i: u8) -> O, owned [sym], { let sym = own::<Str>(sym); non_reserved_symbol(&sym, i != 0).into_raw() });
boxed!(l_Lean_Parser_nonReservedSymbol___boxed = l_Lean_Parser_nonReservedSymbol(sym, ub(i)); [sym, i] release []);
entry!("Lean.Parser.nonReservedSymbolFn", fn l_Lean_Parser_nonReservedSymbolFn(sym: O, c: O, s: O) -> O, owned [sym, c, s],
    { let msg = quoted(view::<Str>(&sym).as_str()).into_raw(); non_reserved_symbol_fn_aux_c(sym, msg, c, s) });
entry!("Lean.Parser.nonReservedSymbolFnAux", fn l_Lean_Parser_nonReservedSymbolFnAux(sym: O, msg: O, c: O, s: O) -> O, owned [sym, msg, c, s],
    non_reserved_symbol_fn_aux_c(sym, msg, c, s));
entry!("Lean.Parser.nonReservedSymbolInfo", fn l_Lean_Parser_nonReservedSymbolInfo(sym: O, i: u8) -> O, owned [sym],
    { let sym = own::<Str>(sym); non_reserved_symbol_info(&sym, i != 0).into_raw() });
boxed!(l_Lean_Parser_nonReservedSymbolInfo___boxed = l_Lean_Parser_nonReservedSymbolInfo(sym, ub(i)); [sym, i] release []);
entry!("Lean.Parser.nonReservedSymbolNoAntiquot", fn l_Lean_Parser_nonReservedSymbolNoAntiquot(sym: O, i: u8) -> O, owned [sym],
    { let sym = own::<Str>(sym); non_reserved_symbol_no_antiquot(&sym, i != 0).into_raw() });
boxed!(l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed = l_Lean_Parser_nonReservedSymbolNoAntiquot(sym, ub(i)); [sym, i] release []);
entry!("Lean.Parser.notFollowedBy", fn l_Lean_Parser_notFollowedBy(p: O, msg: O) -> O, owned [p, msg], { let p = own::<Parser>(p); not_followed_by(&p, own(msg)).into_raw() });
entry!("Lean.Parser.notFollowedByFn", fn l_Lean_Parser_notFollowedByFn(p: O, msg: O, c: O, s: O) -> O, owned [p, c, s],
    { let p = own::<Closure>(p); not_followed_by_fn(&p, bor(&msg), &ctx(c), st(s)).into_raw() });
boxed!(l_Lean_Parser_notFollowedByFn___boxed = l_Lean_Parser_notFollowedByFn(p, msg, c, s); [p, msg, c, s] release [msg]);
entry!("Lean.Parser.numLitFn", fn l_Lean_Parser_numLitFn(c: O, s: O) -> O, owned [c, s], num_lit_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.numberFnAux", fn l_Lean_Parser_numberFnAux(ws: u8, c: O, s: O) -> O, owned [c, s], number_fn_aux(ws != 0, &ctx(c), st(s)).into_raw());
boxed!(l_Lean_Parser_numberFnAux___boxed = l_Lean_Parser_numberFnAux(ub(ws), c, s); [ws, c, s] release []);
entry!("Lean.Parser.octalNumberFn", fn l_Lean_Parser_octalNumberFn(sp: O, ws: u8, c: O, s: O) -> O, owned [sp, c, s],
    { let r = octal_number_fn(usz(sp), ws != 0, &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_octalNumberFn___boxed = l_Lean_Parser_octalNumberFn(sp, ub(ws), c, s); [sp, ws, c, s] release []);
entry!("Lean.Parser.optionalFn", fn l_Lean_Parser_optionalFn(p: O, c: O, s: O) -> O, owned [p, c, s], optional_fn_c(p, c, s));
entry!("Lean.Parser.optionalInfo", fn l_Lean_Parser_optionalInfo(i: O) -> O, owned [i], { let i = own::<ParserInfo>(i); optional_info(&i).into_raw() });
entry!("Lean.Parser.optionalNoAntiquot", fn l_Lean_Parser_optionalNoAntiquot(p: O) -> O, owned [p], { let p = own::<Parser>(p); optional_no_antiquot(&p).into_raw() });
entry!("Lean.Parser.orelse", fn l_Lean_Parser_orelse(p: O, q: O) -> O, owned [p, q], { let (p, q) = (own::<Parser>(p), own::<Parser>(q)); orelse(&p, &q).into_raw() });
entry!("Lean.Parser.orelseFn", fn l_Lean_Parser_orelseFn(p: O, q: O, c: O, s: O) -> O, owned [p, q, c, s], orelse_fn_c(p, q, c, s));
entry!("Lean.Parser.orelseFnCore", fn l_Lean_Parser_orelseFnCore(p: O, q: O, b: u8, c: O, s: O) -> O, owned [p, q, c, s],
    orelse_fn_core_c(p, q, lean_box(b as usize), c, s));
boxed!(l_Lean_Parser_orelseFnCore___boxed = l_Lean_Parser_orelseFnCore(p, q, ub(b), c, s); [p, q, b, c, s] release []);
entry!("Lean.Parser.orelseInfo", fn l_Lean_Parser_orelseInfo(p: O, q: O) -> O, owned [p, q],
    { let (p, q) = (own::<ParserInfo>(p), own::<ParserInfo>(q)); orelse_info(&p, &q).into_raw() });
entry!("Lean.Parser.peekToken", fn l_Lean_Parser_peekToken(c: O, s: O) -> O, owned [c, s], peek_result(peek_token(&ctx(c), st(s))));
entry!("Lean.Parser.peekTokenAux", fn l_Lean_Parser_peekTokenAux(c: O, s: O) -> O, owned [c, s], peek_result(peek_token_aux(&ctx(c), st(s))));
entry!("Lean.Parser.prattParser", fn l_Lean_Parser_prattParser(k: O, t: O, b: u8, a: O, c: O, s: O) -> O, owned [k, t, a, c, s],
    { let (k, a) = (own::<Name>(k), own::<Closure>(a)); let r = pratt_parser(&k, t, LeadingIdentBehavior::of(b), &a, &ctx(c), st(s)); lean_dec(t); r.into_raw() });
boxed!(l_Lean_Parser_prattParser___boxed = l_Lean_Parser_prattParser(k, t, ub(b), a, c, s); [k, t, b, a, c, s] release []);
entry!("Lean.Parser.quotedCharCoreFn", fn l_Lean_Parser_quotedCharCoreFn(q: O, i: u8, c: O, s: O) -> O, owned [q, c, s],
    quoted_char_core_fn_c(q, lean_box(i as usize), c, s));
boxed!(l_Lean_Parser_quotedCharCoreFn___boxed = l_Lean_Parser_quotedCharCoreFn(q, ub(i), c, s); [q, i, c, s] release []);
entry!("Lean.Parser.quotedCharFn", fn l_Lean_Parser_quotedCharFn(c: O, s: O) -> O, owned [c, s], quoted_char_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.quotedStringFn", fn l_Lean_Parser_quotedStringFn(c: O, s: O) -> O, owned [c, s], quoted_string_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.rawCh", fn l_Lean_Parser_rawCh(ch: u32, ws: u8) -> O, owned [], raw_ch(ch, ws != 0).into_raw());
boxed!(l_Lean_Parser_rawCh___boxed = l_Lean_Parser_rawCh(lean_unbox_uint32(ch), ub(ws)); [ch, ws] release []);
entry!("Lean.Parser.rawFn", fn l_Lean_Parser_rawFn(p: O, ws: u8, c: O, s: O) -> O, owned [p, c, s], raw_fn_c(p, lean_box(ws as usize), c, s));
boxed!(l_Lean_Parser_rawFn___boxed = l_Lean_Parser_rawFn(p, ub(ws), c, s); [p, ws, c, s] release []);
entry!("Lean.Parser.rawIdentFn", fn l_Lean_Parser_rawIdentFn(ws: u8, c: O, s: O) -> O, owned [c, s], raw_ident_fn(ws != 0, &ctx(c), st(s)).into_raw());
boxed!(l_Lean_Parser_rawIdentFn___boxed = l_Lean_Parser_rawIdentFn(ub(ws), c, s); [ws, c, s] release []);
entry!("Lean.Parser.rawStrLitFnAux", fn l_Lean_Parser_rawStrLitFnAux(sp: O, c: O, s: O) -> O, owned [sp, c, s],
    { let r = raw_str_lit_fn_aux(usz(sp), &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
entry!("Lean.Parser.recover", fn l_Lean_Parser_recover(p: O, h: O) -> O, owned [p, h], { let p = own::<Parser>(p); recover(&p, own(h)).into_raw() });
entry!("Lean.Parser.recoverFn", fn l_Lean_Parser_recoverFn(p: O, r: O, c: O, s: O) -> O, owned [p, r, c, s], recover_fn_c(p, r, c, s));
entry!("Lean.Parser.recover'", fn l_Lean_Parser_recover_x27(p: O, h: O) -> O, owned [p, h], { let p = own::<Parser>(p); recover_prime(&p, own(h)).into_raw() });
entry!("Lean.Parser.runLongestMatchParser", fn l_Lean_Parser_runLongestMatchParser(l: O, slp: O, p: O, c: O, s: O) -> O, owned [l, slp, p, c, s],
{
    let (slp, p) = (own::<Nat>(slp), own::<Closure>(p));
    let r = run_longest_match_parser(opt_syntax(&l), &slp, &p, &ctx(c), st(s));
    lean_dec(l);
    r.into_raw()
});
entry!("Lean.Parser.satisfyFn", fn l_Lean_Parser_satisfyFn(p: O, msg: O, c: O, s: O) -> O, owned [p, msg, s],
    { let (p, msg) = (own::<Closure>(p), own::<Str>(msg)); satisfy_fn(CharPred::Lean(&p), &msg, bor(&c), st(s)).into_raw() });
boxed!(l_Lean_Parser_satisfyFn___boxed = l_Lean_Parser_satisfyFn(p, msg, c, s); [p, msg, c, s] release [c]);
entry!("Lean.Parser.satisfySymbolFn", fn l_Lean_Parser_satisfySymbolFn(p: O, e: O, c: O, s: O) -> O, owned [p, e, c, s], satisfy_symbol_fn_c(p, e, c, s));
entry!("Lean.Parser.scientificLitFn", fn l_Lean_Parser_scientificLitFn(c: O, s: O) -> O, owned [c, s], scientific_lit_fn(&ctx(c), st(s)).into_raw());

entry!("Lean.Parser.sepBy", fn l_Lean_Parser_sepBy(p: O, sep: O, ps: O, a: u8) -> O, owned [p, sep, ps],
    { let (p, sep, ps) = (own::<Parser>(p), own::<Str>(sep), own::<Parser>(ps)); sep_by(&p, &sep, &ps, a != 0).into_raw() });
boxed!(l_Lean_Parser_sepBy___boxed = l_Lean_Parser_sepBy(p, sep, ps, ub(a)); [p, sep, ps, a] release []);
entry!("Lean.Parser.sepBy1", fn l_Lean_Parser_sepBy1(p: O, sep: O, ps: O, a: u8) -> O, owned [p, sep, ps],
    { let (p, sep, ps) = (own::<Parser>(p), own::<Str>(sep), own::<Parser>(ps)); sep_by1(&p, &sep, &ps, a != 0).into_raw() });
boxed!(l_Lean_Parser_sepBy1___boxed = l_Lean_Parser_sepBy1(p, sep, ps, ub(a)); [p, sep, ps, a] release []);
entry!("Lean.Parser.sepByFn", fn l_Lean_Parser_sepByFn(a: u8, p: O, sep: O, c: O, s: O) -> O, owned [p, sep, c, s], sep_by_fn_c(lean_box(a as usize), p, sep, c, s));
boxed!(l_Lean_Parser_sepByFn___boxed = l_Lean_Parser_sepByFn(ub(a), p, sep, c, s); [a, p, sep, c, s] release []);
entry!("Lean.Parser.sepBy1Fn", fn l_Lean_Parser_sepBy1Fn(a: u8, p: O, sep: O, c: O, s: O) -> O, owned [p, sep, c, s], sep_by1_fn_c(lean_box(a as usize), p, sep, c, s));
boxed!(l_Lean_Parser_sepBy1Fn___boxed = l_Lean_Parser_sepBy1Fn(ub(a), p, sep, c, s); [a, p, sep, c, s] release []);
entry!("Lean.Parser.sepByInfo", fn l_Lean_Parser_sepByInfo(p: O, sep: O) -> O, owned [p, sep],
    { let (p, sep) = (own::<ParserInfo>(p), own::<ParserInfo>(sep)); sep_by_info(&p, &sep).into_raw() });
entry!("Lean.Parser.sepBy1Info", fn l_Lean_Parser_sepBy1Info(p: O, sep: O) -> O, owned [p, sep],
    { let (p, sep) = (own::<ParserInfo>(p), own::<ParserInfo>(sep)); sep_by1_info(&p, &sep).into_raw() });
entry!("Lean.Parser.sepByNoAntiquot", fn l_Lean_Parser_sepByNoAntiquot(p: O, sep: O, a: u8) -> O, owned [p, sep],
    { let (p, sep) = (own::<Parser>(p), own::<Parser>(sep)); sep_by_no_antiquot(&p, &sep, a != 0).into_raw() });
boxed!(l_Lean_Parser_sepByNoAntiquot___boxed = l_Lean_Parser_sepByNoAntiquot(p, sep, ub(a)); [p, sep, a] release []);
entry!("Lean.Parser.sepBy1NoAntiquot", fn l_Lean_Parser_sepBy1NoAntiquot(p: O, sep: O, a: u8) -> O, owned [p, sep],
    { let (p, sep) = (own::<Parser>(p), own::<Parser>(sep)); sep_by1_no_antiquot(&p, &sep, a != 0).into_raw() });
boxed!(l_Lean_Parser_sepBy1NoAntiquot___boxed = l_Lean_Parser_sepBy1NoAntiquot(p, sep, ub(a)); [p, sep, a] release []);
entry!("Lean.Parser.sepByElemParser", fn l_Lean_Parser_sepByElemParser(p: O, sep: O) -> O, owned [p, sep],
    { let (p, sep) = (own::<Parser>(p), own::<Str>(sep)); sep_by_elem_parser(&p, &sep).into_raw() });
entry!("Lean.Parser.setExpected", fn l_Lean_Parser_setExpected(e: O, p: O) -> O, owned [e, p], set_expected(own(e), own(p)).into_raw());
entry!("Lean.Parser.setExpectedFn", fn l_Lean_Parser_setExpectedFn(e: O, p: O, c: O, s: O) -> O, owned [e, p, c, s], set_expected_fn_c(e, p, c, s));
entry!("Lean.Parser.setLhsPrec", fn l_Lean_Parser_setLhsPrec(p: O) -> O, owned [p], set_lhs_prec(own(p)).into_raw());
entry!("Lean.Parser.setLhsPrecFn", fn l_Lean_Parser_setLhsPrecFn(p: O, _c: O, s: O) -> O, owned [p, s], set_lhs_prec_fn(own(p), st(s)).into_raw());
boxed!(l_Lean_Parser_setLhsPrecFn___boxed = l_Lean_Parser_setLhsPrecFn(p, c, s); [p, c, s] release [c]);
entry!("Lean.Parser.setLhsPrecFn._redArg", fn l_Lean_Parser_setLhsPrecFn___redArg(p: O, s: O) -> O, owned [p, s], set_lhs_prec_fn(own(p), st(s)).into_raw());
entry!("Lean.Parser.strAux", fn l_Lean_Parser_strAux(sym: O, msg: O, j: O, c: O, s: O) -> O, owned [msg, j, s],
    { let msg = own::<Str>(msg); let r = str_aux(bor(&sym), &msg, usz(j), bor(&c), st(s)); lean_dec(j); r.into_raw() });
boxed!(l_Lean_Parser_strAux___boxed = l_Lean_Parser_strAux(sym, msg, j, c, s); [sym, msg, j, c, s] release [sym, c]);
entry!("Lean.Parser.strLitFn", fn l_Lean_Parser_strLitFn(c: O, s: O) -> O, owned [c, s], str_lit_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.strLitFnAux", fn l_Lean_Parser_strLitFnAux(sp: O, ws: u8, c: O, s: O) -> O, owned [sp, c, s],
    { let r = str_lit_fn_aux(usz(sp), ws != 0, &ctx(c), st(s)); lean_dec(sp); r.into_raw() });
boxed!(l_Lean_Parser_strLitFnAux___boxed = l_Lean_Parser_strLitFnAux(sp, ub(ws), c, s); [sp, ws, c, s] release []);
entry!("Lean.Parser.stringGapFn", fn l_Lean_Parser_stringGapFn(n: u8, c: O, s: O) -> O, owned [s], string_gap_fn(n != 0, bor(&c), st(s)).into_raw());
boxed!(l_Lean_Parser_stringGapFn___boxed = l_Lean_Parser_stringGapFn(ub(n), c, s); [n, c, s] release [c]);
entry!("Lean.Parser.suppressInsideQuot", fn l_Lean_Parser_suppressInsideQuot(p: O) -> O, owned [p], suppress_inside_quot(own(p)).into_raw());
entry!("Lean.Parser.symbol", fn l_Lean_Parser_symbol(sym: O) -> O, owned [sym], { let sym = own::<Str>(sym); symbol(&sym).into_raw() });
entry!("Lean.Parser.symbolFn", fn l_Lean_Parser_symbolFn(sym: O, c: O, s: O) -> O, owned [sym, c, s],
    { let msg = quoted(view::<Str>(&sym).as_str()).into_raw(); symbol_fn_aux_c(sym, msg, c, s) });
entry!("Lean.Parser.symbolFnAux", fn l_Lean_Parser_symbolFnAux(sym: O, msg: O, c: O, s: O) -> O, owned [sym, msg, c, s], symbol_fn_aux_c(sym, msg, c, s));
entry!("Lean.Parser.symbolInfo", fn l_Lean_Parser_symbolInfo(sym: O) -> O, owned [sym], { let sym = own::<Str>(sym); symbol_info(&sym).into_raw() });
entry!("Lean.Parser.symbolNoAntiquot", fn l_Lean_Parser_symbolNoAntiquot(sym: O) -> O, owned [sym], { let sym = own::<Str>(sym); symbol_no_antiquot(&sym).into_raw() });
entry!("Lean.Parser.takeDigitsFn", fn l_Lean_Parser_takeDigitsFn(d: O, e: O, n: u8, c: O, s: O) -> O, owned [d, e, s],
    { let (d, e) = (own::<Closure>(d), own::<Str>(e)); take_digits_fn(CharPred::Lean(&d), &e, n != 0, bor(&c), st(s)).into_raw() });
boxed!(l_Lean_Parser_takeDigitsFn___boxed = l_Lean_Parser_takeDigitsFn(d, e, ub(n), c, s); [d, e, n, c, s] release [c]);
entry!("Lean.Parser.takeUntilFn", fn l_Lean_Parser_takeUntilFn(p: O, c: O, s: O) -> O, owned [p, s],
    { let p = own::<Closure>(p); take_until_fn(CharPred::Lean(&p), bor(&c), st(s)).into_raw() });
boxed!(l_Lean_Parser_takeUntilFn___boxed = l_Lean_Parser_takeUntilFn(p, c, s); [p, c, s] release [c]);
entry!("Lean.Parser.takeWhileFn", fn l_Lean_Parser_takeWhileFn(p: O, c: O, s: O) -> O, owned [p, s],
    { let p = own::<Closure>(p); take_while_fn(CharPred::Lean(&p), bor(&c), st(s)).into_raw() });
boxed!(l_Lean_Parser_takeWhileFn___boxed = l_Lean_Parser_takeWhileFn(p, c, s); [p, c, s] release [c]);
entry!("Lean.Parser.takeWhile1Fn", fn l_Lean_Parser_takeWhile1Fn(p: O, msg: O, c: O, s: O) -> O, owned [p, msg, c, s], take_while1_fn_c(p, msg, c, s));
entry!("Lean.Parser.termParser", fn l_Lean_Parser_termParser(p: O) -> O, owned [p], term_parser(own(p)).into_raw());
entry!("Lean.Parser.tokenAntiquotFn", fn l_Lean_Parser_tokenAntiquotFn(c: O, s: O) -> O, owned [c, s], token_antiquot_fn(&ctx(c), st(s)).into_raw());
entry!("Lean.Parser.tokenFn", fn l_Lean_Parser_tokenFn(e: O, c: O, s: O) -> O, owned [e, c, s], token_fn_c(e, c, s));
entry!("Lean.Parser.tokenWithAntiquot", fn l_Lean_Parser_tokenWithAntiquot(p: O) -> O, owned [p], token_with_antiquot(own(p)).into_raw());
entry!("Lean.Parser.trailingLoop", fn l_Lean_Parser_trailingLoop(t: O, c: O, s: O) -> O, owned [t, c, s],
    { let r = trailing_loop(t, &ctx(c), st(s)); lean_dec(t); r.into_raw() });
entry!("Lean.Parser.trailingLoopStep", fn l_Lean_Parser_trailingLoopStep(t: O, l: O, ps: O, c: O, s: O) -> O, owned [t, l, ps, c, s],
    { let l = own::<Syntax>(l); let r = trailing_loop_step(t, &l, own(ps), &ctx(c), st(s)); lean_dec(t); r.into_raw() });
entry!("Lean.Parser.trailingNode", fn l_Lean_Parser_trailingNode(n: O, prec: O, lp: O, p: O) -> O, owned [n, prec, lp, p],
    { let (n, prec, lp, p) = (own::<Name>(n), own::<Nat>(prec), own::<Nat>(lp), own::<Parser>(p)); trailing_node(&n, &prec, &lp, &p).into_raw() });
entry!("Lean.Parser.trailingNodeAux", fn l_Lean_Parser_trailingNodeAux(n: O, p: O) -> O, owned [n, p],
    { let (n, p) = (own::<Name>(n), own::<Parser>(p)); trailing_node_aux(&n, &p).into_raw() });
entry!("Lean.Parser.trailingNodeFn", fn l_Lean_Parser_trailingNodeFn(n: O, p: O, c: O, s: O) -> O, owned [n, p, c, s], trailing_node_fn_c(n, p, c, s));
entry!("Lean.Parser.unicodeSymbol", fn l_Lean_Parser_unicodeSymbol(a: O, b: O, _pp: u8) -> O, owned [a, b],
    { let (a, b) = (own::<Str>(a), own::<Str>(b)); unicode_symbol(&a, &b).into_raw() });
boxed!(l_Lean_Parser_unicodeSymbol___boxed = l_Lean_Parser_unicodeSymbol(a, b, ub(pp)); [a, b, pp] release []);
entry!("Lean.Parser.unicodeSymbol._redArg", fn l_Lean_Parser_unicodeSymbol___redArg(a: O, b: O) -> O, owned [a, b],
    { let (a, b) = (own::<Str>(a), own::<Str>(b)); unicode_symbol(&a, &b).into_raw() });
entry!("Lean.Parser.unicodeSymbolFn", fn l_Lean_Parser_unicodeSymbolFn(a: O, b: O, c: O, s: O) -> O, owned [a, b, c, s],
{
    let e = list_of(&[&format!("'{}', '{}'", view::<Str>(&a).as_str(), view::<Str>(&b).as_str())]);
    unicode_symbol_fn_aux_c(a, b, e.into_raw(), c, s)
});
entry!("Lean.Parser.unicodeSymbolFnAux", fn l_Lean_Parser_unicodeSymbolFnAux(a: O, b: O, e: O, c: O, s: O) -> O, owned [a, b, e, c, s],
    unicode_symbol_fn_aux_c(a, b, e, c, s));
entry!("Lean.Parser.unicodeSymbolInfo", fn l_Lean_Parser_unicodeSymbolInfo(a: O, b: O) -> O, owned [a, b],
    { let (a, b) = (own::<Str>(a), own::<Str>(b)); unicode_symbol_info(&a, &b).into_raw() });
entry!("Lean.Parser.unicodeSymbolNoAntiquot", fn l_Lean_Parser_unicodeSymbolNoAntiquot(a: O, b: O, _pp: u8) -> O, owned [a, b],
    { let (a, b) = (own::<Str>(a), own::<Str>(b)); unicode_symbol_no_antiquot(&a, &b).into_raw() });
boxed!(l_Lean_Parser_unicodeSymbolNoAntiquot___boxed = l_Lean_Parser_unicodeSymbolNoAntiquot(a, b, ub(pp)); [a, b, pp] release []);
entry!("Lean.Parser.unicodeSymbolNoAntiquot._redArg", fn l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(a: O, b: O) -> O, owned [a, b],
    { let (a, b) = (own::<Str>(a), own::<Str>(b)); unicode_symbol_no_antiquot(&a, &b).into_raw() });
entry!("Lean.Parser.whitespace", fn l_Lean_Parser_whitespace(c: O, s: O) -> O, owned [c, s], whitespace_c(c, s));
entry!("Lean.Parser.withAntiquot", fn l_Lean_Parser_withAntiquot(a: O, p: O) -> O, owned [a, p],
    { let (a, p) = (own::<Parser>(a), own::<Parser>(p)); with_antiquot(&a, &p).into_raw() });
entry!("Lean.Parser.withAntiquotAcceptLhs", fn l_Lean_Parser_withAntiquotAcceptLhs(a: O, p: O) -> O, owned [a, p],
    { let (a, p) = (own::<Parser>(a), own::<Parser>(p)); with_antiquot_accept_lhs(&a, &p).into_raw() });
entry!("Lean.Parser.withAntiquotFn", fn l_Lean_Parser_withAntiquotFn(a: O, p: O, b: u8, c: O, s: O) -> O, owned [a, p, c, s],
    with_antiquot_fn_c(a, p, lean_box(b as usize), c, s));
boxed!(l_Lean_Parser_withAntiquotFn___boxed = l_Lean_Parser_withAntiquotFn(a, p, ub(b), c, s); [a, p, b, c, s] release []);
entry!("Lean.Parser.withAntiquotSpliceAndSuffix", fn l_Lean_Parser_withAntiquotSpliceAndSuffix(k: O, p: O, x: O) -> O, owned [k, p, x],
    { let (k, p, x) = (own::<Name>(k), own::<Parser>(p), own::<Parser>(x)); with_antiquot_splice_and_suffix(&k, &p, &x).into_raw() });
entry!("Lean.Parser.withAntiquotSuffixSplice", fn l_Lean_Parser_withAntiquotSuffixSplice(k: O, p: O, x: O) -> O, owned [k, p, x],
    { let (k, p, x) = (own::<Name>(k), own::<Parser>(p), own::<Parser>(x)); with_antiquot_suffix_splice(&k, &p, &x).into_raw() });
entry!("Lean.Parser.withForbidden", fn l_Lean_Parser_withForbidden(tk: O, p: O) -> O, owned [tk, p], with_forbidden(own(tk), own(p)).into_raw());
entry!("Lean.Parser.withForbiddens", fn l_Lean_Parser_withForbiddens(tks: O, p: O, _h: O) -> O, owned [tks, p], with_forbiddens(own(tks), own(p)).into_raw());
entry!("Lean.Parser.withForbiddens._redArg", fn l_Lean_Parser_withForbiddens___redArg(tks: O, p: O) -> O, owned [tks, p], with_forbiddens(own(tks), own(p)).into_raw());
entry!("Lean.Parser.withPosition", fn l_Lean_Parser_withPosition(p: O) -> O, owned [p], with_position(own(p)).into_raw());
entry!("Lean.Parser.withPositionAfterLinebreak", fn l_Lean_Parser_withPositionAfterLinebreak(p: O) -> O, owned [p], with_position_after_linebreak(own(p)).into_raw());
entry!("Lean.Parser.withResultOf", fn l_Lean_Parser_withResultOf(p: O, f: O) -> O, owned [p, f], { let p = own::<Parser>(p); with_result_of(&p, own(f)).into_raw() });
entry!("Lean.Parser.withResultOfFn", fn l_Lean_Parser_withResultOfFn(p: O, f: O, c: O, s: O) -> O, owned [p, f, c, s], with_result_of_fn_c(p, f, c, s));
entry!("Lean.Parser.withResultOfInfo", fn l_Lean_Parser_withResultOfInfo(i: O) -> O, owned [i], { let i = own::<ParserInfo>(i); with_result_of_info(&i).into_raw() });
entry!("Lean.Parser.withoutForbidden", fn l_Lean_Parser_withoutForbidden(p: O) -> O, owned [p], without_forbidden(own(p)).into_raw());
entry!("Lean.Parser.withoutInfo", fn l_Lean_Parser_withoutInfo(p: O) -> O, owned [p], { let p = own::<Parser>(p); without_info(&p).into_raw() });
entry!("Lean.Parser.withoutPosition", fn l_Lean_Parser_withoutPosition(p: O) -> O, owned [p], without_position(own(p)).into_raw());

/// `s.foldArgs f b` (`s` borrowed): `f` applied to each argument and the accumulator.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_foldArgs___redArg(s: O, f: O, b: O) -> O {
    unsafe {
        let args = l_Lean_Syntax_getArgs(s);
        let mut acc = b;
        for i in 0..lean_array_size(args) {
            let a = *lean_array_cptr(args).add(i);
            lean_inc(a);
            lean_inc(f);
            acc = lean_apply_2(f, a, acc);
        }
        lean_dec(args);
        lean_dec(f);
        acc
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_foldArgs(_b: O, s: O, f: O, b: O) -> O {
    unsafe { l_Lean_Syntax_foldArgs___redArg(s, f, b) }
}
boxed!(l_Lean_Syntax_foldArgs___redArg___boxed = l_Lean_Syntax_foldArgs___redArg(s, f, b); [s, f, b] release [s]);
boxed!(l_Lean_Syntax_foldArgs___boxed = l_Lean_Syntax_foldArgs(e, s, f, b); [e, s, f, b] release [s]);

/// `s.foldArgsM f b` in the monad `inst` (`s` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_foldArgsM___redArg(inst: O, s: O, f: O, b: O) -> O {
    unsafe { fold_args_m(inst, s, f, b) }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_foldArgsM(_b: O, inst: O, _m: O, s: O, f: O, b: O) -> O {
    unsafe { fold_args_m(inst, s, f, b) }
}
boxed!(l_Lean_Syntax_foldArgsM___redArg___boxed = l_Lean_Syntax_foldArgsM___redArg(inst, s, f, b); [inst, s, f, b] release [s]);
boxed!(l_Lean_Syntax_foldArgsM___boxed = l_Lean_Syntax_foldArgsM(e, inst, m, s, f, b); [e, inst, m, s, f, b] release [s]);

/// `fun s _ => f s` (owned).
unsafe extern "C" fn for_args_step(f: O, s: O, u: O) -> O {
    unsafe {
        lean_dec(u);
        lean_apply_1(f, s)
    }
}

/// `s.forArgsM f`: `s.foldArgsM (fun s _ => f s) ()`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_forArgsM___redArg(inst: O, s: O, f: O) -> O {
    unsafe {
        fold_args_m(
            inst,
            s,
            closure(for_args_step as *const (), 3, vec![f]).into_raw(),
            lean_box(0),
        )
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Syntax_forArgsM(_m: O, inst: O, s: O, f: O) -> O {
    unsafe { l_Lean_Syntax_forArgsM___redArg(inst, s, f) }
}
boxed!(l_Lean_Syntax_forArgsM___redArg___boxed = l_Lean_Syntax_forArgsM___redArg(inst, s, f); [inst, s, f] release [s]);
boxed!(l_Lean_Syntax_forArgsM___boxed = l_Lean_Syntax_forArgsM(m, inst, s, f); [m, inst, s, f] release [s]);

// ---------------------------------------------------------------------------------------------
// Globals and the module initializer

macro_rules! globals {
    ($($name:ident),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub static mut $name: O = core::ptr::null_mut();
        )*
        /// The globals, referenced from the binary so the linker keeps them.
        fn global_addresses() -> Vec<*const ()> {
            vec![$(&raw const $name as *const ()),*]
        }
    };
}

globals!(
    l_Lean_Parser_epsilonInfo,
    l_Lean_Parser_instAndThenParserFn,
    l_Lean_Parser_instAndThenParser,
    l_Lean_Parser_instOrElseParserFn,
    l_Lean_Parser_instOrElseParser,
    l_Lean_Parser_instBEqOrElseOnAntiquotBehavior,
    l_Lean_Parser_instBEqRecoveryContext,
    l_Lean_Parser_instReprRecoveryContext,
    l_Lean_Parser_numLitNoAntiquot,
    l_Lean_Parser_hexnumNoAntiquot,
    l_Lean_Parser_scientificLitNoAntiquot,
    l_Lean_Parser_strLitNoAntiquot,
    l_Lean_Parser_charLitNoAntiquot,
    l_Lean_Parser_nameLitNoAntiquot,
    l_Lean_Parser_identNoAntiquot,
    l_Lean_Parser_rawIdentNoAntiquot,
    l_Lean_Parser_hygieneInfoNoAntiquot,
    l_Lean_Parser_eoi,
    l_Lean_Parser_instInhabitedPrattParsingTables,
    l_Lean_Parser_instBEqLeadingIdentBehavior,
    l_Lean_Parser_instReprLeadingIdentBehavior,
    l_Lean_Parser_instInhabitedParserCategory_default,
    l_Lean_Parser_instInhabitedParserCategory,
    l_Lean_Parser_categoryParserFnRef,
    l_Lean_Parser_categoryParserFnExtension,
    l_Lean_Parser_categoryParserFn___closed__1,
    l_Lean_Parser_checkNoImmediateColon,
    l_Lean_Parser_pushNone,
    l_Lean_Parser_antiquotNestedExpr,
    l_Lean_Parser_antiquotExpr,
    l_Lean_Parser_instCoeStringParser,
    l_Lean_Parser_fieldIdx,
    l_Lean_Parser_skip,
    l_Lean_Parser_withForbiddens___auto__1,
);

/// `instInhabited LeadingIdentBehavior` (`.default`).
#[unsafe(no_mangle)]
pub static mut l_Lean_Parser_instInhabitedLeadingIdentBehavior: u8 = 0;
#[unsafe(no_mangle)]
pub static mut l_Lean_Parser_instInhabitedLeadingIdentBehavior_default: u8 = 0;

/// Stores `v` (owned) in a global, persistent.
unsafe fn set(g: *mut O, v: O) {
    unsafe {
        lean_mark_persistent(v);
        *g = v;
    }
}

/// A closure of a `(c, s)` parser function (no fixed arguments).
fn pfn(f: *const ()) -> Closure {
    parser_fn(f, vec![])
}

macro_rules! cs_fn {
    ($($name:ident = $f:ident;)*) => {$(
        unsafe extern "C" fn $name(c: O, s: O) -> O {
            unsafe { let c = ParserContext::from_raw(c); $f(&c, ParserState::from_raw(s)).into_raw() }
        }
    )*};
}
cs_fn! {
    num_lit_fn_c = num_lit_fn;
    hexnum_fn_c = hexnum_fn;
    scientific_lit_fn_c = scientific_lit_fn;
    str_lit_fn_c = str_lit_fn;
    char_lit_fn_c = char_lit_fn;
    name_lit_fn_c = name_lit_fn;
    ident_fn_c = ident_fn;
    hygiene_info_fn_c = hygiene_info_fn;
    eoi_fn_c = eoi_fn;
    check_no_immediate_colon_fn_c = check_no_immediate_colon_fn;
    field_idx_fn_c = field_idx_fn;
}

unsafe extern "C" fn push_none_fn_c(c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        push_none_fn(st(s)).into_raw()
    }
}

unsafe extern "C" fn skip_fn_c(c: O, s: O) -> O {
    unsafe {
        lean_dec(c);
        s
    }
}

/// `fun p q => f p (q ())` of the `AndThen`/`OrElse` instances (owned).
unsafe extern "C" fn inst_andthen_fn(p: O, q: O) -> O {
    unsafe { andthen_fn_of(own(p), own(lean_apply_1(q, lean_box(0)))).into_raw() }
}
unsafe extern "C" fn inst_andthen(p: O, q: O) -> O {
    unsafe {
        let (p, q) = (
            own::<Parser>(p),
            own::<Parser>(lean_apply_1(q, lean_box(0))),
        );
        andthen(&p, &q).into_raw()
    }
}
unsafe extern "C" fn inst_orelse_fn(p: O, q: O) -> O {
    unsafe {
        parser_fn(
            orelse_fn_c as *const (),
            vec![p, lean_apply_1(q, lean_box(0))],
        )
        .into_raw()
    }
}
unsafe extern "C" fn inst_orelse(p: O, q: O) -> O {
    unsafe {
        let (p, q) = (
            own::<Parser>(p),
            own::<Parser>(lean_apply_1(q, lean_box(0))),
        );
        orelse(&p, &q).into_raw()
    }
}

/// `categoryParserFnRef`'s initial value `fun (_ : Name) => whitespace` (owned).
unsafe extern "C" fn default_category_parser_fn(n: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(n);
        whitespace_c(c, s)
    }
}

/// `categoryParserFn`'s `Inhabited` default: `fun _ _ s => s` (owned).
unsafe extern "C" fn inhabited_category_parser_fn(n: O, c: O, s: O) -> O {
    unsafe {
        lean_dec(n);
        lean_dec(c);
        s
    }
}

/// The extension's initial state `categoryParserFnRef.get` (an `IO` action, owned).
unsafe extern "C" fn category_parser_fn_ref_get(r: O, _w: O) -> O {
    unsafe {
        let v = lean_st_ref_get(r);
        lean_dec(r);
        lean_io_result_mk_ok(v)
    }
}

unsafe extern "C" {
    fn l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg() -> O;
    fn lean_st_ref_get(r: O) -> O;
}

/// `Syntax.node .none k args`.
fn stx_node(k: Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), k, Array::from_vec(args))
}

/// `withForbiddens._auto_1`: the syntax of the tactic `decide`.
fn with_forbiddens_auto() -> Syntax {
    let tac = |n: &str| Name::of(&["Lean", "Parser", "Tactic", n]);
    let null = || kind(unsafe { l_Lean_nullKind });
    let opt_config = stx_node(tac("optConfig"), vec![stx_node(null(), vec![])]);
    let decide = stx_node(
        tac("decide"),
        vec![
            Syntax::atom(SourceInfo::none(), Str::new("decide")),
            opt_config,
        ],
    );
    stx_node(
        tac("tacticSeq"),
        vec![stx_node(
            tac("tacticSeq1Indented"),
            vec![stx_node(null(), vec![decide])],
        )],
    )
}

/// `Parser` value of `{ fn, info }`.
unsafe fn parser_global(g: *mut O, info: ParserInfo, f: Closure) {
    unsafe { set(g, Parser::mk(info, f).into_raw()) }
}

/// The closed terms set up before the first built-in registration.
unsafe fn init_globals_1() {
    unsafe {
        set(
            &raw mut l_Lean_Parser_epsilonInfo,
            info_ft(FirstTokens::epsilon()).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instAndThenParserFn,
            closure(inst_andthen_fn as *const (), 2, vec![]).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instAndThenParser,
            closure(inst_andthen as *const (), 2, vec![]).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instOrElseParserFn,
            closure(inst_orelse_fn as *const (), 2, vec![]).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instOrElseParser,
            closure(inst_orelse as *const (), 2, vec![]).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instBEqOrElseOnAntiquotBehavior,
            closure(
                l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed as *const (),
                2,
                vec![],
            )
            .into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instBEqRecoveryContext,
            closure(
                l_Lean_Parser_instBEqRecoveryContext_beq___boxed as *const (),
                2,
                vec![],
            )
            .into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instReprRecoveryContext,
            closure(
                l_Lean_Parser_instReprRecoveryContext_repr___boxed as *const (),
                2,
                vec![],
            )
            .into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instCoeStringParser,
            closure(l_Lean_Parser_symbol as *const (), 1, vec![]).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_skip,
            Parser::mk(epsilon_info(), pfn(skip_fn_c as *const ())).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_pushNone,
            parser_of(pfn(push_none_fn_c as *const ())).into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_checkNoImmediateColon,
            parser_of(pfn(check_no_immediate_colon_fn_c as *const ())).into_raw(),
        );
        let tables = lean_alloc_ctor(0, 4, 0);
        lean_ctor_set(tables, 0, lean_box(1));
        lean_ctor_set(tables, 1, lean_box(0));
        lean_ctor_set(tables, 2, lean_box(1));
        lean_ctor_set(tables, 3, lean_box(0));
        set(
            &raw mut l_Lean_Parser_instInhabitedPrattParsingTables,
            tables,
        );
        set(
            &raw mut l_Lean_Parser_instBEqLeadingIdentBehavior,
            closure(
                l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed as *const (),
                2,
                vec![],
            )
            .into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_instReprLeadingIdentBehavior,
            closure(
                l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed as *const (),
                2,
                vec![],
            )
            .into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_categoryParserFn___closed__1,
            closure(inhabited_category_parser_fn as *const (), 3, vec![]).into_raw(),
        );
    }
}

/// Runs a generated registration, `None` on success.
unsafe fn reg(r: O) -> core::option::Option<O> {
    unsafe {
        if lean_io_result_is_ok(r) {
            lean_dec(r);
            None
        } else {
            Some(r)
        }
    }
}

macro_rules! try_reg {
    ($builtin:expr, $($f:ident),*) => {
        if $builtin {
            $( if let Some(e) = reg(lean_abi::lean::parser::basic::registrations::$f()) { return Some(e); } )*
        }
    };
}

/// `runtime_initialize_Lean_Parser_Basic`, in the order of Lean's initializer.
unsafe fn runtime_init(builtin: bool) -> core::option::Option<O> {
    unsafe {
        init_globals_1();
        try_reg!(
            builtin, reg_0, reg_1, reg_2, reg_3, reg_4, reg_5, reg_6, reg_7, reg_8, reg_9
        );
        let atomic = |g: *mut O, f: *const (), k: &str| parser_global(g, mk_atomic_info(k), pfn(f));
        atomic(
            &raw mut l_Lean_Parser_numLitNoAntiquot,
            num_lit_fn_c as *const (),
            "num",
        );
        atomic(
            &raw mut l_Lean_Parser_hexnumNoAntiquot,
            hexnum_fn_c as *const (),
            "hexnum",
        );
        atomic(
            &raw mut l_Lean_Parser_scientificLitNoAntiquot,
            scientific_lit_fn_c as *const (),
            "scientific",
        );
        atomic(
            &raw mut l_Lean_Parser_strLitNoAntiquot,
            str_lit_fn_c as *const (),
            "str",
        );
        atomic(
            &raw mut l_Lean_Parser_charLitNoAntiquot,
            char_lit_fn_c as *const (),
            "char",
        );
        atomic(
            &raw mut l_Lean_Parser_nameLitNoAntiquot,
            name_lit_fn_c as *const (),
            "name",
        );
        atomic(
            &raw mut l_Lean_Parser_identNoAntiquot,
            ident_fn_c as *const (),
            "ident",
        );
        set(
            &raw mut l_Lean_Parser_rawIdentNoAntiquot,
            parser_of(parser_fn(raw_ident_fn_c as *const (), vec![lean_box(1)])).into_raw(),
        );
        parser_global(
            &raw mut l_Lean_Parser_hygieneInfoNoAntiquot,
            node_info(&kind(l_Lean_hygieneInfoKind), &epsilon_info()),
            pfn(hygiene_info_fn_c as *const ()),
        );
        try_reg!(
            builtin, reg_10, reg_11, reg_12, reg_13, reg_14, reg_15, reg_16, reg_17, reg_18
        );
        set(
            &raw mut l_Lean_Parser_eoi,
            parser_of(pfn(eoi_fn_c as *const ())).into_raw(),
        );
        let kinds = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(
            kinds,
            0,
            l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg(),
        );
        lean_inc(l_Lean_Parser_instInhabitedPrattParsingTables);
        let cat = lean_alloc_ctor(0, 3, 1);
        lean_ctor_set(cat, 0, lean_box(0));
        lean_ctor_set(cat, 1, kinds);
        lean_ctor_set(cat, 2, l_Lean_Parser_instInhabitedPrattParsingTables);
        lean_ctor_set_uint8(cat, 24, 0);
        set(
            &raw mut l_Lean_Parser_instInhabitedParserCategory_default,
            cat,
        );
        l_Lean_Parser_instInhabitedParserCategory = cat;
        let r =
            lean_st_mk_ref(closure(default_category_parser_fn as *const (), 3, vec![]).into_raw());
        set(&raw mut l_Lean_Parser_categoryParserFnRef, r);
        lean_inc(r);
        let mk_initial = closure(category_parser_fn_ref_get as *const (), 2, vec![r]).into_raw();
        let ext_name = Name::of(&["Lean", "Parser", "categoryParserFnExtension"]).into_raw();
        let res = l_Lean_registerEnvExtension___redArg(
            mk_initial,
            lean_box(0),
            lean_box(2),
            ext_name,
            0,
            0,
        );
        if !lean_io_result_is_ok(res) {
            return Some(res);
        }
        let ext = lean_io_result_get_value(res);
        lean_inc(ext);
        lean_dec(res);
        set(&raw mut l_Lean_Parser_categoryParserFnExtension, ext);
        try_reg!(builtin, reg_19);
        set(
            &raw mut l_Lean_Parser_antiquotNestedExpr,
            mk_antiquot_nested_expr().into_raw(),
        );
        set(
            &raw mut l_Lean_Parser_antiquotExpr,
            mk_antiquot_expr().into_raw(),
        );
        try_reg!(builtin, reg_20, reg_21, reg_22, reg_23, reg_24);
        let field_idx = Parser::mk(mk_atomic_info("fieldIdx"), pfn(field_idx_fn_c as *const ()));
        let fi = with_antiquot(
            &mk_antiquot(&Str::new("fieldIdx"), &Name::of(&["fieldIdx"]), true, false),
            &field_idx,
        );
        set(&raw mut l_Lean_Parser_fieldIdx, fi.into_raw());
        None
    }
}

unsafe extern "C" {
    fn lean_st_mk_ref(v: O) -> O;
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Parser_Basic, meta_initialize_Lean_Parser_Basic, initialize_Lean_Parser_Basic;
    imports: [
        Lean_Parser_Types: runtime_initialize_Lean_Parser_Types, initialize_Lean_Parser_Types
    ];
    globals: [
        l_Lean_Parser_epsilonInfo,
        l_Lean_Parser_instAndThenParserFn,
        l_Lean_Parser_instAndThenParser,
        l_Lean_Parser_instOrElseParserFn,
        l_Lean_Parser_instOrElseParser,
        l_Lean_Parser_instBEqOrElseOnAntiquotBehavior,
        l_Lean_Parser_instBEqRecoveryContext,
        l_Lean_Parser_instReprRecoveryContext,
        l_Lean_Parser_numLitNoAntiquot,
        l_Lean_Parser_hexnumNoAntiquot,
        l_Lean_Parser_scientificLitNoAntiquot,
        l_Lean_Parser_strLitNoAntiquot,
        l_Lean_Parser_charLitNoAntiquot,
        l_Lean_Parser_nameLitNoAntiquot,
        l_Lean_Parser_identNoAntiquot,
        l_Lean_Parser_rawIdentNoAntiquot,
        l_Lean_Parser_hygieneInfoNoAntiquot,
        l_Lean_Parser_eoi,
        l_Lean_Parser_instInhabitedPrattParsingTables,
        l_Lean_Parser_instBEqLeadingIdentBehavior,
        l_Lean_Parser_instReprLeadingIdentBehavior,
        l_Lean_Parser_instInhabitedParserCategory_default,
        l_Lean_Parser_instInhabitedParserCategory,
        l_Lean_Parser_categoryParserFnRef,
        l_Lean_Parser_categoryParserFnExtension,
        l_Lean_Parser_checkNoImmediateColon,
        l_Lean_Parser_pushNone,
        l_Lean_Parser_antiquotNestedExpr,
        l_Lean_Parser_antiquotExpr,
        l_Lean_Parser_instCoeStringParser,
        l_Lean_Parser_fieldIdx,
        l_Lean_Parser_skip,
        l_Lean_Parser_withForbiddens___auto__1
    ];
    aliases: [];
    runtime: |builtin| unsafe { runtime_init(builtin != 0) };
    meta: |_builtin| unsafe {
        set(&raw mut l_Lean_Parser_withForbiddens___auto__1, with_forbiddens_auto().into_raw());
        None
    };
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = global_addresses();
    v.extend([
        l_Lean_Parser_andthen as *const (),
        l_Lean_Parser_andthenFn as *const (),
        l_Lean_Parser_andthenInfo as *const (),
        l_Lean_Parser_anyOfFn as *const (),
        l_Lean_Parser_atomic as *const (),
        l_Lean_Parser_atomicFn as *const (),
        l_Lean_Parser_binNumberFn as *const (),
        l_Lean_Parser_binNumberFn___boxed as *const (),
        l_Lean_Parser_categoryParser as *const (),
        l_Lean_Parser_categoryParserFn as *const (),
        l_Lean_Parser_charLitFn as *const (),
        l_Lean_Parser_charLitFnAux as *const (),
        l_Lean_Parser_checkLhsPrec as *const (),
        l_Lean_Parser_checkLhsPrecFn as *const (),
        l_Lean_Parser_checkLhsPrecFn___boxed as *const (),
        l_Lean_Parser_checkLhsPrecFn___redArg as *const (),
        l_Lean_Parser_checkLhsPrecFn___redArg___boxed as *const (),
        l_Lean_Parser_checkPrec as *const (),
        l_Lean_Parser_checkPrecFn as *const (),
        l_Lean_Parser_checkPrecFn___boxed as *const (),
        l_Lean_Parser_checkStackTop as *const (),
        l_Lean_Parser_checkStackTopFn as *const (),
        l_Lean_Parser_checkStackTopFn___boxed as *const (),
        l_Lean_Parser_checkStackTopFn___redArg as *const (),
        l_Lean_Parser_checkTailLinebreak as *const (),
        l_Lean_Parser_checkTailLinebreak___boxed as *const (),
        l_Lean_Parser_checkTailNoWs as *const (),
        l_Lean_Parser_checkTailNoWs___boxed as *const (),
        l_Lean_Parser_checkTailWs as *const (),
        l_Lean_Parser_checkTailWs___boxed as *const (),
        l_Lean_Parser_chFn as *const (),
        l_Lean_Parser_chFn___boxed as *const (),
        l_Lean_Parser_dbgTraceState as *const (),
        l_Lean_Parser_dbgTraceStateFn as *const (),
        l_Lean_Parser_decimalNumberFn as *const (),
        l_Lean_Parser_decimalNumberFn___boxed as *const (),
        l_Lean_Parser_decQuotDepth as *const (),
        l_Lean_Parser_eoiFn as *const (),
        l_Lean_Parser_eoiFn___boxed as *const (),
        l_Lean_Parser_errorAtSavedPos as *const (),
        l_Lean_Parser_errorAtSavedPos___boxed as *const (),
        l_Lean_Parser_errorAtSavedPosFn as *const (),
        l_Lean_Parser_errorAtSavedPosFn___boxed as *const (),
        l_Lean_Parser_expectTokenFn as *const (),
        l_Lean_Parser_expectTokenFn___boxed as *const (),
        l_Lean_Parser_fieldIdxFn as *const (),
        l_Lean_Parser_finishCommentBlock as *const (),
        l_Lean_Parser_finishCommentBlock___boxed as *const (),
        l_Lean_Parser_hexDigitFn as *const (),
        l_Lean_Parser_hexDigitFn___boxed as *const (),
        l_Lean_Parser_hexNumberFn as *const (),
        l_Lean_Parser_hexNumberFn___boxed as *const (),
        l_Lean_Parser_hexnumFn as *const (),
        l_Lean_Parser_hygieneInfoFn as *const (),
        l_Lean_Parser_hygieneInfoFn___boxed as *const (),
        l_Lean_Parser_identEq as *const (),
        l_Lean_Parser_identEqFn as *const (),
        l_Lean_Parser_identFn as *const (),
        l_Lean_Parser_identFnAux as *const (),
        l_Lean_Parser_identFnAux___boxed as *const (),
        l_Lean_Parser_incQuotDepth as *const (),
        l_Lean_Parser_indexed as *const (),
        l_Lean_Parser_indexed___boxed as *const (),
        l_Lean_Parser_indexed___redArg as *const (),
        l_Lean_Parser_indexed___redArg___boxed as *const (),
        l_Lean_Parser_instBEqLeadingIdentBehavior_beq as *const (),
        l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed as *const (),
        l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq as *const (),
        l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed as *const (),
        l_Lean_Parser_instBEqRecoveryContext_beq as *const (),
        l_Lean_Parser_instBEqRecoveryContext_beq___boxed as *const (),
        l_Lean_Parser_instDecidableEqRecoveryContext as *const (),
        l_Lean_Parser_instDecidableEqRecoveryContext___boxed as *const (),
        l_Lean_Parser_instDecidableEqRecoveryContext_decEq as *const (),
        l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed as *const (),
        l_Lean_Parser_instReprLeadingIdentBehavior_repr as *const (),
        l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed as *const (),
        l_Lean_Parser_instReprRecoveryContext_repr as *const (),
        l_Lean_Parser_instReprRecoveryContext_repr___boxed as *const (),
        l_Lean_Parser_instReprRecoveryContext_repr___redArg as *const (),
        l_Lean_Parser_invalidLongestMatchParser as *const (),
        l_Lean_Parser_isIdCont as *const (),
        l_Lean_Parser_isIdCont___boxed as *const (),
        l_Lean_Parser_isQuotableCharDefault as *const (),
        l_Lean_Parser_isQuotableCharDefault___boxed as *const (),
        l_Lean_Parser_isRawStrLitStart as *const (),
        l_Lean_Parser_isRawStrLitStart___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_both_elim as *const (),
        l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg as *const (),
        l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_ctorElim as *const (),
        l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg as *const (),
        l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_default_elim as *const (),
        l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg as *const (),
        l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_symbol_elim as *const (),
        l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed as *const (),
        l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg as *const (),
        l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed as *const (),
        l_Lean_Parser_leadingNode as *const (),
        l_Lean_Parser_leadingParser as *const (),
        l_Lean_Parser_leadingParserAux as *const (),
        l_Lean_Parser_leadingParserAux___boxed as *const (),
        l_Lean_Parser_leadingParser___boxed as *const (),
        l_Lean_Parser_longestMatchFn as *const (),
        l_Lean_Parser_longestMatchFnAux as *const (),
        l_Lean_Parser_longestMatchFnAux___boxed as *const (),
        l_Lean_Parser_longestMatchMkResult as *const (),
        l_Lean_Parser_longestMatchMkResult___boxed as *const (),
        l_Lean_Parser_longestMatchStep as *const (),
        l_Lean_Parser_longestMatchStep___boxed as *const (),
        l_Lean_Parser_lookahead as *const (),
        l_Lean_Parser_lookaheadFn as *const (),
        l_Lean_Parser_many1Fn as *const (),
        l_Lean_Parser_many1NoAntiquot as *const (),
        l_Lean_Parser_many1Unbox as *const (),
        l_Lean_Parser_manyAux as *const (),
        l_Lean_Parser_manyFn as *const (),
        l_Lean_Parser_manyNoAntiquot as *const (),
        l_Lean_Parser_mergeOrElseErrors as *const (),
        l_Lean_Parser_mergeOrElseErrors___boxed as *const (),
        l_Lean_Parser_mkAntiquot as *const (),
        l_Lean_Parser_mkAntiquot___boxed as *const (),
        l_Lean_Parser_mkAntiquotSplice as *const (),
        l_Lean_Parser_mkAtomicInfo as *const (),
        l_Lean_Parser_mkIdResult as *const (),
        l_Lean_Parser_mkIdResult___boxed as *const (),
        l_Lean_Parser_mkNodeToken as *const (),
        l_Lean_Parser_mkNodeToken___boxed as *const (),
        l_Lean_Parser_mkTokenAndFixPos as *const (),
        l_Lean_Parser_mkTokenAndFixPos___boxed as *const (),
        l_Lean_Parser_nameLitFn as *const (),
        l_Lean_Parser_node as *const (),
        l_Lean_Parser_nodeFn as *const (),
        l_Lean_Parser_nodeInfo as *const (),
        l_Lean_Parser_nodeWithAntiquot as *const (),
        l_Lean_Parser_nodeWithAntiquot___boxed as *const (),
        l_Lean_Parser_noFirstTokenInfo as *const (),
        l_Lean_Parser_nonReservedSymbol as *const (),
        l_Lean_Parser_nonReservedSymbol___boxed as *const (),
        l_Lean_Parser_nonReservedSymbolFn as *const (),
        l_Lean_Parser_nonReservedSymbolFnAux as *const (),
        l_Lean_Parser_nonReservedSymbolInfo as *const (),
        l_Lean_Parser_nonReservedSymbolInfo___boxed as *const (),
        l_Lean_Parser_nonReservedSymbolNoAntiquot as *const (),
        l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed as *const (),
        l_Lean_Parser_notFollowedBy as *const (),
        l_Lean_Parser_notFollowedByFn as *const (),
        l_Lean_Parser_notFollowedByFn___boxed as *const (),
        l_Lean_Parser_numberFnAux as *const (),
        l_Lean_Parser_numberFnAux___boxed as *const (),
        l_Lean_Parser_numLitFn as *const (),
        l_Lean_Parser_octalNumberFn as *const (),
        l_Lean_Parser_octalNumberFn___boxed as *const (),
        l_Lean_Parser_optionalFn as *const (),
        l_Lean_Parser_optionalInfo as *const (),
        l_Lean_Parser_optionalNoAntiquot as *const (),
        l_Lean_Parser_orelse as *const (),
        l_Lean_Parser_orelseFn as *const (),
        l_Lean_Parser_orelseFnCore as *const (),
        l_Lean_Parser_orelseFnCore___boxed as *const (),
        l_Lean_Parser_orelseInfo as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___boxed as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg as *const (),
        l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg___boxed as *const (),
        l_Lean_Parser_ParserContext_mkEmptySubstringAt as *const (),
        l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed as *const (),
        l_Lean_Parser_ParserState_keepLatest as *const (),
        l_Lean_Parser_ParserState_keepLatest___boxed as *const (),
        l_Lean_Parser_ParserState_keepNewError as *const (),
        l_Lean_Parser_ParserState_keepNewError___boxed as *const (),
        l_Lean_Parser_ParserState_keepPrevError as *const (),
        l_Lean_Parser_ParserState_keepPrevError___boxed as *const (),
        l_Lean_Parser_ParserState_keepTop as *const (),
        l_Lean_Parser_ParserState_keepTop___boxed as *const (),
        l_Lean_Parser_ParserState_mergeErrors as *const (),
        l_Lean_Parser_ParserState_mergeErrors___boxed as *const (),
        l_Lean_Parser_ParserState_replaceLongest as *const (),
        l_Lean_Parser_ParserState_replaceLongest___boxed as *const (),
        l_Lean_Parser_peekToken as *const (),
        l_Lean_Parser_peekTokenAux as *const (),
        l_Lean_Parser_prattParser as *const (),
        l_Lean_Parser_prattParser___boxed as *const (),
        l_Lean_Parser_quotedCharCoreFn as *const (),
        l_Lean_Parser_quotedCharCoreFn___boxed as *const (),
        l_Lean_Parser_quotedCharFn as *const (),
        l_Lean_Parser_quotedStringFn as *const (),
        l_Lean_Parser_rawCh as *const (),
        l_Lean_Parser_rawCh___boxed as *const (),
        l_Lean_Parser_rawFn as *const (),
        l_Lean_Parser_rawFn___boxed as *const (),
        l_Lean_Parser_rawIdentFn as *const (),
        l_Lean_Parser_rawIdentFn___boxed as *const (),
        l_Lean_Parser_rawStrLitFnAux as *const (),
        l_Lean_Parser_recover as *const (),
        l_Lean_Parser_recoverFn as *const (),
        l_Lean_Parser_recover_x27 as *const (),
        l_Lean_Parser_runLongestMatchParser as *const (),
        l_Lean_Parser_satisfyFn as *const (),
        l_Lean_Parser_satisfyFn___boxed as *const (),
        l_Lean_Parser_satisfySymbolFn as *const (),
        l_Lean_Parser_scientificLitFn as *const (),
        l_Lean_Parser_sepBy as *const (),
        l_Lean_Parser_sepBy1 as *const (),
        l_Lean_Parser_sepBy1___boxed as *const (),
        l_Lean_Parser_sepBy1Fn as *const (),
        l_Lean_Parser_sepBy1Fn___boxed as *const (),
        l_Lean_Parser_sepBy1Info as *const (),
        l_Lean_Parser_sepBy1NoAntiquot as *const (),
        l_Lean_Parser_sepBy1NoAntiquot___boxed as *const (),
        l_Lean_Parser_sepBy___boxed as *const (),
        l_Lean_Parser_sepByElemParser as *const (),
        l_Lean_Parser_sepByFn as *const (),
        l_Lean_Parser_sepByFn___boxed as *const (),
        l_Lean_Parser_sepByInfo as *const (),
        l_Lean_Parser_sepByNoAntiquot as *const (),
        l_Lean_Parser_sepByNoAntiquot___boxed as *const (),
        l_Lean_Parser_setExpected as *const (),
        l_Lean_Parser_setExpectedFn as *const (),
        l_Lean_Parser_setLhsPrec as *const (),
        l_Lean_Parser_setLhsPrecFn as *const (),
        l_Lean_Parser_setLhsPrecFn___boxed as *const (),
        l_Lean_Parser_setLhsPrecFn___redArg as *const (),
        l_Lean_Parser_strAux as *const (),
        l_Lean_Parser_strAux___boxed as *const (),
        l_Lean_Parser_stringGapFn as *const (),
        l_Lean_Parser_stringGapFn___boxed as *const (),
        l_Lean_Parser_strLitFn as *const (),
        l_Lean_Parser_strLitFnAux as *const (),
        l_Lean_Parser_strLitFnAux___boxed as *const (),
        l_Lean_Parser_suppressInsideQuot as *const (),
        l_Lean_Parser_symbol as *const (),
        l_Lean_Parser_symbolFn as *const (),
        l_Lean_Parser_symbolFnAux as *const (),
        l_Lean_Parser_symbolInfo as *const (),
        l_Lean_Parser_symbolNoAntiquot as *const (),
        l_Lean_Parser_takeDigitsFn as *const (),
        l_Lean_Parser_takeDigitsFn___boxed as *const (),
        l_Lean_Parser_takeUntilFn as *const (),
        l_Lean_Parser_takeUntilFn___boxed as *const (),
        l_Lean_Parser_takeWhile1Fn as *const (),
        l_Lean_Parser_takeWhileFn as *const (),
        l_Lean_Parser_takeWhileFn___boxed as *const (),
        l_Lean_Parser_termParser as *const (),
        l_Lean_Parser_tokenAntiquotFn as *const (),
        l_Lean_Parser_tokenFn as *const (),
        l_Lean_Parser_TokenMap_insert as *const (),
        l_Lean_Parser_TokenMap_insert___redArg as *const (),
        l_Lean_Parser_TokenMap_instEmptyCollection as *const (),
        l_Lean_Parser_TokenMap_instEmptyCollection___redArg as *const (),
        l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed as *const (),
        l_Lean_Parser_TokenMap_instForInProdNameListOfMonad as *const (),
        l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1 as *const (),
        l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg as *const (),
        l_Lean_Parser_TokenMap_instInhabited as *const (),
        l_Lean_Parser_TokenMap_instInhabited___redArg as *const (),
        l_Lean_Parser_TokenMap_instInhabited___redArg___boxed as *const (),
        l_Lean_Parser_tokenWithAntiquot as *const (),
        l_Lean_Parser_trailingLoop as *const (),
        l_Lean_Parser_trailingLoopStep as *const (),
        l_Lean_Parser_trailingNode as *const (),
        l_Lean_Parser_trailingNodeAux as *const (),
        l_Lean_Parser_trailingNodeFn as *const (),
        l_Lean_Parser_unicodeSymbol as *const (),
        l_Lean_Parser_unicodeSymbol___boxed as *const (),
        l_Lean_Parser_unicodeSymbolFn as *const (),
        l_Lean_Parser_unicodeSymbolFnAux as *const (),
        l_Lean_Parser_unicodeSymbolInfo as *const (),
        l_Lean_Parser_unicodeSymbolNoAntiquot as *const (),
        l_Lean_Parser_unicodeSymbolNoAntiquot___boxed as *const (),
        l_Lean_Parser_unicodeSymbolNoAntiquot___redArg as *const (),
        l_Lean_Parser_unicodeSymbol___redArg as *const (),
        l_Lean_Parser_whitespace as *const (),
        l_Lean_Parser_withAntiquot as *const (),
        l_Lean_Parser_withAntiquotAcceptLhs as *const (),
        l_Lean_Parser_withAntiquotFn as *const (),
        l_Lean_Parser_withAntiquotFn___boxed as *const (),
        l_Lean_Parser_withAntiquotSpliceAndSuffix as *const (),
        l_Lean_Parser_withAntiquotSuffixSplice as *const (),
        l_Lean_Parser_withForbidden as *const (),
        l_Lean_Parser_withForbiddens as *const (),
        l_Lean_Parser_withForbiddens___redArg as *const (),
        l_Lean_Parser_withoutForbidden as *const (),
        l_Lean_Parser_withoutInfo as *const (),
        l_Lean_Parser_withoutPosition as *const (),
        l_Lean_Parser_withPosition as *const (),
        l_Lean_Parser_withPositionAfterLinebreak as *const (),
        l_Lean_Parser_withResultOf as *const (),
        l_Lean_Parser_withResultOfFn as *const (),
        l_Lean_Parser_withResultOfInfo as *const (),
        l_Lean_Syntax_foldArgs as *const (),
        l_Lean_Syntax_foldArgs___boxed as *const (),
        l_Lean_Syntax_foldArgsM as *const (),
        l_Lean_Syntax_foldArgsM___boxed as *const (),
        l_Lean_Syntax_foldArgsM___redArg as *const (),
        l_Lean_Syntax_foldArgsM___redArg___boxed as *const (),
        l_Lean_Syntax_foldArgs___redArg as *const (),
        l_Lean_Syntax_foldArgs___redArg___boxed as *const (),
        l_Lean_Syntax_forArgsM as *const (),
        l_Lean_Syntax_forArgsM___boxed as *const (),
        l_Lean_Syntax_forArgsM___redArg as *const (),
        l_Lean_Syntax_forArgsM___redArg___boxed as *const (),
        runtime_initialize_Lean_Parser_Basic as *const (),
        meta_initialize_Lean_Parser_Basic as *const (),
        initialize_Lean_Parser_Basic as *const (),
        &raw const l_Lean_Parser_instInhabitedLeadingIdentBehavior as *const (),
        &raw const l_Lean_Parser_instInhabitedLeadingIdentBehavior_default as *const (),
    ]);
    v
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_leadingParser___boxed(
    k: O,
    t: O,
    b: O,
    a: O,
    c: O,
    s: O,
) -> O {
    unsafe { l_Lean_Parser_leadingParser(k, t, ub(b), a, c, s) }
}
