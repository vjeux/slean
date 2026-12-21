//! The compiled lambdas of Lean v4.36.0's `src/Lean/Parser/Basic.lean` and `Types.lean` that
//! slean-parser's parsers close over (`import!` paps of their `l_…___lam__N` symbols, built into
//! `Parser`/`ParserInfo` objects), as Rust exports: the all-Rust binary has no compiled lambdas
//! (the oracle's `refscan --calls`, Dec 11). Each mirrors its IR body (raw glue: `Obj`, borrowed
//! `&Obj`, `u32` characters, `u8` Booleans).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::parser::types::{
    CacheableParserContext, CacheableParserContextApi as _, ParserCacheApi as _, ParserInfo,
    ParserInfoApi as _, ParserState, ParserStateApi as _,
};
use lean_types::prelude::*;

// `lean_apply_1`/`lean_apply_2` directly: these lambdas run for every builtin parser at
// start-up (the token and kind tables), so no argument vector and no generic `lean_apply_m`.
fn app1(f: &Obj, a: Obj) -> Obj {
    Closure::cast_ref(f).apply1(a)
}

thread_local! {
    /// spec 023 FR90: the collectors the running [`collect`] applied, by address.
    static COLLECTED: std::cell::RefCell<Option<rustc_hash::FxHashSet<usize>>> = Default::default();
}

/// spec 023 FR90: `collectKinds init`, each collector it composes applied once (a parser reached
/// again adds what the kind set already holds; Lean's walk repeats every shared one).
pub fn collect(collector: &Obj, init: Obj) -> Obj {
    let outer = COLLECTED.with(|c| c.replace(Some(Default::default())));
    let r = app1(collector, init);
    COLLECTED.with(|c| *c.borrow_mut() = outer);
    r
}

/// `info.collectTokens []`, in full: its repeats and order are Lean's (spec 023 FR90).
pub fn tokens_of(info: &ParserInfo) -> lean_types::List<LString> {
    Value::from_obj(app1(
        info.collect_tokens(),
        lean_types::List::<LString>::nil().into_obj(),
    ))
}

/// `info.collectKinds init` ([`collect`]).
pub fn kinds_of<T: Value>(info: &ParserInfo, init: T) -> T {
    T::from_obj(collect(info.collect_kinds(), init.into_obj()))
}

/// A part of a composed collector within [`collect`]: `s` itself when applied already.
fn collect_part(f: &Obj, s: Obj) -> Obj {
    let again = COLLECTED.with(|c| {
        c.borrow_mut()
            .as_mut()
            .is_some_and(|set| !set.insert(f.addr()))
    });
    if again { s } else { app1(f, s) }
}

fn app2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

fn ctx(o: Obj) -> CacheableParserContext {
    CacheableParserContext::from_obj(o)
}

/// `andthenInfo`'s `fun s => g (f s)` (collectTokens).
#[lean_obj::lean_export("Lean.Parser.andthenInfo._lam_0")]
pub fn andthen_info_lam_0(f: Obj, g: Obj, s: Obj) -> Obj {
    app1(&g, app1(&f, s))
}
/// `andthenInfo`'s `fun s => g (f s)` (collectKinds).
#[lean_obj::lean_export("Lean.Parser.andthenInfo._lam_1")]
pub fn andthen_info_lam_1(f: Obj, g: Obj, s: Obj) -> Obj {
    collect_part(&g, collect_part(&f, s))
}
/// `binNumberFn`'s `fun c => c == '0' || c == '1'`.
#[lean_obj::lean_export("Lean.Parser.binNumberFn._lam_0", boxed)]
pub fn bin_number_fn_lam_0(c: u32) -> u8 {
    (c == '0' as u32 || c == '1' as u32) as u8
}
/// `categoryParser`'s `fun c => { c with prec }`.
#[lean_obj::lean_export("Lean.Parser.categoryParser._lam_0")]
pub fn category_parser_lam_0(prec: Obj, c: Obj) -> Obj {
    ctx(c).with_prec(Value::from_obj(prec)).into_obj()
}
/// `chFn c`'s `fun d => d == c` (as compiled: `c == d`).
#[lean_obj::lean_export("Lean.Parser.chFn._lam_0", boxed)]
pub fn ch_fn_lam_0(c: u32, d: u32) -> u8 {
    (c == d) as u8
}
/// `dbgTraceStateFn`'s `fun _ => s`.
#[lean_obj::lean_export("Lean.Parser.dbgTraceStateFn._lam_0", boxed)]
pub fn dbg_trace_state_fn_lam_0(s: &Obj, _u: Obj) -> Obj {
    s.clone()
}
/// `hexNumberFn`'s hexadecimal digit test (`0-9`, `a-f`, `A-F`).
#[lean_obj::lean_export("Lean.Parser.hexNumberFn._lam_0", boxed)]
pub fn hex_number_fn_lam_0(c: u32) -> u8 {
    let ch = |x: char| x as u32;
    ((ch('0') <= c && c <= ch('9'))
        || (ch('a') <= c && c <= ch('f'))
        || (ch('A') <= c && c <= ch('F'))) as u8
}
/// `many1Unbox`'s `fun stx => if stx.getNumArgs == 1 then stx[0] else stx`.
#[lean_obj::lean_export("Lean.Parser.many1Unbox._lam_0", boxed)]
pub fn many1_unbox_lam_0(stx: &Obj) -> Obj {
    let s = Syntax::cast_ref(stx);
    if slean_init::core_data::init::prelude::syntax_get_num_args(s) == lean_obj::Nat::small(1) {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::small(0)).into_obj()
    } else {
        stx.clone()
    }
}
/// `nodeInfo n p`'s `fun s => (p.collectKinds s).insert n`.
#[lean_obj::lean_export("Lean.Parser.nodeInfo._lam_0")]
pub fn node_info_lam_0(f: Obj, n: Obj, s: Obj) -> Obj {
    let kinds = collect_part(&f, s);
    super::entries::syntax_node_kind_set_insert(Value::from_obj(kinds), Value::from_obj(n))
        .into_obj()
}
/// `octalNumberFn`'s `fun c => '0' ≤ c && c ≤ '7'`.
#[lean_obj::lean_export("Lean.Parser.octalNumberFn._lam_0", boxed)]
pub fn octal_number_fn_lam_0(c: u32) -> u8 {
    ('0' as u32 <= c && c <= '7' as u32) as u8
}
/// `recover`'s `fun _ => handler` (the constant parser).
#[lean_obj::lean_export("Lean.Parser.recover._lam_0", boxed)]
pub fn recover_lam_0(x: &Obj, _y: &Obj) -> Obj {
    x.clone()
}
/// `recover'`'s `fun e c s => (handler e).fn c s`.
#[lean_obj::lean_export("Lean.Parser.recover'._lam_0")]
pub fn recover_prime_lam_0(handler: Obj, e: Obj, c: Obj, s: Obj) -> Obj {
    let p = app1(&handler, e);
    let fun = match p.ctor() {
        Some(pc) => pc.field(1).clone(),
        None => unreachable!("a Parser"),
    };
    app2(&fun, c, s)
}
/// `suppressInsideQuot`'s `fun c => if c.quotDepth == 0 then { c with suppressInsideQuot :=
/// true } else c`.
#[lean_obj::lean_export("Lean.Parser.suppressInsideQuot._lam_0")]
pub fn suppress_inside_quot_lam_0(c: Obj) -> Obj {
    let c = ctx(c);
    if *c.quot_depth() == lean_obj::Nat::small(0) {
        c.with_suppress_inside_quot(true).into_obj()
    } else {
        c.into_obj()
    }
}
/// `symbolFnAux sym`'s `fun s => s == sym`.
#[lean_obj::lean_export("Lean.Parser.symbolFnAux._lam_0", boxed)]
pub fn symbol_fn_aux_lam_0(sym: &Obj, s: &Obj) -> u8 {
    (LString::cast_ref(s).as_str() == LString::cast_ref(sym).as_str()) as u8
}
/// `symbolInfo sym`'s `fun tks => sym :: tks`.
#[lean_obj::lean_export("Lean.Parser.symbolInfo._lam_0")]
pub fn symbol_info_lam_0(sym: Obj, tks: Obj) -> Obj {
    lean_types::List::<Obj>::cons(sym, Value::from_obj(tks)).into_obj()
}
/// `takeWhileFn p`'s `fun c => !p c`.
#[lean_obj::lean_export("Lean.Parser.takeWhileFn._lam_0", boxed)]
pub fn take_while_fn_lam_0(p: Obj, c: u32) -> u8 {
    let r = app1(&p, Obj::boxed(c as usize));
    (r.unbox() != Some(1)) as u8
}
/// `tokenWithAntiquot`'s `fun c s => let s := fn c s; if c.input.get s.pos == '%' then
/// tokenAntiquotFn c s else s`.
#[lean_obj::lean_export("Lean.Parser.tokenWithAntiquot._lam_0")]
pub fn token_with_antiquot_lam_0(fun: Obj, c: Obj, s: Obj) -> Obj {
    let core = match c.ctor() {
        Some(cc) => cc.field(0).clone(),
        None => unreachable!("a ParserContext"),
    };
    let input = match core.ctor() {
        Some(ic) => ic.field(0).clone(),
        None => unreachable!("an InputContext"),
    };
    let s = Closure::from_obj(fun).into_apply2(c.clone(), s);
    let pos = ParserState::cast_ref(&s).pos().clone();
    use lean_types::init::prelude::PosRawApi as _;
    let ch = slean_rt::string::utf8_get(LString::cast_ref(&input), pos.byte_idx());
    if ch == '%' as u32 {
        super::entries::token_antiquot_fn(Value::from_obj(c), ParserState::from_obj(s)).into_obj()
    } else {
        s
    }
}
/// `unicodeSymbolFnAux sym asciiSym`'s `fun s => s == sym || s == asciiSym`.
#[lean_obj::lean_export("Lean.Parser.unicodeSymbolFnAux._lam_0", boxed)]
pub fn unicode_symbol_fn_aux_lam_0(sym: &Obj, ascii: &Obj, s: &Obj) -> u8 {
    let s = LString::cast_ref(s).as_str();
    (s == LString::cast_ref(sym).as_str() || s == LString::cast_ref(ascii).as_str()) as u8
}
/// `unicodeSymbolInfo sym asciiSym`'s `fun tks => asciiSym :: sym :: tks`.
#[lean_obj::lean_export("Lean.Parser.unicodeSymbolInfo._lam_0")]
pub fn unicode_symbol_info_lam_0(sym: Obj, ascii: Obj, tks: Obj) -> Obj {
    let l = lean_types::List::<Obj>::cons(sym, Value::from_obj(tks));
    lean_types::List::<Obj>::cons(ascii, l).into_obj()
}
/// `whitespace`'s `fun c => c == '\n'`.
#[lean_obj::lean_export("Lean.Parser.whitespace._lam_0", boxed)]
pub fn whitespace_lam_0(c: u32) -> u8 {
    (c == '\n' as u32) as u8
}
/// `withAntiquotSuffixSplice kind p suffix`'s `fun c s => let s := p.fn c s; if s.hasError then
/// s else if s.stxStack.back.isAntiquots then withAntiquotSuffixSpliceFn kind suffix c s else s`.
#[lean_obj::lean_export("Lean.Parser.withAntiquotSuffixSplice._lam_0")]
pub fn with_antiquot_suffix_splice_lam_0(fun: Obj, kind: Obj, suffix: Obj, c: Obj, s: Obj) -> Obj {
    let s = Closure::from_obj(fun).into_apply2(c.clone(), s);
    let (no_error, antiquots) = {
        let st = ParserState::cast_ref(&s);
        let no_error = st.error_msg().get().is_none();
        let antiquots = no_error
            && crate::data::vocab::syntax::is_antiquots(super::entries::syntax_stack_back(
                st.stx_stack(),
            ));
        (no_error, antiquots)
    };
    if !no_error || !antiquots {
        return s;
    }
    super::basic::with_antiquot_suffix_splice_fn(
        &Value::from_obj(kind),
        &Value::from_obj(suffix),
        &Value::from_obj(c),
        ParserState::from_obj(s),
    )
    .into_obj()
}
/// `withForbidden tk`'s `fun c => if c.forbiddenTks.contains tk then c else { c with forbiddenTks
/// := c.forbiddenTks.push tk }`.
#[lean_obj::lean_export("Lean.Parser.withForbidden._lam_0")]
pub fn with_forbidden_lam_0(tk: Obj, c: Obj) -> Obj {
    let c = ctx(c);
    let tk = LString::from_obj(tk);

    {
        if c.forbidden_tks().iter().any(|t| t.as_str() == tk.as_str()) {
            return c.into_obj();
        }
        c.update_forbidden_tks(|tks| tks.push(tk)).into_obj()
    }
}
/// `mergeForbiddenTks init tks`: `init` with each token of `tks` not among `init`'s own appended.
fn merge_forbidden_tks(init: LArray<LString>, tks: &LArray<LString>) -> LArray<LString> {
    let size = init.len();
    let mut ts = init;
    for tk in tks.iter() {
        let present = (0..size).any(|i| {
            ts.get(i)
                .map(|t| t.as_str() == tk.as_str())
                .unwrap_or(false)
        });
        if !present {
            ts = ts.push(tk.clone());
        }
    }
    ts
}
/// `withForbiddens tks`' `fun c => { c with forbiddenTks := if c.forbiddenTks.isEmpty then tks
/// else mergeForbiddenTks c.forbiddenTks tks }`.
#[lean_obj::lean_export("Lean.Parser.withForbiddens._redArg._lam_0")]
pub fn with_forbiddens_lam_0(tks: Obj, c: Obj) -> Obj {
    let c = ctx(c);
    let tks = LArray::<LString>::from_obj(tks);

    {
        let merged = if c.forbidden_tks().is_empty() {
            tks
        } else {
            merge_forbidden_tks(c.forbidden_tks().clone(), &tks)
        };
        c.with_forbidden_tks(merged).into_obj()
    }
}
/// `withPositionAfterLinebreak`'s `fun c => if checkTailLinebreak prev then { c with savedPos? :=
/// some pos } else c`.
#[lean_obj::lean_export("Lean.Parser.withPositionAfterLinebreak._lam_0", boxed)]
pub fn with_position_after_linebreak_lam_0(prev: &Obj, pos: Obj, c: Obj) -> Obj {
    if super::entries::check_tail_linebreak(Syntax::cast_ref(prev)) {
        ctx(c)
            .with_saved_pos_q(lean_types::Option::some(PosRaw::from_obj(pos)))
            .into_obj()
    } else {
        c
    }
}
lean_obj::import! {
    pap fn with_position_after_linebreak_lam_0_pap(prev: Obj, pos: Obj) -> Closure =
        "l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed" / 3;
    pap fn with_position_lam_0_pap(s: Obj) -> Closure = "l_Lean_Parser_withPosition___lam__0___boxed" / 2;
}
/// `withPositionAfterLinebreak p`'s `fun c s => adaptCacheableContextFn (…s.stxStack.back,
/// s.pos…) p c s`.
#[lean_obj::lean_export("Lean.Parser.withPositionAfterLinebreak._lam_1")]
pub fn with_position_after_linebreak_lam_1(p: Obj, c: Obj, s: Obj) -> Obj {
    let (prev, pos) = {
        let st = ParserState::cast_ref(&s);
        (
            super::entries::syntax_stack_back(st.stx_stack()),
            st.pos().clone(),
        )
    };
    let f = with_position_after_linebreak_lam_0_pap(prev.into_obj(), pos.into_obj());
    super::entries::adapt_cacheable_context_fn(
        f.into_obj(),
        p,
        Value::from_obj(c),
        ParserState::from_obj(s),
    )
    .into_obj()
}
/// `withPosition`'s `fun c => { c with savedPos? := some s.pos }`.
#[lean_obj::lean_export("Lean.Parser.withPosition._lam_0", boxed)]
pub fn with_position_lam_0(s: &Obj, c: Obj) -> Obj {
    let pos = ParserState::cast_ref(s).pos().clone();
    ctx(c)
        .with_saved_pos_q(lean_types::Option::some(pos))
        .into_obj()
}
/// `withPosition p`'s `fun c s => adaptCacheableContextFn (…s…) p c s`.
#[lean_obj::lean_export("Lean.Parser.withPosition._lam_1")]
pub fn with_position_lam_1(p: Obj, c: Obj, s: Obj) -> Obj {
    let f = with_position_lam_0_pap(s.clone());
    super::entries::adapt_cacheable_context_fn(
        f.into_obj(),
        p,
        Value::from_obj(c),
        ParserState::from_obj(s),
    )
    .into_obj()
}
/// `withoutForbidden`'s `fun c => { c with forbiddenTks := #[] }`.
#[lean_obj::lean_export("Lean.Parser.withoutForbidden._lam_0")]
pub fn without_forbidden_lam_0(c: Obj) -> Obj {
    ctx(c).with_forbidden_tks(LArray::new()).into_obj()
}
/// `withoutPosition`'s `fun c => { c with savedPos? := none }`.
#[lean_obj::lean_export("Lean.Parser.withoutPosition._lam_0")]
pub fn without_position_lam_0(c: Obj) -> Obj {
    ctx(c)
        .with_saved_pos_q(lean_types::Option::none())
        .into_obj()
}
/// `adaptUncacheableContextFn f p`'s `fun c s => p (f c) s`.
#[lean_obj::lean_export("Lean.Parser.adaptUncacheableContextFn._lam_0")]
pub fn adapt_uncacheable_context_fn_lam_0(f: Obj, p: Obj, c: Obj, s: Obj) -> Obj {
    // `f` released before `p` runs (see types::adapt_cacheable_context_fn).
    let c = app1(&f, c);
    drop(f);
    app2(&p, c, s)
}
/// `withResetCacheFn p`'s `fun c s => …`: `p` run with an empty parser cache (the token cache
/// kept), the original parser cache put back afterwards.
#[lean_obj::lean_export("Lean.Parser.withResetCacheFn._lam_0")]
pub fn with_reset_cache_fn_lam_0(p: Obj, c: Obj, s: Obj) -> Obj {
    use slean_rt::containers::HashMapExt as _;
    let s = ParserState::from_obj(s);
    let cache = s.cache().clone();
    let saved = cache.parser_cache().clone();
    let empty = lean_types::lean_std::data::hash_map::basic::HashMap::<
        lean_types::init::prelude::Name,
        Obj,
    >::empty();
    let s = s.with_cache(cache.with_parser_cache(Value::from_obj(empty.into_obj())));
    let s = ParserState::from_obj(app2(&p, c, s.into_obj()));
    let cache = s.cache().clone();
    s.with_cache(cache.with_parser_cache(saved)).into_obj()
}
