//! Port of Lean v4.36.0's `src/Lean/Parser/Types.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the parser's input and module contexts, its state (syntax stack, position, cache,
//! errors), first-token sets, `ParserInfo`/`Parser`, and the caching combinators. Definitions in
//! the source's order (as extension traits over the generated views); the C entry points compiled
//! Lean calls are at the end.

use crate::ext::*;
use crate::hashmap;
use lean_abi::init::prelude::{Name, PosRaw, SourceInfo, SubstringRaw, Syntax};
use lean_abi::lean::parser::types::*;
use lean_abi::{Array, Closure, Handle, List, Nat, Option as LOption, Prod, Str};
use slean_rt::lean::*;

pub(crate) const MODULE: &str = "Lean.Parser.Types";

unsafe extern "C" {
    fn l_Lean_Syntax_getPos_x3f(stx: O, canonical_only: u8) -> O;
    fn l_Lean_Syntax_structEq(a: O, b: O) -> u8;
    fn l_Lean_FileMap_toPosition(fmap: O, pos: O) -> O;
    fn l_Lean_mkErrorStringWithPos(file: O, pos: O, msg: O, end_pos: O, kind: O, name: O) -> O;
    fn l_Lean_addBuiltinDocString(decl: O, doc: O) -> O;
    fn l_Lean_PersistentHashMap_insert___redArg(beq: O, hash: O, m: O, k: O, v: O) -> O;
    static l_Lean_Name_instBEq: O;
    static l_Lean_instHashableName: O;
    static l_Lean_instInhabitedFileMap_default: O;
}

/// `mkAtom info val`.
pub fn mk_atom(info: SourceInfo, val: Str) -> Syntax {
    Syntax::atom(info, val)
}

/// `getNext input pos`: the character after `pos`.
pub fn get_next(input: &Str, p: &PosRaw) -> u32 {
    unsafe {
        let q = lean_string_utf8_next(input.as_raw(), p.as_raw());
        let c = lean_string_utf8_get(input.as_raw(), q);
        lean_dec(q);
        c
    }
}

pub const MAX_PREC: usize = 1024;
pub const ARG_PREC: usize = 1023;
pub const LEAD_PREC: usize = 1022;
pub const MIN_PREC: usize = 10;

/// `SyntaxNodeKindSet.insert s k` (a `PersistentHashMap Name Unit`).
pub unsafe fn syntax_node_kind_set_insert(s: O, k: Name) -> O {
    unsafe {
        lean_inc(l_Lean_Name_instBEq);
        lean_inc(l_Lean_instHashableName);
        l_Lean_PersistentHashMap_insert___redArg(
            l_Lean_Name_instBEq,
            l_Lean_instHashableName,
            s,
            k.into_raw(),
            lean_box(0),
        )
    }
}

// ---------------------------------------------------------------------------------------------
// InputContext

/// `InputContext.mk input fileName endPos _ fileMap`.
pub unsafe fn input_context_mk(
    input: Str,
    file_name: Str,
    end_pos: PosRaw,
    file_map: O,
) -> InputContext {
    InputContext::mk(
        input,
        file_name,
        unsafe { Handle::from_raw(file_map) },
        end_pos,
    )
}

pub trait InputContextOps {
    fn input(&self) -> Str;
    fn at_end(&self, p: &PosRaw) -> bool;
    fn get(&self, p: &PosRaw) -> u32;
    fn get_fast(&self, p: &PosRaw) -> u32;
    fn next(&self, p: &PosRaw) -> PosRaw;
    fn next_fast(&self, p: &PosRaw) -> PosRaw;
    fn extract(&self, b: &PosRaw, e: &PosRaw) -> Str;
    fn substring(&self, start_pos: PosRaw, stop_pos: PosRaw) -> SubstringRaw;
    fn get_next(&self, p: &PosRaw) -> u32;
    fn prev(&self, p: &PosRaw) -> PosRaw;
}

impl InputContextOps for InputContext {
    /// `c.input`.
    fn input(&self) -> Str {
        unsafe {
            Str::from_raw(lean_string_utf8_extract(
                self.input_string().as_raw(),
                lean_box(0),
                self.end_pos().as_raw(),
            ))
        }
    }
    /// `c.atEnd p`.
    #[inline]
    fn at_end(&self, p: &PosRaw) -> bool {
        self.end_pos().nat_le(p)
    }
    /// `c.get p`.
    #[inline]
    fn get(&self, p: &PosRaw) -> u32 {
        unsafe { lean_string_utf8_get(self.input_string().as_raw(), p.as_raw()) }
    }
    /// `c.get' p _`.
    #[inline]
    fn get_fast(&self, p: &PosRaw) -> u32 {
        unsafe { lean_string_utf8_get_fast(self.input_string().as_raw(), p.as_raw()) }
    }
    /// `c.next p`.
    #[inline]
    fn next(&self, p: &PosRaw) -> PosRaw {
        unsafe {
            PosRaw::from_raw(lean_string_utf8_next(
                self.input_string().as_raw(),
                p.as_raw(),
            ))
        }
    }
    /// `c.next' p _`.
    #[inline]
    fn next_fast(&self, p: &PosRaw) -> PosRaw {
        unsafe {
            PosRaw::from_raw(lean_string_utf8_next_fast(
                self.input_string().as_raw(),
                p.as_raw(),
            ))
        }
    }
    /// `c.extract b e`.
    fn extract(&self, b: &PosRaw, e: &PosRaw) -> Str {
        unsafe {
            Str::from_raw(lean_string_utf8_extract(
                self.input_string().as_raw(),
                b.as_raw(),
                e.as_raw(),
            ))
        }
    }
    /// `c.substring startPos stopPos`.
    fn substring(&self, start_pos: PosRaw, stop_pos: PosRaw) -> SubstringRaw {
        let stop = if stop_pos.nat_le(self.end_pos()) {
            stop_pos
        } else {
            self.end_pos().clone()
        };
        SubstringRaw::mk(self.input_string().clone(), start_pos, stop)
    }
    /// `c.getNext pos`.
    #[inline]
    fn get_next(&self, p: &PosRaw) -> u32 {
        self.get(&self.next(p))
    }
    /// `c.prev pos`.
    #[inline]
    fn prev(&self, p: &PosRaw) -> PosRaw {
        unsafe {
            PosRaw::from_raw(lean_string_utf8_prev(
                self.input_string().as_raw(),
                p.as_raw(),
            ))
        }
    }
}

/// `c.setEndPos endPos _`.
pub fn set_end_pos(c: ParserContext, end_pos: PosRaw) -> ParserContext {
    let ic = c.input().clone().with_end_pos(end_pos);
    c.with_input(ic)
}

// ---------------------------------------------------------------------------------------------
// Errors

/// `expectedToString`.
fn expected_to_string(es: &[&str]) -> String {
    match es {
        [] => String::new(),
        [e] => e.to_string(),
        [e1, e2] => format!("{e1} or {e2}"),
        [e, rest @ ..] => format!("{e}, {}", expected_to_string(rest)),
    }
}

/// `{ expected := ex }`.
pub fn error_expected(ex: List<Str>) -> Error {
    Error::mk(Syntax::missing(), Str::new(""), ex)
}

pub trait ErrorOps {
    fn to_lean_string(&self) -> String;
    fn merge(&self, e2: &Error) -> Error;
    fn beq(&self, other: &Error) -> bool;
}

impl ErrorOps for Error {
    /// `e.toString`.
    fn to_lean_string(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if !self.unexpected().as_str().is_empty() {
            parts.push(self.unexpected().as_str().to_string());
        }
        if !self.expected().is_nil() {
            let mut ex: Vec<&str> = self.expected().iter().map(|s| s.as_str()).collect();
            ex.sort();
            ex.dedup();
            parts.push(format!("expected {}", expected_to_string(&ex)));
        }
        parts.join("; ")
    }
    /// `e₁.merge e₂`.
    fn merge(&self, e2: &Error) -> Error {
        let unexpected = if e2.unexpected().as_str().is_empty() {
            self.unexpected()
        } else {
            e2.unexpected()
        };
        Error::mk(
            e2.unexpected_tk().clone(),
            unexpected.clone(),
            self.expected().clone().append(e2.expected().clone()),
        )
    }
    /// The derived `BEq Error`.
    fn beq(&self, other: &Error) -> bool {
        (unsafe {
            l_Lean_Syntax_structEq(
                self.unexpected_tk().as_raw(),
                other.unexpected_tk().as_raw(),
            ) != 0
        }) && self.unexpected().as_str() == other.unexpected().as_str()
            && {
                let (a, b): (Vec<&Str>, Vec<&Str>) = (
                    self.expected().iter().collect(),
                    other.expected().iter().collect(),
                );
                a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| x.as_str() == y.as_str())
            }
    }
}

// ---------------------------------------------------------------------------------------------
// The parser cache

/// `BEq CacheableParserContext`: `forbiddenTks` compared by pointer first.
pub fn cacheable_beq(a: &CacheableParserContext, b: &CacheableParserContext) -> bool {
    a.prec().nat_eq(b.prec())
        && a.quot_depth().nat_eq(b.quot_depth())
        && a.suppress_inside_quot() == b.suppress_inside_quot()
        && match (a.saved_pos_q().get(), b.saved_pos_q().get()) {
            (None, None) => true,
            (Some(x), Some(y)) => x.nat_eq(y),
            _ => false,
        }
        && (a.forbidden_tks().ptr_eq(b.forbidden_tks()) || {
            let (fa, fb) = (a.forbidden_tks(), b.forbidden_tks());
            fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(fb.iter())
                    .all(|(x, y)| x.as_str() == y.as_str())
        })
}

/// The derived `BEq ParserCacheKey`.
pub fn cache_key_beq(a: &ParserCacheKey, b: &ParserCacheKey) -> bool {
    cacheable_beq(
        a.to_cacheable_parser_context(),
        b.to_cacheable_parser_context(),
    ) && a.parser_name().name_eq(b.parser_name())
        && a.pos().nat_eq(b.pos())
}

/// `hash k = hash (k.pos, k.parserName)`.
pub fn cache_key_hash(k: &ParserCacheKey) -> u64 {
    cache_key_hash_of(
        unsafe { lean_uint64_of_nat(k.pos().as_raw()) },
        k.parser_name().hash(),
    )
}

/// `hash (pos, parserName)` from `pos.byteIdx` (as a UInt64) and the name's hash. String.Pos.Raw's
/// Hashable is derived (Init/Data/String/Hashable.lean): `mixHash 0 (hash byteIdx)`.
fn cache_key_hash_of(byte_idx: u64, name_hash: u64) -> u64 {
    let hpos = slean_rt::hash::lean_uint64_mix_hash(0, byte_idx);
    slean_rt::hash::lean_uint64_mix_hash(hpos, name_hash)
}

/// `initCacheForInput input`.
pub fn init_cache_for_input(input: &Str) -> ParserCache {
    let size = unsafe { lean_string_size(input.as_raw()) - 1 };
    let token_cache = TokenCacheEntry::mk(pos(size + 1), pos(0), Syntax::missing());
    ParserCache::mk(token_cache, unsafe { Handle::from_raw(hashmap::empty(8)) })
}

// ---------------------------------------------------------------------------------------------
// The syntax stack

pub trait SyntaxStackOps: Sized {
    fn to_subarray(&self) -> O;
    fn size(&self) -> usize;
    fn shrink(self, n: usize) -> Self;
    fn push(self, a: Syntax) -> Self;
    fn pop(self) -> Self;
    fn back(&self) -> Syntax;
    fn get_at(&self, i: usize) -> Syntax;
    fn extract(&self, start: usize, stop: usize) -> Array<Syntax>;
    fn append(self, stxs: &Array<Syntax>) -> Self;
}

/// `SyntaxStack.empty`.
pub fn syntax_stack_empty() -> SyntaxStack {
    SyntaxStack::mk(Array::empty(), nat(0))
}

impl SyntaxStackOps for SyntaxStack {
    /// `stack.toSubarray`: `stack.raw.toSubarray stack.drop`.
    fn to_subarray(&self) -> O {
        let size = self.raw().len();
        let start = self.drop().val().min(size);
        unsafe {
            let o = lean_alloc_ctor(0, 3, 0);
            lean_ctor_set(o, 0, self.raw().clone().into_raw());
            lean_ctor_set(o, 1, lean_box(start));
            lean_ctor_set(o, 2, lean_box(size));
            o
        }
    }
    /// `stack.size`.
    #[inline]
    fn size(&self) -> usize {
        self.raw().len() - self.drop().val()
    }
    /// `stack.shrink n`.
    fn shrink(self, n: usize) -> SyntaxStack {
        let target = self.drop().val() + n;
        let raw = self.raw().clone();
        let s = self.with_raw(Array::empty());
        s.with_raw(raw.shrink(target))
    }
    /// `stack.push a`.
    fn push(self, a: Syntax) -> SyntaxStack {
        let raw = self.raw().clone();
        let s = self.with_raw(Array::empty());
        s.with_raw(raw.push(a))
    }
    /// `stack.pop`.
    fn pop(self) -> SyntaxStack {
        if self.size() == 0 {
            return self;
        }
        let raw = self.raw().clone();
        let s = self.with_raw(Array::empty());
        s.with_raw(raw.pop())
    }
    /// `stack.back`.
    fn back(&self) -> Syntax {
        if self.size() > 0 {
            self.raw().back().cloned().unwrap_or_else(Syntax::missing)
        } else {
            panic_syntax(
                "Lean.Parser.SyntaxStack.back",
                315,
                4,
                "SyntaxStack.back: element is inaccessible",
            )
        }
    }
    /// `stack.get! i`.
    fn get_at(&self, i: usize) -> Syntax {
        if i < self.size() {
            self.raw().at(self.drop().val() + i).clone()
        } else {
            panic_syntax(
                "Lean.Parser.SyntaxStack.get!",
                321,
                4,
                "SyntaxStack.get!: element is inaccessible",
            )
        }
    }
    /// `stack.extract start stop`.
    fn extract(&self, start: usize, stop: usize) -> Array<Syntax> {
        let d = self.drop().val();
        self.raw().extract(d + start, d + stop)
    }
    /// `stack ++ stxs`.
    fn append(self, stxs: &Array<Syntax>) -> SyntaxStack {
        let raw = self.raw().clone();
        let s = self.with_raw(Array::empty());
        s.with_raw(raw.append(stxs))
    }
}

/// A `panic!` in this module returning `Syntax.missing`.
fn panic_syntax(decl: &str, line: u32, col: u32, msg: &str) -> Syntax {
    let m = format!("PANIC at {decl} {MODULE}:{line}:{col}: {msg}");
    unsafe { Syntax::from_raw(lean_panic_fn(lean_box(0), Str::new(&m).into_raw())) }
}

// ---------------------------------------------------------------------------------------------
// The parser state

/// An entry of `ParserState.recoveredErrors`: `(pos, stack, error)`.
pub type RecoveredError = Prod<PosRaw, Prod<SyntaxStack, Error>>;

pub trait ParserStateOps: Sized {
    fn has_error(&self) -> bool;
    fn stack_size(&self) -> usize;
    fn pos_val(&self) -> usize;
    fn map_stack(self, f: impl FnOnce(SyntaxStack) -> SyntaxStack) -> Self;
    fn restore(self, ini_stack_sz: usize, ini_pos: PosRaw) -> Self;
    fn set_pos(self, p: PosRaw) -> Self;
    fn push_syntax(self, n: Syntax) -> Self;
    fn pop_syntax(self) -> Self;
    fn shrink_stack(self, ini_stack_sz: usize) -> Self;
    fn next(self, c: &ParserContext, p: &PosRaw) -> Self;
    fn next_fast(self, c: &ParserContext, p: &PosRaw) -> Self;
    fn mk_node(self, k: Name, ini_stack_sz: usize) -> Self;
    fn mk_trailing_node(self, k: Name, ini_stack_sz: usize) -> Self;
    fn all_errors(&self) -> Array<RecoveredError>;
    fn set_error(self, e: Error) -> Self;
    fn mk_error(self, msg: Str) -> Self;
    fn mk_unexpected_error(self, msg: Str, expected: List<Str>, push_missing: bool) -> Self;
    fn mk_eoi_error(self, expected: List<Str>) -> Self;
    fn mk_errors_at(
        self,
        ex: List<Str>,
        p: PosRaw,
        init_stack_sz: core::option::Option<usize>,
    ) -> Self;
    fn mk_error_at(self, msg: Str, p: PosRaw, init_stack_sz: core::option::Option<usize>) -> Self;
    fn mk_unexpected_token_errors(self, ex: List<Str>, ini_pos: PosRaw) -> Self;
    fn mk_unexpected_token_error(self, msg: Str, ini_pos: PosRaw) -> Self;
    fn mk_unexpected_error_at(self, msg: Str, p: PosRaw) -> Self;
    fn to_error_msg(&self, ctx: &InputContext) -> Str;
}

impl ParserStateOps for ParserState {
    /// `s.hasError`.
    #[inline]
    fn has_error(&self) -> bool {
        !self.error_msg().is_none()
    }
    /// `s.stackSize`.
    #[inline]
    fn stack_size(&self) -> usize {
        self.stx_stack().size()
    }
    #[inline]
    fn pos_val(&self) -> usize {
        self.pos().val()
    }
    /// Applies `f` to the syntax stack.
    #[inline]
    fn map_stack(self, f: impl FnOnce(SyntaxStack) -> SyntaxStack) -> ParserState {
        let st = self.stx_stack().clone();
        let s = self.with_stx_stack(unsafe { SyntaxStack::from_raw(lean_box(0)) });
        s.with_stx_stack(f(st))
    }
    /// `s.restore iniStackSz iniPos`.
    fn restore(self, ini_stack_sz: usize, ini_pos: PosRaw) -> ParserState {
        self.map_stack(|st| st.shrink(ini_stack_sz))
            .with_error_msg(LOption::none())
            .with_pos(ini_pos)
    }
    /// `s.setPos pos`.
    #[inline]
    fn set_pos(self, p: PosRaw) -> ParserState {
        self.with_pos(p)
    }
    /// `s.pushSyntax n`.
    #[inline]
    fn push_syntax(self, n: Syntax) -> ParserState {
        self.map_stack(|st| st.push(n))
    }
    /// `s.popSyntax`.
    #[inline]
    fn pop_syntax(self) -> ParserState {
        self.map_stack(|st| st.pop())
    }
    /// `s.shrinkStack iniStackSz`.
    #[inline]
    fn shrink_stack(self, ini_stack_sz: usize) -> ParserState {
        self.map_stack(|st| st.shrink(ini_stack_sz))
    }
    /// `s.next c pos`.
    #[inline]
    fn next(self, c: &ParserContext, p: &PosRaw) -> ParserState {
        let q = c.input().next(p);
        self.with_pos(q)
    }
    /// `s.next' c pos _`.
    #[inline]
    fn next_fast(self, c: &ParserContext, p: &PosRaw) -> ParserState {
        let q = c.input().next_fast(p);
        self.with_pos(q)
    }
    /// `s.mkNode k iniStackSz`.
    fn mk_node(self, k: Name, ini_stack_sz: usize) -> ParserState {
        if self.has_error() && self.stack_size() == ini_stack_sz {
            // An error with no new nodes on the stack: `missing` instead of a node of kind `k`.
            return self.push_syntax(Syntax::missing());
        }
        self.map_stack(|st| {
            let args = st.extract(ini_stack_sz, st.size());
            st.shrink(ini_stack_sz)
                .push(Syntax::node(SourceInfo::none(), k, args))
        })
    }
    /// `s.mkTrailingNode k iniStackSz`.
    fn mk_trailing_node(self, k: Name, ini_stack_sz: usize) -> ParserState {
        self.map_stack(|st| {
            let from = ini_stack_sz.saturating_sub(1);
            let args = st.extract(from, st.size());
            st.shrink(from)
                .push(Syntax::node(SourceInfo::none(), k, args))
        })
    }
    /// `s.allErrors`.
    fn all_errors(&self) -> Array<RecoveredError> {
        let errs = self.recovered_errors().clone();
        match self.error_msg().get() {
            Some(e) => errs.push(Prod::new(
                self.pos().clone(),
                Prod::new(self.stx_stack().clone(), e.clone()),
            )),
            None => errs,
        }
    }
    /// `s.setError e`.
    #[inline]
    fn set_error(self, e: Error) -> ParserState {
        self.with_error_msg(LOption::some(e))
    }
    /// `s.mkError msg`.
    fn mk_error(self, msg: Str) -> ParserState {
        self.set_error(error_expected(List::from_vec(vec![msg])))
            .push_syntax(Syntax::missing())
    }
    /// `s.mkUnexpectedError msg expected pushMissing`.
    fn mk_unexpected_error(self, msg: Str, expected: List<Str>, push_missing: bool) -> ParserState {
        let s = self.set_error(Error::mk(Syntax::missing(), msg, expected));
        if push_missing {
            s.push_syntax(Syntax::missing())
        } else {
            s
        }
    }
    /// `s.mkEOIError expected`.
    fn mk_eoi_error(self, expected: List<Str>) -> ParserState {
        self.mk_unexpected_error(Str::new("unexpected end of input"), expected, true)
    }
    /// `s.mkErrorsAt ex pos initStackSz?`.
    fn mk_errors_at(
        self,
        ex: List<Str>,
        p: PosRaw,
        init_stack_sz: core::option::Option<usize>,
    ) -> ParserState {
        let mut s = self.set_pos(p);
        if let Some(sz) = init_stack_sz {
            s = s.shrink_stack(sz);
        }
        s.set_error(error_expected(ex))
            .push_syntax(Syntax::missing())
    }
    /// `s.mkErrorAt msg pos initStackSz?`.
    fn mk_error_at(
        self,
        msg: Str,
        p: PosRaw,
        init_stack_sz: core::option::Option<usize>,
    ) -> ParserState {
        self.mk_errors_at(List::from_vec(vec![msg]), p, init_stack_sz)
    }
    /// `s.mkUnexpectedTokenErrors ex iniPos`.
    fn mk_unexpected_token_errors(self, ex: List<Str>, ini_pos: PosRaw) -> ParserState {
        let tk = self.stx_stack().back();
        let p = if ini_pos.val() > 0 {
            ini_pos
        } else {
            syntax_pos_bang(&tk)
        };
        self.set_pos(p)
            .set_error(Error::mk(tk, Str::new(""), ex))
            .pop_syntax()
            .push_syntax(Syntax::missing())
    }
    /// `s.mkUnexpectedTokenError msg iniPos`.
    fn mk_unexpected_token_error(self, msg: Str, ini_pos: PosRaw) -> ParserState {
        self.mk_unexpected_token_errors(List::from_vec(vec![msg]), ini_pos)
    }
    /// `s.mkUnexpectedErrorAt msg pos`.
    fn mk_unexpected_error_at(self, msg: Str, p: PosRaw) -> ParserState {
        self.set_pos(p).mk_unexpected_error(msg, List::nil(), true)
    }
    /// `s.toErrorMsg ctx`.
    fn to_error_msg(&self, ctx: &InputContext) -> Str {
        let mut out = String::new();
        for entry in self.all_errors().iter() {
            if !out.is_empty() {
                out.push('\n');
            }
            let err = entry.snd().snd();
            unsafe {
                let position = l_Lean_FileMap_toPosition(
                    ctx.file_map().clone().into_raw(),
                    entry.fst().as_raw(),
                );
                let msg = Str::new(&err.to_lean_string());
                let s = l_Lean_mkErrorStringWithPos(
                    ctx.file_name().clone().into_raw(),
                    position,
                    msg.as_raw(),
                    lean_box(0),
                    lean_box(0),
                    lean_box(0),
                );
                out.push_str(Str::from_raw(s).as_str());
            }
        }
        Str::new(&out)
    }
}

/// `tk.getPos?.get!`.
fn syntax_pos_bang(tk: &Syntax) -> PosRaw {
    unsafe {
        let p = LOption::<PosRaw>::from_raw(l_Lean_Syntax_getPos_x3f(tk.as_raw(), 0));
        match p.get() {
            Some(v) => v.clone(),
            None => PosRaw::from_raw(lean_panic_fn(
                lean_box(0),
                Str::new("PANIC at Option.get! Init.Data.Option.BasicAux:21:14: value is none")
                    .into_raw(),
            )),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// First tokens

pub trait FirstTokensOps: Sized {
    fn seq(self, b: Self) -> Self;
    fn to_optional(self) -> Self;
    fn merge(self, b: Self) -> Self;
    fn to_str(&self) -> String;
}

impl FirstTokensOps for FirstTokens {
    /// `seq`.
    fn seq(self, b: FirstTokens) -> FirstTokens {
        match (self.view(), b.view()) {
            (FirstTokensView::Epsilon, _) => b,
            (FirstTokensView::OptTokens { a0: s1 }, FirstTokensView::OptTokens { a0: s2 }) => {
                FirstTokens::opt_tokens(s1.clone().append(s2.clone()))
            }
            (FirstTokensView::OptTokens { a0: s1 }, FirstTokensView::Tokens { a0: s2 }) => {
                FirstTokens::tokens(s1.clone().append(s2.clone()))
            }
            (FirstTokensView::OptTokens { .. }, FirstTokensView::Unknown) => FirstTokens::unknown(),
            _ => self,
        }
    }
    /// `toOptional`.
    fn to_optional(self) -> FirstTokens {
        match self.view() {
            FirstTokensView::Tokens { a0 } => FirstTokens::opt_tokens(a0.clone()),
            _ => self,
        }
    }
    /// `merge`.
    fn merge(self, b: FirstTokens) -> FirstTokens {
        match (self.view(), b.view()) {
            (FirstTokensView::Epsilon, _) => b.to_optional(),
            (_, FirstTokensView::Epsilon) => self.to_optional(),
            (FirstTokensView::Tokens { a0: s1 }, FirstTokensView::Tokens { a0: s2 }) => {
                FirstTokens::tokens(s1.clone().append(s2.clone()))
            }
            (FirstTokensView::OptTokens { a0: s1 }, FirstTokensView::OptTokens { a0: s2 })
            | (FirstTokensView::Tokens { a0: s1 }, FirstTokensView::OptTokens { a0: s2 })
            | (FirstTokensView::OptTokens { a0: s1 }, FirstTokensView::Tokens { a0: s2 }) => {
                FirstTokens::opt_tokens(s1.clone().append(s2.clone()))
            }
            _ => FirstTokens::unknown(),
        }
    }
    /// `toStr`.
    fn to_str(&self) -> String {
        let show = |l: &List<Str>| {
            let items: Vec<&str> = l.iter().map(|s| s.as_str()).collect();
            format!("[{}]", items.join(", "))
        };
        match self.view() {
            FirstTokensView::Epsilon => "epsilon".into(),
            FirstTokensView::Unknown => "unknown".into(),
            FirstTokensView::Tokens { a0 } => show(a0),
            FirstTokensView::OptTokens { a0 } => format!("?{}", show(a0)),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Combinators

/// `withFn f p`: `{ p with fn := f p.fn }`.
pub fn with_fn(f: impl FnOnce(Closure) -> Closure, p: Parser) -> Parser {
    let g = f(p.r#fn().clone());
    p.with_fn(g)
}

/// `adaptCacheableContextFn f p c s`.
pub fn adapt_cacheable_context_fn(
    f: &Closure,
    p: &Closure,
    c: ParserContext,
    s: ParserState,
) -> ParserState {
    let cc = c.cacheable().clone();
    let cc = unsafe {
        CacheableParserContext::from_raw(lean_apply_1(f.clone().into_raw(), cc.into_raw()))
    };
    p.run(&c.with_cacheable(cc), s)
}

pub(crate) unsafe extern "C" fn adapt_cacheable_context_fn_c(f: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (f, p) = (Closure::from_raw(f), Closure::from_raw(p));
        adapt_cacheable_context_fn(&f, &p, ParserContext::from_raw(c), ParserState::from_raw(s))
            .into_raw()
    }
}

/// `adaptCacheableContext f p`.
pub fn adapt_cacheable_context(f: Closure, p: Parser) -> Parser {
    with_fn(
        |fn_| {
            parser_fn(
                adapt_cacheable_context_fn_c as *const (),
                vec![f.into_raw(), fn_.into_raw()],
            )
        },
        p,
    )
}

/// `withStackDrop drop p c s`.
fn with_stack_drop(
    drop: usize,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let init_drop = s.stx_stack().drop().clone();
    let s = s.map_stack(|st| st.with_drop(nat(drop)));
    let s = p(c, s);
    s.map_stack(|st| st.with_drop(init_drop))
}

/// An empty parser cache map (`{}`).
fn empty_parser_cache_map<T: Handle>() -> T {
    unsafe { T::from_raw(hashmap::empty(8)) }
}

/// `withResetCacheFn p c s`.
pub fn with_reset_cache_fn(
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    with_stack_drop(
        0,
        |c, s| {
            let parser_cache = s.cache().parser_cache().clone();
            let cache = s
                .cache()
                .clone()
                .with_parser_cache(empty_parser_cache_map());
            let s = p(c, s.with_cache(cache));
            let cache = s.cache().clone().with_parser_cache(parser_cache);
            s.with_cache(cache)
        },
        c,
        s,
    )
}

unsafe extern "C" fn with_reset_cache_fn_c(p: O, c: O, s: O) -> O {
    unsafe {
        let (p, c) = (Closure::from_raw(p), ParserContext::from_raw(c));
        with_reset_cache_fn(|c, s| p.run(c, s), &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withResetCache p`.
pub fn with_reset_cache(p: Parser) -> Parser {
    with_fn(
        |fn_| parser_fn(with_reset_cache_fn_c as *const (), vec![fn_.into_raw()]),
        p,
    )
}

/// `adaptUncacheableContextFn f p c s`.
pub fn adapt_uncacheable_context_fn(
    f: &Closure,
    p: &Closure,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    with_reset_cache_fn(
        |c, s| {
            // The adapted context's environment belongs to the parser (e.g. withNamespaces' scoped
            // entries for `open … in` inside a term): its changes are no command's writes, so they
            // are not recorded (spec 030 FR9).
            let c2 = slean_record::unrecorded(|| unsafe {
                ParserContext::from_raw(lean_apply_1(f.clone().into_raw(), c.clone().into_raw()))
            });
            p.run(&c2, s)
        },
        c,
        s,
    )
}

/// `withCacheFn parserName p c s`.
pub fn with_cache_fn(
    parser_name: Name,
    p: impl FnOnce(&ParserContext, ParserState) -> ParserState,
    c: &ParserContext,
    s: ParserState,
) -> ParserState {
    let key = ParserCacheKey::mk(c.cacheable().clone(), parser_name, s.pos().clone());
    let h = cache_key_hash(&key);
    let beq = |a: O, b: O| unsafe { cache_key_beq(view(&a), view(&b)) };
    if let Some(r) =
        unsafe { hashmap::get(s.cache().parser_cache().as_raw(), key.as_raw(), h, beq) }
    {
        let r: &ParserCacheEntry = unsafe { view(&r) };
        let (stx, lhs_prec, new_pos, err) = (
            r.stx().clone(),
            r.lhs_prec().clone(),
            r.new_pos().clone(),
            r.error_msg().clone(),
        );
        return s
            .map_stack(|st| st.push(stx))
            .with_lhs_prec(lhs_prec)
            .with_pos(new_pos)
            .with_error_msg(err);
    }
    let init_stack_sz = s.stx_stack().raw().len();
    let s = s.with_lhs_prec(nat(0)).with_error_msg(LOption::none());
    let s = with_stack_drop(init_stack_sz, p, c, s);
    if s.stx_stack().raw().len() != init_stack_sz + 1 {
        let msg = format!(
            "PANIC at Lean.Parser.withCacheFn {MODULE}:569:4: withCacheFn: unexpected stack growth (size {})",
            s.stx_stack().raw().len()
        );
        return unsafe {
            ParserState::from_raw(lean_panic_fn(s.into_raw(), Str::new(&msg).into_raw()))
        };
    }
    let entry = ParserCacheEntry::mk(
        s.stx_stack().back(),
        s.lhs_prec().clone(),
        s.pos().clone(),
        s.error_msg().clone(),
    );
    let pc = s.cache().parser_cache().clone();
    let cache = s
        .cache()
        .clone()
        .with_parser_cache(unsafe { Handle::from_raw(lean_box(0)) });
    let pc = unsafe {
        hashmap::insert(
            pc.into_raw(),
            key.into_raw(),
            entry.into_raw(),
            h,
            beq,
            |k| cache_key_hash(view(&k)),
        )
    };
    s.with_cache(cache.with_parser_cache(unsafe { Handle::from_raw(pc) }))
}

pub(crate) unsafe extern "C" fn with_cache_fn_c(name: O, p: O, c: O, s: O) -> O {
    unsafe {
        let (name, p, c) = (
            Name::from_raw(name),
            Closure::from_raw(p),
            ParserContext::from_raw(c),
        );
        with_cache_fn(name, |c, s| p.run(c, s), &c, ParserState::from_raw(s)).into_raw()
    }
}

/// `withCache parserName p`.
pub fn with_cache(parser_name: Name, p: Parser) -> Parser {
    with_fn(
        |fn_| {
            parser_fn(
                with_cache_fn_c as *const (),
                vec![parser_name.into_raw(), fn_.into_raw()],
            )
        },
        p,
    )
}

/// `ParserFn.run p ictx pmctx tokens s`.
pub unsafe fn parser_fn_run(
    p: &Closure,
    ictx: InputContext,
    pmctx: ParserModuleContext,
    tokens: O,
    s: ParserState,
) -> ParserState {
    let cacheable =
        CacheableParserContext::mk(nat(0), nat(0), false, LOption::none(), Array::empty());
    let core = ParserContextCore::mk(ictx, pmctx, cacheable, unsafe { Handle::from_raw(tokens) });
    p.run(&ParserContext::mk(core), s)
}

// C entry points (to be generated: PORT-DESIGN.md, `calls`)

#[inline(always)]
unsafe fn b<T: Handle>(o: &O) -> &T {
    unsafe { view(o) }
}
#[inline(always)]
unsafe fn own<T: Handle>(o: O) -> T {
    unsafe { T::from_raw(o) }
}
#[inline(always)]
fn opt_nat(o: O) -> Option<usize> {
    if lean_is_scalar(o) {
        None
    } else {
        Some(unsafe { lean_unbox(lean_ctor_get(o, 0)) })
    }
}

macro_rules! entry {
    // `O` is forwarded as the token itself: slean_leanobj::entry! picks its object arm (results
    // compared by value in check mode) by matching it, which a captured `$r:ty` never does.
    ($name:literal, fn $sym:ident($($a:ident),*) -> O, owned [$($o:ident),*], $body:expr) => {
        slean_leanobj::entry!(MODULE, $name, fn $sym($($a: O),*) -> O, owned [$($o),*], $body);
    };
    ($name:literal, fn $sym:ident($($a:ident),*) -> $r:ty, owned [$($o:ident),*], $body:expr) => {
        slean_leanobj::entry!(MODULE, $name, fn $sym($($a: O),*) -> $r, owned [$($o),*], $body);
    };
}

/// A `_boxed` wrapper: owned boxed arguments; `$b` are released after the call, scalar results
/// boxed with `$boxr`.
macro_rules! boxed {
    ($boxed:ident = $f:ident($($a:ident),*) [$($bor:ident),*] $(| $boxr:path)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O),*) -> O {
            unsafe {
                let r = $f($($a),*);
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
fn box_u32(v: u32) -> O {
    unsafe { lean_box_uint32(v) }
}

entry!("Lean.Parser.mkAtom", fn l_Lean_Parser_mkAtom(info, val) -> O, owned [info, val],
    mk_atom(own(info), own(val)).into_raw());
entry!("Lean.Parser.mkIdent", fn l_Lean_Parser_mkIdent(info, raw, val) -> O, owned [info, raw, val],
    crate::ext::mk_ident(own(info), own(raw), own(val)).into_raw());
entry!("Lean.Parser.getNext", fn l_Lean_Parser_getNext(input, pos) -> u32, owned [],
    get_next(b(&input), b(&pos)));
boxed!(l_Lean_Parser_getNext___boxed = l_Lean_Parser_getNext(input, pos) [input, pos] | box_u32);
entry!("Lean.Parser.SyntaxNodeKindSet.insert", fn l_Lean_Parser_SyntaxNodeKindSet_insert(s, k) -> O, owned [s, k],
    syntax_node_kind_set_insert(s, own(k)));

entry!("Lean.Parser.InputContext.mk", fn l_Lean_Parser_InputContext_mk(input, file_name, end_pos, h, file_map) -> O,
    owned [input, file_name, end_pos, file_map],
    { let _ = h; input_context_mk(own(input), own(file_name), own(end_pos), file_map).into_raw() });
entry!("Lean.Parser.InputContext.input", fn l_Lean_Parser_InputContext_input(c) -> O, owned [],
    b::<InputContext>(&c).input().into_raw());
boxed!(l_Lean_Parser_InputContext_input___boxed = l_Lean_Parser_InputContext_input(c)[c]);
entry!("Lean.Parser.InputContext.atEnd", fn l_Lean_Parser_InputContext_atEnd(c, p) -> u8, owned [],
    b::<InputContext>(&c).at_end(b(&p)) as u8);
boxed!(l_Lean_Parser_InputContext_atEnd___boxed = l_Lean_Parser_InputContext_atEnd(c, p) [c, p] | box_u8);
entry!("Lean.Parser.InputContext.get", fn l_Lean_Parser_InputContext_get(c, p) -> u32, owned [],
    b::<InputContext>(&c).get(b(&p)));
boxed!(l_Lean_Parser_InputContext_get___boxed = l_Lean_Parser_InputContext_get(c, p) [c, p] | box_u32);
entry!("Lean.Parser.InputContext.get'", fn l_Lean_Parser_InputContext_get_x27(c, p, h) -> u32, owned [],
    { let _ = h; b::<InputContext>(&c).get_fast(b(&p)) });
boxed!(l_Lean_Parser_InputContext_get_x27___boxed = l_Lean_Parser_InputContext_get_x27(c, p, h) [c, p] | box_u32);
entry!("Lean.Parser.InputContext.next", fn l_Lean_Parser_InputContext_next(c, p) -> O, owned [],
    b::<InputContext>(&c).next(b(&p)).into_raw());
boxed!(l_Lean_Parser_InputContext_next___boxed = l_Lean_Parser_InputContext_next(c, p) [c, p]);
entry!("Lean.Parser.InputContext.next'", fn l_Lean_Parser_InputContext_next_x27(c, p, h) -> O, owned [],
    { let _ = h; b::<InputContext>(&c).next_fast(b(&p)).into_raw() });
boxed!(l_Lean_Parser_InputContext_next_x27___boxed = l_Lean_Parser_InputContext_next_x27(c, p, h) [c, p]);
entry!("Lean.Parser.InputContext.extract", fn l_Lean_Parser_InputContext_extract(c, bp, ep) -> O, owned [],
    b::<InputContext>(&c).extract(b(&bp), b(&ep)).into_raw());
boxed!(l_Lean_Parser_InputContext_extract___boxed = l_Lean_Parser_InputContext_extract(c, bp, ep) [c, bp, ep]);
entry!("Lean.Parser.InputContext.substring", fn l_Lean_Parser_InputContext_substring(c, bp, ep) -> O, owned [bp, ep],
    b::<InputContext>(&c).substring(own(bp), own(ep)).into_raw());
boxed!(
    l_Lean_Parser_InputContext_substring___boxed =
        l_Lean_Parser_InputContext_substring(c, bp, ep)[c]
);
entry!("Lean.Parser.InputContext.getNext", fn l_Lean_Parser_InputContext_getNext(c, p) -> u32, owned [],
    b::<InputContext>(&c).get_next(b(&p)));
boxed!(l_Lean_Parser_InputContext_getNext___boxed = l_Lean_Parser_InputContext_getNext(c, p) [c, p] | box_u32);
entry!("Lean.Parser.InputContext.prev", fn l_Lean_Parser_InputContext_prev(c, p) -> O, owned [],
    b::<InputContext>(&c).prev(b(&p)).into_raw());
boxed!(l_Lean_Parser_InputContext_prev___boxed = l_Lean_Parser_InputContext_prev(c, p) [c, p]);
entry!("Lean.Parser.ParserContext.setEndPos", fn l_Lean_Parser_ParserContext_setEndPos(c, e, h) -> O, owned [c, e],
    { let _ = h; set_end_pos(own(c), own(e)).into_raw() });
entry!("Lean.Parser.ParserContext.setEndPos", fn l_Lean_Parser_ParserContext_setEndPos___redArg(c, e) -> O, owned [c, e],
    set_end_pos(own(c), own(e)).into_raw());

entry!("Lean.Parser.Error.toString", fn l_Lean_Parser_Error_toString(e) -> O, owned [e],
    Str::new(&own::<Error>(e).to_lean_string()).into_raw());
entry!("Lean.Parser.Error.merge", fn l_Lean_Parser_Error_merge(e1, e2) -> O, owned [e1, e2],
    own::<Error>(e1).merge(&own::<Error>(e2)).into_raw());
entry!("Lean.Parser.instBEqError.beq", fn l_Lean_Parser_instBEqError_beq(x, y) -> u8, owned [],
    b::<Error>(&x).beq(b(&y)) as u8);
boxed!(l_Lean_Parser_instBEqError_beq___boxed = l_Lean_Parser_instBEqError_beq(x, y) [x, y] | box_u8);
entry!("Lean.Parser.instBEqCacheableParserContext.unsafe_2",
    fn l_Lean_Parser_instBEqCacheableParserContext_unsafe__2(x, y) -> u8, owned [],
    cacheable_beq(b(&x), b(&y)) as u8);
boxed!(l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___boxed =
    l_Lean_Parser_instBEqCacheableParserContext_unsafe__2(x, y) [x, y] | box_u8);
entry!("Lean.Parser.instBEqParserCacheKey.beq", fn l_Lean_Parser_instBEqParserCacheKey_beq(x, y) -> u8, owned [],
    cache_key_beq(b(&x), b(&y)) as u8);
boxed!(l_Lean_Parser_instBEqParserCacheKey_beq___boxed = l_Lean_Parser_instBEqParserCacheKey_beq(x, y) [x, y] | box_u8);
entry!("Lean.Parser.initCacheForInput", fn l_Lean_Parser_initCacheForInput(input) -> O, owned [],
    init_cache_for_input(b(&input)).into_raw());
boxed!(l_Lean_Parser_initCacheForInput___boxed = l_Lean_Parser_initCacheForInput(input)[input]);

entry!("Lean.Parser.SyntaxStack.toSubarray", fn l_Lean_Parser_SyntaxStack_toSubarray(st) -> O, owned [st],
    own::<SyntaxStack>(st).to_subarray());
entry!("Lean.Parser.SyntaxStack.size", fn l_Lean_Parser_SyntaxStack_size(st) -> O, owned [],
    nat(b::<SyntaxStack>(&st).size()).into_raw());
boxed!(l_Lean_Parser_SyntaxStack_size___boxed = l_Lean_Parser_SyntaxStack_size(st)[st]);
entry!("Lean.Parser.SyntaxStack.isEmpty", fn l_Lean_Parser_SyntaxStack_isEmpty(st) -> u8, owned [],
    (b::<SyntaxStack>(&st).size() == 0) as u8);
boxed!(
    l_Lean_Parser_SyntaxStack_isEmpty___boxed = l_Lean_Parser_SyntaxStack_isEmpty(st)[st] | box_u8
);
entry!("Lean.Parser.SyntaxStack.shrink", fn l_Lean_Parser_SyntaxStack_shrink(st, n) -> O, owned [st],
    own::<SyntaxStack>(st).shrink(b::<Nat>(&n).val()).into_raw());
boxed!(l_Lean_Parser_SyntaxStack_shrink___boxed = l_Lean_Parser_SyntaxStack_shrink(st, n)[n]);
entry!("Lean.Parser.SyntaxStack.push", fn l_Lean_Parser_SyntaxStack_push(st, a) -> O, owned [st, a],
    own::<SyntaxStack>(st).push(own(a)).into_raw());
entry!("Lean.Parser.SyntaxStack.pop", fn l_Lean_Parser_SyntaxStack_pop(st) -> O, owned [st],
    own::<SyntaxStack>(st).pop().into_raw());
entry!("Lean.Parser.SyntaxStack.back", fn l_Lean_Parser_SyntaxStack_back(st) -> O, owned [],
    b::<SyntaxStack>(&st).back().into_raw());
boxed!(l_Lean_Parser_SyntaxStack_back___boxed = l_Lean_Parser_SyntaxStack_back(st)[st]);
entry!("Lean.Parser.SyntaxStack.get!", fn l_Lean_Parser_SyntaxStack_get_x21(st, i) -> O, owned [],
    b::<SyntaxStack>(&st).get_at(b::<Nat>(&i).val()).into_raw());
boxed!(l_Lean_Parser_SyntaxStack_get_x21___boxed = l_Lean_Parser_SyntaxStack_get_x21(st, i) [st, i]);
entry!("Lean.Parser.SyntaxStack.extract", fn l_Lean_Parser_SyntaxStack_extract(st, i, j) -> O, owned [],
    b::<SyntaxStack>(&st).extract(b::<Nat>(&i).val(), b::<Nat>(&j).val()).into_raw());
boxed!(l_Lean_Parser_SyntaxStack_extract___boxed = l_Lean_Parser_SyntaxStack_extract(st, i, j) [st, i, j]);

unsafe extern "C" fn stack_append_boxed(st: O, stxs: O) -> O {
    unsafe {
        let r = own::<SyntaxStack>(st).append(b(&stxs)).into_raw();
        lean_dec(stxs);
        r
    }
}

entry!("Lean.Parser.ParserState.hasError", fn l_Lean_Parser_ParserState_hasError(s) -> u8, owned [s],
    own::<ParserState>(s).has_error() as u8);
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_ParserState_hasError___boxed(s: O) -> O {
    unsafe { lean_box(l_Lean_Parser_ParserState_hasError(s) as usize) }
}
entry!("Lean.Parser.ParserState.stackSize", fn l_Lean_Parser_ParserState_stackSize(s) -> O, owned [],
    nat(b::<ParserState>(&s).stack_size()).into_raw());
boxed!(l_Lean_Parser_ParserState_stackSize___boxed = l_Lean_Parser_ParserState_stackSize(s)[s]);
entry!("Lean.Parser.ParserState.restore", fn l_Lean_Parser_ParserState_restore(s, sz, pos) -> O, owned [s, pos],
    own::<ParserState>(s).restore(b::<Nat>(&sz).val(), own(pos)).into_raw());
boxed!(
    l_Lean_Parser_ParserState_restore___boxed = l_Lean_Parser_ParserState_restore(s, sz, pos)[sz]
);
entry!("Lean.Parser.ParserState.setPos", fn l_Lean_Parser_ParserState_setPos(s, pos) -> O, owned [s, pos],
    own::<ParserState>(s).set_pos(own(pos)).into_raw());
entry!("Lean.Parser.ParserState.setCache", fn l_Lean_Parser_ParserState_setCache(s, cache) -> O, owned [s, cache],
    own::<ParserState>(s).with_cache(own(cache)).into_raw());
entry!("Lean.Parser.ParserState.pushSyntax", fn l_Lean_Parser_ParserState_pushSyntax(s, n) -> O, owned [s, n],
    own::<ParserState>(s).push_syntax(own(n)).into_raw());
entry!("Lean.Parser.ParserState.popSyntax", fn l_Lean_Parser_ParserState_popSyntax(s) -> O, owned [s],
    own::<ParserState>(s).pop_syntax().into_raw());
entry!("Lean.Parser.ParserState.shrinkStack", fn l_Lean_Parser_ParserState_shrinkStack(s, sz) -> O, owned [s],
    own::<ParserState>(s).shrink_stack(b::<Nat>(&sz).val()).into_raw());
boxed!(
    l_Lean_Parser_ParserState_shrinkStack___boxed =
        l_Lean_Parser_ParserState_shrinkStack(s, sz)[sz]
);
entry!("Lean.Parser.ParserState.next", fn l_Lean_Parser_ParserState_next(s, c, pos) -> O, owned [s],
    own::<ParserState>(s).next(b(&c), b(&pos)).into_raw());
boxed!(l_Lean_Parser_ParserState_next___boxed = l_Lean_Parser_ParserState_next(s, c, pos) [c, pos]);
entry!("Lean.Parser.ParserState.next'", fn l_Lean_Parser_ParserState_next_x27(s, c, pos, h) -> O, owned [s],
    { let _ = h; own::<ParserState>(s).next_fast(b(&c), b(&pos)).into_raw() });
boxed!(l_Lean_Parser_ParserState_next_x27___boxed = l_Lean_Parser_ParserState_next_x27(s, c, pos, h) [c, pos]);
entry!("Lean.Parser.ParserState.next'", fn l_Lean_Parser_ParserState_next_x27___redArg(s, c, pos) -> O, owned [s],
    own::<ParserState>(s).next_fast(b(&c), b(&pos)).into_raw());
entry!("Lean.Parser.ParserState.mkNode", fn l_Lean_Parser_ParserState_mkNode(s, k, sz) -> O, owned [s, k],
    own::<ParserState>(s).mk_node(own(k), b::<Nat>(&sz).val()).into_raw());
boxed!(l_Lean_Parser_ParserState_mkNode___boxed = l_Lean_Parser_ParserState_mkNode(s, k, sz)[sz]);
entry!("Lean.Parser.ParserState.mkTrailingNode", fn l_Lean_Parser_ParserState_mkTrailingNode(s, k, sz) -> O, owned [s, k],
    own::<ParserState>(s).mk_trailing_node(own(k), b::<Nat>(&sz).val()).into_raw());
boxed!(
    l_Lean_Parser_ParserState_mkTrailingNode___boxed =
        l_Lean_Parser_ParserState_mkTrailingNode(s, k, sz)[sz]
);
entry!("Lean.Parser.ParserState.allErrors", fn l_Lean_Parser_ParserState_allErrors(s) -> O, owned [s],
    own::<ParserState>(s).all_errors().into_raw());
entry!("Lean.Parser.ParserState.setError", fn l_Lean_Parser_ParserState_setError(s, e) -> O, owned [s, e],
    own::<ParserState>(s).set_error(own(e)).into_raw());
entry!("Lean.Parser.ParserState.mkError", fn l_Lean_Parser_ParserState_mkError(s, msg) -> O, owned [s, msg],
    own::<ParserState>(s).mk_error(own(msg)).into_raw());
entry!("Lean.Parser.ParserState.mkUnexpectedError",
    fn l_Lean_Parser_ParserState_mkUnexpectedError(s, msg, ex, push_missing) -> O, owned [s, msg, ex],
    own::<ParserState>(s).mk_unexpected_error(own(msg), own(ex), push_missing as usize as u8 != 0).into_raw());
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_ParserState_mkUnexpectedError___boxed(
    s: O,
    msg: O,
    ex: O,
    pm: O,
) -> O {
    unsafe {
        type F = unsafe extern "C" fn(O, O, O, u8) -> O;
        let f: F = core::mem::transmute(l_Lean_Parser_ParserState_mkUnexpectedError as *const ());
        f(s, msg, ex, lean_unbox(pm) as u8)
    }
}
entry!("Lean.Parser.ParserState.mkEOIError", fn l_Lean_Parser_ParserState_mkEOIError(s, ex) -> O, owned [s, ex],
    own::<ParserState>(s).mk_eoi_error(own(ex)).into_raw());
entry!("Lean.Parser.ParserState.mkErrorsAt", fn l_Lean_Parser_ParserState_mkErrorsAt(s, ex, pos, sz) -> O, owned [s, ex, pos],
    own::<ParserState>(s).mk_errors_at(own(ex), own(pos), opt_nat(sz)).into_raw());
boxed!(
    l_Lean_Parser_ParserState_mkErrorsAt___boxed =
        l_Lean_Parser_ParserState_mkErrorsAt(s, ex, pos, sz)[sz]
);
entry!("Lean.Parser.ParserState.mkErrorAt", fn l_Lean_Parser_ParserState_mkErrorAt(s, msg, pos, sz) -> O, owned [s, msg, pos],
    own::<ParserState>(s).mk_error_at(own(msg), own(pos), opt_nat(sz)).into_raw());
boxed!(
    l_Lean_Parser_ParserState_mkErrorAt___boxed =
        l_Lean_Parser_ParserState_mkErrorAt(s, msg, pos, sz)[sz]
);
entry!("Lean.Parser.ParserState.mkUnexpectedTokenErrors",
    fn l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(s, ex, ini) -> O, owned [s, ex, ini],
    own::<ParserState>(s).mk_unexpected_token_errors(own(ex), own(ini)).into_raw());
entry!("Lean.Parser.ParserState.mkUnexpectedTokenError",
    fn l_Lean_Parser_ParserState_mkUnexpectedTokenError(s, msg, ini) -> O, owned [s, msg, ini],
    own::<ParserState>(s).mk_unexpected_token_error(own(msg), own(ini)).into_raw());
entry!("Lean.Parser.ParserState.mkUnexpectedErrorAt",
    fn l_Lean_Parser_ParserState_mkUnexpectedErrorAt(s, msg, pos) -> O, owned [s, msg, pos],
    own::<ParserState>(s).mk_unexpected_error_at(own(msg), own(pos)).into_raw());
entry!("Lean.Parser.ParserState.toErrorMsg", fn l_Lean_Parser_ParserState_toErrorMsg(ctx, s) -> O, owned [ctx, s],
    own::<ParserState>(s).to_error_msg(&own::<InputContext>(ctx)).into_raw());

entry!("Lean.Parser.FirstTokens.seq", fn l_Lean_Parser_FirstTokens_seq(x, y) -> O, owned [x, y],
    own::<FirstTokens>(x).seq(own(y)).into_raw());
entry!("Lean.Parser.FirstTokens.toOptional", fn l_Lean_Parser_FirstTokens_toOptional(x) -> O, owned [x],
    own::<FirstTokens>(x).to_optional().into_raw());
entry!("Lean.Parser.FirstTokens.merge", fn l_Lean_Parser_FirstTokens_merge(x, y) -> O, owned [x, y],
    own::<FirstTokens>(x).merge(own(y)).into_raw());
entry!("Lean.Parser.FirstTokens.toStr", fn l_Lean_Parser_FirstTokens_toStr(x) -> O, owned [],
    Str::new(&b::<FirstTokens>(&x).to_str()).into_raw());
boxed!(l_Lean_Parser_FirstTokens_toStr___boxed = l_Lean_Parser_FirstTokens_toStr(x)[x]);

/// A compiler-generated `casesOn`-style eliminator (`ctorElim`, `<ctor>.elim`): `k` applied to
/// the fields of `t` (owned), or `k` itself for a constructor without fields.
fn ctor_elim(t: O, k: O) -> O {
    unsafe {
        if lean_is_scalar(t) {
            return k;
        }
        let mut r = k;
        for i in 0..lean_ctor_num_objs(t) as u32 {
            let f = lean_ctor_get(t, i);
            lean_inc(f);
            r = lean_apply_1(r, f);
        }
        lean_dec(t);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_ctorElim(_m: O, _i: O, t: O, _h: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_ctorElim___boxed(
    m: O,
    i: O,
    t: O,
    h: O,
    k: O,
) -> O {
    unsafe {
        let r = l_Lean_Parser_FirstTokens_ctorElim(m, i, t, h, k);
        lean_dec(i);
        r
    }
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_epsilon_elim(_m: O, t: O, _h: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_unknown_elim(_m: O, t: O, _h: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_tokens_elim(_m: O, t: O, _h: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_optTokens_elim(_m: O, t: O, _h: O, k: O) -> O {
    ctor_elim(t, k)
}

entry!("Lean.Parser.withFn", fn l_Lean_Parser_withFn(f, p) -> O, owned [f, p],
    with_fn(|g| Closure::from_raw(lean_apply_1(f, g.into_raw())), own(p)).into_raw());
entry!("Lean.Parser.adaptCacheableContextFn", fn l_Lean_Parser_adaptCacheableContextFn(f, p, c, s) -> O,
    owned [f, p, c, s], adapt_cacheable_context_fn_c(f, p, c, s));
entry!("Lean.Parser.adaptCacheableContext", fn l_Lean_Parser_adaptCacheableContext(f, p) -> O, owned [f, p],
    adapt_cacheable_context(own(f), own(p)).into_raw());
entry!("Lean.Parser.withResetCacheFn", fn l_Lean_Parser_withResetCacheFn(p, c, s) -> O, owned [p, c, s],
    with_reset_cache_fn_c(p, c, s));
entry!("Lean.Parser.withResetCache", fn l_Lean_Parser_withResetCache(p) -> O, owned [p],
    with_reset_cache(own(p)).into_raw());
entry!("Lean.Parser.adaptUncacheableContextFn", fn l_Lean_Parser_adaptUncacheableContextFn(f, p, c, s) -> O,
    owned [f, p, c, s],
    adapt_uncacheable_context_fn(&own(f), &own(p), &own(c), own(s)).into_raw());
entry!("Lean.Parser.withCacheFn", fn l_Lean_Parser_withCacheFn(name, p, c, s) -> O, owned [name, p, c, s],
    with_cache_fn_c(name, p, c, s));
entry!("Lean.Parser.withCache", fn l_Lean_Parser_withCache(name, p) -> O, owned [name, p],
    with_cache(own(name), own(p)).into_raw());
entry!("Lean.Parser.ParserFn.run", fn l_Lean_Parser_ParserFn_run(p, ictx, pmctx, tokens, s) -> O,
    owned [p, ictx, pmctx, tokens, s],
    parser_fn_run(&own(p), own(ictx), own(pmctx), tokens, own(s)).into_raw());

/// `instInhabitedParserFn`'s `fun _ s => s` (both borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_instInhabitedParserFn___lam__0(_c: O, s: O) -> O {
    unsafe {
        lean_inc(s);
        s
    }
}

// ---------------------------------------------------------------------------------------------
// Closed terms, set by the runtime initializer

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
    l_Lean_Parser_InputContext_endPos__valid___autoParam,
    l_Lean_Parser_InputContext_mk___auto__1,
    l_Lean_Parser_maxPrec,
    l_Lean_Parser_argPrec,
    l_Lean_Parser_leadPrec,
    l_Lean_Parser_minPrec,
    l_Lean_Parser_Error_instToString,
    l_Lean_Parser_FirstTokens_instToString,
    l_Lean_Parser_SyntaxStack_empty,
    l_Lean_Parser_SyntaxStack_instHAppendArraySyntax,
    l_Lean_Parser_instBEqCacheableParserContext,
    l_Lean_Parser_instBEqError,
    l_Lean_Parser_instBEqParserCacheKey,
    l_Lean_Parser_instCoeParserContextInputContext,
    l_Lean_Parser_instHashableParserCacheKey,
    l_Lean_Parser_instInhabitedError,
    l_Lean_Parser_instInhabitedError_default,
    l_Lean_Parser_instInhabitedFirstTokens,
    l_Lean_Parser_instInhabitedFirstTokens_default,
    l_Lean_Parser_instInhabitedInputContext,
    l_Lean_Parser_instInhabitedParser,
    l_Lean_Parser_instInhabitedParser_default,
    l_Lean_Parser_instInhabitedParserFn,
    l_Lean_Parser_instInhabitedParserInfo,
    l_Lean_Parser_instInhabitedParserInfo_default,
);

unsafe extern "C" fn parser_fn_default_boxed(c: O, s: O) -> O {
    unsafe {
        let r = l_Lean_Parser_instInhabitedParserFn___lam__0(c, s);
        lean_dec(c);
        lean_dec(s);
        r
    }
}
unsafe extern "C" fn id_fn(_boxed: O, x: O) -> O {
    x
}
unsafe extern "C" fn error_to_string_fn(e: O) -> O {
    unsafe { l_Lean_Parser_Error_toString(e) }
}
unsafe extern "C" fn key_hash_boxed(k: O) -> O {
    unsafe {
        let h = cache_key_hash(b(&k));
        lean_dec(k);
        lean_box_uint64(h)
    }
}
unsafe extern "C" fn to_input_context(c: O) -> O {
    unsafe {
        let ic = own::<ParserContext>(c).input().clone();
        ic.into_raw()
    }
}

/// A persistent closure of `f` with arity `arity` and no fixed arguments.
fn closed_fn(f: *const (), arity: u32) -> O {
    unsafe {
        let c = lean_alloc_closure(f as *mut core::ffi::c_void, arity, 0);
        lean_mark_persistent(c);
        c
    }
}

/// The runtime initializer's closed terms.
unsafe fn init_globals() {
    unsafe {
        l_Lean_Parser_maxPrec = lean_box(MAX_PREC);
        l_Lean_Parser_argPrec = lean_box(ARG_PREC);
        l_Lean_Parser_leadPrec = lean_box(LEAD_PREC);
        l_Lean_Parser_minPrec = lean_box(MIN_PREC);
        l_Lean_Parser_Error_instToString = closed_fn(error_to_string_fn as *const (), 1);
        l_Lean_Parser_FirstTokens_instToString =
            closed_fn(l_Lean_Parser_FirstTokens_toStr___boxed as *const (), 1);
        let empty = syntax_stack_empty().into_raw();
        lean_mark_persistent(empty);
        l_Lean_Parser_SyntaxStack_empty = empty;
        l_Lean_Parser_SyntaxStack_instHAppendArraySyntax =
            closed_fn(stack_append_boxed as *const (), 2);
        l_Lean_Parser_instBEqCacheableParserContext = closed_fn(
            l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___boxed as *const (),
            2,
        );
        l_Lean_Parser_instBEqError =
            closed_fn(l_Lean_Parser_instBEqError_beq___boxed as *const (), 2);
        l_Lean_Parser_instBEqParserCacheKey = closed_fn(
            l_Lean_Parser_instBEqParserCacheKey_beq___boxed as *const (),
            2,
        );
        l_Lean_Parser_instCoeParserContextInputContext =
            closed_fn(to_input_context as *const (), 1);
        l_Lean_Parser_instHashableParserCacheKey = closed_fn(key_hash_boxed as *const (), 1);
        let err = error_expected(List::nil()).into_raw();
        lean_mark_persistent(err);
        l_Lean_Parser_instInhabitedError_default = err;
        l_Lean_Parser_instInhabitedError = err;
        l_Lean_Parser_instInhabitedFirstTokens_default = lean_box(0);
        l_Lean_Parser_instInhabitedFirstTokens = lean_box(0);
        lean_inc(l_Lean_instInhabitedFileMap_default);
        let empty_str = Str::new("");
        let ic = InputContext::mk(
            empty_str.clone(),
            empty_str,
            Handle::from_raw(l_Lean_instInhabitedFileMap_default),
            pos(0),
        )
        .into_raw();
        lean_mark_persistent(ic);
        l_Lean_Parser_instInhabitedInputContext = ic;
        let parser_fn = closed_fn(parser_fn_default_boxed as *const (), 2);
        l_Lean_Parser_instInhabitedParserFn = parser_fn;
        let info = ParserInfo::mk(
            Closure::from_raw(lean_alloc_closure(id_fn as *mut core::ffi::c_void, 2, 1)),
            Closure::from_raw(lean_alloc_closure(id_fn as *mut core::ffi::c_void, 2, 1)),
            FirstTokens::unknown(),
        );
        // `id` closures over a dummy fixed argument (`fun x => x` takes one argument).
        lean_closure_set(info.collect_tokens().as_raw(), 0, lean_box(0));
        lean_closure_set(info.collect_kinds().as_raw(), 0, lean_box(0));
        let info = info.into_raw();
        lean_mark_persistent(info);
        l_Lean_Parser_instInhabitedParserInfo_default = info;
        l_Lean_Parser_instInhabitedParserInfo = info;
        let parser =
            Parser::mk(ParserInfo::from_raw(info), Closure::from_raw(parser_fn)).into_raw();
        lean_mark_persistent(parser);
        l_Lean_Parser_instInhabitedParser_default = parser;
        l_Lean_Parser_instInhabitedParser = parser;
    }
}

/// `InputContext.endPos_valid._autoParam` (Types.lean: `endPos_valid : endPos ≤ inputString.rawEndPos
/// := by simp`): the syntax of the tactic block `simp`, which `InputContext.mk._auto_1` shares.
fn input_context_end_pos_valid_auto() -> Syntax {
    let node =
        |k: Name, args: Vec<Syntax>| Syntax::node(SourceInfo::none(), k, Array::from_vec(args));
    let tac = |n: &str| Name::of(&["Lean", "Parser", "Tactic", n]);
    let null = |args: Vec<Syntax>| node(Name::of(&["null"]), args);
    let simp = node(
        tac("simp"),
        vec![
            Syntax::atom(SourceInfo::none(), Str::new("simp")),
            node(tac("optConfig"), vec![null(vec![])]),
            null(vec![]),
            null(vec![]),
            null(vec![]),
            null(vec![]),
        ],
    );
    node(
        tac("tacticSeq"),
        vec![node(tac("tacticSeq1Indented"), vec![null(vec![simp])])],
    )
}

/// The doc string `@[builtin_doc]` registers for `withCache` (`withCacheFn`'s).
const WITH_CACHE_DOC: &str = "Run `p` and record result in parser cache for any further invocation with this `parserName`, parser context, and parser state.\n`p` cannot access syntax stack elements pushed before the invocation in order to make caching independent of parser history.\nAs this excludes trailing parsers from being cached, we also reset `lhsPrec`, which is not read but set by leading parsers, to 0\nin order to increase cache hits. Finally, `errorMsg` is also reset to `none` as a leading parser should not be called in the first\nplace if there was an error.";

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Parser_Types, meta_initialize_Lean_Parser_Types, initialize_Lean_Parser_Types;
    imports: [
        Lean_Data_Trie: runtime_initialize_Lean_Data_Trie, initialize_Lean_Data_Trie,
        Lean_DocString_Extension: runtime_initialize_Lean_DocString_Extension, initialize_Lean_DocString_Extension,
        Init_Data_String_OrderInstances: runtime_initialize_Init_Data_String_OrderInstances, initialize_Init_Data_String_OrderInstances
    ];
    globals: [
        l_Lean_Parser_InputContext_endPos__valid___autoParam,
        l_Lean_Parser_InputContext_mk___auto__1,
        l_Lean_Parser_maxPrec,
        l_Lean_Parser_argPrec,
        l_Lean_Parser_leadPrec,
        l_Lean_Parser_minPrec,
        l_Lean_Parser_Error_instToString,
        l_Lean_Parser_FirstTokens_instToString,
        l_Lean_Parser_SyntaxStack_empty,
        l_Lean_Parser_SyntaxStack_instHAppendArraySyntax,
        l_Lean_Parser_instBEqCacheableParserContext,
        l_Lean_Parser_instBEqError,
        l_Lean_Parser_instBEqParserCacheKey,
        l_Lean_Parser_instCoeParserContextInputContext,
        l_Lean_Parser_instHashableParserCacheKey,
        l_Lean_Parser_instInhabitedError,
        l_Lean_Parser_instInhabitedError_default,
        l_Lean_Parser_instInhabitedFirstTokens,
        l_Lean_Parser_instInhabitedFirstTokens_default,
        l_Lean_Parser_instInhabitedInputContext,
        l_Lean_Parser_instInhabitedParser,
        l_Lean_Parser_instInhabitedParser_default,
        l_Lean_Parser_instInhabitedParserFn,
        l_Lean_Parser_instInhabitedParserInfo,
        l_Lean_Parser_instInhabitedParserInfo_default
    ];
    aliases: [];
    runtime: |_builtin| unsafe {
        init_globals();
        let decl = Name::of(&["Lean", "Parser", "withCache"]);
        let r = l_Lean_addBuiltinDocString(decl.into_raw(), Str::new(WITH_CACHE_DOC).into_raw());
        if lean_io_result_is_ok(r) {
            lean_dec(r);
            None
        } else {
            Some(r)
        }
    };
    // the original's meta initializer sets the auto parameter of `InputContext.endPos_valid`, which
    // structure instances that omit the field elaborate (Mathlib's linters build `InputContext`s)
    meta: |_builtin| unsafe {
        let tac = input_context_end_pos_valid_auto().into_raw();
        lean_mark_persistent(tac);
        l_Lean_Parser_InputContext_endPos__valid___autoParam = tac;
        l_Lean_Parser_InputContext_mk___auto__1 = tac;
        None
    };
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = global_addresses();
    v.extend(red_arg_entry_points());
    v.extend([
        l_Lean_Parser_mkAtom as *const (),
        l_Lean_Parser_mkIdent as *const (),
        l_Lean_Parser_getNext as *const (),
        l_Lean_Parser_getNext___boxed as *const (),
        l_Lean_Parser_SyntaxNodeKindSet_insert as *const (),
        l_Lean_Parser_InputContext_mk as *const (),
        l_Lean_Parser_InputContext_input as *const (),
        l_Lean_Parser_InputContext_input___boxed as *const (),
        l_Lean_Parser_InputContext_atEnd as *const (),
        l_Lean_Parser_InputContext_atEnd___boxed as *const (),
        l_Lean_Parser_InputContext_get as *const (),
        l_Lean_Parser_InputContext_get___boxed as *const (),
        l_Lean_Parser_InputContext_get_x27 as *const (),
        l_Lean_Parser_InputContext_get_x27___boxed as *const (),
        l_Lean_Parser_InputContext_next as *const (),
        l_Lean_Parser_InputContext_next___boxed as *const (),
        l_Lean_Parser_InputContext_next_x27 as *const (),
        l_Lean_Parser_InputContext_next_x27___boxed as *const (),
        l_Lean_Parser_InputContext_extract as *const (),
        l_Lean_Parser_InputContext_extract___boxed as *const (),
        l_Lean_Parser_InputContext_substring as *const (),
        l_Lean_Parser_InputContext_substring___boxed as *const (),
        l_Lean_Parser_InputContext_getNext as *const (),
        l_Lean_Parser_InputContext_getNext___boxed as *const (),
        l_Lean_Parser_InputContext_prev as *const (),
        l_Lean_Parser_InputContext_prev___boxed as *const (),
        l_Lean_Parser_ParserContext_setEndPos as *const (),
        l_Lean_Parser_ParserContext_setEndPos___redArg as *const (),
        l_Lean_Parser_Error_toString as *const (),
        l_Lean_Parser_Error_merge as *const (),
        l_Lean_Parser_instBEqError_beq as *const (),
        l_Lean_Parser_instBEqError_beq___boxed as *const (),
        l_Lean_Parser_instBEqCacheableParserContext_unsafe__2 as *const (),
        l_Lean_Parser_instBEqCacheableParserContext_unsafe__2___boxed as *const (),
        l_Lean_Parser_instBEqParserCacheKey_beq as *const (),
        l_Lean_Parser_instBEqParserCacheKey_beq___boxed as *const (),
        l_Lean_Parser_initCacheForInput as *const (),
        l_Lean_Parser_initCacheForInput___boxed as *const (),
        l_Lean_Parser_SyntaxStack_toSubarray as *const (),
        l_Lean_Parser_SyntaxStack_size as *const (),
        l_Lean_Parser_SyntaxStack_size___boxed as *const (),
        l_Lean_Parser_SyntaxStack_isEmpty as *const (),
        l_Lean_Parser_SyntaxStack_isEmpty___boxed as *const (),
        l_Lean_Parser_SyntaxStack_shrink as *const (),
        l_Lean_Parser_SyntaxStack_shrink___boxed as *const (),
        l_Lean_Parser_SyntaxStack_push as *const (),
        l_Lean_Parser_SyntaxStack_pop as *const (),
        l_Lean_Parser_SyntaxStack_back as *const (),
        l_Lean_Parser_SyntaxStack_back___boxed as *const (),
        l_Lean_Parser_SyntaxStack_get_x21 as *const (),
        l_Lean_Parser_SyntaxStack_get_x21___boxed as *const (),
        l_Lean_Parser_SyntaxStack_extract as *const (),
        l_Lean_Parser_SyntaxStack_extract___boxed as *const (),
        l_Lean_Parser_ParserState_hasError as *const (),
        l_Lean_Parser_ParserState_hasError___boxed as *const (),
        l_Lean_Parser_ParserState_stackSize as *const (),
        l_Lean_Parser_ParserState_stackSize___boxed as *const (),
        l_Lean_Parser_ParserState_restore as *const (),
        l_Lean_Parser_ParserState_restore___boxed as *const (),
        l_Lean_Parser_ParserState_setPos as *const (),
        l_Lean_Parser_ParserState_setCache as *const (),
        l_Lean_Parser_ParserState_pushSyntax as *const (),
        l_Lean_Parser_ParserState_popSyntax as *const (),
        l_Lean_Parser_ParserState_shrinkStack as *const (),
        l_Lean_Parser_ParserState_shrinkStack___boxed as *const (),
        l_Lean_Parser_ParserState_next as *const (),
        l_Lean_Parser_ParserState_next___boxed as *const (),
        l_Lean_Parser_ParserState_next_x27 as *const (),
        l_Lean_Parser_ParserState_next_x27___boxed as *const (),
        l_Lean_Parser_ParserState_next_x27___redArg as *const (),
        l_Lean_Parser_ParserState_mkNode as *const (),
        l_Lean_Parser_ParserState_mkNode___boxed as *const (),
        l_Lean_Parser_ParserState_mkTrailingNode as *const (),
        l_Lean_Parser_ParserState_mkTrailingNode___boxed as *const (),
        l_Lean_Parser_ParserState_allErrors as *const (),
        l_Lean_Parser_ParserState_setError as *const (),
        l_Lean_Parser_ParserState_mkError as *const (),
        l_Lean_Parser_ParserState_mkUnexpectedError as *const (),
        l_Lean_Parser_ParserState_mkUnexpectedError___boxed as *const (),
        l_Lean_Parser_ParserState_mkEOIError as *const (),
        l_Lean_Parser_ParserState_mkErrorsAt as *const (),
        l_Lean_Parser_ParserState_mkErrorsAt___boxed as *const (),
        l_Lean_Parser_ParserState_mkErrorAt as *const (),
        l_Lean_Parser_ParserState_mkErrorAt___boxed as *const (),
        l_Lean_Parser_ParserState_mkUnexpectedTokenErrors as *const (),
        l_Lean_Parser_ParserState_mkUnexpectedTokenError as *const (),
        l_Lean_Parser_ParserState_mkUnexpectedErrorAt as *const (),
        l_Lean_Parser_ParserState_toErrorMsg as *const (),
        l_Lean_Parser_FirstTokens_seq as *const (),
        l_Lean_Parser_FirstTokens_toOptional as *const (),
        l_Lean_Parser_FirstTokens_merge as *const (),
        l_Lean_Parser_FirstTokens_toStr as *const (),
        l_Lean_Parser_FirstTokens_toStr___boxed as *const (),
        l_Lean_Parser_FirstTokens_ctorElim as *const (),
        l_Lean_Parser_FirstTokens_ctorElim___boxed as *const (),
        l_Lean_Parser_FirstTokens_epsilon_elim as *const (),
        l_Lean_Parser_FirstTokens_unknown_elim as *const (),
        l_Lean_Parser_FirstTokens_tokens_elim as *const (),
        l_Lean_Parser_FirstTokens_optTokens_elim as *const (),
        l_Lean_Parser_withFn as *const (),
        l_Lean_Parser_adaptCacheableContextFn as *const (),
        l_Lean_Parser_adaptCacheableContext as *const (),
        l_Lean_Parser_withResetCacheFn as *const (),
        l_Lean_Parser_withResetCache as *const (),
        l_Lean_Parser_adaptUncacheableContextFn as *const (),
        l_Lean_Parser_withCacheFn as *const (),
        l_Lean_Parser_withCache as *const (),
        l_Lean_Parser_ParserFn_run as *const (),
        l_Lean_Parser_instInhabitedParserFn___lam__0 as *const (),
        runtime_initialize_Lean_Parser_Types as *const (),
        meta_initialize_Lean_Parser_Types as *const (),
        initialize_Lean_Parser_Types as *const (),
    ]);
    v
}

// `_redArg` forms (erased arguments dropped) and their boxed wrappers.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_ctorElim___redArg(t: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_epsilon_elim___redArg(t: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_unknown_elim___redArg(t: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_tokens_elim___redArg(t: O, k: O) -> O {
    ctor_elim(t, k)
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Parser_FirstTokens_optTokens_elim___redArg(t: O, k: O) -> O {
    ctor_elim(t, k)
}
entry!("Lean.Parser.InputContext.get'", fn l_Lean_Parser_InputContext_get_x27___redArg(c, p) -> u32, owned [],
    b::<InputContext>(&c).get_fast(b(&p)));
boxed!(l_Lean_Parser_InputContext_get_x27___redArg___boxed = l_Lean_Parser_InputContext_get_x27___redArg(c, p) [c, p] | box_u32);
entry!("Lean.Parser.InputContext.next'", fn l_Lean_Parser_InputContext_next_x27___redArg(c, p) -> O, owned [],
    b::<InputContext>(&c).next_fast(b(&p)).into_raw());
boxed!(l_Lean_Parser_InputContext_next_x27___redArg___boxed = l_Lean_Parser_InputContext_next_x27___redArg(c, p) [c, p]);
entry!("Lean.Parser.InputContext.mk", fn l_Lean_Parser_InputContext_mk___redArg(input, file_name, end_pos, file_map) -> O,
    owned [input, file_name, end_pos, file_map],
    input_context_mk(own(input), own(file_name), own(end_pos), file_map).into_raw());
boxed!(l_Lean_Parser_ParserState_next_x27___redArg___boxed = l_Lean_Parser_ParserState_next_x27___redArg(s, c, pos) [c, pos]);
boxed!(l_Lean_Parser_instInhabitedParserFn___lam__0___boxed = l_Lean_Parser_instInhabitedParserFn___lam__0(c, s) [c, s]);

/// The `_redArg` entry points, referenced from the binary so the linker keeps them.
pub fn red_arg_entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Parser_FirstTokens_ctorElim___redArg as *const (),
        l_Lean_Parser_FirstTokens_epsilon_elim___redArg as *const (),
        l_Lean_Parser_FirstTokens_unknown_elim___redArg as *const (),
        l_Lean_Parser_FirstTokens_tokens_elim___redArg as *const (),
        l_Lean_Parser_FirstTokens_optTokens_elim___redArg as *const (),
        l_Lean_Parser_InputContext_get_x27___redArg as *const (),
        l_Lean_Parser_InputContext_get_x27___redArg___boxed as *const (),
        l_Lean_Parser_InputContext_next_x27___redArg as *const (),
        l_Lean_Parser_InputContext_next_x27___redArg___boxed as *const (),
        l_Lean_Parser_InputContext_mk___redArg as *const (),
        l_Lean_Parser_ParserState_next_x27___redArg___boxed as *const (),
        l_Lean_Parser_instInhabitedParserFn___lam__0___boxed as *const (),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    // The runtime's panic path names this IO entry, which Lean's compiled code defines.
    #[unsafe(no_mangle)]
    extern "C" fn lean_io_eprintln(_s: O, _w: O) -> O {
        unreachable!()
    }

    /// spec 024 FR9: the parser cache's keys hash as Lean's instances do (`hash (k.pos,
    /// k.parserName)` over String.Pos.Raw's derived Hashable), so the entries a port inserts land
    /// in the buckets where compiled code looks them up. The expected values are Lean v4.36.0's, from
    /// `#eval hash ({ prec := 0, parserName := `term, pos := ⟨11⟩ } : ParserCacheKey)` and so on;
    /// the name hashes are the ones Lean stores in those names.
    #[test]
    fn cache_key_hash_matches_lean() {
        // `term` at 11
        assert_eq!(
            cache_key_hash_of(11, 0x777a_92fd_a2b5_e6bb),
            1110825777336490646
        );
        // the anonymous name (hash 1723) at 0
        assert_eq!(cache_key_hash_of(0, 1723), 10575033256927461068);
        // `Lean.Parser.Term.attributes` at 1234567
        assert_eq!(
            cache_key_hash_of(1234567, 0x2328_7d19_a9c4_b842),
            5780002676408565592
        );
    }
}
