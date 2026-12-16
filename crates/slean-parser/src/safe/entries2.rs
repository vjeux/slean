//! The ported declarations of Lean.Parser.StrInterpolation, Lean.Parser.Module and
//! Lean.Parser.Extension as abi-gen's `port` items call them (spec 016), running the safe ports in
//! `super::str_interpolation`, `super::module` and `super::extension`. They are named in
//! `# pending` in ports.txt until their batch is switched on (spec 004 FR3).

#![forbid(unsafe_code)]

use super::extension as x;
use super::module as m;
use super::str_interpolation as si;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, Name, Syntax};
use lean_types::lean::data::trie::Trie;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::basic::{LeadingIdentBehavior, ParserCategory};
use lean_types::lean::parser::extension::{Entry, State};
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

// Lean.Parser.StrInterpolation

/// `Lean.Parser.isQuotableCharForStrInterpolant`.
pub fn is_quotable_char_for_str_interpolant(x0: char) -> bool {
    si::is_quotable_char_for_str_interpolant(x0 as u32)
}

/// `Lean.Parser.interpolatedStrFn`.
pub fn interpolated_str_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    si::interpolated_str_fn(&Closure::from_obj(x0), &x1, x2)
}

/// `Lean.Parser.interpolatedStrNoAntiquot`.
pub fn interpolated_str_no_antiquot(x0: Parser) -> Parser {
    si::interpolated_str_no_antiquot(x0)
}

/// The parser `interpolatedStr(p)` parses a string literal like `"foo"` (see `str`), but the string
/// may also contain `{}` escapes, and within the escapes the parser `p` is used. For example,
/// `interpolatedStr(term)` will parse `"foo {2 + 2}"`, where `2 + 2` is parsed as a term rather than
/// as a string. Note that the full Lean term grammar is available here, including string literals,
/// so for example `"foo {"bar" ++ "baz"}"` is a legal interpolated string (which evaluates to
/// `foo barbaz`).
///
/// This parser has arity 1, and returns a `interpolatedStrKind` with an odd number of arguments,
/// alternating between chunks of literal text and results from `p`. The literal chunks contain
/// uninterpreted substrings of the input. For example, `"foo\n{2 + 2}"` would have three arguments:
/// an atom `"foo\n{`, the parsed `2 + 2` term, and then the atom `}"`.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.interpolatedStr",
    lean_src = "Lean/Parser/StrInterpolation.lean:74",
    doc
)]
pub fn interpolated_str(x0: Parser) -> Parser {
    si::interpolated_str(x0)
}

// Lean.Parser.Module

/// `Lean.Parser.Module.updateTokens`.
pub fn module_update_tokens(x0: Trie<LString>) -> Trie<LString> {
    m::update_tokens(x0)
}

/// `Lean.Parser.isTerminalCommand`.
pub fn is_terminal_command(x0: Syntax) -> bool {
    m::is_terminal_command(&x0)
}

/// `Lean.Parser.parseCommand`.
pub fn parse_command(
    x0: InputContext,
    x1: ParserModuleContext,
    x2: ModuleParserState,
    x3: MessageLog,
) -> Prod<Syntax, Prod<ModuleParserState, MessageLog>> {
    let (stx, mps, msgs) = m::parse_command(&x0, &x1, &x2, x3);
    Prod::new(stx, Prod::new(mps, msgs))
}

// Lean.Parser.Extension

/// `Lean.Parser.addParserTokens`.
pub fn add_parser_tokens(x0: Trie<LString>, x1: ParserInfo) -> Except<LString, Trie<LString>> {
    x::add_parser_tokens(x0, &x1)
}

/// `Lean.Parser.addLeadingParser`.
pub fn add_leading_parser(
    x0: x::ParserCategories,
    x1: Name,
    x2: Name,
    x3: Parser,
    x4: Nat,
) -> Except<LString, x::ParserCategories> {
    x::add_leading_parser(x0, &x1, &x2, &x3, &x4)
}

/// `Lean.Parser.addTrailingParser`.
pub fn add_trailing_parser(
    x0: x::ParserCategories,
    x1: Name,
    x2: Name,
    x3: Parser,
    x4: Nat,
) -> Except<LString, x::ParserCategories> {
    x::add_trailing_parser(x0, &x1, &x2, &x3, &x4)
}

/// `Lean.Parser.addParser`.
pub fn add_parser(
    x0: x::ParserCategories,
    x1: Name,
    x2: Name,
    x3: bool,
    x4: Parser,
    x5: Nat,
) -> Except<LString, x::ParserCategories> {
    x::add_parser(x0, &x1, &x2, x3, &x4, &x5)
}

/// `Lean.Parser.ParserExtension.addEntryImpl`.
pub fn parser_extension_add_entry_impl(x0: State, x1: Entry) -> State {
    x::add_entry_impl(x0, &x1)
}

/// `Lean.Parser.getParserCategory?`.
pub fn get_parser_category(x0: LeanEnvironment, x1: &Name) -> LOption<ParserCategory> {
    x::get_parser_category_env(&x0, x1)
}

/// `Lean.Parser.isParserCategory`.
pub fn is_parser_category(x0: LeanEnvironment, x1: &Name) -> bool {
    x::is_parser_category(&x0, x1)
}

/// `Lean.Parser.leadingIdentBehavior`.
pub fn leading_ident_behavior(x0: LeanEnvironment, x1: &Name) -> LeadingIdentBehavior {
    x::leading_ident_behavior_env(&x0, x1)
}

/// `Lean.Parser.getSyntaxNodeKinds`.
pub fn get_syntax_node_kinds(x0: LeanEnvironment) -> List<Name> {
    x::get_syntax_node_kinds(&x0)
}

/// `Lean.Parser.addSyntaxNodeKind`.
pub fn add_syntax_node_kind(x0: LeanEnvironment, x1: Name) -> LeanEnvironment {
    x::add_syntax_node_kind(x0, x1)
}

/// `Lean.Parser.getTokenTable`.
pub fn get_token_table(x0: LeanEnvironment) -> Trie<LString> {
    x::get_token_table(&x0)
}

/// `Lean.Parser.mkParserState`.
pub fn mk_parser_state(x0: &LString) -> ParserState {
    x::mk_parser_state(x0)
}

/// `Lean.Parser.mkCategoryAntiquotParser`.
pub fn mk_category_antiquot_parser(x0: Name) -> Parser {
    x::mk_category_antiquot_parser(&x0)
}

/// `Lean.Parser.categoryParserFnImpl`.
pub fn category_parser_fn_impl(x0: Name, x1: ParserContext, x2: ParserState) -> ParserState {
    x::category_parser_fn_impl(&x0, &x1, x2)
}

/// `Lean.Parser.getParserPriority`.
pub fn get_parser_priority(x0: &Syntax) -> Except<LString, Nat> {
    x::get_parser_priority(x0)
}

// ----- Lean.Parser.Basic's isQuotableCharDefault and addQuotDepth, Lean.Parser.Types'
// instHashableParserCacheKey (elaborator core's since runtime's 21:17 handoff) -----

/// `isQuotableCharDefault c`: one of `\ " ' r n t`.
pub fn is_quotable_char_default(c: char) -> bool {
    super::basic::is_quotable_char_default(c as u32)
}

/// `addQuotDepth i p` (private): `adaptCacheableContext` with the quotation depth shifted by `i`
/// (`_lam_0`'s native closure over `i`).
pub fn add_quot_depth(i: lean_obj::Int, p: Parser) -> Parser {
    super::basic::adapt_cacheable_context(super::imports::add_quot_depth_lam_0_pap(i.into_obj()), p)
}

/// `addQuotDepth`'s `fun c => { c with quotDepth := c.quotDepth + i |>.toNat }`.
pub fn add_quot_depth_lam_0(i: &Obj, c: Obj) -> Obj {
    let c = CacheableParserContext::from_obj(c);
    let d = lean_obj::Int::of_nat(c.quot_depth())
        .add(lean_obj::Int::cast_ref(i))
        .to_nat();
    c.with_quot_depth(d).into_obj()
}

lean_obj::import! {
    /// `String.instHashableRaw.hash` (Init's derived instance).
    fn string_pos_raw_hash(p: &lean_types::init::prelude::PosRaw) -> u64 = "l_String_instHashableRaw_hash";
    /// `instHashableParserCacheKey`'s `hash` as a native closure.
    pap fn parser_cache_key_hash_pap() -> Closure =
        "l_Lean_Parser_instHashableParserCacheKey___lam__0___boxed" / 1;
}

/// `instHashableParserCacheKey`'s `hash k := hash (k.pos, k.parserName)`.
pub fn parser_cache_key_hash(k: &Obj) -> u64 {
    let k = ParserCacheKey::cast_ref(k);
    lean_types::hash_eq::mix_hash(
        string_pos_raw_hash(k.pos()),
        lean_containers::key::Key::key_hash(k.parser_name()),
    )
}

/// `instHashableParserCacheKey` (spec 016 FR16: the native closure of the exported `hash`).
pub fn inst_hashable_parser_cache_key() -> lean_types::init::prelude::Hashable<ParserCacheKey> {
    lean_types::init::prelude::Hashable::from_obj(parser_cache_key_hash_pap().into_obj())
}
