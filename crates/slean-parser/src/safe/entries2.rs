//! The ported declarations of Lean.Parser.StrInterpolation, Lean.Parser.Module and
//! Lean.Parser.Extension as abi-gen's `port` items call them (spec 016), running the safe ports in
//! `super::str_interpolation`, `super::module` and `super::extension`. They are named in
//! ports.pending.txt until their batch is switched on (spec 004 FR3).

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

/// `Lean.Parser.interpolatedStr`.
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
