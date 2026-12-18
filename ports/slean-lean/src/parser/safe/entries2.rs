//! The ported declarations of Lean.Parser.StrInterpolation, Lean.Parser.Module and
//! Lean.Parser.Extension as abi-gen's `port` items call them (spec 016), running the safe ports in
//! `super::str_interpolation`, `super::module` and `super::extension`. They are named in
//! `# pending` in ports.txt until their batch is switched on (spec 004).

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
#[lean_obj::lean_export("Lean.Parser.isQuotableCharForStrInterpolant", boxed)]
pub fn is_quotable_char_for_str_interpolant(x0: char) -> bool {
    si::is_quotable_char_for_str_interpolant(x0 as u32)
}

/// `Lean.Parser.interpolatedStrFn`.
#[lean_obj::lean_export("Lean.Parser.interpolatedStrFn")]
pub fn interpolated_str_fn(x0: Obj, x1: ParserContext, x2: ParserState) -> ParserState {
    si::interpolated_str_fn(&Closure::from_obj(x0), &x1, x2)
}

/// `Lean.Parser.interpolatedStrNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.interpolatedStrNoAntiquot")]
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
#[lean_obj::lean_export("Lean.Parser.interpolatedStr")]
pub fn interpolated_str(x0: Parser) -> Parser {
    si::interpolated_str(x0)
}

// Lean.Parser.Module

/// `Lean.Parser.Module.updateTokens`.
#[lean_obj::lean_export("Lean.Parser.Module.updateTokens")]
pub fn module_update_tokens(x0: Trie<LString>) -> Trie<LString> {
    m::update_tokens(x0)
}

/// `Lean.Parser.isTerminalCommand`.
#[lean_obj::lean_export("Lean.Parser.isTerminalCommand", boxed)]
pub fn is_terminal_command(x0: Syntax) -> bool {
    m::is_terminal_command(&x0)
}

/// `Lean.Parser.parseCommand`.
#[lean_obj::lean_export("Lean.Parser.parseCommand")]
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
#[lean_obj::lean_export("Lean.Parser.addParserTokens")]
pub fn add_parser_tokens(x0: Trie<LString>, x1: ParserInfo) -> Except<LString, Trie<LString>> {
    x::add_parser_tokens(x0, &x1)
}

/// `Lean.Parser.addLeadingParser`.
#[lean_obj::lean_export("Lean.Parser.addLeadingParser")]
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
#[lean_obj::lean_export("Lean.Parser.addTrailingParser")]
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
#[lean_obj::lean_export("Lean.Parser.addParser", boxed)]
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
#[lean_obj::lean_export("Lean.Parser.ParserExtension.addEntryImpl")]
pub fn parser_extension_add_entry_impl(x0: State, x1: Entry) -> State {
    x::add_entry_impl(x0, &x1)
}

/// `Lean.Parser.getParserCategory?`.
#[lean_obj::lean_export("Lean.Parser.getParserCategory?", boxed)]
pub fn get_parser_category(x0: LeanEnvironment, x1: &Name) -> LOption<ParserCategory> {
    x::get_parser_category_env(&x0, x1)
}

/// `Lean.Parser.isParserCategory`.
#[lean_obj::lean_export("Lean.Parser.isParserCategory", boxed)]
pub fn is_parser_category(x0: LeanEnvironment, x1: &Name) -> bool {
    x::is_parser_category(&x0, x1)
}

/// `Lean.Parser.getSyntaxNodeKindCategories`.
#[lean_obj::lean_export("Lean.Parser.getSyntaxNodeKindCategories", boxed)]
pub fn get_syntax_node_kind_categories(x0: LeanEnvironment, x1: Name) -> lean_obj::LArray<Name> {
    x::get_syntax_node_kind_categories(&x0, &x1)
}

/// `Lean.Parser.leadingIdentBehavior`.
#[lean_obj::lean_export("Lean.Parser.leadingIdentBehavior", boxed, ret_repr = u8)]
pub fn leading_ident_behavior(x0: LeanEnvironment, x1: &Name) -> LeadingIdentBehavior {
    x::leading_ident_behavior_env(&x0, x1)
}

/// `Lean.Parser.getSyntaxNodeKinds`.
#[lean_obj::lean_export("Lean.Parser.getSyntaxNodeKinds")]
pub fn get_syntax_node_kinds(x0: LeanEnvironment) -> List<Name> {
    x::get_syntax_node_kinds(&x0)
}

/// `Lean.Parser.addSyntaxNodeKind`.
#[lean_obj::lean_export("Lean.Parser.addSyntaxNodeKind")]
pub fn add_syntax_node_kind(x0: LeanEnvironment, x1: Name) -> LeanEnvironment {
    x::add_syntax_node_kind(x0, x1)
}

/// `Lean.Parser.getTokenTable`.
#[lean_obj::lean_export("Lean.Parser.getTokenTable")]
pub fn get_token_table(x0: LeanEnvironment) -> Trie<LString> {
    x::get_token_table(&x0)
}

/// `Lean.Parser.mkParserState`.
#[lean_obj::lean_export("Lean.Parser.mkParserState", boxed)]
pub fn mk_parser_state(x0: &LString) -> ParserState {
    x::mk_parser_state(x0)
}

/// `Lean.Parser.mkCategoryAntiquotParser`.
#[lean_obj::lean_export("Lean.Parser.mkCategoryAntiquotParser")]
pub fn mk_category_antiquot_parser(x0: Name) -> Parser {
    x::mk_category_antiquot_parser(&x0)
}

/// `Lean.Parser.categoryParserFnImpl`.
#[lean_obj::lean_export("Lean.Parser.categoryParserFnImpl")]
pub fn category_parser_fn_impl(x0: Name, x1: ParserContext, x2: ParserState) -> ParserState {
    x::category_parser_fn_impl(&x0, &x1, x2)
}

/// `Lean.Parser.getParserPriority`.
#[lean_obj::lean_export("Lean.Parser.getParserPriority", boxed)]
pub fn get_parser_priority(x0: &Syntax) -> Except<LString, Nat> {
    x::get_parser_priority(x0)
}

// ----- Lean.Parser.Basic's isQuotableCharDefault and addQuotDepth, Lean.Parser.Types'
// instHashableParserCacheKey (elaborator core's since runtime's 21:17 handoff) -----

/// `isQuotableCharDefault c`: one of `\ " ' r n t`.
#[lean_obj::lean_export("Lean.Parser.isQuotableCharDefault", boxed)]
pub fn is_quotable_char_default(c: char) -> bool {
    super::basic::is_quotable_char_default(c as u32)
}

/// `addQuotDepth i p` (private): `adaptCacheableContext` with the quotation depth shifted by `i`
/// (`_lam_0`'s native closure over `i`).
#[lean_obj::lean_export("_private.Lean.Parser.Basic.0.Lean.Parser.addQuotDepth")]
pub fn add_quot_depth(i: lean_obj::Int, p: Parser) -> Parser {
    super::basic::adapt_cacheable_context(super::imports::add_quot_depth_lam_0_pap(i.into_obj()), p)
}

/// `addQuotDepth`'s `fun c => { c with quotDepth := c.quotDepth + i |>.toNat }`.
#[lean_obj::lean_export("_private.Lean.Parser.Basic.0.Lean.Parser.addQuotDepth._lam_0", boxed)]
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
#[lean_obj::lean_export("Lean.Parser.instHashableParserCacheKey._lam_0", boxed)]
pub fn parser_cache_key_hash(k: &Obj) -> u64 {
    let k = ParserCacheKey::cast_ref(k);
    lean_types::hash_eq::mix_hash(
        string_pos_raw_hash(k.pos()),
        slean_rt::containers::key::Key::key_hash(k.parser_name()),
    )
}

/// `instHashableParserCacheKey` (spec 016: the native closure of the exported `hash`).
#[lean_obj::lean_export("Lean.Parser.instHashableParserCacheKey", module = "Lean.Parser.Types")]
pub fn inst_hashable_parser_cache_key() -> lean_types::init::prelude::Hashable<ParserCacheKey> {
    lean_types::init::prelude::Hashable::from_obj(parser_cache_key_hash_pap().into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.mkInputContext._auto_1", module = "Lean.Parser.Extension")] pub c_l_lean_parser_mkinputcontext_auto_1 "Lean.Parser.mkInputContext._auto_1" = {
        let v1453_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_14();
        let v1452_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_14();
        let v1451_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_14();
        let v1450_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_14();
        let v1447_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_14();
        let v1447_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1448_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1447_x_2.clone()).push(v1447_x_1.clone()));
        let v1446_x_1 = s("optConfig");
        let v1446_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_0();
        let v1446_x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let v1446_x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        let v1448_x_2 = f_l_lean_name_mkstr4(v1446_x_4.clone(), v1446_x_3.clone(), v1446_x_2.clone(), v1446_x_1.clone());
        let v1448_x_3 = boxed(2);
        let v1449_x_1 = ctor(1, [v1448_x_3.clone(), v1448_x_2.clone(), v1448_x_1.clone()], 0).finish();
        let v1443_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_8();
        let v1444_x_1 = f_l_lean_mkatom(v1443_x_1.clone());
        let v1444_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1449_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1444_x_2.clone()).push(v1444_x_1.clone()));
        let v1450_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1449_x_2.clone()).push(v1449_x_1.clone()));
        let v1451_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1450_x_2.clone()).push(v1450_x_1.clone()));
        let v1452_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1451_x_2.clone()).push(v1451_x_1.clone()));
        let v1453_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1452_x_2.clone()).push(v1452_x_1.clone()));
        let v1454_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1453_x_2.clone()).push(v1453_x_1.clone()));
        let v1463_x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_8();
        let v1463_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_0();
        let v1463_x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let v1463_x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        let v1454_x_2 = f_l_lean_name_mkstr4(v1463_x_4.clone(), v1463_x_3.clone(), v1463_x_2.clone(), v1463_x_1.clone());
        let v1454_x_3 = boxed(2);
        let v1455_x_1 = ctor(1, [v1454_x_3.clone(), v1454_x_2.clone(), v1454_x_1.clone()], 0).finish();
        let v1455_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1456_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1455_x_2.clone()).push(v1455_x_1.clone()));
        let v1456_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_7();
        let v1456_x_3 = boxed(2);
        let v1457_x_1 = ctor(1, [v1456_x_3.clone(), v1456_x_2.clone(), v1456_x_1.clone()], 0).finish();
        let v1457_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1458_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1457_x_2.clone()).push(v1457_x_1.clone()));
        let v1458_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_5();
        let v1458_x_3 = boxed(2);
        let v1459_x_1 = ctor(1, [v1458_x_3.clone(), v1458_x_2.clone(), v1458_x_1.clone()], 0).finish();
        let v1459_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1460_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1459_x_2.clone()).push(v1459_x_1.clone()));
        let v1460_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_2();
        let v1460_x_3 = boxed(2);
        ctor(1, [v1460_x_3.clone(), v1460_x_2.clone(), v1460_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_0 "Lean.Parser.mkInputContext._auto_1._closed_0" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_14 "Lean.Parser.mkInputContext._auto_1._closed_14" = {
        let x_1 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_7();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_2 "Lean.Parser.mkInputContext._auto_1._closed_2" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_0();
        let x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_3 "Lean.Parser.mkInputContext._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_5 "Lean.Parser.mkInputContext._auto_1._closed_5" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_0();
        let x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_7 "Lean.Parser.mkInputContext._auto_1._closed_7" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkinputcontext_auto_1_closed_8 "Lean.Parser.mkInputContext._auto_1._closed_8" = { s("simp") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.mkParserAttributeImpl._auto_1", module = "Lean.Parser.Extension")] pub c_l_lean_parser_mkparserattributeimpl_auto_1 "Lean.Parser.mkParserAttributeImpl._auto_1" = { c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_18() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkparserofconstantunsafe_closed_3 "Lean.Parser.mkParserOfConstantUnsafe._closed_3" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_mkparserofconstantunsafe_closed_4 "Lean.Parser.mkParserOfConstantUnsafe._closed_4" = { s("Parser") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.registerBuiltinDynamicParserAttribute._auto_1", module = "Lean.Parser.Extension")] pub c_l_lean_parser_registerbuiltindynamicparserattribute_auto_1 "Lean.Parser.registerBuiltinDynamicParserAttribute._auto_1" = {
        c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_18()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.registerBuiltinParserAttribute._auto_1", module = "Lean.Parser.Extension")] pub c_l_lean_parser_registerbuiltinparserattribute_auto_1 "Lean.Parser.registerBuiltinParserAttribute._auto_1" = {
        c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_18()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_0 "Lean.Parser.registerBuiltinParserAttribute._auto_1._closed_0" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_18 "Lean.Parser.registerBuiltinParserAttribute._auto_1._closed_18" = {
        let v1480_x_1 = s("decl_name%");
        let v1481_x_1 = f_l_lean_mkatom(v1480_x_1.clone());
        let v1481_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1466_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1481_x_2.clone()).push(v1481_x_1.clone()));
        let v1478_x_1 = s("declName");
        let v1478_x_2 = s("Term");
        let v1478_x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let v1478_x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        let v1466_x_2 = f_l_lean_name_mkstr4(v1478_x_4.clone(), v1478_x_3.clone(), v1478_x_2.clone(), v1478_x_1.clone());
        let v1466_x_3 = boxed(2);
        let v1467_x_1 = ctor(1, [v1466_x_3.clone(), v1466_x_2.clone(), v1466_x_1.clone()], 0).finish();
        let v1474_x_1 = c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_0();
        let v1475_x_1 = f_l_lean_mkatom(v1474_x_1.clone());
        let v1475_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1467_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1475_x_2.clone()).push(v1475_x_1.clone()));
        let v1468_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1467_x_2.clone()).push(v1467_x_1.clone()));
        let v1465_x_1 = c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_0();
        let v1465_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_0();
        let v1465_x_3 = c_l_lean_parser_mkparserofconstantunsafe_closed_4();
        let v1465_x_4 = c_l_lean_parser_mkparserofconstantunsafe_closed_3();
        let v1468_x_2 = f_l_lean_name_mkstr4(v1465_x_4.clone(), v1465_x_3.clone(), v1465_x_2.clone(), v1465_x_1.clone());
        let v1468_x_3 = boxed(2);
        let v1469_x_1 = ctor(1, [v1468_x_3.clone(), v1468_x_2.clone(), v1468_x_1.clone()], 0).finish();
        let v1469_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1470_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1469_x_2.clone()).push(v1469_x_1.clone()));
        let v1470_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_7();
        let v1470_x_3 = boxed(2);
        let v1471_x_1 = ctor(1, [v1470_x_3.clone(), v1470_x_2.clone(), v1470_x_1.clone()], 0).finish();
        let v1471_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let v1472_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1471_x_2.clone()).push(v1471_x_1.clone()));
        let v1472_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_5();
        let v1472_x_3 = boxed(2);
        let v1473_x_1 = ctor(1, [v1472_x_3.clone(), v1472_x_2.clone(), v1472_x_1.clone()], 0).finish();
        let v1473_x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_3();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1473_x_2.clone()).push(v1473_x_1.clone()));
        let x_2 = c_l_lean_parser_mkinputcontext_auto_1_closed_2();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.registerParserCategory._auto_1", module = "Lean.Parser.Extension")] pub c_l_lean_parser_registerparsercategory_auto_1 "Lean.Parser.registerParserCategory._auto_1" = { c_l_lean_parser_registerbuiltinparserattribute_auto_1_closed_18() } }
}
