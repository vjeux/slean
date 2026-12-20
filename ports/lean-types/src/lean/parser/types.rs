//! Lean module `Lean.Parser.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Parser.CacheableParserContext")]
#[derive(LeanBEq)]
pub struct CacheableParserContext {
    prec: lean_obj::Nat,
    quot_depth: lean_obj::Nat,
    suppress_inside_quot: bool,
    #[lean("savedPos?")]
    saved_pos_q: crate::Option<crate::init::prelude::PosRaw>,
    #[lean("forbiddenTk?")]
    forbidden_tk_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Parser.Error")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <Error as ErrorApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::LString::new(""), <crate::List<lean_obj::LString> as crate::ListApi<_>>::nil()))]
pub struct Error {
    unexpected_tk: crate::init::prelude::Syntax,
    unexpected: lean_obj::LString,
    expected: crate::List<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Parser.FirstTokens")]
#[derive(LeanInhabited)]
#[lean(default = <FirstTokens as FirstTokensApi>::epsilon())]
pub enum FirstTokens {
    Epsilon,
    Unknown,
    Tokens(crate::List<lean_obj::LString>),
    OptTokens(crate::List<lean_obj::LString>),
}

#[lean_obj::lean_struct("Lean.Parser.InputContext", ctor = "Lean.Parser.InputContext.mk'")]
pub struct InputContext {
    input_string: lean_obj::LString,
    file_name: lean_obj::LString,
    file_map: crate::lean::data::position::FileMap,
    end_pos: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_struct("Lean.Parser.Parser")]
pub struct Parser {
    info: ParserInfo,
    r#fn: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Parser.ParserCache")]
pub struct ParserCache {
    token_cache: TokenCacheEntry,
    parser_cache: crate::lean_std::data::hash_map::basic::HashMap<ParserCacheKey, ParserCacheEntry>,
}

#[lean_obj::lean_struct("Lean.Parser.ParserCacheEntry")]
pub struct ParserCacheEntry {
    stx: crate::init::prelude::Syntax,
    lhs_prec: lean_obj::Nat,
    new_pos: crate::init::prelude::PosRaw,
    error_msg: crate::Option<Error>,
}

#[lean_obj::lean_struct("Lean.Parser.ParserCacheKey")]
pub struct ParserCacheKey {
    to_cacheable_parser_context: CacheableParserContext,
    parser_name: crate::init::prelude::Name,
    pos: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_struct(
    "Lean.Parser.ParserContext",
    ctor = "_private.Lean.Parser.Types.0.Lean.Parser.ParserContext.mk",
    trivial
)]
pub struct ParserContext {
    to_parser_context_core: ParserContextCore,
}

#[lean_obj::lean_struct("Lean.Parser.ParserContextCore")]
pub struct ParserContextCore {
    to_input_context: InputContext,
    to_parser_module_context: ParserModuleContext,
    to_cacheable_parser_context: CacheableParserContext,
    tokens: crate::lean::data::trie::Trie<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Parser.ParserInfo")]
pub struct ParserInfo {
    collect_tokens: lean_obj::Obj,
    collect_kinds: lean_obj::Obj,
    first_tokens: FirstTokens,
}

#[lean_obj::lean_struct("Lean.Parser.ParserModuleContext")]
pub struct ParserModuleContext {
    env: crate::lean::environment::LeanEnvironment,
    options: crate::lean::data::options::Options,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
}

#[lean_obj::lean_struct("Lean.Parser.ParserState")]
pub struct ParserState {
    stx_stack: SyntaxStack,
    lhs_prec: lean_obj::Nat,
    pos: crate::init::prelude::PosRaw,
    cache: ParserCache,
    error_msg: crate::Option<Error>,
    recovered_errors: lean_obj::LArray<
        crate::Prod<crate::init::prelude::PosRaw, crate::Prod<SyntaxStack, Error>>,
    >,
}

#[lean_obj::lean_struct(
    "Lean.Parser.SyntaxStack",
    ctor = "_private.Lean.Parser.Types.0.Lean.Parser.SyntaxStack.mk"
)]
pub struct SyntaxStack {
    raw: lean_obj::LArray<crate::init::prelude::Syntax>,
    drop: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Parser.TokenCacheEntry")]
pub struct TokenCacheEntry {
    start_pos: crate::init::prelude::PosRaw,
    stop_pos: crate::init::prelude::PosRaw,
    token: crate::init::prelude::Syntax,
}

/// `Hash`/`Eq` of [`ParserCacheKey`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::ParserCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Parser_instHashableParserCacheKey___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Parser_instBEqParserCacheKey_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CacheableParserContext;
    pub struct Error;
    pub struct FirstTokens;
    pub struct InputContext;
    pub struct Parser;
    pub struct ParserCache;
    pub struct ParserCacheEntry;
    pub struct ParserCacheKey;
    pub struct ParserContext;
    pub struct ParserContextCore;
    pub struct ParserInfo;
    pub struct ParserModuleContext;
    pub struct ParserState;
    pub struct SyntaxStack;
    pub struct TokenCacheEntry;
}
