//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Parser/Extension.lean
crate::builtin_options! {
    namespace "Lean.Parser";
    #[lean_obj::lean_export("_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.4243742150._hygCtx._hyg.4", io, boxed)] init_fn_internal_parse_quot_with_current_stage = "internal.parseQuotWithCurrentStage": Bool = false,
        "(Lean bootstrapping) use parsers from the current stage inside quotations";
}

// src/Lean/DocString/Extension.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.1462683259._hygCtx._hyg.4", io, boxed)] init_fn_doc_verso = "doc.verso": Bool = false,
        "whether to use Verso syntax in docstrings";
    #[lean_obj::lean_export("_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.2096677768._hygCtx._hyg.4", io, boxed)] init_fn_doc_verso_module = "doc.verso.module": Bool = false,
        "whether to use Verso syntax in module docstrings (falls back to `doc.verso` if not set)";
}

/// A reference to the empty `NameMap` (a tree map's leaf, `box(1)`).
fn empty_name_map_ref() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(1))
            .as_obj()
            .clone(),
    )
}

/// `private builtin_initialize builtinDocStrings : IO.Ref (NameMap String) ← IO.mkRef {}`
/// (src/Lean/DocString/Extension.lean:126): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.1174734686._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_doc_strings()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_name_map_ref()
}

/// `private builtin_initialize builtinVersoDocStrings : IO.Ref (NameMap VersoDocString) ← IO.mkRef
/// {}` (src/Lean/DocString/Extension.lean:138): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Extension.0.Lean.initFn._@.Lean.DocString.Extension.797151674._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_verso_doc_strings()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_name_map_ref()
}

// `Lean.Parser.Extension`'s references (src/Lean/Parser/Extension.lean): their `initFn`s, each a
// reference to its type's `{}`.

fn mk_ref(v: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(v)
        .as_obj()
        .clone())
}

/// `builtin_initialize builtinTokenTable : IO.Ref TokenTable ← IO.mkRef {}` (line 20): the empty
/// trie.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.3332318574._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_token_table()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(crate::data::data::trie::empty().into_obj())
}

/// The empty persistent hash map (an entries node of nulls).
fn empty_persistent_hash_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(slean_rt::containers::phash_map::raw::mk_empty_entries())
}

/// `builtin_initialize builtinSyntaxNodeKindSetRef : IO.Ref SyntaxNodeKindSet ← IO.mkRef {}` (line
/// 23).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.848551512._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_syntax_node_kind_set_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize builtinParserCategoriesRef : IO.Ref ParserCategories ← IO.mkRef {}` (line 40).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.3941088830._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_parser_categories_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize parserAliasesRef : IO.Ref (NameMap ParserAliasValue) ← IO.mkRef {}` (line
/// 223): the empty map (a tree map's leaf, `box(1)`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.1840072248._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parser_aliases_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAlias2kindRef : IO.Ref (NameMap SyntaxNodeKind) ← IO.mkRef {}` (line
/// 224).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.1409780179._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parser_alias2kind_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAliases2infoRef : IO.Ref (NameMap ParserAliasInfo) ← IO.mkRef {}`
/// (line 225).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.1856488369._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parser_aliases2info_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAttributeHooks : IO.Ref (List ParserAttributeHook) ← IO.mkRef {}`
/// (line 313): the empty list.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.917526378._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parser_attribute_hooks()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

lean_obj::import! {
    pap fn category_parser_fn_impl_closure() -> lean_obj::closure::Closure =
        "l_Lean_Parser_categoryParserFnImpl" / 3;
}

/// `builtin_initialize categoryParserFnRef.set categoryParserFnImpl` (line 436).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Extension.0.Lean.Parser.initFn._@.Lean.Parser.Extension.767730617._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_set_category_parser_fn() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
        crate::lean_globals::lean::parser::basic::CATEGORY_PARSER_FN_REF
            .get()
            .clone(),
    )
    .expect("categoryParserFnRef: an IO.Ref");
    r.set(category_parser_fn_impl_closure().into_obj());
    Ok(())
}

// src/Lean/Parser/Basic.lean:1767-1769, ported by elaborator core.

/// `categoryParserFnRef`'s initial function, `fun (_ : Name) => whitespace` (the initFn's
/// `_lam_0`): the category name is ignored and `whitespace` runs on the context and state.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Basic.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Basic.367397207._hygCtx._hyg.2",
    boxed
)]
pub fn category_parser_fn_default(
    _cat: &lean_obj::Obj,
    c: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    crate::parser::safe::basic::whitespace(
        lean_types::lean::parser::types::ParserContext::cast_ref(&c),
        lean_types::lean::parser::types::ParserState::from_obj(s),
    )
    .into_obj()
}

lean_obj::import! {
    pap fn category_parser_fn_default_pap() -> lean_obj::closure::Closure = "l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed" / 3;
    pap fn category_parser_fn_ext_mk_initial(r: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize categoryParserFnRef : IO.Ref CategoryParserFn ← IO.mkRef fun (_ : Name)
/// => whitespace`: its `initFn`, a new reference to the initial function's closure.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Basic.0.Lean.Parser.initFn._@.Lean.Parser.Basic.367397207._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_category_parser_fn_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(
        category_parser_fn_default_pap().into_obj(),
    )
    .as_obj()
    .clone())
}

/// `categoryParserFnExtension`'s initial state, `categoryParserFnRef.get` (the initFn's `_lam_0`,
/// an `IO` action over the borrowed reference).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Basic.0.Lean.Parser.initFn._lam_0._@.Lean.Parser.Basic.281847278._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn category_parser_fn_ext_initial(r: &lean_obj::Obj) -> lean_obj::Obj {
    let v = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(r.clone())
        .expect("an IO.Ref")
        .get();
    lean_obj::closure::est_out(Ok(v))
}

/// `builtin_initialize categoryParserFnExtension : EnvExtension CategoryParserFn ←
/// registerEnvExtension $ categoryParserFnRef.get` (`asyncMode := .mainOnly`, `name :=
/// decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Basic.0.Lean.Parser.initFn._@.Lean.Parser.Basic.281847278._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_category_parser_fn_extension() -> Result<
    lean_types::lean::environment::EnvExtension<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let r = crate::lean_globals::lean::parser::basic::CATEGORY_PARSER_FN_REF
        .get()
        .clone();
    crate::env::environment::register_env_extension(
        lean_obj::Shared::new(category_parser_fn_ext_mk_initial(r).into_obj()).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        AsyncMode::main_only(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Parser",
            "categoryParserFnExtension",
        ]))
        .into_inner(),
        false,
        false,
    )
}
