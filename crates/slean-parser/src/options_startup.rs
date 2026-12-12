//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Parser/Extension.lean
slean_data::builtin_options! {
    namespace "Lean.Parser";
    init_fn_internal_parse_quot_with_current_stage = "internal.parseQuotWithCurrentStage": Bool = false,
        "(Lean bootstrapping) use parsers from the current stage inside quotations";
}

// src/Lean/DocString/Extension.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_doc_verso = "doc.verso": Bool = false,
        "whether to use Verso syntax in docstrings";
    init_fn_doc_verso_module = "doc.verso.module": Bool = false,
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
pub fn init_fn_builtin_doc_strings()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_name_map_ref()
}

/// `private builtin_initialize builtinVersoDocStrings : IO.Ref (NameMap VersoDocString) ← IO.mkRef
/// {}` (src/Lean/DocString/Extension.lean:138): its `initFn`.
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
pub fn init_fn_builtin_token_table()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    mk_ref(slean_data::data::trie::empty().into_obj())
}

/// The empty persistent hash map (an entries node of nulls).
fn empty_persistent_hash_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_containers::phash_map::raw::mk_empty_entries())
}

/// `builtin_initialize builtinSyntaxNodeKindSetRef : IO.Ref SyntaxNodeKindSet ← IO.mkRef {}` (line
/// 23).
pub fn init_fn_builtin_syntax_node_kind_set_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize builtinParserCategoriesRef : IO.Ref ParserCategories ← IO.mkRef {}` (line 40).
pub fn init_fn_builtin_parser_categories_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize parserAliasesRef : IO.Ref (NameMap ParserAliasValue) ← IO.mkRef {}` (line
/// 223): the empty map (a tree map's leaf, `box(1)`).
pub fn init_fn_parser_aliases_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAlias2kindRef : IO.Ref (NameMap SyntaxNodeKind) ← IO.mkRef {}` (line
/// 224).
pub fn init_fn_parser_alias2kind_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAliases2infoRef : IO.Ref (NameMap ParserAliasInfo) ← IO.mkRef {}`
/// (line 225).
pub fn init_fn_parser_aliases2info_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `builtin_initialize parserAttributeHooks : IO.Ref (List ParserAttributeHook) ← IO.mkRef {}`
/// (line 313): the empty list.
pub fn init_fn_parser_attribute_hooks()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

lean_obj::import! {
    pap fn category_parser_fn_impl_closure() -> lean_obj::closure::Closure =
        "l_Lean_Parser_categoryParserFnImpl" / 3;
}

/// `builtin_initialize categoryParserFnRef.set categoryParserFnImpl` (line 436).
pub fn init_fn_set_category_parser_fn() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
        lean_calls::lean::parser::basic::CATEGORY_PARSER_FN_REF
            .get()
            .clone(),
    )
    .expect("categoryParserFnRef: an IO.Ref");
    r.set(category_parser_fn_impl_closure().into_obj());
    Ok(())
}
