//! Port of part of Lean v4.36.0's `src/Lean/DocString/Extension.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: recognizing Verso doc comments and the nesting rules of
//! Verso module-doc snippets.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi, Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::doc_string::extension::{
    Snippet, SnippetApi, VersoModuleDocs, VersoModuleDocsApi,
};
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt;

use crate::core::rt::names::name;

/// `isVersoDocComment stx`: the comment's body is a Verso body.
pub fn is_verso_doc_comment(stx: &Syntax) -> bool {
    let body = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
    slean_init::core_data::init::prelude::syntax_is_of_kind(
        body,
        &name(&["Lean", "Parser", "Command", "versoCommentBody"]),
    )
}

/// `Snippet.canNestIn level snippet`: its first section is at most one level deeper.
pub fn snippet_can_nest_in(level: &Nat, snippet: &Snippet) -> bool {
    match snippet.sections().iter().next() {
        Some(s) => *s.fst() <= level.add(&Nat::small(1)),
        None => true,
    }
}

/// `Snippet.terminalNesting snippet`: the level of its last section.
pub fn snippet_terminal_nesting(snippet: &Snippet) -> Option<Nat> {
    let secs = snippet.sections();
    let n = secs.len();
    if n == 0 {
        None
    } else {
        secs.iter().nth(n - 1).map(|s| s.fst().clone())
    }
}

/// `VersoModuleDocs.terminalNesting docs`: the last snippet's terminal nesting that exists.
pub fn terminal_nesting(docs: &VersoModuleDocs) -> Option<Nat> {
    let snippets = docs.snippets();
    (0..PersistentArrayExt::size(snippets))
        .rev()
        .find_map(|i| snippets.get(i).and_then(snippet_terminal_nesting))
}

/// `VersoModuleDocs.canAdd docs snippet`.
pub fn can_add(docs: &VersoModuleDocs, snippet: &Snippet) -> bool {
    match terminal_nesting(docs) {
        Some(level) => snippet_can_nest_in(&level, snippet),
        None => true,
    }
}

/// Port entries of `Lean.DocString.Extension`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    fn opt(o: Option<Nat>) -> lean_types::Option<Nat> {
        match o {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        }
    }

    /// `isVersoDocComment`.
    pub fn is_verso_doc_comment(stx: &TSyntax) -> bool {
        super::is_verso_doc_comment(stx.raw())
    }
    /// `VersoModuleDocs.Snippet.canNestIn`.
    pub fn snippet_can_nest_in(level: &Nat, snippet: &Snippet) -> bool {
        super::snippet_can_nest_in(level, snippet)
    }
    /// `VersoModuleDocs.Snippet.terminalNesting`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.Snippet.terminalNesting", boxed)]
    pub fn snippet_terminal_nesting(snippet: &Snippet) -> lean_types::Option<Nat> {
        opt(super::snippet_terminal_nesting(snippet))
    }
    /// `VersoModuleDocs.terminalNesting`.
    pub fn terminal_nesting(docs: &VersoModuleDocs) -> lean_types::Option<Nat> {
        opt(super::terminal_nesting(docs))
    }
    /// `VersoModuleDocs.isEmpty`.
    pub fn is_empty(docs: &VersoModuleDocs) -> bool {
        PersistentArrayExt::size(docs.snippets()) == 0
    }
    /// `VersoModuleDocs.add`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.add")]
    pub fn add(docs: VersoModuleDocs, snippet: Snippet) -> Except<LString, VersoModuleDocs> {
        if !super::can_add(&docs, &snippet) {
            return Except::error(LString::new("Can't nest this snippet here"));
        }
        Except::ok(VersoModuleDocs::mk(docs.snippets().clone().push(snippet)))
    }
}

// ---------------------------------------------------------------------------------------------
// The rest of Lean.DocString.Extension (docstring track): builtin docstrings, the internal lookup,
// module docs and the assembly of Verso module docs.

/// The docstring parts of `Lean.DocString.Extension` the docstring track ports.
pub mod rest {
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::init::core::{Sum, SumApi};
    use lean_types::init::prelude::{Except, ExceptApi, Name, NameApi};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::doc_string::extension::{ElabBlock, ElabInline};
    use lean_types::lean::doc_string::extension::{
        Snippet, SnippetApi, VersoDocString, VersoDocStringApi, VersoModuleDocs, VersoModuleDocsApi,
    };
    use lean_types::lean::doc_string::types::{Block, Part, PartApi};
    use lean_types::lean::environment::LeanEnvironment;
    use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};
    use slean_rt::containers::persistent_array::PersistentArrayExt;

    type Blk = Block<ElabInline, ElabBlock>;
    type Prt = Part<ElabInline, ElabBlock, Obj>;

    fn name_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    }

    /// A builtin `IO.Ref` global.
    fn io_ref(r: &Obj) -> lean_obj::monad::LeanRef<Obj> {
        lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("a builtin IO.Ref")
    }

    /// `m.find? k` on a `NameMap`.
    fn name_map_find<'a>(map: &'a Obj, k: &Name) -> Option<&'a Obj> {
        slean_rt::containers::tree_map::raw::get_entry(&name_cmp, map, k.as_obj()).map(|(_, v)| v)
    }

    /// `addBuiltinDocString declName docString`.
    #[lean_obj::lean_export("Lean.addBuiltinDocString", io, boxed)]
    pub fn add_builtin_doc_string(decl_name: Name, doc_string: LString) -> Result<(), IoError> {
        let doc_string =
            slean_init::core_data::init::data::string::extra::string_remove_leading_spaces(
                doc_string,
            );
        io_ref(crate::lean_globals::lean::doc_string::extension::BUILTIN_DOC_STRINGS.get()).modify(
            |m| {
                slean_rt::containers::tree_map::raw::insert(
                    &name_cmp,
                    m,
                    decl_name.into_obj(),
                    doc_string.into_obj(),
                )
            },
        );
        Ok(())
    }

    /// `removeBuiltinDocString declName`.
    pub fn remove_builtin_doc_string(decl_name: &Name) -> Result<(), IoError> {
        io_ref(crate::lean_globals::lean::doc_string::extension::BUILTIN_DOC_STRINGS.get()).modify(
            |m| slean_rt::containers::tree_map::raw::erase(&name_cmp, m, decl_name.as_obj()),
        );
        Ok(())
    }

    /// `MapDeclarationExtension.find? (level := .server) env declName` with `inh` the default.
    pub(super) fn map_decl_find<T: Value>(
        inh: Obj,
        ext: &lean_types::lean::env_extension::MapDeclarationExtension<T>,
        env: &LeanEnvironment,
        decl_name: &Name,
    ) -> LOption<T> {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        let pext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            ext.as_obj(),
        );
        let async_mode = pext.to_env_extension().async_mode().clone();
        ::lean_obj::retype(crate::env::env_extension::map_find(
            lean_types::init::prelude::Inhabited::<T>::from_obj(inh),
            ext,
            env.clone(),
            decl_name.clone(),
            &async_mode,
            lean_types::lean::environment::OLeanLevel::from_repr(1),
        ))
    }

    /// `findInternalDocString? env declName includeBuiltin`: the declaration's own Markdown or
    /// Verso docstring (through `inherit_doc`), else a builtin one.
    #[lean_obj::lean_export("Lean.findInternalDocString?", io, boxed)]
    pub fn find_internal_doc_string_q(
        env: LeanEnvironment,
        decl_name: Name,
        include_builtin: bool,
    ) -> Result<LOption<Sum<LString, VersoDocString>>, IoError> {
        let mut decl_name = decl_name;
        loop {
            let target = map_decl_find(
                Name::anonymous().into_obj(),
                crate::lean_globals::lean::doc_string::extension::INHERIT_DOC_STRING_EXT.get(),
                &env,
                &decl_name,
            );
            match target.get() {
                Some(t) => decl_name = t.clone(),
                None => break,
            }
        }
        if let Some(md) = map_decl_find(
            LString::new("").into_obj(),
            crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT.get(),
            &env,
            &decl_name,
        )
        .get()
        {
            return Ok(LOption::some(Sum::inl(md.clone())));
        }
        let empty_verso = VersoDocString::mk(LArray::new(), LArray::new()).into_obj();
        if let Some(v) = map_decl_find(
            empty_verso,
            crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT.get(),
            &env,
            &decl_name,
        )
        .get()
        {
            return Ok(LOption::some(Sum::inr(v.clone())));
        }
        if include_builtin {
            let docs =
                io_ref(crate::lean_globals::lean::doc_string::extension::BUILTIN_DOC_STRINGS.get())
                    .get();
            if let Some(d) = name_map_find(&docs, &decl_name) {
                return Ok(LOption::some(Sum::inl(LString::cast_ref(d).clone())));
            }
            let verso = io_ref(
                crate::lean_globals::lean::doc_string::extension::BUILTIN_VERSO_DOC_STRINGS.get(),
            )
            .get();
            if let Some(d) = name_map_find(&verso, &decl_name) {
                return Ok(LOption::some(Sum::inr(VersoDocString::cast_ref(d).clone())));
            }
        }
        Ok(LOption::none())
    }

    /// `VersoModuleDocs.Snippet.addBlock snippet block`: the block appended to the last section's
    /// content, or to the text when there is no section.
    pub fn snippet_add_block(snippet: Snippet, block: Blk) -> Snippet {
        let n = snippet.sections().len();
        if n == 0 {
            return snippet.update_text(|text| text.push(block));
        }
        let mut sections: Vec<_> = snippet.sections().iter().cloned().collect();
        let last = sections.pop().unwrap();
        let (level, rest) = (last.fst().clone(), last.snd().clone());
        let (range, part) = (rest.fst().clone(), rest.snd().clone());
        let content = part.content().clone().push(block);
        sections.push(Prod::new(
            level,
            Prod::new(range, part.with_content(content)),
        ));
        snippet.with_sections(LArray::from_vec(sections))
    }

    /// `VersoModuleDocs.Snippet.addPart snippet level range part`.
    pub fn snippet_add_part(
        snippet: Snippet,
        level: Nat,
        range: lean_types::lean::data::declaration_range::DeclarationRange,
        part: Prt,
    ) -> Snippet {
        snippet.update_sections(|sections| sections.push(Prod::new(level, Prod::new(range, part))))
    }

    /// The module docs' extension (`moduleDocExt`) as its type.
    fn module_doc_ext() -> lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> {
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            crate::lean_globals::lean::doc_string::extension::MODULE_DOC_EXT.get(),
        )
        .clone()
    }

    /// The Verso module docs' extension (`versoModuleDocExt`) as its type.
    fn verso_module_doc_ext() -> lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>
    {
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            crate::lean_globals::lean::doc_string::extension::VERSO_MODULE_DOC_EXT.get(),
        )
        .clone()
    }

    fn async_mode_of(
        ext: &lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    ) -> lean_types::lean::environment::AsyncMode {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        ext.to_env_extension().async_mode().clone()
    }

    fn empty_pa() -> Obj {
        <lean_types::lean::data::persistent_array::PersistentArray<Obj> as PersistentArrayExt<
            Obj,
        >>::empty()
        .into_obj()
    }

    /// `addMainModuleDoc env doc`.
    pub fn add_main_module_doc(
        env: LeanEnvironment,
        doc: lean_types::lean::doc_string::extension::ModuleDoc,
    ) -> LeanEnvironment {
        let ext = module_doc_ext();
        let am = async_mode_of(&ext);
        crate::env::environment::add_entry(ext, env, doc.into_obj(), &am, Name::anonymous())
    }

    /// `getMainModuleDoc env`.
    #[lean_obj::lean_export("Lean.getMainModuleDoc")]
    pub fn get_main_module_doc(
        env: LeanEnvironment,
    ) -> lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::doc_string::extension::ModuleDoc,
    > {
        let ext = module_doc_ext();
        let am = async_mode_of(&ext);
        ::lean_obj::retype(crate::env::env_extension::simple_get_state(
            lean_types::init::prelude::Inhabited::from_obj(empty_pa()),
            ext.as_obj(),
            env,
            &am,
            Name::anonymous(),
        ))
    }

    /// `getModuleDoc? env moduleName`.
    #[lean_obj::lean_export("Lean.getModuleDoc?", boxed)]
    pub fn get_module_doc_q(
        env: &LeanEnvironment,
        module_name: &Name,
    ) -> LOption<LArray<lean_types::lean::doc_string::extension::ModuleDoc>> {
        let Some(idx) = crate::env::environment::get_module_idx_q(env, module_name)
            .get()
            .cloned()
        else {
            return LOption::none();
        };
        let inh = Prod::<Obj, Obj>::new(
            {
                use lean_types::ListApi;
                lean_types::List::<Obj>::nil()
            }
            .into_obj(),
            empty_pa(),
        )
        .into_obj();
        let entries: LArray<Obj> = crate::env::environment::get_module_entries(
            lean_types::init::prelude::Inhabited::from_obj(inh),
            &module_doc_ext(),
            env,
            &idx,
            lean_types::lean::environment::OLeanLevel::from_repr(1),
        );
        LOption::some(LArray::from_vec(
            entries.iter().map(|o| Value::from_obj(o.clone())).collect(),
        ))
    }

    /// `VersoModuleDocs.add! docs snippet`: the snippet added; a panic (with `default`) when it
    /// cannot nest at the docs' terminal level.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.add!")]
    pub fn add_bang(docs: VersoModuleDocs, snippet: Snippet) -> VersoModuleDocs {
        use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
        let ok = match super::entries::terminal_nesting(&docs).get() {
            Some(level) => super::entries::snippet_can_nest_in(level, &snippet),
            None => true,
        };
        if !ok {
            return lean_types::externs::init::prelude::panic_core(
                &Inhabited::mk(crate::lean_globals::lean::doc_string::extension::INST_INHABITED_VERSO_MODULE_DOCS_DEFAULT.get().clone()),
                slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.DocString.Extension"),
                    &LString::new("Lean.VersoModuleDocs.add!"),
                    Nat::small(346),
                    Nat::small(4),
                    &LString::new("Can't nest this snippet here"),
                ),
            );
        }
        VersoModuleDocs::mk(docs.snippets().clone().push(snippet))
    }

    /// `getMainVersoModuleDocs env`.
    #[lean_obj::lean_export("Lean.getMainVersoModuleDocs")]
    pub fn get_main_verso_module_docs(env: LeanEnvironment) -> VersoModuleDocs {
        let ext = verso_module_doc_ext();
        let am = async_mode_of(&ext);
        ::lean_obj::retype(crate::env::env_extension::simple_get_state(
            ::lean_obj::retype(
                crate::lean_globals::lean::doc_string::extension::INST_INHABITED_VERSO_MODULE_DOCS
                    .get()
                    .clone(),
            ),
            ext.as_obj(),
            env,
            &am,
            Name::anonymous(),
        ))
    }

    /// `getVersoModuleDoc? env moduleName`.
    pub fn get_verso_module_doc_q(
        env: &LeanEnvironment,
        module_name: &Name,
    ) -> LOption<LArray<Snippet>> {
        let Some(idx) = crate::env::environment::get_module_idx_q(env, module_name)
            .get()
            .cloned()
        else {
            return LOption::none();
        };
        let inh = Prod::<Obj, Obj>::new(
            {
                use lean_types::ListApi;
                lean_types::List::<Obj>::nil()
            }
            .into_obj(),
            crate::lean_globals::lean::doc_string::extension::INST_INHABITED_VERSO_MODULE_DOCS_DEFAULT
                .get()
                .clone()
                .into_obj(),
        )
        .into_obj();
        let entries: LArray<Obj> = crate::env::environment::get_module_entries(
            lean_types::init::prelude::Inhabited::from_obj(inh),
            &verso_module_doc_ext(),
            env,
            &idx,
            lean_types::lean::environment::OLeanLevel::from_repr(1),
        );
        LOption::some(LArray::from_vec(
            entries.iter().map(|o| Value::from_obj(o.clone())).collect(),
        ))
    }

    /// `addVersoModuleDocSnippet env snippet`: the snippet added when it nests after the docs so
    /// far.
    pub fn add_verso_module_doc_snippet(
        env: LeanEnvironment,
        snippet: Snippet,
    ) -> Except<LString, LeanEnvironment> {
        let docs = get_main_verso_module_docs(env.clone());
        if super::can_add(&docs, &snippet) {
            let ext = verso_module_doc_ext();
            let am = async_mode_of(&ext);
            Except::ok(crate::env::environment::add_entry(
                ext,
                env,
                snippet.into_obj(),
                &am,
                Name::anonymous(),
            ))
        } else {
            let n = super::terminal_nesting(&docs)
                .map(|n| format!("(expected at most {n})"))
                .unwrap_or_default();
            Except::error(LString::new(&format!("Can't add - incorrect nesting {n})")))
        }
    }
}

fn is_verso_comment_body(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    let mut parts = Vec::new();
    let mut n = n;
    while !matches!(n.view(), NameView::Anonymous) {
        let next = match n.view() {
            NameView::Str { pre, str } => {
                parts.push(str.as_str());
                pre
            }
            _ => return false,
        };
        n = next;
    }
    parts == ["versoCommentBody", "Command", "Parser", "Lean"]
}

/// A doc comment's text (`Lean.getDocStringText`, Lean/DocString/Extension.lean): `stx[1]` an atom
/// (`.atom _ val`), or `versoCommentBody` whose `stx[1][0]` is one, gives `val` without its trailing
/// `"-/"` (`val.extract 0 (val.rawEndPos.unoffsetBy ⟨2⟩)`); anything else is no doc string text.
pub fn extract_doc_string_text(raw: &Syntax) -> Option<LString> {
    use lean_types::init::prelude::SyntaxView;
    let without_end = |val: &LString| {
        let s = val.as_str();
        let end = s.len().saturating_sub(2);
        LString::new(s.get(..end).unwrap_or(s))
    };
    let body = slean_init::core_data::init::prelude::syntax_get_arg(raw, &Nat::from_u64(1));
    match body.view() {
        SyntaxView::Atom { val, .. } => Some(without_end(val)),
        SyntaxView::Node { kind, args, .. } if is_verso_comment_body(kind) => {
            match args.get(0).map(|a| a.view()) {
                Some(SyntaxView::Atom { val, .. }) => Some(without_end(val)),
                _ => None,
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The monad-generic docstring writers of Lean.DocString.Extension, over the caller's instances.

/// `throwIfHasDocString`, `addDocStringCore`, `removeDocStringCore`, `addDocStringCore'` and
/// `addInheritedDocString` (src/Lean/DocString/Extension.lean), each an action of the caller's
/// monad built from its `Monad`, `MonadError` and `MonadEnv` instances (and `MonadLiftT IO` for
/// the docstring lookup of `addInheritedDocString`): every `← getEnv` and `modifyEnv` is one of
/// the instance's, in the original's order.
pub mod writers {

    // The Lean globals and declarations these writers use that slean-parser's dependencies do
    // not port (slean-env ports them), each named once (spec 016).

    // The captures every continuation starts with.
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_extension/derived.rs"]
pub mod derived;
