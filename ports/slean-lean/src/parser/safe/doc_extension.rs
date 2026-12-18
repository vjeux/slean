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
    #[lean_obj::lean_export("Lean.isVersoDocComment", boxed)]
    pub fn is_verso_doc_comment(stx: &TSyntax) -> bool {
        super::is_verso_doc_comment(stx.raw())
    }
    /// `VersoModuleDocs.Snippet.canNestIn`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.Snippet.canNestIn", boxed)]
    pub fn snippet_can_nest_in(level: &Nat, snippet: &Snippet) -> bool {
        super::snippet_can_nest_in(level, snippet)
    }
    /// `VersoModuleDocs.Snippet.terminalNesting`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.Snippet.terminalNesting", boxed)]
    pub fn snippet_terminal_nesting(snippet: &Snippet) -> lean_types::Option<Nat> {
        opt(super::snippet_terminal_nesting(snippet))
    }
    /// `VersoModuleDocs.terminalNesting`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.terminalNesting", boxed)]
    pub fn terminal_nesting(docs: &VersoModuleDocs) -> lean_types::Option<Nat> {
        opt(super::terminal_nesting(docs))
    }
    /// `VersoModuleDocs.isEmpty`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.isEmpty", boxed)]
    pub fn is_empty(docs: &VersoModuleDocs) -> bool {
        PersistentArrayExt::size(docs.snippets()) == 0
    }
    /// `VersoModuleDocs.canAdd`.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.canAdd", boxed)]
    pub fn can_add(docs: &VersoModuleDocs, snippet: &Snippet) -> bool {
        super::can_add(docs, snippet)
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
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name, NameApi};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::doc_string::extension::{
        DocContext, DocContextApi, DocFrame, DocFrameApi, Snippet, SnippetApi, VersoDocString,
        VersoDocStringApi, VersoModuleDocs, VersoModuleDocsApi,
    };
    use lean_types::lean::doc_string::extension::{ElabBlock, ElabInline};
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
    #[lean_obj::lean_export("Lean.removeBuiltinDocString", io, boxed)]
    pub fn remove_builtin_doc_string(decl_name: &Name) -> Result<(), IoError> {
        io_ref(crate::lean_globals::lean::doc_string::extension::BUILTIN_DOC_STRINGS.get()).modify(
            |m| slean_rt::containers::tree_map::raw::erase(&name_cmp, m, decl_name.as_obj()),
        );
        Ok(())
    }

    /// `getBuiltinVersoDocStrings`.
    #[lean_obj::lean_export("Lean.getBuiltinVersoDocStrings", io, boxed)]
    pub fn get_builtin_verso_doc_strings() -> Result<Obj, IoError> {
        Ok(io_ref(
            crate::lean_globals::lean::doc_string::extension::BUILTIN_VERSO_DOC_STRINGS.get(),
        )
        .get())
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
    #[lean_obj::lean_export("Lean.VersoModuleDocs.Snippet.addBlock")]
    pub fn snippet_add_block(snippet: Snippet, block: Blk) -> Snippet {
        let n = snippet.sections().len();
        if n == 0 {
            let text = snippet.text().clone().push(block);
            return snippet.with_text(text);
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
    #[lean_obj::lean_export("Lean.VersoModuleDocs.Snippet.addPart")]
    pub fn snippet_add_part(
        snippet: Snippet,
        level: Nat,
        range: lean_types::lean::data::declaration_range::DeclarationRange,
        part: Prt,
    ) -> Snippet {
        let sections = snippet
            .sections()
            .clone()
            .push(Prod::new(level, Prod::new(range, part)));
        snippet.with_sections(sections)
    }

    /// `DocContext.level ctx`: the number of open frames.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.level",
        boxed
    )]
    pub fn doc_context_level(ctx: &DocContext) -> Nat {
        Nat::small(ctx.context().len())
    }

    /// `DocContext.close ctx`: the innermost frame closed into a part of its parent.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.close"
    )]
    pub fn doc_context_close(ctx: DocContext) -> Except<LString, DocContext> {
        if ctx.context().is_empty() {
            return Except::error(LString::new("Can't close a section: none are open"));
        }
        let mut frames: Vec<DocFrame> = ctx.context().iter().cloned().collect();
        let last = frames.pop().unwrap();
        let part = Prt::mk(
            last.title().clone(),
            last.title_string().clone(),
            LOption::none(),
            ctx.content().clone(),
            ctx.prior_parts().clone(),
        );
        Except::ok(DocContext::mk(
            last.content().clone(),
            last.prior_parts().clone().push(part),
            LArray::from_vec(frames),
        ))
    }

    /// `DocContext.closeAll ctx`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.closeAll"
    )]
    pub fn doc_context_close_all(ctx: DocContext) -> Except<LString, DocContext> {
        let mut ctx = ctx;
        while !ctx.context().is_empty() {
            match doc_context_close(ctx).view() {
                ExceptView::Ok { a0 } => ctx = a0.clone(),
                ExceptView::Error { a0 } => return Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            }
        }
        Except::ok(ctx)
    }

    /// `DocContext.addPart ctx partLevel part`: frames closed down to the part's level, the part
    /// added there.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.addPart"
    )]
    pub fn doc_context_add_part(
        ctx: DocContext,
        part_level: Nat,
        part: Prt,
    ) -> Except<LString, DocContext> {
        let mut ctx = ctx;
        loop {
            let level = doc_context_level(&ctx);
            if part_level > level {
                let msg = format!("Invalid nesting: expected at most {level} but got {part_level}");
                return Except::error(LString::new(&msg));
            }
            if part_level == level {
                let parts = ctx.prior_parts().clone().push(part);
                return Except::ok(ctx.with_prior_parts(parts));
            }
            match doc_context_close(ctx).view() {
                ExceptView::Ok { a0 } => ctx = a0.clone(),
                ExceptView::Error { a0 } => return Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            }
        }
    }

    /// `DocContext.addBlocks ctx blocks`: blocks before any sub-part.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.addBlocks",
        boxed
    )]
    pub fn doc_context_add_blocks(
        ctx: DocContext,
        blocks: &LArray<Blk>,
    ) -> Except<LString, DocContext> {
        if ctx.prior_parts().is_empty() {
            let mut content: Vec<Blk> = ctx.content().iter().cloned().collect();
            content.extend(blocks.iter().cloned());
            Except::ok(ctx.with_content(LArray::from_vec(content)))
        } else {
            Except::error(LString::new("Can't add content after sub-parts"))
        }
    }

    /// `DocContext.addSnippet ctx snippet`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext.addSnippet",
        boxed
    )]
    pub fn doc_context_add_snippet(
        ctx: DocContext,
        snippet: &Snippet,
    ) -> Except<LString, DocContext> {
        let mut ctx = match doc_context_add_blocks(ctx, snippet.text()).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
            ExceptView::_Phantom(..) => unreachable!(),
        };
        for s in snippet.sections().iter() {
            let (l, p) = (s.fst().clone(), s.snd().snd().clone());
            ctx = match doc_context_add_part(ctx, l, p).view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0 } => return Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            };
        }
        Except::ok(ctx)
    }

    /// `VersoModuleDocs.assemble docs`: the snippets as one Verso docstring.
    #[lean_obj::lean_export("Lean.VersoModuleDocs.assemble", boxed)]
    pub fn assemble(docs: &VersoModuleDocs) -> Except<LString, VersoDocString> {
        let mut ctx = DocContext::mk(LArray::new(), LArray::new(), LArray::new());
        let snippets = docs.snippets();
        for i in 0..PersistentArrayExt::size(snippets) {
            let s = snippets.get(i).expect("in range");
            ctx = match doc_context_add_snippet(ctx, s).view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0 } => return Except::error(a0.clone()),
                ExceptView::_Phantom(..) => unreachable!(),
            };
        }
        let ctx = match doc_context_close_all(ctx).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
            ExceptView::_Phantom(..) => unreachable!(),
        };
        Except::ok(VersoDocString::mk(
            ctx.content().clone(),
            ctx.prior_parts().clone(),
        ))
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
    #[lean_obj::lean_export("Lean.addMainModuleDoc")]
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

    /// `getVersoModuleDocs` (`@getMainVersoModuleDocs`).
    /// `Doc.Inline.custom val content` (`@[inline]`): `.other (.custom (.mk val)) content`, `val`'s
    /// type named by its `TypeName` instance (a `Dynamic` is the name and the value).
    #[lean_obj::lean_export("Lean.Doc.Inline.custom", erased = [0], red_arg(x1, x2, x3))]
    pub fn inline_custom(
        inst: lean_types::init::dynamic::TypeName<Obj>,
        val: Obj,
        content: LArray<lean_types::lean::doc_string::types::Inline<ElabInline>>,
    ) -> lean_types::lean::doc_string::types::Inline<ElabInline> {
        use lean_types::lean::doc_string::extension::ElabInlineApi as _;
        use lean_types::lean::doc_string::types::{Inline, InlineApi as _};
        // A single-field class: the instance is its `typeName`.
        let type_name = Name::from_obj(inst.into_obj());
        let dynamic = Prod::<Name, Obj>::new(type_name, val).into_obj();
        Inline::other(ElabInline::custom(Value::from_obj(dynamic)), content)
    }

    /// `Doc.Inline.deferred index content` (`@[inline]`): `.other (.deferred index) content`.
    #[lean_obj::lean_export("Lean.Doc.Inline.deferred")]
    pub fn inline_deferred(
        index: Nat,
        content: LArray<lean_types::lean::doc_string::types::Inline<ElabInline>>,
    ) -> lean_types::lean::doc_string::types::Inline<ElabInline> {
        use lean_types::lean::doc_string::extension::ElabInlineApi as _;
        use lean_types::lean::doc_string::types::{Inline, InlineApi as _};
        Inline::other(ElabInline::deferred(index), content)
    }

    /// `Doc.Block.custom val content` (`@[inline]`): `.other (.custom (.mk val)) content`.
    #[lean_obj::lean_export("Lean.Doc.Block.custom", erased = [0], red_arg(x1, x2, x3))]
    pub fn block_custom(
        inst: lean_types::init::dynamic::TypeName<Obj>,
        val: Obj,
        content: LArray<Blk>,
    ) -> Blk {
        use lean_types::lean::doc_string::extension::ElabBlockApi as _;
        use lean_types::lean::doc_string::types::BlockApi as _;
        // A single-field class: the instance is its `typeName`.
        let type_name = Name::from_obj(inst.into_obj());
        let dynamic = Prod::<Name, Obj>::new(type_name, val).into_obj();
        Blk::other(ElabBlock::custom(Value::from_obj(dynamic)), content)
    }

    /// `Doc.Block.deferred index content` (`@[inline]`): `.other (.deferred index) content`.
    #[lean_obj::lean_export("Lean.Doc.Block.deferred")]
    pub fn block_deferred(index: Nat, content: LArray<Blk>) -> Blk {
        use lean_types::lean::doc_string::extension::ElabBlockApi as _;
        use lean_types::lean::doc_string::types::BlockApi as _;
        Blk::other(ElabBlock::deferred(index), content)
    }

    #[lean_obj::lean_export("Lean.getVersoModuleDocs")]
    pub fn get_verso_module_docs(env: LeanEnvironment) -> VersoModuleDocs {
        get_main_verso_module_docs(env)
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
                    Nat::small(367),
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
    #[lean_obj::lean_export("Lean.getVersoModuleDoc?", boxed)]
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
    #[lean_obj::lean_export("Lean.addVersoModuleDocSnippet")]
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

/// Whether `n` is `Lean.Parser.Command.commentBody`.
fn is_comment_body(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    let mut parts = Vec::new();
    let mut n = n.clone();
    loop {
        let next = match n.view() {
            NameView::Str { pre, str } => {
                parts.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Anonymous => break,
            _ => return false,
        };
        n = next;
    }
    parts == ["commentBody", "Command", "Parser", "Lean"]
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

/// Version-aware extraction of a doc comment's text (`Lean.getDocStringText`):
/// - `>= v4.36`: `commentBody #[.atom _ text, _]` -> `text`
/// - `<= v4.35`: `.atom _ val` (or `versoCommentBody #[.atom _ val, ..]`) -> `val` with trailing `"-/"` stripped.
pub fn extract_doc_string_text(raw: &Syntax) -> Option<LString> {
    use lean_types::init::prelude::SyntaxView;
    let body = slean_init::core_data::init::prelude::syntax_get_arg(raw, &Nat::from_u64(1));

    match body.view() {
        SyntaxView::Atom { val, .. } => {
            let s = val.as_str();
            let end = s.len().saturating_sub(2);
            Some(LString::new(s.get(..end).unwrap_or(s)))
        }
        SyntaxView::Node { kind, args, .. } if is_verso_comment_body(kind) => {
            if let Some(SyntaxView::Atom { val, .. }) = args.get(0).map(|a| a.view()) {
                let s = val.as_str();
                let end = s.len().saturating_sub(2);
                Some(LString::new(s.get(..end).unwrap_or(s)))
            } else {
                None
            }
        }
        SyntaxView::Node { kind, args, .. }
            if is_comment_body(kind)
                && args.len() == 2
                && matches!(args.get(0).map(|a| a.view()), Some(SyntaxView::Atom { .. })) =>
        {
            if let Some(SyntaxView::Atom { val, .. }) = args.get(0).map(|a| a.view()) {
                Some(val.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `getDocStringText stx` (live from Lean.DocString.Add's compiled code; from build, Dec 10): the
/// text of a Markdown doc comment's body (`commentBody #[.atom _ text, _]`), else
/// `throwErrorAt stx "unexpected doc string{indentD stx}"`.
#[lean_obj::lean_export("Lean.getDocStringText", erased = [0], red_arg(x1, x2, x3))]
pub fn get_doc_string_text(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    stx: TSyntax,
) -> lean_obj::Obj {
    use lean_obj::{Obj, Value};
    let raw = Syntax::from_obj(stx.into_obj());
    if let Some(text) = extract_doc_string_text(&raw) {
        let pure =
            lean_obj::closure::Closure::cast_ref(inst_monad.to_applicative().to_pure().pure());
        return pure.apply2(Obj::boxed(0), text.into_obj());
    }
    let msg = lean_types::lean::message::MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "unexpected doc string",
        )),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            raw.clone(),
        )),
    );
    crate::env::exception::throw_error_at(inst_monad, inst_error, raw, msg)
}

// ---------------------------------------------------------------------------------------------
// The monad-generic docstring writers of Lean.DocString.Extension, over the caller's instances.

/// `throwIfHasDocString`, `addDocStringCore`, `removeDocStringCore`, `addDocStringCore'` and
/// `addInheritedDocString` (src/Lean/DocString/Extension.lean), each an action of the caller's
/// monad built from its `Monad`, `MonadError` and `MonadEnv` instances (and `MonadLiftT IO` for
/// the docstring lookup of `addInheritedDocString`): every `← getEnv` and `modifyEnv` is one of
/// the instance's, in the original's order.
pub mod writers {
    use crate::data::monad::Dict;
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Obj, Value};
    use lean_types::init::core::{Sum, SumView};
    use lean_types::init::prelude::{Inhabited, Monad, MonadLiftT, MonadLiftTApi, Name, NameApi};
    use lean_types::lean::doc_string::extension::VersoDocString;
    use lean_types::lean::env_extension::{MapDeclarationExtension, MapDeclarationExtensionApi};
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi, LeanEnvironment, MonadEnv, MonadEnvApi,
    };
    use lean_types::lean::exception::MonadError;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    use lean_types::{Option as LOption, OptionApi};

    // The Lean globals and declarations these writers use that slean-parser's dependencies do
    // not port (slean-env ports them), each named once (spec 016).

    fn doc_string_ext() -> &'static MapDeclarationExtension<LString> {
        crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT.get()
    }

    fn verso_doc_string_ext() -> &'static MapDeclarationExtension<VersoDocString> {
        crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT.get()
    }

    fn inherit_doc_string_ext() -> &'static MapDeclarationExtension<Name> {
        crate::lean_globals::lean::doc_string::extension::INHERIT_DOC_STRING_EXT.get()
    }

    /// `isPrivateName n`.
    fn is_private(n: &Name) -> bool {
        crate::core::private_name::is_private_name(n)
    }

    /// `(env.getModuleIdxFor? declName).isSome`.
    fn imported(env: &LeanEnvironment, decl: &Name) -> bool {
        crate::env::environment::get_module_idx_for_q(env, decl)
            .get()
            .is_some()
    }

    /// `throwError msg` of the captured `Monad m` and `MonadError m`.
    fn throw(c: &[Obj], msg: MessageData) -> Obj {
        crate::env::exception::throw_error(
            Monad::<Obj>::cast_ref(&c[MONAD]).clone(),
            MonadError::<Obj>::cast_ref(&c[ERR]).clone(),
            msg,
        )
    }

    /// `ext.insert env declName val allowOverwrite`.
    fn insert<T: Value>(
        ext: &MapDeclarationExtension<T>,
        env: Obj,
        decl: &Name,
        val: T,
        allow_overwrite: bool,
    ) -> Obj {
        crate::core::rt::compat::map_ext_insert(
            ext.clone(),
            LeanEnvironment::from_obj(env),
            decl.clone(),
            val,
        )
        .into_obj()
    }

    /// `ext.contains (asyncMode := .local) env declName` (the `Inhabited` default is only the
    /// unread value of the search key's pair).
    fn contains_local<T: Value>(
        ext: &MapDeclarationExtension<T>,
        env: &LeanEnvironment,
        decl: &Name,
    ) -> bool {
        crate::env::env_extension::map_contains(
            Inhabited::from_obj(LString::new("").into_obj()),
            MapDeclarationExtension::<Obj>::cast_ref(ext.as_obj()),
            env.clone(),
            decl.clone(),
        )
    }

    /// `docStringExt.modifyState env (·.erase declName) (asyncMode := .mainOnly)`.
    fn erase_doc_string(env: LeanEnvironment, decl: Obj) -> LeanEnvironment {
        // `(·.erase declName)` on the extension's `NameMap`
        let erase = Closure::from_fn_with(vec![decl], 1, |k, mut args| {
            slean_rt::containers::tree_map::raw::erase(
                &|a: &Obj, b: &Obj| {
                    slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
                },
                args.remove(0),
                &k[0],
            )
        });
        crate::env::environment::persistent_modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                doc_string_ext().to_persistent_env_extension().clone(),
            )),
            env,
            erase.into_obj(),
            &AsyncMode::main_only(),
            Name::anonymous(),
        )
    }

    // The captures every continuation starts with.
    const MONAD: usize = 0;
    const ERR: usize = 1;
    const ENV: usize = 2;
    const DECL: usize = 3;

    fn caps(monad: Monad<Obj>, err: MonadError<Obj>, menv: MonadEnv<Obj>, decl: Name) -> Vec<Obj> {
        vec![
            monad.into_obj(),
            err.into_obj(),
            menv.into_obj(),
            decl.into_obj(),
        ]
    }

    fn decl(c: &[Obj]) -> &Name {
        Name::cast_ref(&c[DECL])
    }

    /// `← getEnv` of the captured `MonadEnv m`.
    fn get_env(c: &[Obj]) -> Obj {
        MonadEnv::<Obj>::cast_ref(&c[ENV]).get_env().clone()
    }

    /// `modifyEnv f` of the captured `MonadEnv m`.
    fn modify_env(c: &[Obj], f: Closure) -> Obj {
        Closure::cast_ref(MonadEnv::<Obj>::cast_ref(&c[ENV]).modify_env()).apply1(f.into_obj())
    }

    fn pure_unit(c: &[Obj]) -> Obj {
        Dict::of(&c[MONAD]).pure(Obj::boxed(0))
    }

    fn text(s: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
    }

    /// `m!"{before}{.ofConstName declName}{after}"`.
    fn msg_const(before: &str, decl: &Name, after: &str) -> MessageData {
        let name = crate::data::vocab::message_format::of_const_name_port(decl.clone(), false);
        MessageData::compose(MessageData::compose(text(before), name), text(after))
    }

    /// `throwIfHasDocString declName`: the error when the declaration has a Markdown or a Verso
    /// docstring on this branch (`asyncMode := .local`).
    #[lean_obj::lean_export("Lean.throwIfHasDocString", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn throw_if_has_doc_string(
        monad: Monad<Obj>,
        err: MonadError<Obj>,
        menv: MonadEnv<Obj>,
        decl_name: Name,
    ) -> Obj {
        let c = caps(monad, err, menv, decl_name);
        let get = get_env(&c);
        Dict::of(&c[MONAD]).bind_with(get, c, |c, env| {
            let env = LeanEnvironment::from_obj(env);
            if contains_local(doc_string_ext(), &env, decl(c))
                || contains_local(verso_doc_string_ext(), &env, decl(c))
            {
                return throw(
                    c,
                    msg_const(
                        "invalid doc string, declaration `",
                        decl(c),
                        "` already has one",
                    ),
                );
            }
            pure_unit(c)
        })
    }

    /// `addDocStringCore declName docString`: the error for an imported declaration, else the
    /// docstring (its leading spaces removed) set, replacing an existing one.
    #[lean_obj::lean_export("Lean.addDocStringCore", erased = [0], boxed, red_arg(x1, x2, x3, x5, x6))]
    pub fn add_doc_string_core(
        monad: Monad<Obj>,
        err: MonadError<Obj>,
        menv: MonadEnv<Obj>,
        _lift: &MonadLiftT<Obj, Obj>,
        decl_name: Name,
        doc_string: LString,
    ) -> Obj {
        let mut c = caps(monad, err, menv, decl_name);
        let get = get_env(&c);
        c.push(doc_string.into_obj());
        Dict::of(&c[MONAD]).bind_with(get, c, |c, env| {
            if imported(LeanEnvironment::cast_ref(&env), decl(c)) {
                return throw(
                    c,
                    msg_const(
                        "invalid doc string, declaration `",
                        decl(c),
                        "` is in an imported module",
                    ),
                );
            }
            let f = Closure::from_fn_with(vec![c[DECL].clone(), c[4].clone()], 1, |k, mut args| {
                let doc =
                    slean_init::core_data::init::data::string::extra::string_remove_leading_spaces(
                        LString::cast_ref(&k[1]).clone(),
                    );
                insert(
                    doc_string_ext(),
                    args.remove(0),
                    Name::cast_ref(&k[0]),
                    doc,
                    true,
                )
            });
            modify_env(c, f)
        })
    }

    /// `removeDocStringCore declName`: the error for an imported declaration, else its docstring
    /// erased from `docStringExt`'s state (`asyncMode := .mainOnly`).
    #[lean_obj::lean_export("Lean.removeDocStringCore", erased = [0], boxed, red_arg(x1, x2, x3, x5))]
    pub fn remove_doc_string_core(
        monad: Monad<Obj>,
        err: MonadError<Obj>,
        menv: MonadEnv<Obj>,
        _lift: &MonadLiftT<Obj, Obj>,
        decl_name: Name,
    ) -> Obj {
        let c = caps(monad, err, menv, decl_name);
        let get = get_env(&c);
        Dict::of(&c[MONAD]).bind_with(get, c, |c, env| {
            if imported(LeanEnvironment::cast_ref(&env), decl(c)) {
                return throw(
                    c,
                    msg_const(
                        "invalid doc string removal, declaration `",
                        decl(c),
                        "` is in an imported module",
                    ),
                );
            }
            let f = Closure::from_fn_with(vec![c[DECL].clone()], 1, |k, mut args| {
                erase_doc_string(LeanEnvironment::from_obj(args.remove(0)), k[0].clone()).into_obj()
            });
            modify_env(c, f)
        })
    }

    /// `addDocStringCore' declName docString?`: `addDocStringCore` of a docstring, else nothing.
    #[lean_obj::lean_export("Lean.addDocStringCore'", erased = [0], boxed, red_arg(x1, x2, x3, x5, x6))]
    pub fn add_doc_string_core_prime(
        monad: Monad<Obj>,
        err: MonadError<Obj>,
        menv: MonadEnv<Obj>,
        lift: &MonadLiftT<Obj, Obj>,
        decl_name: Name,
        doc_string: LOption<LString>,
    ) -> Obj {
        match doc_string.get() {
            Some(d) => add_doc_string_core(monad, err, menv, lift, decl_name, d.clone()),
            None => Dict::new(&monad).pure(Obj::boxed(0)),
        }
    }

    /// `inheritDocStringExt.find? (level := .server) env declName`.
    fn inherited_target(env: &Obj, decl: &Name) -> LOption<Name> {
        super::rest::map_decl_find(
            Name::anonymous().into_obj(),
            inherit_doc_string_ext(),
            LeanEnvironment::cast_ref(env),
            decl,
        )
    }

    /// `addInheritedDocString declName target`: the `[inherit_doc]` errors (an imported
    /// declaration, one with an `[inherit_doc]` already, a cycle), then the alias recorded in
    /// `inheritDocStringExt`, or, for a public declaration inheriting from a private one, the
    /// target's docstring copied (its own alias when it has none).
    #[lean_obj::lean_export("Lean.addInheritedDocString", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn add_inherited_doc_string(
        monad: Monad<Obj>,
        err: MonadError<Obj>,
        menv: MonadEnv<Obj>,
        lift: MonadLiftT<Obj, Obj>,
        decl_name: Name,
        target: Name,
    ) -> Obj {
        // captures: monad, err, env, declName, target, lift
        let mut c = caps(monad, err, menv, decl_name);
        c.push(target.into_obj());
        c.push(lift.into_obj());
        let get = get_env(&c);
        Dict::of(&c[MONAD]).bind_with(get, c, |c, env| {
            if imported(LeanEnvironment::cast_ref(&env), decl(c)) {
                return throw(
                    c,
                    msg_const(
                        "invalid `[inherit_doc]` attribute, declaration `",
                        decl(c),
                        "` is in an imported module",
                    ),
                );
            }
            let get = get_env(c);
            Dict::of(&c[MONAD]).bind_with(get, c.to_vec(), |c, env| {
                if inherited_target(&env, decl(c)).get().is_some() {
                    return throw(
                        c,
                        msg_const(
                            "invalid `[inherit_doc]` attribute, declaration `",
                            decl(c),
                            "` already has an `[inherit_doc]` attribute",
                        ),
                    );
                }
                let get = get_env(c);
                Dict::of(&c[MONAD]).bind_with(get, c.to_vec(), |c, env| {
                    let target = Name::cast_ref(&c[4]);
                    if inherited_target(&env, target)
                        .get()
                        .is_some_and(|t| lean_types::derive::BEq::beq(t, decl(c)))
                    {
                        return throw(c, text("invalid `[inherit_doc]` attribute, cycle detected"));
                    }
                    if !is_private(decl(c)) && is_private(target) {
                        return copy_private_doc(c);
                    }
                    modify_env(c, insert_alias(c))
                })
            })
        })
    }

    /// `modifyEnv (inheritDocStringExt.insert · declName target)`'s function.
    fn insert_alias(c: &[Obj]) -> Closure {
        Closure::from_fn_with(vec![c[DECL].clone(), c[4].clone()], 1, |k, mut args| {
            insert(
                inherit_doc_string_ext(),
                args.remove(0),
                Name::cast_ref(&k[0]),
                Name::cast_ref(&k[1]).clone(),
                false,
            )
        })
    }

    /// `match ← findInternalDocString? (← getEnv) target with …`: the target's resolved Markdown
    /// or Verso docstring copied to `declName`, or the alias when it has none.
    fn copy_private_doc(c: &[Obj]) -> Obj {
        let get = get_env(c);
        Dict::of(&c[MONAD]).bind_with(get, c.to_vec(), |c, env| {
            // the `IO` lookup, lifted into `m` (`MonadLiftT IO m`, its type argument erased)
            let find = Closure::from_fn_with(vec![env, c[4].clone()], 1, |k, _world| {
                lean_obj::closure::est_out(
                    super::rest::find_internal_doc_string_q(
                        LeanEnvironment::cast_ref(&k[0]).clone(),
                        Name::cast_ref(&k[1]).clone(),
                        true,
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj),
                )
            });
            let lifted = Closure::cast_ref(MonadLiftT::<Obj, Obj>::cast_ref(&c[5]).monad_lift())
                .apply2(Obj::boxed(0), find.into_obj());
            Dict::of(&c[MONAD]).bind_with(lifted, c.to_vec(), |c, found| {
                let found = LOption::<Sum<LString, VersoDocString>>::from_obj(found);
                let f = match found.get().map(|s| s.view()) {
                    Some(SumView::Inl { val }) => {
                        let md = val.clone().into_obj();
                        Closure::from_fn_with(vec![c[DECL].clone(), md], 1, |k, mut a| {
                            insert(
                                doc_string_ext(),
                                a.remove(0),
                                Name::cast_ref(&k[0]),
                                LString::cast_ref(&k[1]).clone(),
                                false,
                            )
                        })
                    }
                    Some(SumView::Inr { val }) => {
                        let v = val.clone().into_obj();
                        Closure::from_fn_with(vec![c[DECL].clone(), v], 1, |k, mut a| {
                            insert(
                                verso_doc_string_ext(),
                                a.remove(0),
                                Name::cast_ref(&k[0]),
                                VersoDocString::cast_ref(&k[1]).clone(),
                                false,
                            )
                        })
                    }
                    _ => insert_alias(c),
                };
                modify_env(c, f)
            })
        })
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_extension/derived.rs"]
pub mod derived;
