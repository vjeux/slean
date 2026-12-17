//! Lean module `Lean.DocString.Extension`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.ElabBlock")]
pub enum ElabBlock {
    Custom { val: lean_obj::Obj },
    Deferred { index: lean_obj::Nat },
}

#[lean_obj::lean_enum("Lean.ElabInline")]
pub enum ElabInline {
    Custom { val: lean_obj::Obj },
    Deferred { index: lean_obj::Nat },
}

#[lean_obj::lean_struct("Lean.ModuleDoc")]
pub struct ModuleDoc {
    doc: lean_obj::LString,
    declaration_range: crate::lean::data::declaration_range::DeclarationRange,
}

#[lean_obj::lean_struct("Lean.VersoDocString")]
#[derive(LeanInhabited)]
#[lean(default = <VersoDocString as VersoDocStringApi>::mk(<lean_obj::LArray<crate::lean::doc_string::types::Block<ElabInline, ElabBlock>>>::new(), <lean_obj::LArray<crate::lean::doc_string::types::Part<ElabInline, ElabBlock, lean_obj::Obj>>>::new()))]
pub struct VersoDocString {
    text: lean_obj::LArray<crate::lean::doc_string::types::Block<ElabInline, ElabBlock>>,
    subsections: lean_obj::LArray<
        crate::lean::doc_string::types::Part<ElabInline, ElabBlock, lean_obj::Obj>,
    >,
}

#[lean_obj::lean_struct("Lean.VersoModuleDocs", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <VersoModuleDocs as VersoModuleDocsApi>::mk(<crate::lean::data::persistent_array::PersistentArray<Snippet> as crate::lean::data::persistent_array::PersistentArrayApi<Snippet>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<Snippet> as crate::lean::data::persistent_array::PersistentArrayNodeApi<Snippet>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<Snippet>>>::new()), <lean_obj::LArray<Snippet>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))))]
pub struct VersoModuleDocs {
    snippets: crate::lean::data::persistent_array::PersistentArray<Snippet>,
}

#[lean_obj::lean_struct("Lean.VersoModuleDocs.Snippet")]
#[derive(LeanInhabited, LeanRepr)]
#[lean(default = <Snippet as SnippetApi>::mk(lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::lean::data::declaration_range::DeclarationRange as crate::derive::Inhabited>::default_value()))]
#[lean(reprfield = "text", get = text)]
#[lean(reprfield = "sections", get = sections, cast = lean_obj::LArray<crate::Prod<lean_obj::Nat, crate::Prod<crate::lean::data::declaration_range::DeclarationRange, crate::lean::doc_string::types::Part<crate::lean::doc_string::extension::ElabInline, crate::lean::doc_string::extension::ElabBlock, crate::Empty>>>>)]
#[lean(reprfield = "declarationRange", get = declaration_range)]
pub struct Snippet {
    text: lean_obj::LArray<crate::lean::doc_string::types::Block<ElabInline, ElabBlock>>,
    sections: lean_obj::LArray<
        crate::Prod<
            lean_obj::Nat,
            crate::Prod<
                crate::lean::data::declaration_range::DeclarationRange,
                crate::lean::doc_string::types::Part<ElabInline, ElabBlock, lean_obj::Obj>,
            >,
        >,
    >,
    declaration_range: crate::lean::data::declaration_range::DeclarationRange,
}

#[lean_obj::lean_struct("_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocContext")]
pub struct DocContext {
    content: lean_obj::LArray<crate::lean::doc_string::types::Block<ElabInline, ElabBlock>>,
    prior_parts: lean_obj::LArray<
        crate::lean::doc_string::types::Part<ElabInline, ElabBlock, lean_obj::Obj>,
    >,
    context: lean_obj::LArray<DocFrame>,
}

#[lean_obj::lean_struct("_private.Lean.DocString.Extension.0.Lean.VersoModuleDocs.DocFrame")]
pub struct DocFrame {
    content: lean_obj::LArray<crate::lean::doc_string::types::Block<ElabInline, ElabBlock>>,
    prior_parts: lean_obj::LArray<
        crate::lean::doc_string::types::Part<ElabInline, ElabBlock, lean_obj::Obj>,
    >,
    title_string: lean_obj::LString,
    title: lean_obj::LArray<crate::lean::doc_string::types::Inline<ElabInline>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElabBlock;
    pub struct ElabInline;
    pub struct ModuleDoc;
    pub struct VersoDocString;
    pub struct VersoModuleDocs;
    pub struct Snippet;
    pub struct DocContext;
    pub struct DocFrame;
}
