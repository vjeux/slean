//! Lean module `Lean.Elab.DocString`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Doc.CodeBlockSuggestion")]
pub struct CodeBlockSuggestion {
    name: crate::init::prelude::Name,
    args: crate::Option<lean_obj::LString>,
    more_info: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Doc.CodeSuggestion")]
pub struct CodeSuggestion {
    role: crate::init::prelude::Name,
    args: crate::Option<lean_obj::LString>,
    more_info: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Doc.DocArg")]
pub enum DocArg {
    Ident { val: crate::init::prelude::TSyntax },
    Num { val: crate::init::prelude::TSyntax },
    Str { val: crate::init::prelude::TSyntax },
}

#[lean_obj::lean_struct("Lean.Doc.FromDocArg", trivial)]
pub struct FromDocArg<T0> {
    from_doc_arg: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.Doc.InternalState",
    ctor = "_private.Lean.Elab.DocString.0.Lean.Doc.InternalState.mk"
)]
pub struct InternalState {
    footnotes: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::LString,
        Ref<crate::lean::doc_string::types::Inline<crate::lean::doc_string::extension::ElabInline>>,
    >,
    urls:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::LString, Ref<lean_obj::LString>>,
    deferred: lean_obj::LArray<crate::lean::doc_string::deferred_check::DeferredCheck>,
}

#[lean_obj::lean_struct("Lean.Doc.State")]
pub struct State {
    scopes: crate::List<crate::lean::elab::command::scope::Scope>,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    lctx: crate::lean::local_context::LocalContext,
    local_instances: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    options: crate::lean::data::options::Options,
}

#[lean_obj::lean_enum("Lean.Doc.SuggestionMode")]
#[derive(LeanBEq, LeanRepr)]
pub enum SuggestionMode {
    Interactive,
    Batch,
}

#[lean_obj::lean_struct("Lean.Doc.WithSyntax")]
pub struct WithSyntax<T0> {
    val: T0,
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_enum("_private.Lean.Elab.DocString.0.Lean.Doc.ArgSpec")]
#[derive(LeanRepr)]
pub enum ArgSpec {
    Positional {
        name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
    },
    Named {
        name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
        default: crate::lean::expr::Expr,
    },
    Many {
        name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
    },
    Flag {
        name: crate::init::prelude::Name,
        default: bool,
    },
}

#[lean_obj::lean_struct("_private.Lean.Elab.DocString.0.Lean.Doc.ElabFootnote", trivial)]
pub struct ElabFootnote {
    name: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("_private.Lean.Elab.DocString.0.Lean.Doc.ElabImage")]
pub struct ElabImage {
    alt: lean_obj::LString,
    name: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("_private.Lean.Elab.DocString.0.Lean.Doc.ElabLink", trivial)]
pub struct ElabLink {
    name: crate::init::prelude::TSyntax,
}

#[lean_obj::lean_struct("_private.Lean.Elab.DocString.0.Lean.Doc.ModuleDocstringState")]
pub struct ModuleDocstringState {
    to_state: State,
    scoped_exts: lean_obj::LArray<
        crate::lean::scoped_env_extension::ScopedEnvExtension<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >,
    >,
}

#[lean_obj::lean_struct("_private.Lean.Elab.DocString.0.Lean.Doc.Ref")]
pub struct Ref<T0> {
    content: T0,
    location: crate::init::prelude::Syntax,
    seen: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CodeBlockSuggestion;
    pub struct CodeSuggestion;
    pub struct DocArg;
    pub struct FromDocArg<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct InternalState;
    pub struct State;
    pub struct WithSyntax<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ArgSpec;
    pub struct ElabFootnote;
    pub struct ElabImage;
    pub struct ElabLink;
    pub struct ModuleDocstringState;
    pub struct Ref<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

pub mod builtin;
