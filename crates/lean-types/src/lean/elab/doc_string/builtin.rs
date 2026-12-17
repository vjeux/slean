//! Lean module `Lean.Elab.DocString.Builtin`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Doc.Data.Attribute", trivial)]
#[derive(LeanRepr)]
pub struct Attribute {
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Attributes", trivial)]
#[derive(LeanRepr)]
pub struct Attributes {
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Const", trivial)]
#[derive(LeanRepr)]
pub struct Const {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.Data.ConvTactic", trivial)]
#[derive(LeanRepr)]
pub struct ConvTactic {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.Data.LeanBlock", trivial)]
pub struct LeanBlock {
    commands: DocCode,
}

#[lean_obj::lean_struct("Lean.Doc.Data.LeanTerm", trivial)]
pub struct LeanTerm {
    term: DocCode,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Local")]
pub struct Local {
    name: crate::init::prelude::Name,
    fvar_id: crate::lean::expr::FVarId,
    lctx: crate::lean::local_context::LocalContext,
    r#type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Doc.Data.ModuleName", trivial)]
#[derive(LeanRepr)]
pub struct ModuleName {
    module: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Option")]
#[derive(LeanRepr)]
pub struct Option {
    name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.Data.SetOption", trivial)]
pub struct SetOption {
    term: DocCode,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Syntax")]
#[derive(LeanRepr)]
pub struct Syntax {
    category: crate::init::prelude::Name,
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Doc.Data.SyntaxCat", trivial)]
#[derive(LeanRepr)]
pub struct SyntaxCat {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.Data.Tactic", trivial)]
#[derive(LeanRepr)]
pub struct Tactic {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Doc.DocCode", trivial)]
pub struct DocCode {
    code: lean_obj::LArray<crate::Prod<lean_obj::LString, crate::Option<DocHighlight>>>,
}

#[lean_obj::lean_enum("Lean.Doc.DocHighlight")]
pub enum DocHighlight {
    Const {
        name: crate::init::prelude::Name,
        signature: crate::init::data::format::basic::Format,
    },
    Var {
        user_name: crate::init::prelude::Name,
        fvar_id: crate::lean::expr::FVarId,
        r#type: crate::init::data::format::basic::Format,
    },
    Field {
        name: crate::init::prelude::Name,
        signature: crate::init::data::format::basic::Format,
    },
    Option {
        name: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
    },
    Keyword,
    Literal {
        kind: crate::init::prelude::Name,
        #[lean("type?")]
        type_q: crate::Option<crate::init::data::format::basic::Format>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Attribute;
    pub struct Attributes;
    pub struct Const;
    pub struct ConvTactic;
    pub struct LeanBlock;
    pub struct LeanTerm;
    pub struct Local;
    pub struct ModuleName;
    pub struct Option;
    pub struct SetOption;
    pub struct Syntax;
    pub struct SyntaxCat;
    pub struct Tactic;
    pub struct DocCode;
    pub struct DocHighlight;
}

pub mod keywords;
pub mod parsing;
pub mod postponed;
pub mod scopes;
