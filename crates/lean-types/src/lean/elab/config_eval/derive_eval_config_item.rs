//! Lean module `Lean.Elab.ConfigEval.DeriveEvalConfigItem`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.EvalConfigItemHandler")]
pub struct EvalConfigItemHandler {
    r#ref: crate::init::prelude::Syntax,
    key: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    kind: EvalConfigItemHandlerKind,
    body: crate::init::prelude::TSyntax,
    #[lean("projFn?")]
    proj_fn_q: crate::Option<crate::init::prelude::Name>,
    #[lean("struct?")]
    struct_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("Lean.Elab.ConfigEval.EvalConfigItemHandlerKind")]
#[derive(LeanBEq)]
pub enum EvalConfigItemHandlerKind {
    Exact,
    Wildcard,
}

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.EvalConfigItemView")]
pub struct EvalConfigItemView {
    omit_fields:
        lean_obj::LArray<crate::Prod<crate::init::prelude::TSyntax, crate::init::prelude::Name>>,
    handlers: lean_obj::LArray<EvalConfigItemHandler>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Elab.ConfigEval.instInhabitedHandlerTrie"))]
#[lean(default = <HandlerTrie as HandlerTrieApi>::mk(<crate::Option<EvalConfigItemHandler> as crate::OptionApi<_>>::none(), lean_obj::LArray::from_vec(vec![]), <crate::Option<EvalConfigItemHandler> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none()))]
pub struct HandlerTrie {
    #[lean("exact?")]
    exact_q: crate::Option<EvalConfigItemHandler>,
    children: lean_obj::LArray<crate::Prod<lean_obj::LString, HandlerTrie>>,
    #[lean("wildcard?")]
    wildcard_q: crate::Option<EvalConfigItemHandler>,
    #[lean("projFn?")]
    proj_fn_q: crate::Option<crate::init::prelude::Name>,
    #[lean("struct?")]
    struct_q: crate::Option<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EvalConfigItemHandler;
    pub struct EvalConfigItemView;
    pub struct HandlerTrie;
}
