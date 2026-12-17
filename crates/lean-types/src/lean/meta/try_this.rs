//! Lean module `Lean.Meta.TryThis`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.TryThis.Suggestion")]
#[derive(LeanInhabited)]
#[lean(default = <Suggestion as SuggestionApi>::mk(<SuggestionText as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::data::json::basic::Json> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::message::MessageData> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none()))]
pub struct Suggestion {
    suggestion: SuggestionText,
    #[lean("preInfo?")]
    pre_info_q: crate::Option<lean_obj::LString>,
    #[lean("postInfo?")]
    post_info_q: crate::Option<lean_obj::LString>,
    #[lean("style?")]
    style_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("messageData?")]
    message_data_q: crate::Option<crate::lean::message::MessageData>,
    #[lean("toCodeActionTitle?")]
    to_code_action_title_q: crate::Option<lean_obj::Obj>,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.TryThis.SuggestionText")]
#[derive(LeanInhabited)]
#[lean(default = <SuggestionText as SuggestionTextApi>::tsyntax(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub enum SuggestionText {
    Tsyntax {
        kind: crate::init::prelude::Name,
        #[lean("a._@._internal._hyg.0")]
        a1: crate::init::prelude::TSyntax,
    },
    String(lean_obj::LString),
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.TryThis.TryThisInfo")]
pub struct TryThisInfo {
    edit: crate::lean::data::lsp::basic::TextEdit,
    code_action_title: lean_obj::LString,
    suggestion: Suggestion,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Suggestion;
    pub struct SuggestionText;
    pub struct TryThisInfo;
}
