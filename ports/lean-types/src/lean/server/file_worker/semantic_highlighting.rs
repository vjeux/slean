//! Lean module `Lean.Server.FileWorker.SemanticHighlighting`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Server.FileWorker.AbsoluteLspSemanticToken")]
#[derive(LeanHashable, LeanBEq)]
pub struct AbsoluteLspSemanticToken {
    pos: crate::lean::data::lsp::basic_aux::Position,
    tail_pos: crate::lean::data::lsp::basic_aux::Position,
    #[lean(scalar = u8)]
    r#type: crate::lean::data::lsp::language_features::SemanticTokenType,
    priority: lean_obj::Nat,
    modifiers: crate::lean::data::lsp::language_features::SemanticTokenModifiers,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.LeanSemanticToken")]
pub struct LeanSemanticToken {
    range: crate::lean::syntax::Range,
    #[lean(scalar = u8)]
    r#type: crate::lean::data::lsp::language_features::SemanticTokenType,
    priority: lean_obj::Nat,
    modifiers: crate::lean::data::lsp::language_features::SemanticTokenModifiers,
}

#[lean_obj::lean_enum("Lean.Server.FileWorker.SemanticTokensState", structure)]
#[derive(LeanInhabited)]
#[lean(default = <SemanticTokensState as SemanticTokensStateApi>::mk_())]
pub enum SemanticTokensState {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.HandleOverlapState"
)]
#[derive(LeanInhabited)]
#[lean(
    inst(Inhabited = "Lean.Server.FileWorker.instInhabitedHandleOverlapState"),
    no_inst(Inhabited)
)]
#[lean(default = <HandleOverlapState as HandleOverlapStateApi>::mk(<lean_obj::LArray<AbsoluteLspSemanticToken>>::new(), <crate::Option<AbsoluteLspSemanticToken> as crate::OptionApi<_>>::none(), <crate::List<AbsoluteLspSemanticToken> as crate::ListApi<_>>::nil()))]
pub struct HandleOverlapState {
    non_overlapping: lean_obj::LArray<AbsoluteLspSemanticToken>,
    #[lean("current?")]
    current_q: crate::Option<AbsoluteLspSemanticToken>,
    surrounding: crate::List<AbsoluteLspSemanticToken>,
}

/// `Hash`/`Eq` of [`AbsoluteLspSemanticToken`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::AbsoluteLspSemanticToken {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AbsoluteLspSemanticToken;
    pub struct LeanSemanticToken;
    pub struct SemanticTokensState;
    pub struct HandleOverlapState;
}
