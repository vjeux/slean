//! Lean module `Lean.Data.Lsp.Diagnostics`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Lsp.DiagnosticCode")]
#[derive(LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = <DiagnosticCode as DiagnosticCodeApi>::int(lean_obj::Int::from_i64(0)))]
pub enum DiagnosticCode {
    Int { i: lean_obj::Int },
    String { s: lean_obj::LString },
}

#[lean_obj::lean_struct("Lean.Lsp.DiagnosticRelatedInformation")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = <DiagnosticRelatedInformation as DiagnosticRelatedInformationApi>::mk(<crate::lean::data::lsp::basic::Location as crate::derive::Inhabited>::default_value(), lean_obj::LString::new("")))]
pub struct DiagnosticRelatedInformation {
    location: crate::lean::data::lsp::basic::Location,
    message: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Lsp.DiagnosticSeverity")]
#[derive(LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = crate::lean::data::lsp::diagnostics::DiagnosticSeverity::Error)]
pub enum DiagnosticSeverity {
    Error,
    Warning,
    Information,
    Hint,
}

#[lean_obj::lean_enum("Lean.Lsp.DiagnosticTag")]
#[derive(LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = crate::lean::data::lsp::diagnostics::DiagnosticTag::Unnecessary)]
pub enum DiagnosticTag {
    Unnecessary,
    Deprecated,
}

#[lean_obj::lean_struct("Lean.Lsp.DiagnosticWith")]
#[derive(LeanToJson, LeanFromJson, LeanBEq)]
pub struct DiagnosticWith<T0> {
    range: crate::lean::data::lsp::basic_aux::Range,
    #[lean("fullRange?")]
    full_range_q: crate::Option<crate::lean::data::lsp::basic_aux::Range>,
    #[lean("severity?")]
    severity_q: crate::Option<crate::Boxed<DiagnosticSeverity>>,
    #[lean("isSilent?")]
    is_silent_q: crate::Option<crate::Boxed<bool>>,
    #[lean("code?")]
    code_q: crate::Option<DiagnosticCode>,
    #[lean("source?")]
    source_q: crate::Option<lean_obj::LString>,
    message: T0,
    #[lean("tags?")]
    tags_q: crate::Option<lean_obj::LArray<crate::Boxed<DiagnosticTag>>>,
    #[lean("leanTags?")]
    lean_tags_q: crate::Option<lean_obj::LArray<crate::Boxed<LeanDiagnosticTag>>>,
    #[lean("relatedInformation?")]
    related_information_q: crate::Option<lean_obj::LArray<DiagnosticRelatedInformation>>,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_enum("Lean.Lsp.LeanDiagnosticTag")]
#[derive(LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = crate::lean::data::lsp::diagnostics::LeanDiagnosticTag::UnsolvedGoals)]
pub enum LeanDiagnosticTag {
    UnsolvedGoals,
    GoalsAccomplished,
}

#[lean_obj::lean_struct("Lean.Lsp.PublishDiagnosticsParams")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited)]
#[lean(default = <PublishDiagnosticsParams as PublishDiagnosticsParamsApi>::mk(lean_obj::LString::new(""), <crate::Option<lean_obj::Int> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none(), <lean_obj::LArray<DiagnosticWith<lean_obj::LString>>>::new()))]
pub struct PublishDiagnosticsParams {
    uri: lean_obj::LString,
    #[lean("version?")]
    version_q: crate::Option<lean_obj::Int>,
    #[lean("isIncremental?")]
    is_incremental_q: crate::Option<crate::Boxed<bool>>,
    diagnostics: lean_obj::LArray<DiagnosticWith<lean_obj::LString>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiagnosticCode;
    pub struct DiagnosticRelatedInformation;
    pub struct DiagnosticWith<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PublishDiagnosticsParams;
}
