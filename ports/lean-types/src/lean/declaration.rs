//! Lean module `Lean.Declaration`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.AxiomVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <AxiomVal as AxiomValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), false))]
pub struct AxiomVal {
    to_constant_val: ConstantVal,
    is_unsafe: bool,
}

#[lean_obj::lean_enum("Lean.ConstantInfo")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <ConstantInfo as ConstantInfoApi>::axiom_info(<AxiomVal as crate::derive::Inhabited>::default_value()))]
pub enum ConstantInfo {
    AxiomInfo { val: AxiomVal },
    DefnInfo { val: DefinitionVal },
    ThmInfo { val: TheoremVal },
    OpaqueInfo { val: OpaqueVal },
    QuotInfo { val: QuotVal },
    InductInfo { val: InductiveVal },
    CtorInfo { val: ConstructorVal },
    RecInfo { val: RecursorVal },
}

#[lean_obj::lean_struct("Lean.ConstantVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <ConstantVal as ConstantValApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct ConstantVal {
    name: crate::init::prelude::Name,
    level_params: crate::List<crate::init::prelude::Name>,
    r#type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Constructor")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <Constructor as ConstructorApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct Constructor {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.ConstructorVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <ConstructorVal as ConstructorValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), false))]
pub struct ConstructorVal {
    to_constant_val: ConstantVal,
    induct: crate::init::prelude::Name,
    cidx: lean_obj::Nat,
    num_params: lean_obj::Nat,
    num_fields: lean_obj::Nat,
    is_unsafe: bool,
}

#[lean_obj::lean_enum("Lean.Declaration")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <Declaration as DeclarationApi>::axiom_decl(<AxiomVal as crate::derive::Inhabited>::default_value()))]
pub enum Declaration {
    AxiomDecl {
        val: AxiomVal,
    },
    DefnDecl {
        val: DefinitionVal,
    },
    ThmDecl {
        val: TheoremVal,
    },
    OpaqueDecl {
        val: OpaqueVal,
    },
    QuotDecl,
    MutualDefnDecl {
        defns: crate::List<DefinitionVal>,
    },
    InductDecl {
        lparams: crate::List<crate::init::prelude::Name>,
        nparams: lean_obj::Nat,
        types: crate::List<InductiveType>,
        is_unsafe: bool,
    },
}

#[lean_obj::lean_enum("Lean.DefinitionSafety")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::declaration::DefinitionSafety::Unsafe)]
pub enum DefinitionSafety {
    Unsafe,
    Safe,
    Partial,
}

#[lean_obj::lean_struct("Lean.DefinitionVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <DefinitionVal as DefinitionValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <ReducibilityHints as crate::derive::Inhabited>::default_value(), <DefinitionSafety as crate::derive::Inhabited>::default_value(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::cons(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil())))]
pub struct DefinitionVal {
    to_constant_val: ConstantVal,
    value: crate::lean::expr::Expr,
    hints: ReducibilityHints,
    #[lean(scalar = u8)]
    safety: DefinitionSafety,
    all: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.InductiveType")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default =<InductiveType as InductiveTypeApi>:: mk (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::List<Constructor> as crate::ListApi<_>>:: nil (), false, false, false, false, false))]
pub struct InductiveType {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    ctors: crate::List<Constructor>,
    is_impredicative: bool,
    is_k: bool,
    has_projections: bool,
    has_eta: bool,
    has_large_elim: bool,
}

#[lean_obj::lean_struct("Lean.InductiveVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default =<InductiveVal as InductiveValApi>:: mk (< ConstantVal as crate::derive::Inhabited>:: default_value (), lean_obj::Nat::from_u64 (0), lean_obj::Nat::from_u64 (0) ,<crate::List<crate::init::prelude::Name> as crate::ListApi<_>>:: nil () ,<crate::List<crate::init::prelude::Name> as crate::ListApi<_>>:: nil (), lean_obj::Nat::from_u64 (0), false, false, false, false, false, false, false))]
pub struct InductiveVal {
    to_constant_val: ConstantVal,
    num_params: lean_obj::Nat,
    num_indices: lean_obj::Nat,
    all: crate::List<crate::init::prelude::Name>,
    ctors: crate::List<crate::init::prelude::Name>,
    num_nested: lean_obj::Nat,
    is_rec: bool,
    is_unsafe: bool,
    is_impredicative: bool,
    is_k: bool,
    has_projections: bool,
    has_eta: bool,
    has_large_elim: bool,
}

#[lean_obj::lean_struct("Lean.OpaqueVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <OpaqueVal as OpaqueValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false, <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::cons(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil())))]
pub struct OpaqueVal {
    to_constant_val: ConstantVal,
    value: crate::lean::expr::Expr,
    is_unsafe: bool,
    all: crate::List<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("Lean.QuotKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::declaration::QuotKind::Type)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[lean_obj::lean_struct("Lean.QuotVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <QuotVal as QuotValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <QuotKind as crate::derive::Inhabited>::default_value()))]
pub struct QuotVal {
    to_constant_val: ConstantVal,
    #[lean(scalar = u8)]
    kind: QuotKind,
}

#[lean_obj::lean_struct("Lean.RecursorRule")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <RecursorRule as RecursorRuleApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct RecursorRule {
    ctor: crate::init::prelude::Name,
    nfields: lean_obj::Nat,
    rhs: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.RecursorVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <RecursorVal as RecursorValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::List<RecursorRule> as crate::ListApi<_>>::nil(), false, false))]
pub struct RecursorVal {
    to_constant_val: ConstantVal,
    all: crate::List<crate::init::prelude::Name>,
    num_params: lean_obj::Nat,
    num_indices: lean_obj::Nat,
    num_motives: lean_obj::Nat,
    num_minors: lean_obj::Nat,
    rules: crate::List<RecursorRule>,
    k: bool,
    is_unsafe: bool,
}

#[lean_obj::lean_enum("Lean.ReducibilityHints")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(borrowed(Elim))]
#[lean(default =<ReducibilityHints as ReducibilityHintsApi>:: opaque ())]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[lean_obj::lean_struct("Lean.TheoremVal")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <TheoremVal as TheoremValApi>::mk(<ConstantVal as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::cons(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil())))]
pub struct TheoremVal {
    to_constant_val: ConstantVal,
    value: crate::lean::expr::Expr,
    all: crate::List<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AxiomVal;
    pub struct ConstantInfo;
    pub struct ConstantVal;
    pub struct Constructor;
    pub struct ConstructorVal;
    pub struct Declaration;
    pub struct DefinitionVal;
    pub struct InductiveType;
    pub struct InductiveVal;
    pub struct OpaqueVal;
    pub struct QuotVal;
    pub struct RecursorRule;
    pub struct RecursorVal;
    pub struct ReducibilityHints;
    pub struct TheoremVal;
}
