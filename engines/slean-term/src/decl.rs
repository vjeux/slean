//! Constants as Lean's environment stores them (`Lean.ConstantInfo`).

use crate::ids::*;

/// The fields every constant has (`Lean.ConstantVal`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConstantVal {
    /// The constant's name.
    pub name: NameId,
    /// Its universe parameters.
    pub level_params: Vec<NameId>,
    /// Its type.
    pub ty: ExprId,
}

/// `Lean.ReducibilityHints`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReducibilityHints {
    /// Never unfolded by lazy delta reduction before regular definitions.
    Opaque,
    /// Always unfolded first.
    Abbrev,
    /// Unfolded by height: higher heights first.
    Regular(u32),
}

/// `Lean.DefinitionSafety`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefinitionSafety {
    /// `unsafe`
    Unsafe,
    /// Ordinary definitions.
    Safe,
    /// `partial`
    Partial,
}

/// `Lean.QuotKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuotKind {
    /// `Quot`
    Type,
    /// `Quot.mk`
    Ctor,
    /// `Quot.lift`
    Lift,
    /// `Quot.ind`
    Ind,
}

/// `Lean.AxiomVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AxiomVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// `unsafe axiom`
    pub is_unsafe: bool,
}

/// `Lean.DefinitionVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DefinitionVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// The body.
    pub value: ExprId,
    /// How eagerly to unfold it.
    pub hints: ReducibilityHints,
    /// Safety.
    pub safety: DefinitionSafety,
    /// The names of the mutual block it belongs to.
    pub all: Vec<NameId>,
}

/// `Lean.TheoremVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TheoremVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// The proof.
    pub value: ExprId,
    /// The names of the mutual block it belongs to.
    pub all: Vec<NameId>,
}

/// `Lean.OpaqueVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OpaqueVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// The value (never unfolded).
    pub value: ExprId,
    /// `unsafe opaque`
    pub is_unsafe: bool,
    /// The names of the mutual block it belongs to.
    pub all: Vec<NameId>,
}

/// `Lean.QuotVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct QuotVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// Which of the four quotient constants this is.
    pub kind: QuotKind,
}

/// Lean 4.38's flags of an inductive type (`InductiveType` and `InductiveVal`'s
/// `isImpredicative`, `isK`, `hasProjections`, `hasEta` and `hasLargeElim`): declared, and checked
/// and obeyed by its kernel. Lean v4.36's declarations have none (spec 014 FR27).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IndFlags {
    /// The type lives in `Prop` at every universe instantiation, and its constructors' fields
    /// may live in any universe.
    pub is_impredicative: bool,
    /// Its recursor reduces K-like.
    pub is_k: bool,
    /// Projections of it are allowed.
    pub has_projections: bool,
    /// Structure eta holds for it.
    pub has_eta: bool,
    /// Its recursor eliminates into any universe.
    pub has_large_elim: bool,
}

/// `Lean.InductiveVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InductiveVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// Number of parameters.
    pub num_params: u32,
    /// Number of indices.
    pub num_indices: u32,
    /// The types of the mutual block.
    pub all: Vec<NameId>,
    /// The constructors, in order.
    pub ctors: Vec<NameId>,
    /// Number of auxiliary types for nested occurrences.
    pub num_nested: u32,
    /// Whether the type is recursive.
    pub is_rec: bool,
    /// `unsafe inductive`
    pub is_unsafe: bool,
    /// Whether a constructor has a field that is a function returning the type.
    pub is_reflexive: bool,
}

/// `Lean.ConstructorVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConstructorVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// The inductive type.
    pub induct: NameId,
    /// Index among the type's constructors.
    pub cidx: u32,
    /// Number of parameters.
    pub num_params: u32,
    /// Number of fields.
    pub num_fields: u32,
    /// `unsafe`
    pub is_unsafe: bool,
}

/// `Lean.RecursorRule`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RecursorRule {
    /// The constructor.
    pub ctor: NameId,
    /// Number of fields of the constructor.
    pub nfields: u32,
    /// The right-hand side.
    pub rhs: ExprId,
}

/// `Lean.RecursorVal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RecursorVal {
    /// Name, universe parameters and type.
    pub cval: ConstantVal,
    /// The types of the mutual block.
    pub all: Vec<NameId>,
    /// Number of parameters.
    pub num_params: u32,
    /// Number of indices.
    pub num_indices: u32,
    /// Number of motives.
    pub num_motives: u32,
    /// Number of minor premises.
    pub num_minors: u32,
    /// Computation rules, one per constructor.
    pub rules: Vec<RecursorRule>,
    /// Whether K-like reduction applies.
    pub k: bool,
    /// `unsafe`
    pub is_unsafe: bool,
}

/// `Lean.ConstantInfo`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ConstantInfo {
    /// An axiom.
    Axiom(AxiomVal),
    /// A definition.
    Defn(DefinitionVal),
    /// A theorem.
    Thm(TheoremVal),
    /// An opaque constant.
    Opaque(OpaqueVal),
    /// One of the quotient constants.
    Quot(QuotVal),
    /// An inductive type.
    Induct(InductiveVal),
    /// A constructor.
    Ctor(ConstructorVal),
    /// A recursor.
    Rec(RecursorVal),
}

impl ConstantInfo {
    /// Name, universe parameters and type.
    pub fn cval(&self) -> &ConstantVal {
        match self {
            ConstantInfo::Axiom(v) => &v.cval,
            ConstantInfo::Defn(v) => &v.cval,
            ConstantInfo::Thm(v) => &v.cval,
            ConstantInfo::Opaque(v) => &v.cval,
            ConstantInfo::Quot(v) => &v.cval,
            ConstantInfo::Induct(v) => &v.cval,
            ConstantInfo::Ctor(v) => &v.cval,
            ConstantInfo::Rec(v) => &v.cval,
        }
    }

    /// The constant's name.
    pub fn name(&self) -> NameId {
        self.cval().name
    }

    /// The value of a definition, theorem or opaque constant.
    pub fn value(&self) -> Option<ExprId> {
        match self {
            ConstantInfo::Defn(v) => Some(v.value),
            ConstantInfo::Thm(v) => Some(v.value),
            ConstantInfo::Opaque(v) => Some(v.value),
            _ => None,
        }
    }

    /// Whether the constant is unsafe.
    pub fn is_unsafe(&self) -> bool {
        match self {
            ConstantInfo::Axiom(v) => v.is_unsafe,
            ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Unsafe,
            ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
            ConstantInfo::Opaque(v) => v.is_unsafe,
            ConstantInfo::Induct(v) => v.is_unsafe,
            ConstantInfo::Ctor(v) => v.is_unsafe,
            ConstantInfo::Rec(v) => v.is_unsafe,
        }
    }
}

/// A declaration record of a lean4export file: a single constant, or an inductive
/// block with the constructors and recursors the export states for it (still to be
/// checked against what the kernel generates).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDecl {
    /// An axiom, definition, theorem, opaque constant or quotient constant.
    Constant(ConstantInfo),
    /// A (mutual) inductive block.
    Inductive {
        /// The inductive types.
        types: Vec<InductiveVal>,
        /// Their constructors.
        ctors: Vec<ConstructorVal>,
        /// Their recursors.
        recs: Vec<RecursorVal>,
    },
}
