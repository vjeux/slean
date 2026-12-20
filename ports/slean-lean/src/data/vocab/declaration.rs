//! Lean/Declaration.lean: reducibility hints, the declaration and constant-info records and
//! their accessors.

use lean_obj::Nat;
use lean_types::List;
use lean_types::init::data::ord::basic::Ordering as LOrdering;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::declaration::{
    AxiomVal, AxiomValApi, ConstantInfo, ConstantInfoView, ConstantVal, ConstantValApi,
    ConstructorVal, ConstructorValApi, Declaration, DeclarationApi, DeclarationView,
    DefinitionSafety, DefinitionVal, DefinitionValApi, InductiveType, InductiveTypeApi,
    InductiveVal, InductiveValApi, OpaqueVal, OpaqueValApi, QuotKind, QuotVal, QuotValApi,
    RecursorRule, RecursorVal, RecursorValApi, ReducibilityHints, ReducibilityHintsApi,
    ReducibilityHintsView, TheoremValApi,
};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `ReducibilityHints.getHeightEx h` (`lean_reducibility_hints_get_height`).
#[lean_obj::lean_export(
    "Lean.ReducibilityHints.getHeightEx",
    symbol = "lean_reducibility_hints_get_height",
    boxed
)]
pub fn get_height_ex(h: &ReducibilityHints) -> u32 {
    let h = h.clone();
    match h.view() {
        ReducibilityHintsView::Regular { a0 } => a0,
        _ => 0,
    }
}
/// `ReducibilityHints.lt a b`: `abbrev` first, then higher definitions first, `opaque` last.
#[lean_obj::lean_export("Lean.ReducibilityHints.lt", boxed)]
pub fn hints_lt(a: &ReducibilityHints, b: &ReducibilityHints) -> bool {
    use ReducibilityHintsView::*;
    match (a.view(), b.view()) {
        (Abbrev, Abbrev) => false,
        (Abbrev, _) => true,
        (Regular { a0: d1 }, Regular { a0: d2 }) => d1 > d2,
        (Regular { .. }, Opaque) => true,
        _ => false,
    }
}
/// `ReducibilityHints.compare a b`.
#[lean_obj::lean_export("Lean.ReducibilityHints.compare", boxed, ret_repr = u8)]
pub fn hints_compare(a: &ReducibilityHints, b: &ReducibilityHints) -> LOrdering {
    use ReducibilityHintsView::*;
    match (a.view(), b.view()) {
        (Abbrev, Abbrev) => LOrdering::Eq,
        (Abbrev, _) => LOrdering::Lt,
        (Regular { .. }, Abbrev) => LOrdering::Gt,
        (Regular { a0: d1 }, Regular { a0: d2 }) => match d2.cmp(&d1) {
            std::cmp::Ordering::Less => LOrdering::Lt,
            std::cmp::Ordering::Equal => LOrdering::Eq,
            std::cmp::Ordering::Greater => LOrdering::Gt,
        },
        (Regular { .. }, Opaque) => LOrdering::Lt,
        (Opaque, Opaque) => LOrdering::Eq,
        (Opaque, _) => LOrdering::Gt,
        _ => unreachable!(),
    }
}
/// `ReducibilityHints.isAbbrev`.
#[lean_obj::lean_export("Lean.ReducibilityHints.isAbbrev", boxed)]
pub fn is_abbrev(h: &ReducibilityHints) -> bool {
    matches!(h.view(), ReducibilityHintsView::Abbrev)
}
/// `ReducibilityHints.isRegular`.
#[lean_obj::lean_export("Lean.ReducibilityHints.isRegular", boxed)]
pub fn is_regular(h: &ReducibilityHints) -> bool {
    matches!(h.view(), ReducibilityHintsView::Regular { .. })
}

/// `mkAxiomValEx` (`lean_mk_axiom_val`).
#[lean_obj::lean_export("Lean.mkAxiomValEx", symbol = "lean_mk_axiom_val", boxed)]
pub fn mk_axiom_val_ex(n: Name, level_params: List<Name>, ty: Expr, is_unsafe: bool) -> AxiomVal {
    AxiomVal::mk(ConstantVal::mk(n, level_params, ty), is_unsafe)
}
/// `AxiomVal.isUnsafeEx v` (`lean_axiom_val_is_unsafe`).
#[lean_obj::lean_export("Lean.AxiomVal.isUnsafeEx", symbol = "lean_axiom_val_is_unsafe", boxed)]
pub fn axiom_is_unsafe_ex(v: &AxiomVal) -> bool {
    let v = v.clone();
    v.is_unsafe()
}
/// `DefinitionVal.getSafetyEx v` (`lean_definition_val_get_safety`).
#[lean_obj::lean_export("Lean.DefinitionVal.getSafetyEx", symbol = "lean_definition_val_get_safety", boxed, ret_repr = u8)]
pub fn definition_get_safety_ex(v: &DefinitionVal) -> DefinitionSafety {
    let v = v.clone();
    v.safety()
}
/// `OpaqueVal.isUnsafeEx v` (`lean_opaque_val_is_unsafe`).
#[lean_obj::lean_export(
    "Lean.OpaqueVal.isUnsafeEx",
    symbol = "lean_opaque_val_is_unsafe",
    boxed
)]
pub fn opaque_is_unsafe_ex(v: &OpaqueVal) -> bool {
    let v = v.clone();
    v.is_unsafe()
}
/// `mkDefinitionValEx` (`lean_mk_definition_val`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkDefinitionValEx", symbol = "lean_mk_definition_val", boxed, repr(x5 = u8))]
pub fn mk_definition_val_ex(
    n: Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
    hints: ReducibilityHints,
    safety: DefinitionSafety,
    all: List<Name>,
) -> DefinitionVal {
    DefinitionVal::mk(
        ConstantVal::mk(n, level_params, ty),
        value,
        hints,
        safety,
        all,
    )
}
/// `mkInductiveTypeEx` (`lean_mk_inductive_type`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkInductiveTypeEx", symbol = "lean_mk_inductive_type", boxed)]
pub fn mk_inductive_type_ex(
    n: Name,
    ty: Expr,
    ctors: List<lean_types::lean::declaration::Constructor>,
    is_impredicative: bool,
    is_k: bool,
    has_projections: bool,
    has_eta: bool,
    has_large_elim: bool,
) -> InductiveType {
    InductiveType::mk(
        n,
        ty,
        ctors,
        is_impredicative,
        is_k,
        has_projections,
        has_eta,
        has_large_elim,
    )
}
/// `InductiveType.isImpredicativeEx` (`lean_inductive_type_is_impredicative`).
#[lean_obj::lean_export(
    "Lean.InductiveType.isImpredicativeEx",
    symbol = "lean_inductive_type_is_impredicative",
    boxed
)]
pub fn inductive_type_is_impredicative_ex(v: &InductiveType) -> bool {
    v.is_impredicative()
}
/// `InductiveType.isKEx` (`lean_inductive_type_is_k`).
#[lean_obj::lean_export("Lean.InductiveType.isKEx", symbol = "lean_inductive_type_is_k", boxed)]
pub fn inductive_type_is_k_ex(v: &InductiveType) -> bool {
    v.is_k()
}
/// `InductiveType.hasProjectionsEx` (`lean_inductive_type_has_projections`).
#[lean_obj::lean_export(
    "Lean.InductiveType.hasProjectionsEx",
    symbol = "lean_inductive_type_has_projections",
    boxed
)]
pub fn inductive_type_has_projections_ex(v: &InductiveType) -> bool {
    v.has_projections()
}
/// `InductiveType.hasEtaEx` (`lean_inductive_type_has_eta`).
#[lean_obj::lean_export(
    "Lean.InductiveType.hasEtaEx",
    symbol = "lean_inductive_type_has_eta",
    boxed
)]
pub fn inductive_type_has_eta_ex(v: &InductiveType) -> bool {
    v.has_eta()
}
/// `InductiveType.hasLargeElimEx` (`lean_inductive_type_has_large_elim`).
#[lean_obj::lean_export(
    "Lean.InductiveType.hasLargeElimEx",
    symbol = "lean_inductive_type_has_large_elim",
    boxed
)]
pub fn inductive_type_has_large_elim_ex(v: &InductiveType) -> bool {
    v.has_large_elim()
}
/// `mkInductiveDeclEs` (`lean_mk_inductive_decl`).
#[lean_obj::lean_export("Lean.mkInductiveDeclEs", symbol = "lean_mk_inductive_decl", boxed)]
pub fn mk_inductive_decl_es(
    lparams: List<Name>,
    nparams: Nat,
    types: List<InductiveType>,
    is_unsafe: bool,
) -> Declaration {
    Declaration::induct_decl(lparams, nparams, types, is_unsafe)
}
/// `Declaration.isUnsafeInductiveDeclEx d` (`lean_is_unsafe_inductive_decl`).
#[lean_obj::lean_export(
    "Lean.Declaration.isUnsafeInductiveDeclEx",
    symbol = "lean_is_unsafe_inductive_decl",
    boxed
)]
pub fn is_unsafe_inductive_decl_ex(d: &Declaration) -> bool {
    let d = d.clone();
    matches!(
        d.view(),
        DeclarationView::InductDecl {
            is_unsafe: true,
            ..
        }
    )
}
/// `Declaration.definitionVal! d`; not a definition is the source's `panic!`, returning
/// `default`.
#[lean_obj::lean_export("Lean.Declaration.definitionVal!", boxed)]
pub fn definition_val_bang(d: &Declaration) -> DefinitionVal {
    match d.view() {
        DeclarationView::DefnDecl { val } => val.clone(),
        _ => crate::data::panic::panic_with_pos(
            ::lean_types::lean::declaration::lean_inst_inhabited_definition_val_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.Declaration",
            "Lean.Declaration.definitionVal!",
            184,
            9,
            "Expected a `Declaration.defnDecl`.",
        ),
    }
}
/// `[``Quot]` and `[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]`: closed lists (spec 002 FR16).
static QUOT_TOP: lean_obj::LeanLazy<List<Name>> =
    lean_obj::LeanLazy::new(|| List::from_vec(vec![super::closed::QUOT.get().clone()]));
static QUOT_NAMES: lean_obj::LeanLazy<List<Name>> = lean_obj::LeanLazy::new(|| {
    List::from_vec(
        ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
            .iter()
            .map(|s| super::closed::mk_name(s))
            .collect(),
    )
});
/// `Declaration.getTopLevelNames d`.
#[lean_obj::lean_export("Lean.Declaration.getTopLevelNames")]
pub fn get_top_level_names(d: Declaration) -> List<Name> {
    let one = |c: &ConstantVal| List::from_vec(vec![c.name().clone()]);
    match d.view() {
        DeclarationView::AxiomDecl { val } => one(val.to_constant_val()),
        DeclarationView::DefnDecl { val } => one(val.to_constant_val()),
        DeclarationView::ThmDecl { val } => one(val.to_constant_val()),
        DeclarationView::OpaqueDecl { val } => one(val.to_constant_val()),
        DeclarationView::QuotDecl => QUOT_TOP.get().clone(),
        DeclarationView::MutualDefnDecl { defns } => List::from_vec(
            defns
                .iter()
                .map(|v| v.to_constant_val().name().clone())
                .collect(),
        ),
        DeclarationView::InductDecl { types, .. } => {
            List::from_vec(types.iter().map(|t| t.name().clone()).collect())
        }
        _ => unreachable!(),
    }
}
/// `Declaration.getNames d`: the top-level names, `Quot`'s four, and each inductive type's
/// recursor and constructors.
#[lean_obj::lean_export("Lean.Declaration.getNames")]
pub fn get_names(d: Declaration) -> List<Name> {
    match d.view() {
        DeclarationView::QuotDecl => QUOT_NAMES.get().clone(),
        DeclarationView::InductDecl { types, .. } => {
            let mut v = Vec::new();
            for t in types.iter() {
                v.push(t.name().clone());
                v.push(Name::str(
                    t.name().clone(),
                    super::closed::REC.get().clone(),
                ));
                v.extend(t.ctors().iter().map(|c| c.name().clone()));
            }
            List::from_vec(v)
        }
        _ => get_top_level_names(d),
    }
}
/// `mkInductiveValEx` (`lean_mk_inductive_val`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkInductiveValEx", symbol = "lean_mk_inductive_val", boxed)]
pub fn mk_inductive_val_ex(
    n: Name,
    level_params: List<Name>,
    ty: Expr,
    num_params: Nat,
    num_indices: Nat,
    all: List<Name>,
    ctors: List<Name>,
    num_nested: Nat,
    is_rec: bool,
    is_unsafe: bool,
    is_impredicative: bool,
    is_k: bool,
    has_projections: bool,
    has_eta: bool,
    has_large_elim: bool,
) -> InductiveVal {
    InductiveVal::mk(
        ConstantVal::mk(n, level_params, ty),
        num_params,
        num_indices,
        all,
        ctors,
        num_nested,
        is_rec,
        is_unsafe,
        is_impredicative,
        is_k,
        has_projections,
        has_eta,
        has_large_elim,
    )
}
/// `InductiveVal.isRecEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.isRecEx",
    symbol = "lean_inductive_val_is_rec",
    boxed
)]
pub fn inductive_is_rec_ex(v: &InductiveVal) -> bool {
    let v = v.clone();
    v.is_rec()
}
/// `InductiveVal.isUnsafeEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.isUnsafeEx",
    symbol = "lean_inductive_val_is_unsafe",
    boxed
)]
pub fn inductive_is_unsafe_ex(v: &InductiveVal) -> bool {
    let v = v.clone();
    v.is_unsafe()
}
/// `InductiveVal.isImpredicativeEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.isImpredicativeEx",
    symbol = "lean_inductive_val_is_impredicative",
    boxed
)]
pub fn inductive_is_impredicative_ex(v: &InductiveVal) -> bool {
    v.is_impredicative()
}
/// `InductiveVal.isKEx v`.
#[lean_obj::lean_export("Lean.InductiveVal.isKEx", symbol = "lean_inductive_val_is_k", boxed)]
pub fn inductive_is_k_ex(v: &InductiveVal) -> bool {
    v.is_k()
}
/// `InductiveVal.hasProjectionsEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.hasProjectionsEx",
    symbol = "lean_inductive_val_has_projections",
    boxed
)]
pub fn inductive_has_projections_ex(v: &InductiveVal) -> bool {
    v.has_projections()
}
/// `InductiveVal.hasEtaEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.hasEtaEx",
    symbol = "lean_inductive_val_has_eta",
    boxed
)]
pub fn inductive_has_eta_ex(v: &InductiveVal) -> bool {
    v.has_eta()
}
/// `InductiveVal.hasLargeElimEx v`.
#[lean_obj::lean_export(
    "Lean.InductiveVal.hasLargeElimEx",
    symbol = "lean_inductive_val_has_large_elim",
    boxed
)]
pub fn inductive_has_large_elim_ex(v: &InductiveVal) -> bool {
    v.has_large_elim()
}
/// `InductiveVal.numCtors v`.
#[lean_obj::lean_export("Lean.InductiveVal.numCtors", boxed)]
pub fn num_ctors(v: &InductiveVal) -> Nat {
    Nat::from_u64(v.ctors().iter().count() as u64)
}
/// `InductiveVal.isNested v`.
#[lean_obj::lean_export("Lean.InductiveVal.isNested", boxed)]
pub fn is_nested(v: &InductiveVal) -> bool {
    !v.num_nested().is_zero()
}
/// `InductiveVal.numTypeFormers v`.
#[lean_obj::lean_export("Lean.InductiveVal.numTypeFormers", boxed)]
pub fn num_type_formers(v: &InductiveVal) -> Nat {
    Nat::from_u64(v.all().iter().count() as u64).add(v.num_nested())
}
/// `mkConstructorValEx` (`lean_mk_constructor_val`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkConstructorValEx", symbol = "lean_mk_constructor_val", boxed)]
pub fn mk_constructor_val_ex(
    n: Name,
    level_params: List<Name>,
    ty: Expr,
    induct: Name,
    cidx: Nat,
    num_params: Nat,
    num_fields: Nat,
    is_unsafe: bool,
) -> ConstructorVal {
    ConstructorVal::mk(
        ConstantVal::mk(n, level_params, ty),
        induct,
        cidx,
        num_params,
        num_fields,
        is_unsafe,
    )
}
/// `ConstructorVal.isUnsafeEx v`.
#[lean_obj::lean_export(
    "Lean.ConstructorVal.isUnsafeEx",
    symbol = "lean_constructor_val_is_unsafe",
    boxed
)]
pub fn constructor_is_unsafe_ex(v: &ConstructorVal) -> bool {
    let v = v.clone();
    v.is_unsafe()
}
/// `mkRecursorValEx` (`lean_mk_recursor_val`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.mkRecursorValEx", symbol = "lean_mk_recursor_val", boxed)]
pub fn mk_recursor_val_ex(
    n: Name,
    level_params: List<Name>,
    ty: Expr,
    all: List<Name>,
    num_params: Nat,
    num_indices: Nat,
    num_motives: Nat,
    num_minors: Nat,
    rules: List<RecursorRule>,
    k: bool,
    is_unsafe: bool,
) -> RecursorVal {
    RecursorVal::mk(
        ConstantVal::mk(n, level_params, ty),
        all,
        num_params,
        num_indices,
        num_motives,
        num_minors,
        rules,
        k,
        is_unsafe,
    )
}
/// `RecursorVal.kEx v`.
#[lean_obj::lean_export("Lean.RecursorVal.kEx", symbol = "lean_recursor_k", boxed)]
pub fn recursor_k_ex(v: &RecursorVal) -> bool {
    let v = v.clone();
    v.k()
}
/// `RecursorVal.isUnsafeEx v`.
#[lean_obj::lean_export(
    "Lean.RecursorVal.isUnsafeEx",
    symbol = "lean_recursor_is_unsafe",
    boxed
)]
pub fn recursor_is_unsafe_ex(v: &RecursorVal) -> bool {
    let v = v.clone();
    v.is_unsafe()
}
/// `RecursorVal.getMajorIdx v`.
#[lean_obj::lean_export("Lean.RecursorVal.getMajorIdx", boxed)]
pub fn get_major_idx(v: &RecursorVal) -> Nat {
    get_first_index_idx(v).add(v.num_indices())
}
/// `RecursorVal.getFirstIndexIdx v`.
#[lean_obj::lean_export("Lean.RecursorVal.getFirstIndexIdx", boxed)]
pub fn get_first_index_idx(v: &RecursorVal) -> Nat {
    get_first_minor_idx(v).add(v.num_minors())
}
/// `RecursorVal.getFirstMinorIdx v`.
#[lean_obj::lean_export("Lean.RecursorVal.getFirstMinorIdx", boxed)]
pub fn get_first_minor_idx(v: &RecursorVal) -> Nat {
    v.num_params().add(v.num_motives())
}
/// `mkQuotValEx` (`lean_mk_quot_val`).
#[lean_obj::lean_export("Lean.mkQuotValEx", symbol = "lean_mk_quot_val", boxed, repr(x3 = u8))]
pub fn mk_quot_val_ex(n: Name, level_params: List<Name>, ty: Expr, kind: QuotKind) -> QuotVal {
    QuotVal::mk(ConstantVal::mk(n, level_params, ty), kind)
}

fn constant_val(c: &ConstantInfo) -> &ConstantVal {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val(),
        _ => unreachable!(),
    }
}
/// `ConstantInfo.toConstantVal c`.
#[lean_obj::lean_export("Lean.ConstantInfo.toConstantVal", boxed)]
pub fn to_constant_val(c: &ConstantInfo) -> ConstantVal {
    constant_val(c).clone()
}
/// `ConstantInfo.isUnsafe c`.
#[lean_obj::lean_export("Lean.ConstantInfo.isUnsafe", boxed)]
pub fn is_unsafe(c: &ConstantInfo) -> bool {
    match c.view() {
        ConstantInfoView::DefnInfo { val } => val.safety() == DefinitionSafety::Unsafe,
        ConstantInfoView::AxiomInfo { val } => val.is_unsafe(),
        ConstantInfoView::OpaqueInfo { val } => val.is_unsafe(),
        ConstantInfoView::InductInfo { val } => val.is_unsafe(),
        ConstantInfoView::CtorInfo { val } => val.is_unsafe(),
        ConstantInfoView::RecInfo { val } => val.is_unsafe(),
        _ => false,
    }
}
/// `ConstantInfo.isPartial c`.
#[lean_obj::lean_export("Lean.ConstantInfo.isPartial", boxed)]
pub fn is_partial(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::DefnInfo { val } if val.safety() == DefinitionSafety::Partial)
}
/// `ConstantInfo.name c`.
#[lean_obj::lean_export("Lean.ConstantInfo.name", boxed)]
pub fn ci_name(c: &ConstantInfo) -> Name {
    constant_val(c).name().clone()
}
/// `ConstantInfo.levelParams c`.
#[lean_obj::lean_export("Lean.ConstantInfo.levelParams", boxed)]
pub fn level_params(c: &ConstantInfo) -> List<Name> {
    constant_val(c).level_params().clone()
}
/// `ConstantInfo.numLevelParams c`.
#[lean_obj::lean_export("Lean.ConstantInfo.numLevelParams", boxed)]
pub fn num_level_params(c: &ConstantInfo) -> Nat {
    Nat::from_u64(constant_val(c).level_params().iter().count() as u64)
}
/// `ConstantInfo.type c`.
#[lean_obj::lean_export("Lean.ConstantInfo.type", boxed)]
pub fn ci_type(c: &ConstantInfo) -> Expr {
    constant_val(c).r#type().clone()
}
/// `ConstantInfo.value? c allowOpaque`.
#[lean_obj::lean_export("Lean.ConstantInfo.value?", boxed)]
pub fn value_q(c: ConstantInfo, allow_opaque: bool) -> LOption<Expr> {
    LOption::from_option(match c.view() {
        ConstantInfoView::DefnInfo { val } => Some(val.value().clone()),
        ConstantInfoView::ThmInfo { val } if allow_opaque => Some(val.value().clone()),
        ConstantInfoView::OpaqueInfo { val } if allow_opaque => Some(val.value().clone()),
        _ => None,
    })
}
/// `ConstantInfo.hasValue c allowOpaque`.
#[lean_obj::lean_export("Lean.ConstantInfo.hasValue", boxed)]
pub fn has_value(c: &ConstantInfo, allow_opaque: bool) -> bool {
    match c.view() {
        ConstantInfoView::DefnInfo { .. } => true,
        ConstantInfoView::ThmInfo { .. } | ConstantInfoView::OpaqueInfo { .. } => allow_opaque,
        _ => false,
    }
}
/// `ConstantInfo.value! c allowOpaque`; no value is one of the source's `panic!`s
/// (Lean/Declaration.lean:485-487), returning `default`. The entry is held compiled: the fallback
/// must not call the compiled `value!`, which is this function once held entries are on.
#[lean_obj::lean_export("Lean.ConstantInfo.value!", boxed)]
pub fn value_bang(c: &ConstantInfo, allow_opaque: bool) -> Expr {
    let no_value = |line: u64, col: u64, msg: &str| {
        crate::data::panic::panic_with_pos(
            super::expr_consts::inst_inhabited_expr(),
            "Lean.Declaration",
            "Lean.ConstantInfo.value!",
            line,
            col,
            msg,
        )
    };
    match c.view() {
        ConstantInfoView::DefnInfo { val } => val.value().clone(),
        ConstantInfoView::ThmInfo { val } if allow_opaque => val.value().clone(),
        ConstantInfoView::OpaqueInfo { val } if allow_opaque => val.value().clone(),
        ConstantInfoView::ThmInfo { .. } => no_value(485, 62, "declaration with value expected"),
        ConstantInfoView::OpaqueInfo { .. } => no_value(486, 62, "declaration with value expected"),
        _ => no_value(
            487,
            31,
            &format!(
                "declaration with value expected, but {} has none",
                crate::data::panic::name_str(&ci_name(c))
            ),
        ),
    }
}
/// `ConstantInfo.hints c`: a definition's, else `opaque`.
#[lean_obj::lean_export("Lean.ConstantInfo.hints", boxed)]
pub fn hints(c: &ConstantInfo) -> ReducibilityHints {
    match c.view() {
        ConstantInfoView::DefnInfo { val } => val.hints().clone(),
        _ => ReducibilityHints::opaque(),
    }
}
/// `ConstantInfo.isCtor`.
#[lean_obj::lean_export("Lean.ConstantInfo.isCtor", boxed)]
pub fn is_ctor(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::CtorInfo { .. })
}
/// `ConstantInfo.isAxiom`.
#[lean_obj::lean_export("Lean.ConstantInfo.isAxiom", boxed)]
pub fn is_axiom(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::AxiomInfo { .. })
}
/// `ConstantInfo.isInductive`.
#[lean_obj::lean_export("Lean.ConstantInfo.isInductive", boxed)]
pub fn is_inductive(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::InductInfo { .. })
}
/// `ConstantInfo.isDefinition`.
#[lean_obj::lean_export("Lean.ConstantInfo.isDefinition", boxed)]
pub fn is_definition(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::DefnInfo { .. })
}
/// `ConstantInfo.isTheorem`.
#[lean_obj::lean_export("Lean.ConstantInfo.isTheorem", boxed)]
pub fn is_theorem(c: &ConstantInfo) -> bool {
    matches!(c.view(), ConstantInfoView::ThmInfo { .. })
}
/// `ConstantInfo.inductiveVal! c`; not an inductive is the source's `panic!`
/// (Lean/Declaration.lean:515), returning `default` (held compiled: see `value_bang`).
#[lean_obj::lean_export("Lean.ConstantInfo.inductiveVal!", boxed)]
pub fn inductive_val_bang(c: &ConstantInfo) -> InductiveVal {
    match c.view() {
        ConstantInfoView::InductInfo { val } => val.clone(),
        _ => crate::data::panic::panic_with_pos(
            ::lean_types::lean::declaration::lean_inst_inhabited_inductive_val_default::<
                crate::data::derive_rt::Rt,
            >(),
            "Lean.Declaration",
            "Lean.ConstantInfo.inductiveVal!",
            515,
            9,
            "Expected a `ConstantInfo.inductInfo`.",
        ),
    }
}
/// `ConstantInfo.all c`: the declarations of its mutual block.
#[lean_obj::lean_export("Lean.ConstantInfo.all", boxed)]
pub fn all(c: &ConstantInfo) -> List<Name> {
    match c.view() {
        ConstantInfoView::InductInfo { val } => val.all().clone(),
        ConstantInfoView::DefnInfo { val } => val.all().clone(),
        ConstantInfoView::ThmInfo { val } => val.all().clone(),
        ConstantInfoView::OpaqueInfo { val } => val.all().clone(),
        _ => List::from_vec(vec![ci_name(c)]),
    }
}
/// `mkRecName declName`.
#[lean_obj::lean_export("Lean.mkRecName")]
pub fn mk_rec_name(n: Name) -> Name {
    Name::str(n, super::closed::REC.get().clone())
}

/// `RecursorVal.getMajorInduct v`: the head constant of the major premise's type (the binder at
/// `getMajorIdx`); an unexpected type shape panics as the original does.
#[lean_obj::lean_export("Lean.RecursorVal.getMajorInduct")]
pub fn recursor_get_major_induct(v: lean_types::lean::declaration::RecursorVal) -> Name {
    use lean_types::lean::declaration::RecursorValApi;
    use lean_types::lean::expr::ExprView;
    let idx = [
        v.num_params(),
        v.num_motives(),
        v.num_minors(),
        v.num_indices(),
    ]
    .iter()
    .try_fold(0usize, |acc, n| n.to_u64().map(|n| acc + n as usize));
    let found = idx.and_then(|idx| {
        let mut e = v.to_constant_val().r#type().clone();
        for _ in 0..idx {
            e = match e.view() {
                ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
                _ => return None,
            };
        }
        let d = match e.view() {
            ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
                binder_type.clone()
            }
            _ => return None,
        };
        match crate::data::vocab::expr::get_app_fn(&d).view() {
            ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
            _ => None,
        }
    });
    match found {
        Some(n) => n,
        // The panicking cases, through `go` as the original does.
        None => {
            recursor_get_major_induct_go(get_major_idx(&v), v.to_constant_val().r#type().clone())
        }
    }
}

/// `RecursorVal.getMajorInduct.go n e` (Declaration.lean:385): under `n` binders,
/// `e.bindingDomain!.getAppFn.constName!` (each `!` panicking as Lean's does).
#[lean_obj::lean_export("_private.Lean.Declaration.0.Lean.RecursorVal.getMajorInduct.go")]
pub fn recursor_get_major_induct_go(n: lean_obj::Nat, e: lean_types::lean::expr::Expr) -> Name {
    use crate::data::vocab::expr::{
        binding_body_bang, binding_domain_bang, const_name_bang, get_app_fn,
    };
    let (mut n, mut e) = (n, e);
    loop {
        if n == lean_obj::Nat::small(0) {
            return const_name_bang(&get_app_fn(&binding_domain_bang(&e)));
        }
        n = n.sub(&lean_obj::Nat::small(1));
        e = binding_body_bang(&e);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_reducibilityhints_compare_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ReducibilityHints_compare___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ReducibilityHints.instOrd", module = "Lean.Declaration")] pub c_l_lean_reducibilityhints_instord "Lean.ReducibilityHints.instOrd" = { obj(p_l_lean_reducibilityhints_compare_boxed_0()) } }
}
