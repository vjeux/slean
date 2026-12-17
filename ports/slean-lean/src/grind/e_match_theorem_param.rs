//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.EMatchTheoremParam`
//! (Lean/Meta/Tactic/Grind/EMatchTheoremParam.lean), the syntax builders (tactic-meta track):
//! a global E-matching theorem as a `grind` lemma, `grind` parameter or `instantiate` parameter
//! (`globalDeclToGrindLemmaSyntax`, `toGrindParam`, `globalDeclToGrindParamSyntax`,
//! `toInstantiateParam`, `globalDeclToInstantiateParamSyntax`). The quotations are built as the
//! compiled code builds them. `getLocalTheoremAnchors` is in `split_anchor`.

use crate::grind::handles::Res;
use crate::name;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, TSyntax};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheoremKind, EMatchTheoremKindView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    K_LEMMA = "Lean.Parser.Tactic.grindLemma",
    K_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin",
    K_PARAM = "Lean.Parser.Tactic.grindParam",
    K_THM = "Lean.Parser.Tactic.Grind.thm",
    K_NULL = "null",
    K_MOD = "Lean.Parser.Attr.grindMod",
    K_EQ = "Lean.Parser.Attr.grindEq",
    K_GEN = "Lean.Parser.Attr.grindGen",
    K_EQ_RHS = "Lean.Parser.Attr.grindEqRhs",
    K_EQ_BOTH = "Lean.Parser.Attr.grindEqBoth",
    K_EQ_BWD = "Lean.Parser.Attr.grindEqBwd",
    K_FWD = "Lean.Parser.Attr.grindFwd",
    K_BWD = "Lean.Parser.Attr.grindBwd",
    K_LR = "Lean.Parser.Attr.grindLR",
    K_RL = "Lean.Parser.Attr.grindRL",
    K_USR = "Lean.Parser.Attr.grindUsr",
    K_PATTERN_IGNORE = "patternIgnore",
    K_GROUP = "group",
    K_TOKEN_FWD = "token.→",
    K_TOKEN_BWD = "token.←",
    K_TOKEN_LR = "token.=>",
    K_TOKEN_RL = "token.<=",
}

fn node(i: &SourceInfo, kind: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(i.clone(), kind.clone(), LArray::from_vec(args))
}

fn atom(i: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(i.clone(), LString::new(s))
}

/// `(grindGen)?`.
fn opt_gen(i: &SourceInfo, g: bool) -> Syntax {
    let args = if g {
        vec![node(i, K_GEN.get(), vec![atom(i, "gen")])]
    } else {
        vec![]
    };
    node(i, K_NULL.get(), args)
}

/// `patternIgnore(tok <|> …)` as the quotation of `tok` builds it.
fn pattern_token(i: &SourceInfo, kind: &Name, tok: &str) -> Syntax {
    node(
        i,
        K_PATTERN_IGNORE.get(),
        vec![node(i, kind, vec![atom(i, tok)])],
    )
}

/// `globalDeclToGrindLemmaSyntax declName kind minIndexable`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheoremParam.0.Lean.Meta.Grind.globalDeclToGrindLemmaSyntax",
    boxed
)]
pub fn global_decl_to_grind_lemma_syntax(
    m: &mut MetaM<'_>,
    decl_name: Name,
    kind: &EMatchTheoremKind,
    min_indexable: bool,
) -> Res<TSyntax> {
    use lean_types::OptionApi as _;
    let unresolve = |m: &mut MetaM<'_>, n: Name| {
        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(m, &n, false)
    };
    let eqn = crate::meta::eqns::exports::is_eqn_thm_q(m.inner_mut(), &decl_name)?;
    let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
    let i = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    if let Some(eqn) = eqn.get().cloned() {
        let n = unresolve(m, eqn)?;
        let decl =
            Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj());
        let stx = node(
            &i,
            K_LEMMA.get(),
            vec![node(&i, K_NULL.get(), vec![]), decl],
        );
        return Ok(TSyntax::from_obj(stx.into_obj()));
    }
    let n = unresolve(m, decl_name)?;
    let decl = Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj());
    // The modifier (`none` for a bare declaration) and whether it is `grindLemmaMin` (`! …`).
    let (modifier, min): (Option<Syntax>, bool) = match kind.view() {
        EMatchTheoremKindView::EqLhs { r#gen: g } => (
            Some(node(&i, K_EQ.get(), vec![atom(&i, "="), opt_gen(&i, g)])),
            false,
        ),
        EMatchTheoremKindView::EqRhs { r#gen: g } => (
            Some(node(
                &i,
                K_EQ_RHS.get(),
                vec![atom(&i, "="), atom(&i, "_"), opt_gen(&i, g)],
            )),
            false,
        ),
        EMatchTheoremKindView::EqBoth { r#gen: g } => (
            Some(node(
                &i,
                K_EQ_BOTH.get(),
                vec![atom(&i, "_"), atom(&i, "="), atom(&i, "_"), opt_gen(&i, g)],
            )),
            false,
        ),
        EMatchTheoremKindView::EqBwd => (
            Some(node(
                &i,
                K_EQ_BWD.get(),
                vec![node(
                    &i,
                    K_PATTERN_IGNORE.get(),
                    vec![node(&i, K_GROUP.get(), vec![atom(&i, "←"), atom(&i, "=")])],
                )],
            )),
            false,
        ),
        EMatchTheoremKindView::User => (Some(node(&i, K_USR.get(), vec![atom(&i, "usr")])), false),
        EMatchTheoremKindView::Bwd { r#gen: g } => (
            Some(node(
                &i,
                K_BWD.get(),
                vec![pattern_token(&i, K_TOKEN_BWD.get(), "←"), opt_gen(&i, g)],
            )),
            min_indexable,
        ),
        EMatchTheoremKindView::Fwd => (
            Some(node(
                &i,
                K_FWD.get(),
                vec![pattern_token(&i, K_TOKEN_FWD.get(), "→")],
            )),
            min_indexable,
        ),
        EMatchTheoremKindView::LeftRight => (
            Some(node(
                &i,
                K_LR.get(),
                vec![pattern_token(&i, K_TOKEN_LR.get(), "=>")],
            )),
            min_indexable,
        ),
        EMatchTheoremKindView::RightLeft => (
            Some(node(
                &i,
                K_RL.get(),
                vec![pattern_token(&i, K_TOKEN_RL.get(), "<=")],
            )),
            min_indexable,
        ),
        EMatchTheoremKindView::Default { r#gen: g } => (
            g.then(|| node(&i, K_GEN.get(), vec![atom(&i, "gen")])),
            min_indexable,
        ),
    };
    let mods = node(
        &i,
        K_NULL.get(),
        modifier
            .map(|md| vec![node(&i, K_MOD.get(), vec![md])])
            .unwrap_or_default(),
    );
    let stx = if min {
        node(&i, K_LEMMA_MIN.get(), vec![atom(&i, "!"), mods, decl])
    } else {
        node(&i, K_LEMMA.get(), vec![mods, decl])
    };
    Ok(TSyntax::from_obj(stx.into_obj()))
}

/// `toGrindParam stx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheoremParam.0.Lean.Meta.Grind.toGrindParam"
)]
pub fn to_grind_param(stx: TSyntax) -> TSyntax {
    let stx = Syntax::from_obj(stx.into_obj());
    TSyntax::from_obj(
        Syntax::node(
            SourceInfo::none(),
            K_PARAM.get().clone(),
            LArray::from_vec(vec![stx]),
        )
        .into_obj(),
    )
}

/// `globalDeclToGrindParamSyntax declName kind minIndexable`.
#[lean_obj::lean_export("Lean.Meta.Grind.globalDeclToGrindParamSyntax", boxed)]
pub fn global_decl_to_grind_param_syntax(
    m: &mut MetaM<'_>,
    decl_name: Name,
    kind: &EMatchTheoremKind,
    min_indexable: bool,
) -> Res<TSyntax> {
    Ok(to_grind_param(global_decl_to_grind_lemma_syntax(
        m,
        decl_name,
        kind,
        min_indexable,
    )?))
}

/// `toInstantiateParam stx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheoremParam.0.Lean.Meta.Grind.toInstantiateParam"
)]
pub fn to_instantiate_param(stx: TSyntax) -> TSyntax {
    let stx = Syntax::from_obj(stx.into_obj());
    TSyntax::from_obj(
        Syntax::node(
            SourceInfo::none(),
            K_THM.get().clone(),
            LArray::from_vec(vec![stx]),
        )
        .into_obj(),
    )
}

/// `globalDeclToInstantiateParamSyntax declName kind minIndexable`.
#[lean_obj::lean_export("Lean.Meta.Grind.globalDeclToInstantiateParamSyntax", boxed)]
pub fn global_decl_to_instantiate_param_syntax(
    m: &mut MetaM<'_>,
    decl_name: Name,
    kind: &EMatchTheoremKind,
    min_indexable: bool,
) -> Res<TSyntax> {
    Ok(to_instantiate_param(global_decl_to_grind_lemma_syntax(
        m,
        decl_name,
        kind,
        min_indexable,
    )?))
}
