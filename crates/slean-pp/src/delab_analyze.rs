//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`
//! (Copyright (c) 2021 Microsoft Corporation, Apache 2.0; see NOTICE): the MetaM helpers the
//! delaborator and the analysis share (`returnsPi`, `isSimpleHOFun`, `isType2Type`, `isFOLike`,
//! `isIdLike`, `isStructureInstance`, and `TopDownAnalyze`'s predicates on expressions).
//! `isDefEqAssigning` and `checkpointDefEq` (a Meta configuration change) and the analysis itself
//! (`AnalyzeM`) stay compiled.

use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    let mut n = Name::anonymous();
    for p in parts {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    n
}

/// `returnsPi motive`: the body under the motive's lambdas is a `∀` (`lambdaTelescope` without
/// whnf or annotation cleanup: instantiating the bound variables keeps the head constructor).
pub fn returns_pi(motive: &Expr) -> bool {
    let mut e = motive.clone();
    loop {
        let next = match e.view() {
            ExprView::Lam { body, .. } => body.clone(),
            ExprView::ForallE { .. } => return true,
            _ => return false,
        };
        e = next;
    }
}

/// `isNonConstFun motive`.
pub fn is_non_const_fun(motive: &Expr) -> bool {
    match motive.view() {
        ExprView::Lam { body, .. } => is_non_const_fun(body),
        _ => lean_calls::lean::expr::has_loose_b_vars(motive),
    }
}

/// `isSimpleHOFun motive`.
pub fn is_simple_ho_fun(motive: &Expr) -> bool {
    !returns_pi(motive) && !is_non_const_fun(motive)
}

/// `isType2Type motive`: its type is `Sort u → Sort v`.
pub fn is_type2_type(m: &mut MetaM<'_>, motive: &Expr) -> R<bool> {
    let ty = lean_calls::lean::meta::basic::infer_type(m, motive.clone())?;
    Ok(match ty.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            matches!(binder_type.view(), ExprView::Sort { .. })
                && matches!(body.view(), ExprView::Sort { .. })
        }
        _ => false,
    })
}

/// `isFOLike motive`: its head is a free variable or a constant.
pub fn is_fo_like(motive: &Expr) -> bool {
    let f = lean_calls::lean::expr::get_app_fn(motive);
    matches!(f.view(), ExprView::Fvar { .. } | ExprView::Const { .. })
}

/// `isIdLike arg`: `fun x => x`.
pub fn is_id_like(arg: &Expr) -> bool {
    match arg.view() {
        ExprView::Lam { body, .. } => matches!(body.view(), ExprView::Bvar { .. }),
        _ => false,
    }
}

/// `isStructureInstance e`: a constructor application of a structure.
pub fn is_structure_instance(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    use lean_types::lean::declaration::ConstructorValApi;
    let s = lean_calls::lean::meta::ctor_recognizer::is_constructor_app_q(m, e.clone())?;
    Ok(match s.get() {
        Some(s) => {
            let env = m.inner().with_state(|st| {
                use lean_types::lean::core_m::StateApi as _;
                st.env().clone()
            });
            lean_calls::lean::structure::is_structure(env, s.induct().clone())
        }
        None => false,
    })
}

/// Whether `e` has a metavariable `p` accepts (`Expr.findMVar? e p |>.isSome`).
fn exists_mvar(e: &Expr, p: &dyn Fn(&lean_types::lean::expr::MVarId) -> bool) -> bool {
    if !lean_types::expr_data::ExprDataApi::has_expr_mvar(e) {
        return false;
    }
    match e.view() {
        ExprView::Proj { r#struct, .. } => exists_mvar(r#struct, p),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => exists_mvar(binder_type, p) || exists_mvar(body, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => exists_mvar(r#type, p) || exists_mvar(value, p) || exists_mvar(body, p),
        ExprView::App { r#fn, arg } => exists_mvar(r#fn, p) || exists_mvar(arg, p),
        ExprView::Mdata { expr, .. } => exists_mvar(expr, p),
        ExprView::Mvar { mvar_id } => p(mvar_id),
        _ => false,
    }
}

fn exists_level_mvar_in_level(
    l: &Level,
    p: &dyn Fn(&lean_types::lean::level::LevelMVarId) -> bool,
) -> bool {
    if !lean_calls::lean::level::has_m_var_ex(l.clone()) {
        return false;
    }
    match l.view() {
        LevelView::Succ { a0: a } => exists_level_mvar_in_level(a, p),
        LevelView::Max { a0: a, a1: b } | LevelView::Imax { a0: a, a1: b } => {
            exists_level_mvar_in_level(a, p) || exists_level_mvar_in_level(b, p)
        }
        LevelView::Mvar { a0: id } => p(id),
        _ => false,
    }
}

/// Whether `e` has a universe metavariable `p` accepts (`Expr.findLevelMVar? e p |>.isSome`).
fn exists_level_mvar(e: &Expr, p: &dyn Fn(&lean_types::lean::level::LevelMVarId) -> bool) -> bool {
    if !lean_types::expr_data::ExprDataApi::has_level_mvar(e) {
        return false;
    }
    match e.view() {
        ExprView::Sort { u } => exists_level_mvar_in_level(u, p),
        ExprView::Const { us, .. } => us.iter().any(|l| exists_level_mvar_in_level(l, p)),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => exists_level_mvar(binder_type, p) || exists_level_mvar(body, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            exists_level_mvar(r#type, p)
                || exists_level_mvar(value, p)
                || exists_level_mvar(body, p)
        }
        ExprView::App { r#fn, arg } => exists_level_mvar(r#fn, p) || exists_level_mvar(arg, p),
        ExprView::Mdata { expr, .. } => exists_level_mvar(expr, p),
        ExprView::Proj { r#struct, .. } => exists_level_mvar(r#struct, p),
        _ => false,
    }
}

/// `TopDownAnalyze.hasMVarAtCurrDepth e`: a metavariable declared at the current depth.
pub fn has_mvar_at_curr_depth(m: &MetaM<'_>, e: &Expr) -> bool {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::{MetavarContextApi, MetavarDeclApi};
    let mctx = m.with_state(|s| s.mctx().clone());
    let depth = mctx.depth().clone();
    exists_mvar(
        e,
        &|id| match lean_calls::lean::metavar_context::find_decl_q(&mctx, id).get() {
            Some(d) => *d.depth() == depth,
            None => false,
        },
    )
}

/// `TopDownAnalyze.hasLevelMVarAtCurrDepth e`.
pub fn has_level_mvar_at_curr_depth(m: &MetaM<'_>, e: &Expr) -> bool {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi;
    let mctx = m.with_state(|s| s.mctx().clone());
    let depth = mctx.depth().clone();
    exists_level_mvar(e, &|id| {
        lean_calls::lean::metavar_context::find_level_depth_q(&mctx, id).get() == Some(&depth)
    })
}

/// `TopDownAnalyze.valUnknown e` (private).
pub fn val_unknown(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let e = {
        use slean_meta::basic::MetaOps;
        m.instantiate_mvars(e.clone())
    };
    Ok(has_mvar_at_curr_depth(m, &e))
}

/// `TopDownAnalyze.typeUnknown e` (private).
pub fn type_unknown(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let ty = lean_calls::lean::meta::basic::infer_type(m, e.clone())?;
    val_unknown(m, &ty)
}

/// `TopDownAnalyze.isHBinOp e`: a heterogeneous binary operator application with six arguments.
pub fn is_h_bin_op(e: &Expr) -> bool {
    if lean_calls::lean::expr::get_app_num_args(e) != Nat::small(6) {
        return false;
    }
    let f = lean_calls::lean::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return false;
    };
    const OPS: [&[&str]; 13] = [
        &["HOr", "hOr"],
        &["HXor", "hXor"],
        &["HAnd", "hAnd"],
        &["HAppend", "hAppend"],
        &["HOrElse", "hOrElse"],
        &["HAndThen", "hAndThen"],
        &["HAdd", "hAdd"],
        &["HSub", "hSub"],
        &["HMul", "hMul"],
        &["HDiv", "hDiv"],
        &["HMod", "hMod"],
        &["HShiftLeft", "hShiftLeft"],
        &["HShiftRight"],
    ];
    OPS.iter().any(|op| name(op) == *decl_name)
}

/// `TopDownAnalyze.isHigherOrder type`: `∀ xs, Sort u` with at least one binder.
pub fn is_higher_order(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    use slean_meta::basic::MetaOps;
    m.forall_telescope_reducing(ty.clone(), false, false, |_, xs, b| {
        Ok(!xs.is_empty() && matches!(b.view(), ExprView::Sort { .. }))
    })
}

/// `TopDownAnalyze.isFunLike e`: its type has at least one binder (after reduction).
pub fn is_fun_like(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    use slean_meta::basic::MetaOps;
    let ty = lean_calls::lean::meta::basic::infer_type(m, e.clone())?;
    m.forall_telescope_reducing(ty, false, false, |_, xs, _| Ok(!xs.is_empty()))
}

/// `TopDownAnalyze.isSubstLike e`: `Eq.ndrec` or `Eq.rec` with six arguments.
pub fn is_subst_like(e: &Expr) -> bool {
    lean_calls::lean::expr::is_app_of_arity(e, &name(&["Eq", "ndrec"]), Nat::small(6))
        || lean_calls::lean::expr::is_app_of_arity(e, &name(&["Eq", "rec"]), Nat::small(6))
}

/// `TopDownAnalyze.nameNotRoundtrippable.containsNum`.
fn contains_num(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, .. } => contains_num(pre),
        NameView::Num { .. } => true,
        NameView::Anonymous => false,
    }
}

/// `TopDownAnalyze.nameNotRoundtrippable n`.
pub fn name_not_roundtrippable(n: &Name) -> bool {
    lean_calls::init::prelude::has_macro_scopes(n)
        || lean_calls::lean::private_name::is_private_name(n)
        || contains_num(n)
}

/// `TopDownAnalyze.mvarName mvar`: the metavariable's user name.
pub fn mvar_name(m: &mut MetaM<'_>, mvar: &Expr) -> R<Name> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let id = lean_calls::lean::expr::mvar_id_bang(mvar);
    let decl = lean_calls::lean::meta::basic::m_var_id_get_decl(m, id)?;
    Ok(decl.user_name().clone())
}

/// `TopDownAnalyze.containsBadMax l`: a `max`/`imax` of two levels with parameters.
pub fn contains_bad_max(l: &Level) -> bool {
    match l.view() {
        LevelView::Succ { a0: a } => contains_bad_max(a),
        LevelView::Max { a0: a, a1: b } | LevelView::Imax { a0: a, a1: b } => {
            (lean_calls::lean::level::has_param_ex(a.clone())
                && lean_calls::lean::level::has_param_ex(b.clone()))
                || contains_bad_max(a)
                || contains_bad_max(b)
        }
        _ => false,
    }
}

/// Port entries of `TopDownAnalyze`'s helpers.
pub mod entries {
    use super::*;

    /// `returnsPi`.
    pub fn returns_pi(_m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        Ok(super::returns_pi(&motive))
    }
    /// `isNonConstFun`.
    pub fn is_non_const_fun(_m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        Ok(super::is_non_const_fun(&motive))
    }
    /// `isSimpleHOFun`.
    pub fn is_simple_ho_fun(_m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        Ok(super::is_simple_ho_fun(&motive))
    }
    /// `isType2Type`.
    pub fn is_type2_type(m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        super::is_type2_type(m, &motive)
    }
    /// `isFOLike`.
    pub fn is_fo_like(_m: &mut MetaM<'_>, motive: Expr) -> R<bool> {
        Ok(super::is_fo_like(&motive))
    }
    /// `isIdLike`.
    pub fn is_id_like(arg: &Expr) -> bool {
        super::is_id_like(arg)
    }
    /// `isStructureInstance`.
    pub fn is_structure_instance(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_structure_instance(m, &e)
    }
    /// `TopDownAnalyze.hasMVarAtCurrDepth`.
    pub fn has_mvar_at_curr_depth(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        Ok(super::has_mvar_at_curr_depth(m, &e))
    }
    /// `TopDownAnalyze.hasLevelMVarAtCurrDepth`.
    pub fn has_level_mvar_at_curr_depth(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        Ok(super::has_level_mvar_at_curr_depth(m, &e))
    }
    /// `TopDownAnalyze.isHBinOp`.
    pub fn is_h_bin_op(e: &Expr) -> bool {
        super::is_h_bin_op(e)
    }
    /// `TopDownAnalyze.isHigherOrder`.
    pub fn is_higher_order(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
        super::is_higher_order(m, &ty)
    }
    /// `TopDownAnalyze.isFunLike`.
    pub fn is_fun_like(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_fun_like(m, &e)
    }
    /// `TopDownAnalyze.isSubstLike`.
    pub fn is_subst_like(e: &Expr) -> bool {
        super::is_subst_like(e)
    }
    /// `TopDownAnalyze.nameNotRoundtrippable`.
    pub fn name_not_roundtrippable(n: &Name) -> bool {
        super::name_not_roundtrippable(n)
    }
    /// `TopDownAnalyze.mvarName`.
    pub fn mvar_name(m: &mut MetaM<'_>, mvar: Expr) -> R<Name> {
        super::mvar_name(m, &mvar)
    }
    /// `TopDownAnalyze.containsBadMax`.
    pub fn contains_bad_max(l: &Level) -> bool {
        super::contains_bad_max(l)
    }
}
