//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Cases.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the `[grind cases]` type set (`CasesTypes`), its attribute
//! validation, and grind's `cases` tactic (a `casesOn` application with one goal per minor
//! premise, the major premise and its indices hidden as implementation details).
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::Res;
use crate::grind::meta_calls::is_proof;
use crate::grind::meta_calls::is_prop;
use crate::grind::meta_calls::{infer_type, whnf};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal};
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::tactic::grind::extension::{CasesTypes, CasesTypesApi};
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};

name! {
    AND = "And",
    EXISTS = "Exists",
    TRUE = "True",
    FALSE = "False",
    UNIT = "Unit",
    EMPTY = "Empty",
    GRIND_CASES = "grind.cases",
    X = "x",
    H = "h",
}

/// `isBuiltinEagerCases declName`: `And`, `Exists`, `True`, `False`, `Unit` or `Empty`.
#[lean_obj::lean_export("Lean.Meta.Grind.isBuiltinEagerCases", boxed)]
pub fn is_builtin_eager_cases(decl_name: &Name) -> bool {
    [
        AND.get(),
        EXISTS.get(),
        TRUE.get(),
        FALSE.get(),
        UNIT.get(),
        EMPTY.get(),
    ]
    .contains(&decl_name)
}

fn cases_map(s: &CasesTypes) -> PersistentHashMap<Name, Boxed<bool>> {
    PersistentHashMap::<Name, Boxed<bool>>::cast_ref(s.cases_map()).clone()
}

/// `CasesTypes.contains s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.contains", boxed)]
pub fn cases_types_contains(s: &CasesTypes, decl_name: &Name) -> bool {
    cases_map(s).contains(decl_name)
}

/// `CasesTypes.erase s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.erase", boxed)]
pub fn cases_types_erase(s: CasesTypes, decl_name: &Name) -> CasesTypes {
    let map = cases_map(&s).erase(decl_name);
    CasesTypes::mk(map.into_obj())
}

/// `CasesTypes.find? s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.find?", boxed)]
pub fn cases_types_find_q(s: &CasesTypes, decl_name: &Name) -> LOption<Boxed<bool>> {
    LOption::from_option(cases_map(s).find(decl_name).cloned())
}

/// `CasesTypes.isEagerSplit s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.isEagerSplit", boxed)]
pub fn cases_types_is_eager_split(s: &CasesTypes, decl_name: &Name) -> bool {
    cases_map(s).find(decl_name).is_some_and(|b| b.get()) || is_builtin_eager_cases(decl_name)
}

/// `CasesTypes.isSplit s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.isSplit", boxed)]
pub fn cases_types_is_split(s: &CasesTypes, decl_name: &Name) -> bool {
    cases_map(s).find(decl_name).is_some() || is_builtin_eager_cases(decl_name)
}

/// `isInductive? declName` (`Lean.MonadEnv`).
fn is_inductive_q(m: &mut CoreM<'_>, decl_name: &Name) -> Option<InductiveVal> {
    let env = crate::core::rt::core_m::CoreOps::env(m);
    match crate::env::environment::find_q(env, decl_name.clone(), false)
        .get()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::InductInfo { val }) => Some(val.clone()),
        _ => None,
    }
}

/// `isCasesAttrCandidate? declName eager`: `declName` when it is an inductive type, non-recursive
/// for an eager split.
#[lean_obj::lean_export("Lean.Meta.Grind.isCasesAttrCandidate?", boxed)]
pub fn is_cases_attr_candidate_q(
    m: &mut CoreM<'_>,
    decl_name: Name,
    eager: bool,
) -> Res<LOption<Name>> {
    Ok(match is_inductive_q(m, &decl_name) {
        Some(info) if !info.is_rec() || !eager => LOption::some(decl_name),
        _ => LOption::none(),
    })
}

/// `isCasesAttrCandidate declName eager`.
#[lean_obj::lean_export("Lean.Meta.Grind.isCasesAttrCandidate", boxed)]
pub fn is_cases_attr_candidate(m: &mut CoreM<'_>, decl_name: Name, eager: bool) -> Res<bool> {
    Ok(is_cases_attr_candidate_q(m, decl_name, eager)?
        .get()
        .is_some())
}

/// `isCasesAttrPredicateCandidate? declName eager`.
#[lean_obj::lean_export("Lean.Meta.Grind.isCasesAttrPredicateCandidate?", boxed)]
pub fn is_cases_attr_predicate_candidate_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    eager: bool,
) -> Res<LOption<InductiveVal>> {
    let Some(decl_name) = is_cases_attr_candidate_q(m.inner_mut(), decl_name, eager)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    crate::meta::basic_misc::exports::is_inductive_predicate_q(m, decl_name)
}

/// `validateCasesAttr declName eager`.
#[lean_obj::lean_export("Lean.Meta.Grind.validateCasesAttr", boxed)]
pub fn validate_cases_attr(m: &mut CoreM<'_>, decl_name: Name, eager: bool) -> Res<()> {
    if !is_cases_attr_candidate(m, decl_name.clone(), eager)? {
        let n = crate::data::vocab::message_format::of_const_name_port(decl_name, false);
        let msg = if eager {
            m!(
                "invalid `[grind cases eager]`, `",
                n,
                "` is not a non-recursive inductive datatype or an alias for one"
            )
        } else {
            m!(
                "invalid `[grind cases]`, `",
                n,
                "` is not an inductive datatype or an alias for one"
            )
        };
        return throw_core(m, msg);
    }
    Ok(())
}

/// `CasesTypes.eraseDecl s declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.CasesTypes.eraseDecl", boxed)]
pub fn cases_types_erase_decl(
    m: &mut CoreM<'_>,
    s: CasesTypes,
    decl_name: Name,
) -> Res<CasesTypes> {
    if cases_types_contains(&s, &decl_name) {
        return Ok(cases_types_erase(s, &decl_name));
    }
    ::lean_obj::retype_result(
        crate::grind::extension::throw_not_marked_with_grind_attribute(m, decl_name),
    )
}

/// `ensureNotBuiltinCases declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.ensureNotBuiltinCases", boxed)]
pub fn ensure_not_builtin_cases(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    if is_builtin_eager_cases(&decl_name) {
        let n = crate::data::vocab::message_format::of_const_name_port(decl_name, false);
        return throw_core(
            m,
            m!(
                "`",
                n,
                "` is marked as a built-in case-split for `grind` and cannot be erased"
            ),
        );
    }
    Ok(())
}

/// `isSimpleFVar e` (private): the last local, or a proof.
fn is_simple_fvar(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let ExprView::Fvar { fvar_id } = e.view() else {
        return Ok(false);
    };
    let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id.clone())?;
    // `LocalContext.numIndices` is `decls.size`; Nat subtraction saturates.
    let num_indices = lean_containers::PersistentArrayExt::size(m.lctx().decls());
    if crate::data::vocab::local_context::index(&decl) == Nat::small(num_indices.saturating_sub(1))
    {
        return Ok(true);
    }
    is_prop(m, crate::data::vocab::local_context::ty(&decl))
}

/// `cases.k mvarId fvarId indices`: the `casesOn` application, one new goal per minor premise.
fn cases_k(
    m: &mut MetaM<'_>,
    tag: &Name,
    info: &lean_types::lean::meta::recursor_info::RecursorInfo,
    mvar_id: MVarId,
    fvar_id: FVarId,
    indices: &[FVarId],
) -> Res<List<MVarId>> {
    let indices_expr: Vec<Expr> = indices.iter().map(|f| Expr::fvar(f.clone())).collect();
    let recursor = crate::meta::meta_tactic::induction::exports::mk_recursor_app_prefix(
        m,
        mvar_id.clone(),
        GRIND_CASES.get().clone(),
        fvar_id.clone(),
        info.clone(),
        &LArray::from_vec(indices_expr.clone()),
    )?;
    // `LocalDeclKind.implDetail`.
    let mut lctx = crate::data::vocab::local_context::lctx_set_kind(
        m.lctx().clone(),
        fvar_id.clone(),
        lean_types::lean::local_context::LocalDeclKind::from_repr(1),
    );
    for f in indices {
        lctx = crate::data::vocab::local_context::lctx_set_kind(
            lctx,
            f.clone(),
            lean_types::lean::local_context::LocalDeclKind::from_repr(1),
        );
    }
    let local_insts = m.local_instances().clone();
    let mut recursor = Expr::app(
        indices_expr.into_iter().fold(recursor, Expr::app),
        Expr::fvar(fvar_id),
    );
    let mut recursor_type = infer_type(m, recursor.clone())?;
    let mut mvar_ids_new = Vec::new();
    let n_minors = crate::meta::recursor_info::exports::num_minors(info)
        .to_small()
        .unwrap_or(0);
    for idx in 1..=n_minors {
        let t = whnf(m, recursor_type.clone())?;
        let ExprView::ForallE {
            binder_type: target_new,
            body: recursor_type_new,
            ..
        } = t.view()
        else {
            return ::lean_obj::retype_result(crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                GRIND_CASES.get().clone(),
                mvar_id,
                LOption::some(m!("unexpected recursor type")),
            ));
        };
        let (target_new, recursor_type_new) = (target_new.clone(), recursor_type_new.clone());
        recursor_type = recursor_type_new;
        let tag_new = if n_minors > 1 {
            Name::num(tag.clone(), Nat::small(idx))
        } else {
            tag.clone()
        };
        // `MetavarKind.syntheticOpaque`.
        let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
            m,
            lctx.clone(),
            local_insts.clone(),
            target_new,
            lean_types::lean::metavar_context::MetavarKind::from_repr(2),
            tag_new,
            Nat::small(0),
        )?;
        recursor = Expr::app(recursor, mvar.clone());
        mvar_ids_new.push(crate::data::vocab::expr::mvar_id_bang(&mvar));
    }
    crate::meta::imports::mvar_id_assign(m, mvar_id, recursor)?;
    Ok(List::from_vec(mvar_ids_new))
}

/// `cases mvarId e`: grind's case analysis on `e`, which must have a (non-recursive) inductive
/// type.
#[lean_obj::lean_export("Lean.Meta.Grind.cases", boxed)]
pub fn cases(m: &mut MetaM<'_>, mvar_id: MVarId, e: Expr) -> Res<List<MVarId>> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let t = infer_type(m, e.clone())?;
        let ty = whnf(m, t)?;
        let throw_inductive_expected = |m: &mut MetaM<'_>| -> Res<List<MVarId>> {
            ::lean_obj::retype_result(crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                GRIND_CASES.get().clone(),
                mvar_id.clone(),
                LOption::some(m!(
                    "(non-recursive) inductive type expected at ",
                    e.clone(),
                    indent_expr(&ty)
                )),
            ))
        };
        let mut f = &ty;
        while let ExprView::App { r#fn, .. } = f.view() {
            f = r#fn;
        }
        let ExprView::Const { decl_name, .. } = f.view() else {
            return throw_inductive_expected(m);
        };
        let decl_name = decl_name.clone();
        let cinfo = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
        if !matches!(cinfo.view(), ConstantInfoView::InductInfo { .. }) {
            return throw_inductive_expected(m);
        }
        let cases_on = Name::str(decl_name, lean_obj::LString::new("casesOn"));
        let info =
            crate::meta::recursor_info::exports::mk_recursor_info(m, cases_on, LOption::none())?;
        if crate::meta::recursor_info::exports::num_indices(&info) > Nat::small(0) {
            let s = crate::tactic::meta::tactic::cases::exports::generalize_indices_prime(
                m,
                mvar_id.clone(),
                e.clone(),
                LOption::none(),
            )?;
            let sid = s.mvar_id().clone();
            let indices: Vec<FVarId> = s.indices_f_var_ids().iter().cloned().collect();
            let fv = s.fvar_id().clone();
            return m
                .with_mvar_context(&sid.clone(), |m| cases_k(m, &tag, &info, sid, fv, &indices));
        }
        if is_simple_fvar(m, &e)? {
            let fvar_id = crate::data::vocab::expr::fvar_id_bang(&e);
            return cases_k(m, &tag, &info, mvar_id.clone(), fvar_id, &[]);
        }
        let x = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), X.get().clone())?;
        let new_id = if is_proof(m, e.clone())? {
            crate::meta::meta_tactic::assert::exports::assert(
                m,
                mvar_id.clone(),
                x,
                ty.clone(),
                e.clone(),
            )?
        } else {
            crate::meta::meta_tactic::assert::exports::assert_ext(
                m,
                mvar_id.clone(),
                x,
                ty.clone(),
                e.clone(),
                H.get().clone(),
            )?
        };
        let r = crate::meta::meta_tactic::intro::exports::intro1(m, new_id)?;
        let (fvar_id, new_id) = (r.fst().clone(), r.snd().clone());
        m.with_mvar_context(&new_id.clone(), |m| {
            cases_k(m, &tag, &info, new_id, fvar_id, &[])
        })
    })
}

/// `throwError msg` in `CoreM`: the current reference, and the message with Core's context.
fn throw_core<T>(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `isSimpleFVar`'s C entry signature (`e` owned).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Cases.0.Lean.Meta.Grind.isSimpleFVar",
    boxed
)]
pub fn entry_is_simple_fvar(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    is_simple_fvar(m, &e)
}

type NameSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name>;

static BUILTIN_EAGER_CASES: lean_obj::LeanLazy<NameSet> = lean_obj::LeanLazy::new(|| {
    use lean_containers::TreeSetExt;
    ["And", "Exists", "True", "False", "Unit", "Empty"]
        .iter()
        .fold(
            <NameSet as TreeSetExt<lean_types::init::prelude::Name>>::empty(),
            |s, x| {
                s.insert(
                    lean_containers::name::quick_cmp,
                    lean_types::init::prelude::Name::str(
                        lean_types::init::prelude::Name::anonymous(),
                        lean_obj::LString::new(x),
                    ),
                )
            },
        )
});

/// `builtinEagerCases` (private): `NameSet.ofList [``And, ``Exists, ``True, ``False, ``Unit,
/// ``Empty]`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Cases.0.Lean.Meta.Grind.builtinEagerCases",
    module = "Lean.Meta.Tactic.Grind.Cases"
)]
pub fn builtin_eager_cases() -> NameSet {
    BUILTIN_EAGER_CASES.get().clone()
}
