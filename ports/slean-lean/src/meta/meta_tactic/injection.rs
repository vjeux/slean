//! `Lean.Meta.Tactic.Injection` (`Lean/Meta/Tactic/Injection.lean`): `injection` on an equation
//! of constructor applications (`injectionCore`, `injectionIntro`, `injection`) and
//! `getCtorNumPropFields`, and `injections`.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::names;
use crate::meta::meta_tactic::subst::heq_to_eq;
use crate::meta::meta_tactic::{clear, intro};
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, throw_tactic_ex,
};
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantValApi, ConstructorVal, ConstructorValApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::tactic::injection::{
    InjectionResult, InjectionResultApi, InjectionResultCore, InjectionResultCoreApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_INJECTION: LeanStatic<Name> = LeanStatic::new();
static NAME_INJECTIONS: LeanStatic<Name> = LeanStatic::new();
static TRACE_INJECTION: LeanStatic<Name> = LeanStatic::new();
static MSG_EQ_EXPECTED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_ILL_FORMED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_CTOR_EXPECTED: LeanStatic<MessageData> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_INJECTION.set(names::simple("injection"));
    NAME_INJECTIONS.set(names::simple("injections"));
    TRACE_INJECTION.set(
        ["Meta", "Tactic", "injection"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
    MSG_EQ_EXPECTED.set(calls::string_to_message_data("equality expected"));
    MSG_ILL_FORMED.set(calls::string_to_message_data(
        "ill-formed noConfusion auxiliary construction",
    ));
    MSG_CTOR_EXPECTED.set(calls::string_to_message_data(
        "equality of constructor applications expected",
    ));
}

/// `getCtorNumPropFields ctorInfo`: how many of the constructor's fields are proofs.
pub fn get_ctor_num_prop_fields(m: &mut MetaM<'_>, ctor: &ConstructorVal) -> MetaResult<usize> {
    let ty = ctor.to_constant_val().r#type().clone();
    let num_params = ctor.num_params().to_small().unwrap_or(usize::MAX);
    let num_fields = ctor.num_fields().to_small().unwrap_or(usize::MAX);
    m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
        let mut n = 0;
        for i in 0..num_fields {
            let x = xs
                .get(num_params + i)
                .cloned()
                .unwrap_or_else(calls::default_expr);
            let ty = m.infer_type(x)?;
            if calls::is_prop(m, ty)? {
                n += 1;
            }
        }
        Ok(n)
    })
}

fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `injectionCore mvarId fvarId`: the `noConfusion` of the equation `fvarId` (an `HEq` of equal
/// types counts): different constructors close the goal; the same one gives a goal with the
/// fields' equations to introduce (proof fields excepted).
pub fn injection_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<InjectionResultCore> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_INJECTION.get())?;
        let decl = m.get_fvar_decl(fvar_id)?;
        let ty = m.whnf(decl_type(&decl))?;
        let prf = Expr::fvar(fvar_id.clone());
        if let Some((alpha, a, beta, b)) = calls::expr_heq_q(&ty) {
            if m.is_def_eq(alpha, beta)? {
                let eq = calls::mk_eq(m, a, b)?;
                let prf = calls::mk_eq_of_heq(m, prf)?;
                return injection_go(m, mvar_id, fvar_id, eq, prf);
            }
        }
        injection_go(m, mvar_id, fvar_id, ty, prf)
    })
}

fn injection_go(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    ty: Expr,
    prf: Expr,
) -> MetaResult<InjectionResultCore> {
    let Some((_, a, b)) = calls::expr_eq_q(&ty) else {
        return throw_tactic_ex(
            m,
            NAME_INJECTION.get(),
            mvar_id,
            Some(MSG_EQ_EXPECTED.get()),
        );
    };
    let target = get_type(m, mvar_id)?;
    let a_ctor = crate::meta::dec_level::exports::is_constructor_app_prime_q(m, a)?;
    let b_ctor = crate::meta::dec_level::exports::is_constructor_app_prime_q(m, b)?;
    let (Some(a_ctor), Some(b_ctor)) = (a_ctor.get().cloned(), b_ctor.get().cloned()) else {
        return throw_tactic_ex(
            m,
            NAME_INJECTION.get(),
            mvar_id,
            Some(MSG_CTOR_EXPECTED.get()),
        );
    };
    if calls::is_tracing_enabled_for(m, TRACE_INJECTION.get()) {
        let prf_ty = m.infer_type(prf.clone())?;
        trace(m, TRACE_INJECTION.get(), || {
            m!(
                "applying noConfusion to ",
                prf_ty,
                " at\n",
                MessageData::of_goal(mvar_id.clone())
            )
        })?;
    }
    // The default transparency: `a` and `b` may be literals.
    let val = m.with_transparency(TransparencyMode::Default, |m| {
        calls::mk_no_confusion(m, target, prf.clone())
    })?;
    if calls::is_tracing_enabled_for(m, TRACE_INJECTION.get()) {
        let val_ty = m.infer_type(val.clone())?;
        trace(m, TRACE_INJECTION.get(), || {
            m!(
                "got no-confusion principle",
                indent_expr(&val),
                "\nof type",
                indent_expr(&val_ty)
            )
        })?;
    }
    if !calls::name_beq(
        a_ctor.to_constant_val().name(),
        b_ctor.to_constant_val().name(),
    ) {
        calls::assign(m, mvar_id, val);
        return Ok(InjectionResultCore::solved());
    }
    let val_type = m.infer_type(val.clone())?;
    let val_type = m.with_transparency(TransparencyMode::Default, |m| m.whnf(val_type))?;
    match val_type.view() {
        ExprView::ForallE { binder_type, .. } => {
            let new_target = calls::head_beta(binder_type.clone());
            let tag = get_tag(m, mvar_id)?;
            let new_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, new_target, tag)?;
            calls::assign(m, mvar_id, Expr::app(val, new_mvar.clone()));
            let g = clear::try_clear(m, &mvar_id_of(&new_mvar), fvar_id)?;
            // `noConfusion` has no equations for proof fields.
            let num_prop_fields = get_ctor_num_prop_fields(m, &a_ctor)?;
            let num_fields = a_ctor.num_fields().to_small().unwrap_or(usize::MAX);
            let num_non_prop = num_fields - num_prop_fields;
            trace(m, TRACE_INJECTION.get(), || {
                m!(
                    "subgoal with ",
                    num_non_prop,
                    " fields:\n",
                    MessageData::of_goal(g.clone())
                )
            })?;
            Ok(InjectionResultCore::subgoal(g, Nat::small(num_non_prop)))
        }
        _ => {
            trace(m, TRACE_INJECTION.get(), || {
                m!(
                    "ill-formed noConfusion auxiliary construction with type:",
                    indent_expr(&val_type)
                )
            })?;
            throw_tactic_ex(m, NAME_INJECTION.get(), mvar_id, Some(MSG_ILL_FORMED.get()))
        }
    }
}

/// `injectionIntro mvarId numEqs newNames tryToClear`: introduces the equations (each `HEq`
/// made an equation when possible), named from `newNames` while it lasts.
pub fn injection_intro(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    num_eqs: usize,
    new_names: List<Name>,
    try_to_clear: bool,
) -> MetaResult<InjectionResult> {
    trace(m, TRACE_INJECTION.get(), || {
        m!(
            "introducing ",
            num_eqs,
            " new equalities at\n",
            MessageData::of_goal(mvar_id.clone())
        )
    })?;
    injection_intro_go(
        m,
        try_to_clear,
        num_eqs,
        mvar_id.clone(),
        Vec::new(),
        new_names,
    )
}

/// `injectionIntro.go n mvarId fvarIds remainingNames`: `n` more equations introduced.
pub fn injection_intro_go(
    m: &mut MetaM<'_>,
    try_to_clear: bool,
    n: usize,
    mvar_id: MVarId,
    fvar_ids: Vec<FVarId>,
    remaining_names: List<Name>,
) -> MetaResult<InjectionResult> {
    let mut g = mvar_id;
    let mut fvar_ids = fvar_ids;
    let mut names = remaining_names;
    for _ in 0..n {
        let (fvar_id, g2) = match names.view() {
            ListView::Cons { head, tail } => {
                let (n, rest) = (head.clone(), tail.clone());
                names = rest;
                intro::intro(m, &g, n)?
            }
            ListView::Nil => intro::intro1(m, &g)?,
        };
        let (fvar_id, g3) = heq_to_eq(m, &g2, &fvar_id, try_to_clear)?;
        fvar_ids.push(fvar_id);
        g = g3;
    }
    Ok(InjectionResult::subgoal(
        g,
        LArray::from_vec(fvar_ids),
        names,
    ))
}

/// `injection mvarId fvarId newNames`.
pub fn injection(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    new_names: List<Name>,
) -> MetaResult<InjectionResult> {
    use lean_types::lean::meta::tactic::injection::InjectionResultCoreView;
    let core = injection_core(m, mvar_id, fvar_id)?;
    match core.view() {
        InjectionResultCoreView::Solved => Ok(InjectionResult::solved()),
        InjectionResultCoreView::Subgoal {
            mvar_id,
            num_new_eqs,
        } => {
            let n = num_new_eqs.to_small().unwrap_or(usize::MAX);
            injection_intro(m, mvar_id, n, new_names, true)
        }
        _ => unreachable!(),
    }
}

type FVarIdSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    use lean_types::lean::expr::FVarIdApi;
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `injections mvarId newNames maxDepth forbidden`: `injection` on every equation of
/// constructor applications in the context, recursively on the new equations (up to
/// `maxDepth`), skipping `forbidden` ones and raw literal equations.
pub fn injections(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    new_names: List<Name>,
    max_depth: usize,
    forbidden: FVarIdSet,
) -> MetaResult<lean_types::lean::meta::tactic::injection::InjectionsResult> {
    use lean_types::lean::meta::basic::ContextApi as _;
    m.with_mvar_context(mvar_id, |m| {
        let fvar_ids: Vec<FVarId> = crate::data::vocab::local_context::get_fvar_ids(m.ctx().lctx())
            .iter()
            .cloned()
            .collect();
        injections_go(
            m,
            max_depth,
            fvar_ids,
            mvar_id.clone(),
            new_names,
            forbidden,
        )
    })
}

/// `injections.go depth fvarIds mvarId newNames forbidden`.
pub fn injections_go(
    m: &mut MetaM<'_>,
    depth: usize,
    fvar_ids: Vec<FVarId>,
    mvar_id: MVarId,
    new_names: List<Name>,
    forbidden: FVarIdSet,
) -> MetaResult<lean_types::lean::meta::tactic::injection::InjectionsResult> {
    use lean_types::lean::meta::tactic::injection::{
        InjectionResultView, InjectionsResult, InjectionsResultApi,
    };
    use slean_rt::containers::tree_set::TreeSetExt;
    let mut fvar_ids: std::collections::VecDeque<FVarId> = fvar_ids.into();
    loop {
        if depth == 0 {
            let msg = m!("recursion depth exceeded");
            return throw_tactic_ex(m, NAME_INJECTIONS.get(), &mvar_id, Some(&msg));
        }
        let Some(fvar_id) = fvar_ids.pop_front() else {
            return Ok(InjectionsResult::subgoal(mvar_id, new_names, forbidden));
        };
        if forbidden.contains(fvar_cmp, &fvar_id) {
            continue;
        }
        let ty = decl_type(&m.get_fvar_decl(&fvar_id)?);
        let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_heq_q(m, &ty)? else {
            continue;
        };
        let lhs = m.whnf(lhs)?;
        let rhs = m.whnf(rhs)?;
        if crate::data::vocab::expr::is_raw_nat_lit(&lhs)
            && crate::data::vocab::expr::is_raw_nat_lit(&rhs)
        {
            continue;
        }
        // `try commitIfNoEx do match (← injection …) with | .solved => … | .subgoal … => go d …
        // catch _ => cont`: the catch also covers the descent into the new equalities, so a
        // deeper failure (`recursion depth exceeded` included) rolls back and goes on with the next
        // hypothesis (spec 023 FR52).
        let (g, names2) = (mvar_id.clone(), new_names.clone());
        let rest: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        let forbidden_cur = forbidden.clone();
        let fvar_cur = fvar_id.clone();
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                calls::commit_if_no_ex(m, |m| {
                    let r = injection(m, &g, &fvar_cur, names2)?;
                    match r.view() {
                        InjectionResultView::Solved => Ok(InjectionsResult::solved()),
                        InjectionResultView::Subgoal {
                            mvar_id: g2,
                            new_eqs,
                            remaining_names,
                        } => {
                            // `mvarId.withContext <| go d (newEqs.toList ++ fvarIds) mvarId
                            // remainingNames (forbidden.insert fvarId)`.
                            let mut next: Vec<FVarId> = new_eqs.iter().cloned().collect();
                            next.extend(rest.iter().cloned());
                            let forbidden2 = forbidden_cur.insert(fvar_cmp, fvar_cur.clone());
                            let (g2, names3) = (g2.clone(), remaining_names.clone());
                            m.with_mvar_context(&g2.clone(), |m| {
                                injections_go(m, depth - 1, next, g2, names3, forbidden2)
                            })
                        }
                        _ => unreachable!(),
                    }
                })
                .map(Some)
            },
            |_, _| Ok(None),
        )?;
        match r {
            Some(res) => return Ok(res),
            None => continue,
        }
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getCtorNumPropFields", boxed)]
    pub fn get_ctor_num_prop_fields(m: &mut MetaM<'_>, ctor: ConstructorVal) -> MetaResult<Nat> {
        Ok(Nat::small(super::get_ctor_num_prop_fields(m, &ctor)?))
    }

    #[lean_obj::lean_export("Lean.Meta.injectionCore", boxed)]
    pub fn injection_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<InjectionResultCore> {
        super::injection_core(m, &mvar_id, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.injectionIntro", boxed)]
    pub fn injection_intro(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        num_eqs: Nat,
        new_names: List<Name>,
        try_to_clear: bool,
    ) -> MetaResult<InjectionResult> {
        let n = num_eqs.to_small().unwrap_or(usize::MAX);
        super::injection_intro(m, &mvar_id, n, new_names, try_to_clear)
    }

    #[lean_obj::lean_export("Lean.Meta.injection", boxed)]
    pub fn injection(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        new_names: List<Name>,
    ) -> MetaResult<InjectionResult> {
        super::injection(m, &mvar_id, &fvar_id, new_names)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Injection.0.Lean.Meta.injectionIntro.go",
        boxed
    )]
    pub fn injection_intro_go(
        m: &mut MetaM<'_>,
        try_to_clear: bool,
        n: Nat,
        mvar_id: MVarId,
        fvar_ids: LArray<FVarId>,
        remaining_names: List<Name>,
    ) -> MetaResult<InjectionResult> {
        let n = n.to_small().unwrap_or(usize::MAX);
        super::injection_intro_go(
            m,
            try_to_clear,
            n,
            mvar_id,
            fvar_ids.iter().cloned().collect(),
            remaining_names,
        )
    }

    #[lean_obj::lean_export("Lean.Meta.injections", boxed)]
    pub fn injections(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        new_names: List<Name>,
        max_depth: Nat,
        forbidden: super::FVarIdSet,
    ) -> MetaResult<lean_types::lean::meta::tactic::injection::InjectionsResult> {
        let d = max_depth.to_small().unwrap_or(usize::MAX);
        super::injections(m, &mvar_id, new_names, d, forbidden)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Injection.0.Lean.Meta.injections.go", boxed)]
    pub fn injections_go(
        m: &mut MetaM<'_>,
        depth: Nat,
        fvar_ids: List<FVarId>,
        mvar_id: MVarId,
        new_names: List<Name>,
        forbidden: super::FVarIdSet,
    ) -> MetaResult<lean_types::lean::meta::tactic::injection::InjectionsResult> {
        let d = depth.to_small().unwrap_or(usize::MAX);
        super::injections_go(
            m,
            d,
            fvar_ids.iter().cloned().collect(),
            mvar_id,
            new_names,
            forbidden,
        )
    }
}
