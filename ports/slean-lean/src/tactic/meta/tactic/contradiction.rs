//! `Lean.Meta.Tactic.Contradiction` (Lean v4.37.0's `Lean/Meta/Tactic/Contradiction.lean`):
//! `MVarId.contradiction` and `MVarId.contradictionCore`, closing a goal from contradictory
//! hypotheses, with the pieces the `match` equations use: `elimEmptyInductive`,
//! `mkGenDiseqFalseProof?`, `processGenDiseq` and `MVarId.closeIfDistinctFloatLits`.

use crate::core::rt::trace::trace;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::assumption::find_local_decl_with_type;
use crate::tactic::meta::tactic::cases::{cases, match_const_induct};
use crate::tactic::meta::tactic::util::{check_not_assigned, get_type, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{LeanStatic, Nat, Obj, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::InductiveValApi;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_CONTRADICTION: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE_ELIM: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE: LeanStatic<Name> = LeanStatic::new();
static NAME_OF_DECIDE_EQ_FALSE: LeanStatic<Name> = LeanStatic::new();
static TRACE_CONTRADICTION: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CONTRADICTION.set(names::simple("contradiction"));
    NAME_FALSE_ELIM.set(dotted(&["False", "elim"]));
    NAME_FALSE.set(dotted(&["Bool", "false"]));
    NAME_OF_DECIDE_EQ_FALSE.set(names::simple("of_decide_eq_false"));
    TRACE_CONTRADICTION.set(dotted(&["Meta", "Tactic", "contradiction"]));
}

/// `{ : Contradiction.Config }`.
pub fn default_config() -> Config {
    Config::mk(true, true, Nat::small(16), false)
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let (f, args) = app_fn_args(e);
    args.len() == arity
        && matches!(f.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

fn app_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => calls::default_expr(),
    }
}

/// `nestedFalseElim mvarId`: a `False.elim h` (with `h` closed) in the target closes the goal.
fn nested_false_elim(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<bool> {
    let target = get_type(m, mvar_id)?;
    let p = Closure::from_fn(1, |mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let ok =
            is_app_of_arity(&e, NAME_FALSE_ELIM.get(), 2) && app_arg(&e).loose_bvar_range() == 0;
        Obj::boxed(ok as usize)
    })
    .into_obj();
    let found = slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(&p), &target);
    let Some(false_elim) = found.get() else {
        return Ok(false);
    };
    let false_proof = app_arg(false_elim);
    let ty = get_type(m, mvar_id)?;
    let v = crate::meta::app_builder::exports::mk_false_elim(m, ty, false_proof)?;
    calls::assign(m, mvar_id, v);
    Ok(true)
}

/// `isElimEmptyInductiveCandidate fvarId`: an inductive with no constructors, or an indexed
/// family.
fn is_elim_empty_inductive_candidate(m: &mut MetaM<'_>, fvar_id: &FVarId) -> MetaResult<bool> {
    let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
    let ty = m.with_transparency(TransparencyMode::Default, |m| m.whnf(ty))?;
    let (f, _) = app_fn_args(&ty);
    Ok(match match_const_induct(m, &f)? {
        Some((info, _)) => {
            info.ctors().iter().count() == 0 || info.num_indices().to_small() != Some(0)
        }
        None => false,
    })
}

/// `commitWhen x` in MetaM: the state kept only when `x` returns `true`.
fn commit_when(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    let s = m.save_state()?;
    match x(m) {
        Ok(true) => Ok(true),
        Ok(false) => {
            m.restore(&s)?;
            Ok(false)
        }
        Err(e) => {
            m.restore(&s)?;
            Err(e)
        }
    }
}

/// `ElimEmptyInductive.elim mvarId fvarId`, the fuel as Lean's `StateRefT Nat`.
fn elim_empty(
    m: &mut MetaM<'_>,
    fuel: &mut usize,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<bool> {
    if *fuel == 0 {
        trace(m, TRACE_CONTRADICTION.get(), || {
            m!("elimEmptyInductive out-of-fuel")
        })?;
        return Ok(false);
    }
    *fuel -= 1;
    commit_when(m, |m| {
        let subgoals = lean_obj::except::try_catch(
            m,
            |m| cases(m, mvar_id, fvar_id, &[], false, None).map(Some),
            |m, ex| {
                let msg = calls::exception_to_message_data(&ex);
                trace(m, TRACE_CONTRADICTION.get(), || msg)?;
                Ok(None)
            },
        )?;
        let Some(subgoals) = subgoals else {
            return Ok(false);
        };
        trace(m, TRACE_CONTRADICTION.get(), || {
            m!("elimEmptyInductive, number subgoals: ", subgoals.len())
        })?;
        for sg in &subgoals {
            let isg = sg.to_induction_subgoal();
            let g = isg.mvar_id().clone();
            let fields: Vec<Expr> = isg.fields().iter().cloned().collect();
            let subst = isg.subst().clone();
            let found = m.with_mvar_context(&g, |m| {
                for field in &fields {
                    let field = crate::tactic::meta::tactic::fvar_subst::exports::apply(
                        subst.clone(),
                        field,
                    );
                    if let ExprView::Fvar { fvar_id: ff } = field.view() {
                        let ff = ff.clone();
                        if is_elim_empty_inductive_candidate(m, &ff)?
                            && elim_empty(m, fuel, &g, &ff)?
                        {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            })?;
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// `elimEmptyInductive mvarId fvarId fuel`: closes `mvarId` if the type of `fvarId` is an empty
/// inductive type; `fuel` bounds the goals the search visits. Whether the goal has been closed.
pub fn elim_empty_inductive(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    fuel: usize,
) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        if is_elim_empty_inductive_candidate(m, fvar_id)? {
            commit_when(m, |m| {
                let g = crate::tactic::meta::tactic::apply::exports::exfalso(m, mvar_id.clone())?;
                let mut fuel = fuel;
                elim_empty(m, &mut fuel, &g, fvar_id)
            })
        } else {
            Ok(false)
        }
    })
}

fn is_eq_or_heq(e: &Expr) -> bool {
    let (f, args) = app_fn_args(e);
    match f.view() {
        ExprView::Const { decl_name, .. } => {
            let n = calls::name_to_string(decl_name);
            (n == "Eq" && args.len() == 3) || (n == "HEq" && args.len() == 4)
        }
        _ => false,
    }
}

fn is_false_const(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if calls::name_to_string(decl_name) == "False")
}

/// `Simp.isEqnThmHypothesis e`.
fn is_gen_diseq(e: &Expr) -> bool {
    fn go(e: &Expr) -> bool {
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => (is_eq_or_heq(binder_type) || calls::has_loose_bvar(body, 0)) && go(body),
            _ => is_false_const(e),
        }
    }
    matches!(e.view(), ExprView::ForallE { .. }) && go(e)
}

/// `mkGenDiseqMask e`: which binders are equalities without forward dependencies.
pub fn mk_gen_diseq_mask(e: &Expr) -> Vec<bool> {
    let mut acc = Vec::new();
    let mut e = e.clone();
    while let ExprView::ForallE {
        binder_type, body, ..
    } = e.view()
    {
        acc.push(!calls::has_loose_bvar(body, 0) && is_eq_or_heq(binder_type));
        e = body.clone();
    }
    acc
}

/// `mkGenDiseqFalseProof? h type`: for `h : type` with `type` a "generalized disequality" (see
/// [`process_gen_diseq`]), a proof of `False` when the equality hypotheses of `type` are proved by
/// reflexivity.
pub fn mk_gen_diseq_false_proof_q(
    m: &mut MetaM<'_>,
    h: &Expr,
    ty: &Expr,
) -> MetaResult<Option<Expr>> {
    if !is_gen_diseq(ty) {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.Meta.mkGenDiseqFalseProof?",
            "Lean.Meta.Tactic.Contradiction",
            122,
            2,
            "assertion violation: isGenDiseq type\n  ",
        );
    }
    m.with_new_mctx_depth(false, |m| -> MetaResult<Option<Expr>> {
        let (args, _, _) = calls::forall_meta_telescope(m, ty.clone())?;
        let mask = mk_gen_diseq_mask(ty);
        for (arg, use_refl) in args.iter().zip(mask.iter()) {
            if !*use_refl {
                continue;
            }
            let at = m.infer_type(arg.clone())?;
            if let Some(p) = crate::meta::match_util::exports::match_eq_q(m, at.clone())?.get() {
                let lhs = p.snd().fst().clone();
                let refl = crate::meta::app_builder::exports::mk_eq_refl(m, lhs)?;
                if !m.is_def_eq(arg.clone(), refl)? {
                    return Ok(None);
                }
            }
            if let Some(p) = crate::meta::match_util::exports::match_heq_q(m, at)?.get() {
                let lhs = p.snd().fst().clone();
                let refl = crate::meta::app_builder::exports::mk_heq_refl(m, lhs)?;
                if !m.is_def_eq(arg.clone(), refl)? {
                    return Ok(None);
                }
            }
        }
        let false_proof =
            m.instantiate_mvars(crate::tactic::expr_util::mk_app_n(h.clone(), args.clone()));
        if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(m, false_proof.clone())? {
            return Ok(None);
        }
        Ok(Some(false_proof))
    })
}

/// `processGenDiseq mvarId localDecl`: closes the goal if `localDecl` is a "generalized
/// disequality" whose equalities hold by reflexivity, such as
/// `h : (x y : Nat) (ys : List Nat) → x = 0 → y::ys = [a, b, c] → False` (the hypotheses of the
/// conditional equations of `match` expressions).
pub fn process_gen_diseq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    local_decl: &LocalDecl,
) -> MetaResult<bool> {
    let h = Expr::fvar(local_decl.fvar_id().clone());
    let Some(false_proof) = mk_gen_diseq_false_proof_q(m, &h, local_decl.type_())? else {
        return Ok(false);
    };
    let ty = get_type(m, mvar_id)?;
    let v = crate::meta::app_builder::exports::mk_false_elim(m, ty, false_proof)?;
    calls::assign(m, mvar_id, v);
    Ok(true)
}

/// `mvarId.closeIfDistinctFloatLits h lhs rhs`: closes `mvarId` when `h : lhs = rhs` equates two
/// distinct `Float`/`Float32` literals (`injection` would unfold the float model on both sides,
/// which is very slow). Whether the goal has been closed.
pub fn close_if_distinct_float_lits(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    h: &Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        if crate::meta::lit_values::float_lit_values_eq_q(m, lhs, rhs)? != Some(false) {
            return Ok(false);
        }
        let eq = crate::meta::app_builder::exports::mk_eq(m, lhs.clone(), rhs.clone())?;
        let hne = crate::meta::app_builder::exports::mk_decide_proof(
            m,
            crate::data::vocab::expr3::mk_not(eq),
        )?;
        let ty = get_type(m, mvar_id)?;
        let v = crate::meta::app_builder::exports::mk_absurd(m, ty, h.clone(), hne)?;
        calls::assign(m, mvar_id, v);
        Ok(true)
    })
}

/// `mvarId.contradictionCore config`: whether the goal has contradictory hypotheses (and is now
/// closed).
pub fn contradiction_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    config: &Config,
) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_CONTRADICTION.get())?;
        if nested_false_elim(m, mvar_id)? {
            return Ok(true);
        }
        let decls = calls::lctx_decls(&m.lctx());
        for decl in &decls {
            if decl.is_implementation_detail() {
                continue;
            }
            let ty = decl.type_().clone();
            let h = Expr::fvar(decl.fvar_id().clone());
            // (h : ¬ p) (h' : p)
            if let Some(p) = crate::meta::match_util::exports::match_not_q(m, ty.clone())?.get().cloned() {
                if let Some(pf) = find_local_decl_with_type(m, &p)? {
                    let gt = get_type(m, mvar_id)?;
                    let v = crate::meta::app_builder::exports::mk_false_elim(m, gt, Expr::app(h.clone(), Expr::fvar(pf)))?;
                    calls::assign(m, mvar_id, v);
                    return Ok(true);
                }
            }
            // (h : Nat.hasNotBit mask i) where that bit is set
            if let Some(prf) = crate::meta::small_utils::exports::refutable_has_not_bit_q(m, ty.clone())?.get().cloned() {
                let gt = get_type(m, mvar_id)?;
                let v = crate::meta::app_builder::exports::mk_absurd(m, gt, prf, h.clone())?;
                calls::assign(m, mvar_id, v);
                return Ok(true);
            }
            // (h : x ≠ x)
            if let Some(p) = crate::meta::match_util::exports::match_ne_q(m, ty.clone())?.get().cloned() {
                let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                if m.is_def_eq(lhs.clone(), rhs)? {
                    let gt = get_type(m, mvar_id)?;
                    let refl = crate::meta::app_builder::exports::mk_eq_refl(m, lhs)?;
                    let v = crate::meta::app_builder::exports::mk_absurd(m, gt, refl, h.clone())?;
                    calls::assign(m, mvar_id, v);
                    return Ok(true);
                }
            }
            let mut is_eq = false;
            // (h : ctor₁ ... = ctor₂ ...)
            if let Some(p) = crate::meta::match_util::exports::match_eq_q(m, ty.clone())?.get().cloned() {
                is_eq = true;
                let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                if let Some(lc) = crate::meta::match_util::exports::match_constructor_app_q(m, lhs)?.get().cloned() {
                    if let Some(rc) = crate::meta::match_util::exports::match_constructor_app_q(m, rhs)?.get().cloned() {
                        if !calls::name_beq(&calls::ctor_val_name(&lc), &calls::ctor_val_name(&rc)) {
                            let gt = get_type(m, mvar_id)?;
                            let v = calls::mk_no_confusion(m, gt, h.clone())?;
                            calls::assign(m, mvar_id, v);
                            return Ok(true);
                        }
                    }
                }
            }
            let mut is_heq = false;
            // (h : ctor₁ ... ≍ ctor₂ ...)
            if let Some(p) = crate::meta::match_util::exports::match_heq_q(m, ty.clone())?.get().cloned() {
                is_heq = true;
                let alpha = p.fst().clone();
                let lhs = p.snd().fst().clone();
                let beta = p.snd().snd().fst().clone();
                let rhs = p.snd().snd().snd().clone();
                if let Some(lc) = crate::meta::match_util::exports::match_constructor_app_q(m, lhs)?.get().cloned() {
                    if let Some(rc) = crate::meta::match_util::exports::match_constructor_app_q(m, rhs)?.get().cloned() {
                        if !calls::name_beq(&calls::ctor_val_name(&lc), &calls::ctor_val_name(&rc))
                            && m.is_def_eq(alpha, beta)?
                        {
                            let gt = get_type(m, mvar_id)?;
                            let heq = calls::mk_eq_of_heq(m, h.clone())?;
                            let v = calls::mk_no_confusion(m, gt, heq)?;
                            calls::assign(m, mvar_id, v);
                            return Ok(true);
                        }
                    }
                }
            }
            // (h : p) s.t. `decide p` evaluates to `false`
            if config.use_decide() && !ty.has_fvar() {
                let ity = m.instantiate_mvars(ty.clone());
                if !ity.has_mvar() && !ity.has_fvar() {
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            let d = crate::meta::app_builder::exports::mk_decide(m, ty.clone())?;
                            let r = m.with_transparency(TransparencyMode::Default, |m| m.whnf(d.clone()))?;
                            if matches!(r.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_FALSE.get())) {
                                let refl = crate::meta::app_builder::exports::mk_eq_refl(m, d.clone())?;
                                let mut args = app_fn_args(&d).1;
                                args.push(refl);
                                let hn = crate::tactic::expr_util::mk_app_n(
                                    Expr::r#const(NAME_OF_DECIDE_EQ_FALSE.get().clone(), lean_types::List::nil()),
                                    args,
                                );
                                let gt = get_type(m, mvar_id)?;
                                let v = crate::meta::app_builder::exports::mk_absurd(m, gt, h.clone(), hn)?;
                                calls::assign(m, mvar_id, v);
                                return Ok(true);
                            }
                            Ok(false)
                        },
                        |_, _| Ok(false),
                    )?;
                    if r {
                        return Ok(true);
                    }
                }
            }
            // "generalized" diseq
            if config.gen_diseq() && is_gen_diseq(&ty) && process_gen_diseq(m, mvar_id, decl)? {
                return Ok(true);
            }
            // (h : <empty-inductive-type>)
            if config.empty_type()
                && !is_eq
                && !is_heq
                && elim_empty_inductive(
                    m,
                    mvar_id,
                    decl.fvar_id(),
                    config.search_fuel().to_small().unwrap_or(usize::MAX),
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `mvarId.contradiction config`.
pub fn contradiction(m: &mut MetaM<'_>, mvar_id: &MVarId, config: &Config) -> MetaResult<()> {
    if !contradiction_core(m, mvar_id, config)? {
        return throw_tactic_ex(m, NAME_CONTRADICTION.get(), mvar_id, None);
    }
    Ok(())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `nestedFalseElim mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Contradiction.0.Lean.Meta.nestedFalseElim",
        boxed
    )]
    pub fn nested_false_elim(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::nested_false_elim(m, &mvar_id)
    }

    /// `isElimEmptyInductiveCandidate fvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Contradiction.0.Lean.Meta.isElimEmptyInductiveCandidate",
        boxed
    )]
    pub fn is_elim_empty_inductive_candidate(
        m: &mut MetaM<'_>,
        fvar_id: FVarId,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::is_elim_empty_inductive_candidate(m, &fvar_id)
    }

    /// `elimEmptyInductive mvarId fvarId fuel`.
    #[lean_obj::lean_export("Lean.Meta.elimEmptyInductive", boxed)]
    pub fn elim_empty_inductive(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        fuel: lean_obj::Nat,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::elim_empty_inductive(m, &mvar_id, &fvar_id, fuel.to_small().unwrap_or(usize::MAX))
    }

    /// `ElimEmptyInductive.elim mvarId fvarId` at Lean's `M` (the fuel in its `StateRefT Nat`, written
    /// back whatever the outcome).
    #[lean_obj::lean_export("Lean.Meta.ElimEmptyInductive.elim", boxed)]
    pub fn elim(
        m: &mut lean_types::monad::ElimEmptyInductiveM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let mut fuel = m.with_state(|n| n.to_small().unwrap_or(usize::MAX));
        let r = super::elim_empty(m.inner_mut(), &mut fuel, &mvar_id, &fvar_id);
        m.state().set(lean_obj::Nat::from_u64(fuel as u64));
        r
    }

    /// `isGenDiseq e`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Contradiction.0.Lean.Meta.isGenDiseq",
        boxed
    )]
    pub fn is_gen_diseq(e: &Expr) -> bool {
        super::is_gen_diseq(e)
    }

    /// `mkGenDiseqMask.go e acc`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Contradiction.0.Lean.Meta.mkGenDiseqMask.go",
        boxed
    )]
    pub fn mk_gen_diseq_mask_go(
        e: &Expr,
        acc: lean_obj::LArray<lean_types::Boxed<bool>>,
    ) -> lean_obj::LArray<lean_types::Boxed<bool>> {
        let mut v: Vec<lean_types::Boxed<bool>> = acc.iter().cloned().collect();
        v.extend(
            super::mk_gen_diseq_mask(e)
                .into_iter()
                .map(lean_types::Boxed::new),
        );
        lean_obj::LArray::from_vec(v)
    }

    /// `processGenDiseq mvarId localDecl`.
    #[lean_obj::lean_export("Lean.Meta.processGenDiseq", boxed)]
    pub fn process_gen_diseq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        local_decl: LocalDecl,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::process_gen_diseq(m, &mvar_id, &local_decl)
    }

    /// `mkGenDiseqFalseProof? h type`.
    #[lean_obj::lean_export("Lean.Meta.mkGenDiseqFalseProof?", boxed)]
    pub fn mk_gen_diseq_false_proof_q(
        m: &mut MetaM<'_>,
        h: Expr,
        ty: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        Ok(lean_types::Option::from_option(
            super::mk_gen_diseq_false_proof_q(m, &h, &ty)?,
        ))
    }

    /// `mvarId.closeIfDistinctFloatLits h lhs rhs`.
    #[lean_obj::lean_export("Lean.MVarId.closeIfDistinctFloatLits", boxed)]
    pub fn close_if_distinct_float_lits(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h: Expr,
        lhs: Expr,
        rhs: Expr,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::close_if_distinct_float_lits(m, &mvar_id, &h, &lhs, &rhs)
    }

    /// `mkGenDiseqMask e`.
    #[lean_obj::lean_export("Lean.Meta.mkGenDiseqMask", boxed)]
    pub fn mk_gen_diseq_mask(e: &Expr) -> lean_obj::LArray<lean_types::Boxed<bool>> {
        crate::tactic::init_ports();
        lean_obj::LArray::from_vec(
            super::mk_gen_diseq_mask(e)
                .into_iter()
                .map(lean_types::Boxed::new)
                .collect(),
        )
    }

    #[lean_obj::lean_export("Lean.MVarId.contradictionCore", boxed)]
    pub fn contradiction_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        config: Config,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::contradiction_core(m, &mvar_id, &config)
    }

    #[lean_obj::lean_export("Lean.MVarId.contradiction", boxed)]
    pub fn contradiction(m: &mut MetaM<'_>, mvar_id: MVarId, config: Config) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::contradiction(m, &mvar_id, &config)
    }
}

/// `ElimEmptyInductive.instMonadBacktrackSavedStateM`'s `restoreState s` (`_lam_0`: `s.restore`
/// at `M := StateRefT Nat MetaM`, its `Nat` reference unused).
#[lean_obj::lean_export(
    "Lean.Meta.ElimEmptyInductive.instMonadBacktrackSavedStateM._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn restore_state_lam(
    m: &mut lean_types::monad::MetaM<'_>,
    s: lean_obj::Obj,
    _counter: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    let s = lean_types::lean::meta::basic::SavedState::from_obj(s);
    crate::meta::basic_state::saved_state_restore(m, &s)?;
    Ok(lean_obj::Obj::boxed(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_elimemptyinductive_instmonadbacktracksavedstatem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_savestate_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_saveState___boxed" / 5;
        pap fn p_l_statereft_x27_lift_boxed_5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.ElimEmptyInductive.instMonadBacktrackSavedStateM", module = "Lean.Meta.Tactic.Contradiction")] pub c_l_lean_meta_elimemptyinductive_instmonadbacktracksavedstatem "Lean.Meta.ElimEmptyInductive.instMonadBacktrackSavedStateM" = {
        let v940_x_1 = obj(p_l_lean_meta_elimemptyinductive_instmonadbacktracksavedstatem_lam_0_boxed_0());
        let v939_x_1 = obj(p_l_lean_meta_savestate_boxed_0());
        let v940_x_2 = obj(p_l_statereft_x27_lift_boxed_5(boxed(0), boxed(0), boxed(0), boxed(0), v939_x_1.clone()));
        ctor(0, [v940_x_2.clone(), v940_x_1.clone()], 0).finish()
    } }
}
