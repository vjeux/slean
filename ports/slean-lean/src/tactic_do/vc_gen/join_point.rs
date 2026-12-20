//! `Lean.Elab.Tactic.VCGen.JoinPoint` (`Lean/Elab/Tactic/VCGen/JoinPoint.lean`): join points of
//! `vcgen +jp`, which proves the code a join point `__do_jp` shares once instead of once per branch.
//!
//! 1. `registerJoinPoint` creates `?H` and binds `__do_jp_spec : ∀ xs ss, ?H xs ss → ⊤ ⊑ wp⟦__do_jp
//!    xs⟧ post eposts ss` in the goal of the join body, adding the goal of the join RHS.
//! 2. `wpJump?` closes the goal of each jump `__do_jp args` with `__do_jp_spec args ?pf` and records
//!    the jump.
//! 3. `finalizeJoinPoint`, once `vcgen` reaches the RHS goal (after every goal of the join body),
//!    assigns `?H` the disjunction of the jumps, each over the locals of its branch and its
//!    arguments, and proves each `?pf`.

use super::handles::{meta_v, sym_v, with_meta_ctx_v, with_mvar_context_v};
use super::reduce::reduce_head;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::{
    mk_app_n_s, mk_const_s, mk_forall_s, mk_fvar_s, mk_let_s, mk_mvar_s, mk_sort_s,
};
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_tag, get_type, throw_error};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{get_app_args, get_app_fn, mk_app_n, mvar_id_bang};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::vc_gen::context::{
    ContextApi, JoinPoint, JoinPointApi, Jump, JumpApi, Scope, ScopeApi, StateApi,
};
use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::monad::{MetaM, SymM, VCGenM};
use lean_types::prelude::*;

tactic_do_name! {
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    PARTIAL_ORDER = "Lean.Order.PartialOrder",
    COMPLETE_LATTICE = "Lean.Order.CompleteLattice",
    COMPLETE_LATTICE_TO_PARTIAL_ORDER = "Lean.Order.CompleteLattice.toPartialOrder",
    INST_PARTIAL_ORDER_PROP = "Std.Internal.Order.instPartialOrderProp",
    INST_COMPLETE_LATTICE_PROP = "Std.Internal.Order.instCompleteLatticeProp",
    INST_PARTIAL_ORDER_UNIT = "Lean.Order.instPartialOrderUnit",
    INST_COMPLETE_LATTICE_UNIT = "Lean.Order.instCompleteLatticeUnit",
    INST_ORDER_PI = "Lean.Order.instOrderPi",
    INST_COMPLETE_LATTICE_PI = "Lean.Order.instCompleteLatticePi",
    INST_PARTIAL_ORDER_PROD = "Lean.Order.instPartialOrderProd",
    INST_COMPLETE_LATTICE_PROD = "Lean.Order.instCompleteLatticeProd",
    TOP = "Lean.Order.top",
    DO_JP_SPEC = "__do_jp_spec",
    H = "h",
    EXISTS = "Exists",
    EXISTS_INTRO = "Exists.intro",
    EQ = "Eq",
    EQ_REFL = "Eq.refl",
    AND = "And",
    AND_INTRO = "And.intro",
    OR = "Or",
    OR_INL = "Or.inl",
    OR_INR = "Or.inr",
    FALSE = "False",
    TRUE = "True",
    TRUE_INTRO = "True.intro",
    PUNIT = "PUnit",
}

/// `Expr.const n []`.
fn const0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// The constant levels of `e`'s head (`e.getAppFn.constLevels!`).
fn head_levels(e: &Expr) -> List<Level> {
    match get_app_fn(e).view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// The free variable of a local declaration.
fn decl_fvar_id(d: &LocalDecl) -> FVarId {
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            fvar_id.clone()
        }
        _ => unreachable!(),
    }
}

/// The type of a local declaration.
fn decl_type(d: &LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

/// `scope.joinPoints` as a typed map.
type JoinPoints = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, JoinPoint>;

/// `FVarIdMap`'s order (`Name.quickCmp` on the ids).
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    use lean_types::lean::expr::FVarIdApi;
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `forallBoundedTelescope ty n k` from `VCGenM` (`cleanupAnnotations := false`,
/// `whnfType := false`).
fn forall_bounded_telescope_v<R>(
    v: &mut VCGenM<'_>,
    ty: Expr,
    n: Option<usize>,
    k: impl FnOnce(&mut VCGenM<'_>, Vec<Expr>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let (ctx, xs, body) =
        meta_v(v).forall_telescope_reducing_aux(ty, n, false, false, |m, xs, body| {
            Ok((m.ctx().clone(), xs.to_vec(), body))
        })?;
    with_meta_ctx_v(v, &ctx, |v| k(v, xs, body))
}

/// `withLCtx lctx localInsts k` from `VCGenM`.
fn with_lctx_v<R>(
    v: &mut VCGenM<'_>,
    lctx: &LocalContext,
    local_insts: &LArray<lean_types::lean::metavar_context::LocalInstance>,
    k: impl FnOnce(&mut VCGenM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = meta_v(v)
        .ctx()
        .clone()
        .with_lctx(lctx.clone())
        .with_local_instances(local_insts.clone());
    with_meta_ctx_v(v, &ctx, k)
}

/// `Lean.Elab.Tactic.VCGen.isJoinPointName` (Lean v4.38): `__do_jp` or `__vcgen_jp` with optional
/// decimal suffix.
pub fn is_join_point_name(n: &Name) -> bool {
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(n);
    if let lean_types::init::prelude::NameView::Str { pre, str: s } = erased.view() {
        if matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous) {
            let s = s.as_str();
            for p in ["__do_jp", "__vcgen_jp"] {
                if let Some(rest) = s.strip_prefix(p) {
                    if rest.chars().all(|c| c.is_ascii_digit()) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// `latticeOfOrder? instPO` (Lean v4.38 `VCGen/JoinPoint.lean`): finds the `CompleteLattice`
/// instance whose order is `instPO`.
fn lattice_of_order_q(s: &mut SymM<'_>, inst_po: &Expr) -> MetaResult<Option<Expr>> {
    if let Some(args) = match_expr(inst_po, COMPLETE_LATTICE_TO_PARTIAL_ORDER.get(), 2) {
        return Ok(Some(args[1].clone()));
    }
    if match_expr(inst_po, INST_PARTIAL_ORDER_PROP.get(), 0).is_some() {
        return Ok(Some(mk_const_s(
            s,
            INST_COMPLETE_LATTICE_PROP.get().clone(),
            List::nil(),
        )?));
    }
    if match_expr(inst_po, INST_PARTIAL_ORDER_UNIT.get(), 0).is_some() {
        return Ok(Some(mk_const_s(
            s,
            INST_COMPLETE_LATTICE_UNIT.get().clone(),
            List::nil(),
        )?));
    }
    if let Some(args) = match_expr(inst_po, INST_ORDER_PI.get(), 3) {
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = args[2].view()
        else {
            return Ok(None);
        };
        let Some(lat) = lattice_of_order_q(s, body)? else {
            return Ok(None);
        };
        let pi = mk_const_s(
            s,
            INST_COMPLETE_LATTICE_PI.get().clone(),
            head_levels(inst_po),
        )?;
        let lam = crate::sym::alpha_share_builder::mk_lambda_s(
            s,
            binder_name.clone(),
            binder_info,
            binder_type.clone(),
            lat,
        )?;
        return Ok(Some(mk_app_n_s(
            s,
            pi,
            &LArray::from_vec(vec![args[0].clone(), args[1].clone(), lam]),
        )?));
    }
    if let Some(args) = match_expr(inst_po, INST_PARTIAL_ORDER_PROD.get(), 4) {
        let Some(la) = lattice_of_order_q(s, &args[2])? else {
            return Ok(None);
        };
        let Some(lb) = lattice_of_order_q(s, &args[3])? else {
            return Ok(None);
        };
        let prod = mk_const_s(
            s,
            INST_COMPLETE_LATTICE_PROD.get().clone(),
            head_levels(inst_po),
        )?;
        return Ok(Some(mk_app_n_s(
            s,
            prod,
            &LArray::from_vec(vec![args[0].clone(), args[1].clone(), la, lb]),
        )?));
    }
    if crate::data::vocab::expr::has_loose_bvars(inst_po) {
        return Ok(None);
    }
    let order_ty = crate::sym::infer_type::infer_type(s, inst_po.clone())?;
    let Some(po_args) = match_expr(&order_ty, PARTIAL_ORDER.get(), 1) else {
        return Ok(None);
    };
    let b = po_args[0].clone();
    let us = head_levels(&order_ty);
    let cl_c = mk_const_s(s, COMPLETE_LATTICE.get().clone(), us.clone())?;
    let cl_ty = mk_app_n_s(s, cl_c, &LArray::from_vec(vec![b.clone()]))?;
    let synth = crate::meta::synth_instance::exports::try_synth_instance(
        s.inner_mut(),
        cl_ty,
        lean_types::Option::none(),
    )?;
    let lean_types::lean::data::l_option::LOptionView::Some { a0: inst_cl } = synth.view() else {
        return Ok(None);
    };
    let inst_cl = crate::sym::sym_m::share_common(s, inst_cl.clone())?;
    let to_po_c = mk_const_s(s, COMPLETE_LATTICE_TO_PARTIAL_ORDER.get().clone(), us)?;
    let order = mk_app_n_s(s, to_po_c, &LArray::from_vec(vec![b, inst_cl.clone()]))?;
    let eq = crate::meta::basic::MetaOps::with_transparency(
        s.inner_mut(),
        lean_types::init::meta_types::TransparencyMode::Instances,
        |m| crate::meta::basic_misc::exports::is_def_eq(m, order, inst_po.clone()),
    )?;
    if !eq {
        return Ok(None);
    }
    Ok(Some(inst_cl))
}

/// `registerJoinPoint scope goal jp val info`: the join point `jp := val` that `wpLet?` introduced
/// into `goal : pre ⊑ wp⟦…⟧ post eposts ss` registered: `scope` with `jp`, `goal` with
/// `__do_jp_spec : ∀ xs ss, ?H xs ss → ⊤ ⊑ wp⟦jp xs⟧ post eposts ss`, and the goal
/// `∀ xs ss, ?H xs ss → ⊤ ⊑ wp⟦val xs⟧ post eposts ss` of the join RHS.
pub fn register_join_point(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    jp: &FVarId,
    val: &Expr,
    info: &WPApp,
) -> MetaResult<Option<(Scope, Vec<MVarId>)>> {
    with_mvar_context_v(v, goal, |v| {
        let user_name = {
            let lctx = meta_v(v).lctx().clone();
            crate::data::vocab::local_context::user_name(
                &crate::data::vocab::local_context::get_bang(lctx, jp.clone()),
            )
        };
        if !(v.ctx().use_jp()
            && is_join_point_name(&user_name)
            && matches!(val.view(), ExprView::Lam { .. }))
        {
            return Ok(None);
        }
        let goal_ty = get_type(meta_v(v), goal)?;
        let Some(rel) = match_expr(&goal_ty, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(None);
        };
        let (alpha, inst) = (rel[0].clone(), rel[1].clone());
        let jp_fvar = mk_fvar_s(sym_v(v), jp.clone())?;
        let jp_ty = crate::sym::infer_type::infer_type(sym_v(v), jp_fvar.clone())?;
        let num_params = crate::tactic_do::do_::vc_gen::basic::get_num_join_params(
            meta_v(v),
            &jp_ty,
            &super::wp_app::prog_ty(info),
        )?;
        let lctx = meta_v(v).lctx().clone();
        let local_insts = meta_v(v).local_instances().clone();
        let num_states = info.excess_args().len();
        let rel_levels = head_levels(&goal_ty);
        let r = forall_bounded_telescope_v(v, jp_ty, Some(num_params), |v, xs, _| {
            forall_bounded_telescope_v(
                v,
                super::wp_app::pred(info),
                Some(num_states),
                |v, ss, b| {
                    let mut xs2 = Vec::with_capacity(xs.len());
                    for x in xs {
                        xs2.push(crate::sym::sym_m::share(sym_v(v), x)?);
                    }
                    let mut ss2 = Vec::with_capacity(ss.len());
                    for st in ss {
                        ss2.push(crate::sym::sym_m::share(sym_v(v), st)?);
                    }
                    let b = crate::sym::sym_m::share(sym_v(v), b)?;
                    let Some(inst_b) = lattice_of_order_q(sym_v(v), &inst)? else {
                        return Ok(None);
                    };
                    let lvl = crate::sym::infer_type::get_level(sym_v(v), b.clone())?;
                    let Some(u) = crate::data::vocab::level::dec(&lvl).get().cloned() else {
                        return throw_error(
                            meta_v(v),
                            m!(
                                "vcgen +jp: `",
                                crate::core::rt::message::of_expr(&b),
                                "` is not a type"
                            ),
                        );
                    };
                    let top_c =
                        mk_const_s(sym_v(v), TOP.get().clone(), List::cons(u, List::nil()))?;
                    let top = mk_app_n_s(sym_v(v), top_c, &LArray::from_vec(vec![b, inst_b]))?;
                    let mut params = xs2.clone();
                    params.extend(ss2.iter().cloned());
                    let params = LArray::from_vec(params);
                    let prop = mk_sort_s(sym_v(v), Level::zero())?;
                    let hyp_ty =
                        crate::sym::abstract_s::mk_forall_fvars_s(sym_v(v), &params, &prop)?;
                    let hyp = calls::mk_fresh_expr_mvar_at(
                        meta_v(v),
                        lctx.clone(),
                        local_insts.clone(),
                        hyp_ty,
                        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                        Name::anonymous(),
                    )?;
                    let hyp = crate::sym::sym_m::share(sym_v(v), hyp)?;
                    // `entails prog`: `∀ xs ss, ?H xs ss → ⊤ ⊑ wp⟦prog⟧ post eposts ss`.
                    let entails = |v: &mut VCGenM<'_>, prog: Expr| -> MetaResult<Expr> {
                        let mut args: Vec<Expr> = info.args().iter().cloned().collect();
                        args[7] = prog;
                        let wp0 =
                            mk_app_n_s(sym_v(v), info.head().clone(), &LArray::from_vec(args))?;
                        let wp = mk_app_n_s(sym_v(v), wp0, &LArray::from_vec(ss2.clone()))?;
                        let rel_c = mk_const_s(
                            sym_v(v),
                            PARTIAL_ORDER_REL.get().clone(),
                            rel_levels.clone(),
                        )?;
                        let rel = mk_app_n_s(
                            sym_v(v),
                            rel_c,
                            &LArray::from_vec(vec![alpha.clone(), inst.clone(), top.clone(), wp]),
                        )?;
                        let h = mk_app_n_s(sym_v(v), hyp.clone(), &params)?;
                        let body =
                            mk_forall_s(sym_v(v), H.get().clone(), BinderInfo::Default, h, rel)?;
                        Ok(crate::sym::abstract_s::mk_forall_fvars_s(
                            sym_v(v),
                            &params,
                            &body,
                        )?)
                    };
                    let jp_app =
                        mk_app_n_s(sym_v(v), jp_fvar.clone(), &LArray::from_vec(xs2.clone()))?;
                    let spec_ty = entails(v, jp_app)?;
                    let val_app = crate::sym::instantiate_s::beta_s(
                        sym_v(v),
                        val,
                        &LArray::from_vec(xs2.clone()),
                    )?;
                    let rhs_ty = entails(v, val_app)?;
                    Ok(Some((mvar_id_bang(&hyp), top, spec_ty, rhs_ty)))
                },
            )
        })?;
        let Some((hyp, top, spec_ty, rhs_ty)) = r else {
            return Ok(None);
        };
        let tag = get_tag(meta_v(v), goal)?;
        let rhs =
            crate::meta::tactic_util::mk_fresh_expr_synthetic_opaque_mvar(meta_v(v), rhs_ty, tag)?;
        let rhs = crate::sym::sym_m::share(sym_v(v), rhs)?;
        let let_target = mk_let_s(
            sym_v(v),
            DO_JP_SPEC.get().clone(),
            spec_ty.clone(),
            rhs.clone(),
            goal_ty,
            false,
        )?;
        let goal = super::util::replace_target_def_eq_fast(meta_v(v), goal, &let_target)?;
        let r = crate::sym::intro::intro_n(sym_v(v), goal, 1, true)?;
        let (decl, goal) = match r.view() {
            IntrosResultView::Goal { new_decls, mvar_id } if !new_decls.is_empty() => {
                (new_decls.iter().next().unwrap().clone(), mvar_id.clone())
            }
            _ => {
                return throw_error(
                    meta_v(v),
                    m!(
                        "vcgen +jp: failed to introduce the proof of",
                        crate::core::rt::message::indent_expr(&spec_ty)
                    ),
                );
            }
        };
        let spec = mk_fvar_s(sym_v(v), decl)?;
        let rhs_goal = mvar_id_bang(&rhs);
        let join_point = JoinPoint::mk(spec, top, hyp, rhs_goal.clone(), Nat::small(num_states));
        {
            use slean_rt::containers::hash_map::HashMapExt as _;
            let (k, jp2) = (rhs_goal.clone(), join_point.clone());
            v.state().update(|s| {
                let p = s
                    .pending_join_points()
                    .clone()
                    .insert(k, lean_types::Prod::new(jp2, LArray::new()));
                s.with_pending_join_points(p)
            });
        }
        let jps: JoinPoints = lean_obj::Value::from_obj(scope.join_points().clone());
        use slean_rt::containers::tree_map::TreeMapExt as _;
        let jps = jps.insert(fvar_cmp, jp.clone(), join_point);
        let scope = scope
            .clone()
            .with_join_points(lean_obj::Value::into_obj(jps));
        Ok(Some((scope, vec![goal, rhs_goal])))
    })
}

/// `wpJump? scope goal info`: the goal `⊤ ⊑ wp⟦jp args⟧ post eposts ss` of a jump to a join point of
/// `scope` closed with `__do_jp_spec args ss ?pf`, `?pf : ?H args ss` recorded for
/// `finalizeJoinPoint`. A jump with a precondition other than `⊤` unfolds `jp` instead (`none`).
pub fn wp_jump_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<Vec<MVarId>>> {
    let prog = super::wp_app::prog(info);
    let ExprView::Fvar { fvar_id: fv } = get_app_fn(&prog).view() else {
        return Ok(None);
    };
    let jps: JoinPoints = lean_obj::Value::from_obj(scope.join_points().clone());
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let Some(jp) = jps.get(fvar_cmp, fv).cloned() else {
        return Ok(None);
    };
    with_mvar_context_v(v, goal, |v| {
        let target = get_type(meta_v(v), goal)?;
        let Some(rel) = match_expr(&target, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(None);
        };
        if rel[2] != *jp.top() {
            return Ok(None);
        }
        let num_states = jp.num_states().to_small().unwrap_or(usize::MAX);
        if info.excess_args().len() != num_states {
            return throw_error(
                meta_v(v),
                m!(
                    "vcgen +jp: the jump",
                    crate::core::rt::message::indent_expr(&prog),
                    "\ndoes not have ",
                    num_states,
                    " states"
                ),
            );
        }
        let mut args = Vec::new();
        for a in get_app_args(&prog)
            .into_iter()
            .chain(info.excess_args().iter().cloned())
        {
            args.push(reduce_head(sym_v(v), &a)?);
        }
        let hyp = mk_mvar_s(sym_v(v), jp.hyp().clone())?;
        let pf_ty = mk_app_n_s(sym_v(v), hyp, &LArray::from_vec(args.clone()))?;
        let pf = crate::meta::tactic_util::mk_fresh_expr_synthetic_opaque_mvar(
            meta_v(v),
            pf_ty,
            Name::anonymous(),
        )?;
        let pf = crate::sym::sym_m::share(sym_v(v), pf)?;
        let mut spec_args = args.clone();
        spec_args.push(pf.clone());
        let prf = mk_app_n_s(sym_v(v), jp.spec().clone(), &LArray::from_vec(spec_args))?;
        calls::assign(meta_v(v), goal, prf);
        let jump = Jump::mk(mvar_id_bang(&pf), LArray::from_vec(args), scope.clone());
        let key = jp.rhs_goal().clone();
        use slean_rt::containers::hash_map::HashMapExt as _;
        v.state().update(|s| {
            let p = s.pending_join_points().clone();
            let p = match p.get(&key).cloned() {
                Some(entry) => {
                    use lean_types::ProdApi as _;
                    let jumps = entry.snd().clone().push(jump);
                    p.insert(key, lean_types::Prod::new(entry.fst().clone(), jumps))
                }
                None => p,
            };
            s.with_pending_join_points(p)
        });
        Ok(Some(Vec::new()))
    })
}

/// `jumpLocals jp jump`: the locals of `jump` after `__do_jp_spec`, except the
/// implementation-detail hypotheses (which would become `∃` binders).
fn jump_locals(m: &mut MetaM<'_>, jp: &JoinPoint, jump: &Jump) -> MetaResult<Vec<LocalDecl>> {
    use crate::data::vocab::local_context as lc;
    let lctx = m.get_mvar_decl(jump.proof())?.lctx().clone();
    let spec_fvar = match jp.spec().view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!(),
    };
    let start = lc::index(&lc::get_bang(lctx.clone(), spec_fvar))
        .to_small()
        .unwrap_or(usize::MAX)
        + 1;
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    Ok(decls
        .iter()
        .skip(start)
        .filter_map(|d| d.get().cloned())
        .filter(|d| !(lc::is_implementation_detail(d) && lc::value_q(d, false).get().is_none()))
        .collect())
}

/// `bindLocal d φ`: `φ` under the local `d`: a `let` for a `let` local, a conjunct `d.type ∧ φ` for
/// a hypothesis that `φ` does not depend on, and `∃ d, φ` otherwise.
fn bind_local(v: &mut VCGenM<'_>, d: &LocalDecl, phi: Expr) -> MetaResult<Expr> {
    use crate::data::vocab::local_context as lc;
    let x = lc::to_expr(d.clone());
    // `mkLambdaFVars`/`mkLetFVars` re-scope a metavariable whose local context contains `d`, such
    // as the invariant of a loop in the branch.
    if lc::value_q(d, false).get().is_some() {
        return calls::mk_let_fvars(meta_v(v), &[x], phi, true, false, BinderInfo::Implicit);
    }
    let lam = calls::mk_lambda_fvars(meta_v(v), &[x], phi)?;
    let ty = decl_type(d);
    let ty_ty = crate::sym::infer_type::infer_type(sym_v(v), ty.clone())?;
    let ExprView::Lam { body, .. } = lam.view() else {
        unreachable!()
    };
    // A conjunct needs no instantiation in its proof, where each `∃` copies the rest.
    if crate::data::vocab::expr::is_prop(&ty_ty) && !crate::data::vocab::expr::has_loose_bvars(body)
    {
        return Ok(crate::data::vocab::expr3::mk_and(ty, body.clone()));
    }
    let u = crate::sym::infer_type::get_level(sym_v(v), ty.clone())?;
    Ok(mk_app_n(
        Expr::r#const(EXISTS.get().clone(), List::cons(u, List::nil())),
        &[ty, lam.clone()],
    ))
}

/// `mkOrTree ps lo hi`: the disjunction of `ps[lo:hi]`, balanced so that each disjunct has depth
/// `O(log (hi - lo))`.
fn mk_or_tree(ps: &[Expr], lo: usize, hi: usize) -> Expr {
    if hi == lo {
        const0(FALSE.get())
    } else if hi == lo + 1 {
        ps[lo].clone()
    } else {
        let mid = (lo + hi) / 2;
        crate::data::vocab::expr3::mk_or(mk_or_tree(ps, lo, mid), mk_or_tree(ps, mid, hi))
    }
}

/// `mkOrIntro φ i lo hi k`: a proof of `φ = mkOrTree ps lo hi` from the proof `k ps[i]` of its
/// disjunct `ps[i]`.
fn mk_or_intro(
    m: &mut MetaM<'_>,
    phi: &Expr,
    i: usize,
    lo: usize,
    hi: usize,
    k: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    if hi == lo + 1 {
        return k(m, phi);
    }
    let Some(args) = match_expr(phi, OR.get(), 2) else {
        return throw_error(
            m,
            m!(
                "vcgen +jp: expected a disjunction",
                crate::core::rt::message::indent_expr(phi)
            ),
        );
    };
    let (a, b) = (args[0].clone(), args[1].clone());
    let mid = (lo + hi) / 2;
    if i < mid {
        let p = mk_or_intro(m, &a, i, lo, mid, k)?;
        Ok(mk_app_n(const0(OR_INL.get()), &[a, b, p]))
    } else {
        let p = mk_or_intro(m, &b, i, mid, hi, k)?;
        Ok(mk_app_n(const0(OR_INR.get()), &[a, b, p]))
    }
}

/// The path of a jump into a trie: the index and number of the disjuncts it passes.
type TriePath = Vec<(usize, usize)>;

/// `mkTrie xs leafParams jumps i`: the trie of the `jumps` from local `i` on, over the parameters
/// `xs` of `?H`. Its disjuncts bind each distinct local `i` of the jumps above the trie of the jumps
/// that share it, and give the equations `xs[j] = args[j]` for `j ∈ leafParams` of each jump without
/// local `i`. Returns the path of each jump.
fn mk_trie(
    v: &mut VCGenM<'_>,
    xs: &[Expr],
    leaf_params: &[usize],
    jumps: &[(Jump, Vec<LocalDecl>)],
    i: usize,
) -> MetaResult<(Expr, Vec<TriePath>)> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    // `byLocal`: the group of each local `i`.
    let mut by_local: Vec<(FVarId, usize)> = Vec::new();
    for (k, (_, locals)) in jumps.iter().enumerate() {
        if let Some(d) = locals.get(i) {
            let id = decl_fvar_id(d);
            if let Some(&(_, g)) = by_local.iter().find(|(f, _)| *f == id) {
                groups[g].push(k);
                continue;
            }
            by_local.push((id, groups.len()));
        }
        groups.push(vec![k]);
    }
    let mut disjuncts = Vec::with_capacity(groups.len());
    let mut paths: Vec<TriePath> = vec![Vec::new(); jumps.len()];
    let n = groups.len();
    for (g, ks) in groups.iter().enumerate() {
        let (jump, locals) = &jumps[ks[0]];
        let (disjunct, sub_paths) = match locals.get(i) {
            Some(d) => {
                let sub: Vec<(Jump, Vec<LocalDecl>)> =
                    ks.iter().map(|&k| jumps[k].clone()).collect();
                let (phi, sub_paths) = mk_trie(v, xs, leaf_params, &sub, i + 1)?;
                let decl = meta_v(v).get_mvar_decl(jump.proof())?;
                let bound = with_lctx_v(v, decl.lctx(), decl.local_instances(), |v| {
                    bind_local(v, d, phi)
                })?;
                (bound, sub_paths)
            }
            None => {
                let mut eqs = Vec::with_capacity(leaf_params.len());
                for &j in leaf_params {
                    let alpha = crate::sym::infer_type::infer_type(sym_v(v), xs[j].clone())?;
                    let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
                    eqs.push(mk_app_n(
                        Expr::r#const(EQ.get().clone(), List::cons(u, List::nil())),
                        &[
                            alpha,
                            xs[j].clone(),
                            jump.args()
                                .get(j)
                                .cloned()
                                .unwrap_or_else(|| Expr::bvar(Nat::small(0))),
                        ],
                    ));
                }
                (
                    crate::data::vocab::expr3::mk_and_n(List::from_vec(eqs)),
                    vec![Vec::new()],
                )
            }
        };
        disjuncts.push(disjunct);
        for (&k, path) in ks.iter().zip(sub_paths) {
            let mut p = vec![(g, n)];
            p.extend(path);
            paths[k] = p;
        }
    }
    Ok((mk_or_tree(&disjuncts, 0, disjuncts.len()), paths))
}

/// `mkEqsProof φ`: a proof of the equations `args = args`, by `rfl` on each.
fn mk_eqs_proof(m: &mut MetaM<'_>, phi: &Expr) -> MetaResult<Expr> {
    if let Some(args) = match_expr(phi, AND.get(), 2) {
        let pa = mk_eqs_proof(m, &args[0])?;
        let pb = mk_eqs_proof(m, &args[1])?;
        return Ok(mk_app_n(
            const0(AND_INTRO.get()),
            &[args[0].clone(), args[1].clone(), pa, pb],
        ));
    }
    if match_expr(phi, TRUE.get(), 0).is_some() {
        return Ok(const0(TRUE_INTRO.get()));
    }
    if let Some(args) = match_expr(phi, EQ.get(), 3) {
        return Ok(mk_app_n(
            Expr::r#const(EQ_REFL.get().clone(), head_levels(phi)),
            &[args[0].clone(), args[1].clone()],
        ));
    }
    throw_error(
        m,
        m!(
            "vcgen +jp: unexpected equations",
            crate::core::rt::message::indent_expr(phi)
        ),
    )
}

/// `mkTrieProof φ path locals`: a proof of `φ`, a trie of `mkTrie` at the arguments of a jump, along
/// the `path` of the jump, whose `locals` witness its `∃`s and its conjuncts.
fn mk_trie_proof(
    m: &mut MetaM<'_>,
    phi: &Expr,
    path: &[(usize, usize)],
    locals: &[LocalDecl],
) -> MetaResult<Expr> {
    let Some(((g, n), path)) = path.split_first() else {
        return throw_error(
            m,
            m!(
                "vcgen +jp: empty path into",
                crate::core::rt::message::indent_expr(phi)
            ),
        );
    };
    let mut k = |m: &mut MetaM<'_>, phi: &Expr| -> MetaResult<Expr> {
        if path.is_empty() {
            return mk_eqs_proof(m, phi);
        }
        let Some((d, locals)) = locals.split_first() else {
            return throw_error(
                m,
                m!(
                    "vcgen +jp: missing local for",
                    crate::core::rt::message::indent_expr(phi)
                ),
            );
        };
        use crate::data::vocab::local_context as lc;
        if lc::value_q(d, false).get().is_some() {
            // `bindLocal` drops a `let` that the rest of `φ` does not use.
            let ExprView::LetE { value, body, .. } = phi.view() else {
                return mk_trie_proof(m, phi, path, locals);
            };
            let phi2 = crate::tactic_do::util::instantiate1(body, value);
            return mk_trie_proof(m, &phi2, path, locals);
        }
        let w = lc::to_expr(d.clone());
        if let Some(args) = match_expr(phi, EXISTS.get(), 2) {
            let body = crate::tactic_do::util::beta(args[1].clone(), &[w.clone()]);
            let p = mk_trie_proof(m, &body, path, locals)?;
            return Ok(mk_app_n(
                Expr::r#const(EXISTS_INTRO.get().clone(), head_levels(phi)),
                &[args[0].clone(), args[1].clone(), w, p],
            ));
        }
        if let Some(args) = match_expr(phi, AND.get(), 2) {
            let p = mk_trie_proof(m, &args[1], path, locals)?;
            return Ok(mk_app_n(
                const0(AND_INTRO.get()),
                &[args[0].clone(), args[1].clone(), w, p],
            ));
        }
        throw_error(
            m,
            m!(
                "vcgen +jp: unexpected binder",
                crate::core::rt::message::indent_expr(phi)
            ),
        )
    };
    mk_or_intro(m, phi, *g, 0, *n, &mut k)
}

/// `commonArg? jp jumps j`: the argument `jumps[k].args[j]` of every jump, if it is one term that
/// mentions only locals common to all jumps (those up to `__do_jp_spec`).
fn common_arg_q(
    v: &mut VCGenM<'_>,
    jp: &JoinPoint,
    jumps: &[Jump],
    j: usize,
) -> MetaResult<Option<Expr>> {
    use crate::data::vocab::local_context as lc;
    let Some(jump0) = jumps.first() else {
        return Ok(None);
    };
    let a = jump0
        .args()
        .get(j)
        .cloned()
        .unwrap_or_else(|| Expr::bvar(Nat::small(0)));
    if !jumps.iter().all(|jump| {
        crate::sym::expr_ptr::is_same_expr(
            &a,
            &jump
                .args()
                .get(j)
                .cloned()
                .unwrap_or_else(|| Expr::bvar(Nat::small(0))),
        )
    }) {
        return Ok(None);
    }
    let decl0 = meta_v(v).get_mvar_decl(jump0.proof())?;
    let max = with_lctx_v(v, decl0.lctx(), decl0.local_instances(), |v| {
        Ok(crate::sym::max_fvar::get_max_fvar(&a, sym_v(v))?)
    })?;
    let Some(fvar_id) = max.get().cloned() else {
        return Ok(Some(a));
    };
    let Some(d) = lc::find_q(decl0.lctx().clone(), fvar_id).get().cloned() else {
        return Ok(None);
    };
    let spec_fvar = match jp.spec().view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!(),
    };
    let spec_index = lc::index(&lc::get_bang(decl0.lctx().clone(), spec_fvar));
    Ok(if lc::index(&d) <= spec_index {
        Some(a)
    } else {
        None
    })
}

/// `finalizeJoinPoint jp jumps`: `?H` of `jp` assigned the equations of the parameters that all its
/// `jumps` agree on, above the trie of the jumps (`False` when no jump reaches `jp`), and each
/// jump's `?pf` its proof. `vcgen` processes the RHS goal of `jp` after every goal below the
/// registration, so every jump is known by then.
pub fn finalize_join_point(v: &mut VCGenM<'_>, jp: &JoinPoint, jumps: &[Jump]) -> MetaResult<()> {
    let mut jumps_locals = Vec::with_capacity(jumps.len());
    for jump in jumps {
        let locals = jump_locals(meta_v(v), jp, jump)?;
        jumps_locals.push((jump.clone(), locals));
    }
    let hyp_ty = get_type(meta_v(v), jp.hyp())?;
    let (ctx, xs) =
        meta_v(v).forall_telescope(hyp_ty, false, |m, xs, _| Ok((m.ctx().clone(), xs.to_vec())))?;
    let (paths, has_eqs) = with_meta_ctx_v(v, &ctx, |v| {
        let mut eqs = Vec::new();
        let mut leaf_params = Vec::new();
        for (j, x) in xs.iter().enumerate() {
            let alpha = crate::sym::infer_type::infer_type(sym_v(v), x.clone())?;
            // A `PUnit` parameter, such as the result `__r` of a `Unit` statement, is irrelevant.
            if crate::data::vocab::expr::is_const_of(&alpha, PUNIT.get()) {
                continue;
            }
            if let Some(a) = common_arg_q(v, jp, jumps, j)? {
                let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
                eqs.push(mk_app_n(
                    Expr::r#const(EQ.get().clone(), List::cons(u, List::nil())),
                    &[alpha, x.clone(), a],
                ));
            } else {
                leaf_params.push(j);
            }
        }
        let (trie, paths) = mk_trie(v, &xs, &leaf_params, &jumps_locals, 0)?;
        let has_eqs = !eqs.is_empty();
        let phi = if has_eqs {
            crate::data::vocab::expr3::mk_and(
                crate::data::vocab::expr3::mk_and_n(List::from_vec(eqs)),
                trie,
            )
        } else {
            trie
        };
        let val = calls::mk_lambda_fvars(meta_v(v), &xs, phi)?;
        calls::assign(meta_v(v), jp.hyp(), val);
        Ok((paths, has_eqs))
    })?;
    for ((jump, locals), path) in jumps_locals.iter().zip(paths) {
        meta_v(v).with_mvar_context(jump.proof(), |m| {
            let ty = get_type(m, jump.proof())?;
            let phi = m.instantiate_mvars(ty);
            if !has_eqs {
                let p = mk_trie_proof(m, &phi, &path, locals)?;
                calls::assign(m, jump.proof(), p);
                return Ok(());
            }
            let Some(args) = match_expr(&phi, AND.get(), 2) else {
                return throw_error(
                    m,
                    m!(
                        "vcgen +jp: expected `∧`",
                        crate::core::rt::message::indent_expr(&phi)
                    ),
                );
            };
            let pa = mk_eqs_proof(m, &args[0])?;
            let pb = mk_trie_proof(m, &args[1], &path, locals)?;
            calls::assign(
                m,
                jump.proof(),
                mk_app_n(
                    const0(AND_INTRO.get()),
                    &[args[0].clone(), args[1].clone(), pa, pb],
                ),
            );
            Ok(())
        })?;
    }
    Ok(())
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::{Option as LOption, Prod};

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.registerJoinPoint", boxed)]
    pub fn register_join_point(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        jp: FVarId,
        val: Expr,
        info: WPApp,
    ) -> MetaResult<LOption<Prod<Scope, List<MVarId>>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::register_join_point(v, &scope, &goal, &jp, &val, &info)?
                .map(|(s, gs)| Prod::new(s, List::from_vec(gs))),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.wpJump?", boxed)]
    pub fn wp_jump_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<List<MVarId>>> {
        let scope = &scope;
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::wp_jump_q(v, scope, &goal, &info)?.map(List::from_vec),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.finalizeJoinPoint", boxed)]
    pub fn finalize_join_point(v: &mut VCGenM<'_>, rhs_goal: MVarId) -> MetaResult<()> {
        crate::tactic_do::util::init();
        use slean_rt::containers::hash_map::HashMapExt as _;
        let entry = v.with_state(|s| s.pending_join_points().get(&rhs_goal).cloned());
        if let Some(p) = entry {
            let jumps: Vec<Jump> = p.snd().iter().cloned().collect();
            super::finalize_join_point(v, p.fst(), &jumps)?;
        }
        Ok(())
    }
}
