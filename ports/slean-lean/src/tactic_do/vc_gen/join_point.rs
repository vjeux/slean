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
use lean_obj::{LArray, Nat, Value as _};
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
/// `mkTrie jumps i`: the trie of `jumps` (each carrying its locals and leaf proposition) from
/// local `i` on. Returns `(trie, paths)`.
fn mk_trie(
    v: &mut VCGenM<'_>,
    jumps: &[(Jump, Vec<LocalDecl>, Expr)],
    i: usize,
) -> MetaResult<(Expr, Vec<TriePath>)> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut by_local: Vec<(FVarId, usize)> = Vec::new();
    for (k, (_, locals, _)) in jumps.iter().enumerate() {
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
        let (jump, locals, leaf) = &jumps[ks[0]];
        let (disjunct, sub_paths) = match locals.get(i) {
            Some(d) => {
                let sub: Vec<(Jump, Vec<LocalDecl>, Expr)> =
                    ks.iter().map(|&k| jumps[k].clone()).collect();
                let (phi, sub_paths) = mk_trie(v, &sub, i + 1)?;
                let decl = meta_v(v).get_mvar_decl(jump.proof())?;
                let bound = with_lctx_v(v, decl.lctx(), decl.local_instances(), |v| {
                    bind_local(v, d, phi)
                })?;
                (bound, sub_paths)
            }
            None => (leaf.clone(), vec![Vec::new()]),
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

// -----------------------------------------------------------------------------------------------
// Anti-unification of the jump arguments (Lean v4.38 `VCGen/JoinPoint.lean`)
// -----------------------------------------------------------------------------------------------

#[derive(Clone)]
struct Hole {
    fvar_id: FVarId,
    ty: Expr,
    vals: Vec<Expr>,
}

#[derive(Clone)]
struct Column {
    lhs: Expr,
    ty: Expr,
    vals: Vec<Expr>,
}

#[derive(Clone, Default)]
struct AUState {
    holes: Vec<Hole>,
    cache: std::collections::HashMap<Vec<usize>, Option<Expr>>,
}

struct AUContext {
    cutoff: usize,
    lctxs: Vec<LocalContext>,
}

fn au_key(ts: &[Expr]) -> Vec<usize> {
    ts.iter().map(|e| e.as_obj().addr()).collect()
}

fn au_is_common(v: &mut VCGenM<'_>, ctx: &AUContext, e: &Expr) -> MetaResult<bool> {
    use crate::data::vocab::local_context as lc;
    let max = crate::sym::max_fvar::get_max_fvar(e, sym_v(v))?;
    let Some(fvar_id) = max.get().cloned() else {
        return Ok(true);
    };
    let lctx = meta_v(v).ctx().lctx().clone();
    let Some(d) = lc::find_q(lctx, fvar_id).get().cloned() else {
        return Ok(false);
    };
    let idx = lc::index(&d).to_small().unwrap_or(usize::MAX);
    Ok(idx < ctx.cutoff)
}

fn au_rigid_args(m: &mut MetaM<'_>, fn_expr: &Expr, n: usize) -> MetaResult<Vec<bool>> {
    use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
    let info = crate::meta::fun_info::get_fun_info_n_args(m, fn_expr, n)?;
    let mut rigid: Vec<bool> = info
        .param_info()
        .iter()
        .map(|p| p.has_fwd_deps() || p.binder_info() == BinderInfo::InstImplicit || p.is_prop())
        .collect();
    for idx in info.result_deps().iter() {
        let i = idx.to_small().unwrap_or(usize::MAX);
        if i < rigid.len() {
            rigid[i] = true;
        }
    }
    Ok(rigid)
}

fn au_mk_hole(
    v: &mut VCGenM<'_>,
    ctx: &AUContext,
    st: &mut AUState,
    ts: &[Expr],
) -> MetaResult<Option<Expr>> {
    let ty = crate::sym::infer_type::infer_type(sym_v(v), ts[0].clone())?;
    if !au_is_common(v, ctx, &ty)? {
        return Ok(None);
    }
    let fvar_id = FVarId::mk(meta_v(v).mk_fresh_id());
    st.holes.push(Hole {
        fvar_id: fvar_id.clone(),
        ty,
        vals: ts.to_vec(),
    });
    Ok(Some(mk_fvar_s(sym_v(v), fvar_id)?))
}

fn au_look_through(cutoff: usize, lctx: &LocalContext, t: &Expr) -> Option<Expr> {
    use crate::data::vocab::local_context as lc;
    let ExprView::Fvar { fvar_id } = t.view() else {
        return None;
    };
    let d = lc::find_q(lctx.clone(), fvar_id.clone()).get().cloned()?;
    let LocalDeclView::Ldecl {
        index,
        value,
        nondep,
        ..
    } = d.view()
    else {
        return None;
    };
    if nondep || index.to_small().unwrap_or(usize::MAX) < cutoff {
        return None;
    }
    Some(au_look_through(cutoff, lctx, value).unwrap_or_else(|| value.clone()))
}

fn au_anti_unify(
    v: &mut VCGenM<'_>,
    ctx: &AUContext,
    st: &mut AUState,
    ts: &[Expr],
) -> MetaResult<Option<Expr>> {
    let key = au_key(ts);
    if let Some(r) = st.cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match au_common_part(v, ctx, st, ts)? {
        Some(g) => Some(g),
        None => au_mk_hole(v, ctx, st, ts)?,
    };
    st.cache.insert(key, r.clone());
    Ok(r)
}

fn au_common_part(
    v: &mut VCGenM<'_>,
    ctx: &AUContext,
    st: &mut AUState,
    ts: &[Expr],
) -> MetaResult<Option<Expr>> {
    let t = &ts[0];
    if ts.iter().all(|s| crate::sym::expr_ptr::is_same_expr(t, s)) && au_is_common(v, ctx, t)? {
        return Ok(Some(t.clone()));
    }
    let mut vs = Vec::with_capacity(ts.len());
    let mut any_changed = false;
    for (k, tk) in ts.iter().enumerate() {
        match au_look_through(ctx.cutoff, &ctx.lctxs[k], tk) {
            Some(val) => {
                if !crate::sym::expr_ptr::is_same_expr(&val, tk) {
                    any_changed = true;
                }
                vs.push(val);
            }
            None => vs.push(tk.clone()),
        }
    }
    if any_changed {
        return au_common_part(v, ctx, st, &vs);
    }
    let fn_expr = get_app_fn(t);
    let n = get_app_args(t).len();
    if n == 0
        || !ts.iter().all(|s| {
            crate::sym::expr_ptr::is_same_expr(&get_app_fn(s), &fn_expr)
                && get_app_args(s).len() == n
        })
    {
        return Ok(None);
    }
    if !au_is_common(v, ctx, &fn_expr)? {
        return Ok(None);
    }
    let saved = st.clone();
    let rigid = au_rigid_args(meta_v(v), &fn_expr, n)?;
    let argss: Vec<Vec<Expr>> = ts.iter().map(get_app_args).collect();
    let mut args = Vec::with_capacity(n);
    for i in 0..n {
        let ai: Vec<Expr> = argss.iter().map(|a| a[i].clone()).collect();
        let a = &ai[0];
        if ai.iter().all(|s| crate::sym::expr_ptr::is_same_expr(a, s)) && au_is_common(v, ctx, a)? {
            args.push(a.clone());
        } else if rigid.get(i).copied().unwrap_or(true) {
            *st = saved;
            return Ok(None);
        } else if let Some(u) = au_anti_unify(v, ctx, st, &ai)? {
            args.push(u);
        } else {
            *st = saved;
            return Ok(None);
        }
    }
    Ok(Some(mk_app_n_s(
        sym_v(v),
        fn_expr.clone(),
        &LArray::from_vec(args),
    )?))
}

fn anti_unify_jumps(
    v: &mut VCGenM<'_>,
    jp: &JoinPoint,
    xs: &[Expr],
    jumps: &[Jump],
) -> MetaResult<(Vec<(usize, Expr)>, Vec<Column>, Vec<Hole>)> {
    use crate::data::vocab::local_context as lc;
    let Some(jump0) = jumps.first() else {
        return Ok((Vec::new(), Vec::new(), Vec::new()));
    };
    let mut types = Vec::with_capacity(xs.len());
    for x in xs {
        types.push(crate::sym::infer_type::infer_type(sym_v(v), x.clone())?);
    }
    let decl0 = meta_v(v).get_mvar_decl(jump0.proof())?;
    let spec_fvar = match jp.spec().view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!(),
    };
    let cutoff = lc::index(&lc::get_bang(decl0.lctx().clone(), spec_fvar))
        .to_small()
        .unwrap_or(usize::MAX)
        + 1;
    let mut lctxs = Vec::with_capacity(jumps.len());
    for jump in jumps {
        lctxs.push(meta_v(v).get_mvar_decl(jump.proof())?.lctx().clone());
    }
    let ctx = AUContext { cutoff, lctxs };
    let mut st = AUState::default();
    let (eqs, mut columns) = with_lctx_v(v, decl0.lctx(), decl0.local_instances(), |v| {
        for (j, x) in xs.iter().enumerate() {
            if !crate::data::vocab::expr::is_const_of(&types[j], PUNIT.get()) {
                let x_s = crate::sym::sym_m::share(sym_v(v), x.clone())?;
                let key: Vec<usize> = jumps
                    .iter()
                    .map(|jp| jp.args().get(j).map_or(0, |a| a.as_obj().addr()))
                    .collect();
                st.cache.insert(key, Some(x_s));
            }
        }
        let mut eqs = Vec::new();
        let mut columns = Vec::new();
        for (j, x) in xs.iter().enumerate() {
            if crate::data::vocab::expr::is_const_of(&types[j], PUNIT.get()) {
                continue;
            }
            let ts: Vec<Expr> = jumps
                .iter()
                .map(|jp| {
                    jp.args()
                        .get(j)
                        .cloned()
                        .unwrap_or_else(|| Expr::bvar(Nat::small(0)))
                })
                .collect();
            if let Some(g) = au_common_part(v, &ctx, &mut st, &ts)? {
                eqs.push((j, g));
            } else {
                columns.push(Column {
                    lhs: x.clone(),
                    ty: types[j].clone(),
                    vals: ts,
                });
            }
        }
        Ok((eqs, columns))
    })?;
    for h in &st.holes {
        columns.push(Column {
            lhs: Expr::fvar(h.fvar_id.clone()),
            ty: h.ty.clone(),
            vals: h.vals.clone(),
        });
    }
    Ok((eqs, columns, st.holes))
}

fn mk_conj_proof(m: &mut MetaM<'_>, phi: &Expr, pfs: &[Expr]) -> MetaResult<Expr> {
    match pfs {
        [] => Ok(const0(TRUE_INTRO.get())),
        [pf] => Ok(pf.clone()),
        [pf, rest @ ..] => {
            let Some(args) = match_expr(phi, AND.get(), 2) else {
                return throw_error(
                    m,
                    m!(
                        "vcgen +jp: expected `∧`",
                        crate::core::rt::message::indent_expr(phi)
                    ),
                );
            };
            let pb = mk_conj_proof(m, &args[1], rest)?;
            Ok(mk_app_n(
                const0(AND_INTRO.get()),
                &[args[0].clone(), args[1].clone(), pf.clone(), pb],
            ))
        }
    }
}

enum Step {
    Bind(Expr),
    Conj(Vec<Expr>),
    LetLocal,
}

fn mk_step_proof(
    m: &mut MetaM<'_>,
    phi: &Expr,
    step: &Step,
    k: impl FnOnce(&mut MetaM<'_>, &Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    match step {
        Step::LetLocal => {
            let ExprView::LetE { value, body, .. } = phi.view() else {
                return k(m, phi);
            };
            let phi2 = crate::tactic_do::util::instantiate1(body, value);
            k(m, &phi2)
        }
        Step::Conj(pfs) => {
            let Some(args) = match_expr(phi, AND.get(), 2) else {
                return throw_error(
                    m,
                    m!(
                        "vcgen +jp: expected `∧`",
                        crate::core::rt::message::indent_expr(phi)
                    ),
                );
            };
            let pa = mk_conj_proof(m, &args[0], pfs)?;
            let pb = k(m, &args[1])?;
            Ok(mk_app_n(
                const0(AND_INTRO.get()),
                &[args[0].clone(), args[1].clone(), pa, pb],
            ))
        }
        Step::Bind(e) => {
            if let Some(args) = match_expr(phi, EXISTS.get(), 2) {
                let body = crate::tactic_do::util::beta(args[1].clone(), &[e.clone()]);
                let p = k(m, &body)?;
                return Ok(mk_app_n(
                    Expr::r#const(EXISTS_INTRO.get().clone(), head_levels(phi)),
                    &[args[0].clone(), args[1].clone(), e.clone(), p],
                ));
            }
            if let Some(args) = match_expr(phi, AND.get(), 2) {
                let p = k(m, &args[1])?;
                return Ok(mk_app_n(
                    const0(AND_INTRO.get()),
                    &[args[0].clone(), args[1].clone(), e.clone(), p],
                ));
            }
            throw_error(
                m,
                m!(
                    "vcgen +jp: unexpected binder",
                    crate::core::rt::message::indent_expr(phi)
                ),
            )
        }
    }
}

fn mk_steps_proof(
    m: &mut MetaM<'_>,
    phi: &Expr,
    steps: &[Step],
    k: impl FnOnce(&mut MetaM<'_>, &Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    match steps {
        [] => k(m, phi),
        [step, rest @ ..] => mk_step_proof(m, phi, step, |m, phi| mk_steps_proof(m, phi, rest, k)),
    }
}

fn mk_trie_proof(
    m: &mut MetaM<'_>,
    phi: &Expr,
    path: &[(usize, usize)],
    steps: &[Step],
    leaf_pfs: &[Expr],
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
            return mk_conj_proof(m, phi, leaf_pfs);
        }
        let Some((step, rest_steps)) = steps.split_first() else {
            return throw_error(
                m,
                m!(
                    "vcgen +jp: missing local for",
                    crate::core::rt::message::indent_expr(phi)
                ),
            );
        };
        mk_step_proof(m, phi, step, |m, phi| {
            mk_trie_proof(m, phi, path, rest_steps, leaf_pfs)
        })
    };
    mk_or_intro(m, phi, *g, 0, *n, &mut k)
}

fn simp_join_term(v: &mut VCGenM<'_>, scope: &Scope, e: Expr) -> MetaResult<(Expr, Option<Expr>)> {
    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
    let e = crate::sym::sym_m::share_common_inc(sym_v(v), e)?;
    let r = super::simp::run_simp_fn(v, scope, e.clone(), crate::sym::simp::simp_m::simp)?;
    match r.view() {
        ResultView::Rfl { .. } => Ok((e, None)),
        ResultView::Step { e_prime, proof, .. } => Ok((e_prime.clone(), Some(proof.clone()))),
        _ => Ok((e, None)),
    }
}

fn mk_join_eq(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    alpha: &Expr,
    lhs: &Expr,
    rhs: &Expr,
) -> MetaResult<(Expr, Option<Expr>)> {
    let (rhs_prime, pf_q) = simp_join_term(v, scope, rhs.clone())?;
    let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
    let eq = mk_app_n(
        Expr::r#const(EQ.get().clone(), List::cons(u, List::nil())),
        &[alpha.clone(), lhs.clone(), rhs_prime],
    );
    Ok((eq, pf_q))
}

fn mk_join_eq_proof(v: &mut VCGenM<'_>, lhs: &Expr, pf_q: Option<&Expr>) -> MetaResult<Expr> {
    if let Some(pf) = pf_q {
        return Ok(pf.clone());
    }
    let alpha = crate::sym::infer_type::infer_type(sym_v(v), lhs.clone())?;
    let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
    Ok(mk_app_n(
        Expr::r#const(EQ_REFL.get().clone(), List::cons(u, List::nil())),
        &[alpha, lhs.clone()],
    ))
}

/// `finalizeJoinPoint goal` (Lean v4.38 `VCGen/JoinPoint.lean`): if `goal` is a pending join point's
/// RHS goal, anti-unify jump arguments, simplify leaf values, assign `?H` and each jump's `?pf`,
/// and introduce binders via `introsHygienic`. Otherwise return `goal` unchanged.
pub fn finalize_join_point(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<MVarId> {
    use crate::data::vocab::local_context as lc;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let Some(entry) = v.with_state(|st| st.pending_join_points().get(goal).cloned()) else {
        return Ok(goal.clone());
    };
    let key = goal.clone();
    v.state().update(|st| {
        let p = st.pending_join_points().clone().erase(&key);
        st.with_pending_join_points(p)
    });
    let (jp, jumps): (JoinPoint, Vec<Jump>) = {
        use lean_types::ProdApi as _;
        (entry.fst().clone(), entry.snd().iter().cloned().collect())
    };
    let mut jumps_locals = Vec::with_capacity(jumps.len());
    for jump in &jumps {
        let locals = jump_locals(meta_v(v), &jp, jump)?;
        jumps_locals.push((jump.clone(), locals));
    }
    let (paths, holes, eq_params, leaf_pfs) = with_mvar_context_v(v, jp.hyp(), |v| {
        let hyp_ty = get_type(meta_v(v), jp.hyp())?;
        let (ctx, xs) = meta_v(v)
            .forall_telescope(hyp_ty, false, |m, xs, _| Ok((m.ctx().clone(), xs.to_vec())))?;
        with_meta_ctx_v(v, &ctx, |v| {
            let (eqs, columns, holes) = anti_unify_jumps(v, &jp, &xs, &jumps)?;
            let mut leaves: Vec<Vec<(Expr, Expr, Option<Expr>)>> = Vec::with_capacity(jumps.len());
            for (k, jump) in jumps.iter().enumerate() {
                let decl = meta_v(v).get_mvar_decl(jump.proof())?;
                let row = with_lctx_v(v, decl.lctx(), decl.local_instances(), |v| {
                    let mut out = Vec::with_capacity(columns.len());
                    for c in &columns {
                        let val = c.vals[k].clone();
                        let (eq_expr, pf_q) = mk_join_eq(v, jump.scope(), &c.ty, &c.lhs, &val)?;
                        out.push((val, eq_expr, pf_q));
                    }
                    Ok(out)
                })?;
                leaves.push(row);
            }
            let trie_jumps: Vec<(Jump, Vec<LocalDecl>, Expr)> = jumps_locals
                .iter()
                .zip(&leaves)
                .map(|((jump, locals), leaf)| {
                    let eq_list: Vec<Expr> = leaf.iter().map(|(_, eq, _)| eq.clone()).collect();
                    (
                        jump.clone(),
                        locals.clone(),
                        crate::data::vocab::expr3::mk_and_n(List::from_vec(eq_list)),
                    )
                })
                .collect();
            let (trie, paths) = mk_trie(v, &trie_jumps, 0)?;
            let mut eq_terms = Vec::with_capacity(eqs.len());
            for (j, g) in &eqs {
                let alpha = crate::sym::infer_type::infer_type(sym_v(v), xs[*j].clone())?;
                let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
                eq_terms.push(mk_app_n(
                    Expr::r#const(EQ.get().clone(), List::cons(u, List::nil())),
                    &[alpha, xs[*j].clone(), g.clone()],
                ));
            }
            let body = if eq_terms.is_empty() {
                trie
            } else {
                crate::data::vocab::expr3::mk_and(
                    crate::data::vocab::expr3::mk_and_n(List::from_vec(eq_terms)),
                    trie,
                )
            };
            let mut lctx = meta_v(v).ctx().lctx().clone();
            let z_name = crate::core::rt::names::name(&["z"]);
            for h in &holes {
                lctx = lc::mk_local_decl(
                    lctx,
                    h.fvar_id.clone(),
                    z_name.clone(),
                    h.ty.clone(),
                    BinderInfo::Default,
                    lean_types::lean::local_context::LocalDeclKind::Default,
                );
            }
            let local_insts = meta_v(v).ctx().local_instances().clone();
            let phi = with_lctx_v(v, &lctx, &local_insts, |v| {
                let mut phi = body;
                for h in holes.iter().rev() {
                    let u = crate::sym::infer_type::get_level(sym_v(v), h.ty.clone())?;
                    let lam =
                        calls::mk_lambda_fvars(meta_v(v), &[Expr::fvar(h.fvar_id.clone())], phi)?;
                    phi = mk_app_n(
                        Expr::r#const(EXISTS.get().clone(), List::cons(u, List::nil())),
                        &[h.ty.clone(), lam],
                    );
                }
                Ok(phi)
            })?;
            let val = calls::mk_lambda_fvars(meta_v(v), &xs, phi)?;
            calls::assign(meta_v(v), jp.hyp(), val);
            let eq_params: Vec<usize> = eqs.into_iter().map(|(j, _)| j).collect();
            let leaf_pfs: Vec<Vec<(Expr, Option<Expr>)>> = leaves
                .into_iter()
                .map(|row| row.into_iter().map(|(val, _, pf_q)| (val, pf_q)).collect())
                .collect();
            Ok((paths, holes, eq_params, leaf_pfs))
        })
    })?;
    for (k, (jump, locals)) in jumps_locals.iter().enumerate() {
        with_mvar_context_v(v, jump.proof(), |v| {
            let ty = get_type(meta_v(v), jump.proof())?;
            let phi = meta_v(v).instantiate_mvars(ty);
            let mut eq_pfs_k = Vec::with_capacity(eq_params.len());
            for &j in &eq_params {
                let arg_j = jump
                    .args()
                    .get(j)
                    .cloned()
                    .unwrap_or_else(|| Expr::bvar(Nat::small(0)));
                eq_pfs_k.push(mk_join_eq_proof(v, &arg_j, None)?);
            }
            let mut leaf_pfs_k = Vec::with_capacity(leaf_pfs[k].len());
            for (val, pf_q) in &leaf_pfs[k] {
                leaf_pfs_k.push(mk_join_eq_proof(v, val, pf_q.as_ref())?);
            }
            let mut top: Vec<Step> = holes
                .iter()
                .map(|h| Step::Bind(h.vals[k].clone()))
                .collect();
            if !eq_params.is_empty() {
                top.push(Step::Conj(eq_pfs_k));
            }
            let steps: Vec<Step> = locals
                .iter()
                .map(|d| {
                    if lc::value_q(d, false).get().is_some() {
                        Step::LetLocal
                    } else {
                        Step::Bind(lc::to_expr(d.clone()))
                    }
                })
                .collect();
            let prf = mk_steps_proof(meta_v(v), &phi, &top, |m, phi| {
                mk_trie_proof(m, phi, &paths[k], &steps, &leaf_pfs_k)
            })?;
            calls::assign(meta_v(v), jump.proof(), prf);
            Ok(())
        })?;
    }
    super::util::intros_hygienic(v, goal)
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
    pub fn finalize_join_point(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<MVarId> {
        crate::tactic_do::util::init();
        super::finalize_join_point(v, &goal)
    }
}
