//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Simp.Result` and `Step` combinators, the theorem usage
//! records, the congruence steps (`congrArgs`, `simpAppUsingCongr`, `tryAutoCongrTheorem?`) and
//! the proofs they build.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::runtime::*;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
use lean_types::lean::meta::tactic::simp::types::UsedSimps;

crate::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_SIMP_CONGR = "Meta.Tactic.simp.congr";
    C_CONGR_THM = "congr.thm";
    N_CAST = "cast";
    N_EQ_REC = "Eq.rec";
    N_EQ_NDREC = "Eq.ndrec";
    N_EQ_REFL = "Eq.refl";
    N_CONGR_FUN = "congrFun";
    N_CONGR_FUN_PRIME = "congrFun'";
    N_CONGR_ARG = "congrArg";
    N_CONGR = "congr";
}

pub type R<T> = MetaResult<T>;

fn opt(e: Option<Expr>) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(e)
}

/// `{ expr, proof?, cache }`.
pub fn mk_result(expr: Expr, proof: Option<Expr>, cache: bool) -> SimpResult {
    SimpResult::mk(expr, opt(proof), cache)
}

/// `{ expr := e }`.
pub fn result_of(e: Expr) -> SimpResult {
    mk_result(e, None, true)
}

pub fn proof_of(r: &SimpResult) -> Option<Expr> {
    r.proof_q().get().cloned()
}

/// `mkEqTransOptProofResult h? cache r`.
pub fn mk_eq_trans_opt_proof_result(
    m: &mut MetaM<'_>,
    h: Option<Expr>,
    cache: bool,
    r: SimpResult,
) -> R<SimpResult> {
    match (h, cache) {
        (None, true) => Ok(r),
        (None, false) => Ok(r.with_cache(false)),
        (Some(p1), cache) => match proof_of(&r) {
            None => {
                let c = cache && r.cache();
                Ok(r.with_proof_q(opt(Some(p1))).with_cache(c))
            }
            Some(p2) => {
                let p = crate::meta::app_builder::exports::mk_eq_trans(m, p1, p2)?;
                let c = cache && r.cache();
                Ok(r.with_proof_q(opt(Some(p))).with_cache(c))
            }
        },
    }
}

/// `Result.mkEqTrans r₁ r₂`.
pub fn result_mk_eq_trans(m: &mut MetaM<'_>, r1: &SimpResult, r2: SimpResult) -> R<SimpResult> {
    mk_eq_trans_opt_proof_result(m, proof_of(r1), r1.cache(), r2)
}

/// `Result.mkEqSymm e r`.
pub fn result_mk_eq_symm(m: &mut MetaM<'_>, e: Expr, r: SimpResult) -> R<SimpResult> {
    match proof_of(&r) {
        None => Ok(r.with_expr(e)),
        Some(p) => {
            let p = crate::meta::app_builder::exports::mk_eq_symm(m, p)?;
            Ok(r.with_expr(e).with_proof_q(opt(Some(p))))
        }
    }
}

/// The `PHashMap Origin Nat` fields of `UsedSimps` and `Diagnostics`.
fn origin_nat_map(
    o: &lean_obj::Obj,
) -> lean_types::lean::data::persistent_hash_map::PersistentHashMap<Origin, lean_obj::Nat> {
    lean_obj::Value::from_obj(o.clone())
}

/// `UsedSimps.insert s thmId`. Rust callers keep the compiled version until the batch's
/// switch-on (`used_simps_insert_ported` is the port).
pub fn used_simps_insert(s: UsedSimps, thm_id: Origin) -> UsedSimps {
    crate::simp::types::exports::used_simps_insert_e(s, thm_id)
}

/// `UsedSimps.insert s thmId`, ported: a new theorem gets the next insertion index.
pub fn used_simps_insert_ported(s: UsedSimps, thm_id: Origin) -> UsedSimps {
    use lean_types::lean::meta::tactic::simp::types::UsedSimpsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let map = origin_nat_map(s.map());
    if map.contains(&thm_id) {
        return s;
    }
    let size = s.size().clone();
    let next = size.add(&lean_obj::Nat::small(1));
    UsedSimps::mk(lean_obj::Value::into_obj(map.insert(thm_id, size)), next)
}

/// `TransformStep.toStep s`.
pub fn transform_step_to_step(s: &lean_types::lean::meta::transform::TransformStep) -> Step {
    use lean_types::lean::meta::transform::TransformStepView as V;
    match s.view() {
        V::Done { e } => Step::done(result_of(e.clone())),
        V::Visit { e } => Step::visit(result_of(e.clone())),
        V::Continue { e_q } => match e_q.get() {
            Some(e) => {
                Step::r#continue(lean_types::Option::from_option(Some(result_of(e.clone()))))
            }
            None => Step::r#continue(lean_types::Option::from_option(None)),
        },
    }
}

/// `mkEqTransResultStep r s`.
pub fn mk_eq_trans_result_step(m: &mut MetaM<'_>, r: &SimpResult, s: Step) -> R<Step> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    match s.view() {
        V::Done { r: r2 } => Ok(Step::done(mk_eq_trans_opt_proof_result(
            m,
            proof_of(r),
            r.cache(),
            r2.clone(),
        )?)),
        V::Visit { e: r2 } => Ok(Step::visit(mk_eq_trans_opt_proof_result(
            m,
            proof_of(r),
            r.cache(),
            r2.clone(),
        )?)),
        V::Continue { e_q } => match e_q.get() {
            None => Ok(Step::r#continue(lean_types::Option::from_option(Some(
                r.clone(),
            )))),
            Some(r2) => {
                let r3 = mk_eq_trans_opt_proof_result(m, proof_of(r), r.cache(), r2.clone())?;
                Ok(Step::r#continue(lean_types::Option::from_option(Some(r3))))
            }
        },
    }
}

/// `isDiagnosticsEnabled`.
pub fn diag_enabled(m: &mut SimpM<'_>) -> bool {
    use crate::core::rt::core_m::CoreOps;
    m.meta_m().inner().is_diagnostics_enabled()
}

/// `recordTriedSimpTheorem thmId` (a `modifyDiag`: nothing unless diagnostics are on).
pub fn record_tried_simp_theorem(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
    record_tried_simp_theorem_ported(m, thm_id)
}

/// `recordSimpTheorem thmId`. Rust callers keep the compiled version until the batch's
/// switch-on (`record_simp_theorem_ported` is the port).
pub fn record_simp_theorem(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
    crate::simp::types::exports::record_simp_theorem_e(m, thm_id).map(|_| ())
}

/// `recordSimpTheorem thmId`, ported: the diagnostics' use counter (a `modifyDiag`), then the
/// theorem into `usedTheorems`, an equation theorem `foo.eq_1` used forward recorded as `foo`.
pub fn record_simp_theorem_ported(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
    record_used_counter(m, &thm_id);
    record_used_theorem(m, thm_id)
}

/// `recordSimpTheorem thmId`'s `modifyDiag`: the diagnostics' use counter.
pub fn record_used_counter(m: &mut SimpM<'_>, thm_id: &Origin) {
    use lean_types::lean::meta::tactic::simp::types::DiagnosticsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    if diag_enabled(m) {
        let id = thm_id.clone();
        m.modify_simp_state(|s| {
            let diag = s.diag().clone();
            let counter = origin_nat_map(diag.used_thm_counter());
            let c_new = match counter.find(&id) {
                Some(c) => c.add(&lean_obj::Nat::small(1)),
                None => lean_obj::Nat::small(1),
            };
            let diag =
                diag.with_used_thm_counter(lean_obj::Value::into_obj(counter.insert(id, c_new)));
            s.with_diag(diag)
        });
    }
}

/// `recordSimpTheorem thmId`'s `usedTheorems` entry: an equation theorem `foo.eq_1` used forward
/// is recorded as `foo` (issue #3547).
pub fn record_used_theorem(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginView;
    let thm_id = match thm_id.view() {
        OriginView::Decl {
            decl_name,
            post,
            inv: false,
        } => {
            let (decl_name, post) = (decl_name.clone(), post);
            match crate::meta::eqns::exports::is_eqn_thm_q(m.meta_m().inner_mut(), &decl_name)?
                .get()
            {
                Some(d) => Origin::decl(d.clone(), post, false),
                None => thm_id,
            }
        }
        _ => thm_id,
    };
    m.modify_simp_state(|s| {
        let used = s.used_theorems().clone();
        s.with_used_theorems(used_simps_insert_ported(used, thm_id))
    });
    Ok(())
}

/// `recordCongrTheorem declName` (a `modifyDiag`).
pub fn record_congr_theorem(m: &mut SimpM<'_>, decl_name: Name) -> R<()> {
    record_congr_theorem_ported(m, decl_name)
}

/// `recordTheoremWithBadKeys thm` (a `modifyDiag`).
pub fn record_theorem_with_bad_keys(
    m: &mut SimpM<'_>,
    thm: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
) -> R<()> {
    record_theorem_with_bad_keys_ported(m, thm)
}

/// `recordTriedSimpTheorem thmId`, ported: the diagnostics' tried counter (a `modifyDiag`).
pub fn record_tried_simp_theorem_ported(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
    use lean_types::lean::meta::tactic::simp::types::DiagnosticsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    if diag_enabled(m) {
        m.modify_simp_state(|s| {
            let diag = s.diag().clone();
            let counter = origin_nat_map(diag.tried_thm_counter());
            let c_new = match counter.find(&thm_id) {
                Some(c) => c.add(&lean_obj::Nat::small(1)),
                None => lean_obj::Nat::small(1),
            };
            let diag = diag
                .with_tried_thm_counter(lean_obj::Value::into_obj(counter.insert(thm_id, c_new)));
            s.with_diag(diag)
        });
    }
    Ok(())
}

/// `recordCongrTheorem declName`, ported: the diagnostics' congruence counter.
pub fn record_congr_theorem_ported(m: &mut SimpM<'_>, decl_name: Name) -> R<()> {
    use lean_types::lean::meta::tactic::simp::types::DiagnosticsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    if diag_enabled(m) {
        m.modify_simp_state(|s| {
            let diag = s.diag().clone();
            let counter: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                Name,
                lean_obj::Nat,
            > = lean_obj::Value::from_obj(diag.congr_thm_counter().clone());
            let c_new = match counter.find(&decl_name) {
                Some(c) => c.add(&lean_obj::Nat::small(1)),
                None => lean_obj::Nat::small(1),
            };
            let diag = diag.with_congr_thm_counter(lean_obj::Value::into_obj(
                counter.insert(decl_name, c_new),
            ));
            s.with_diag(diag)
        });
    }
    Ok(())
}

/// `recordTheoremWithBadKeys thm`, ported: pushed once (by pointer, as Lean's `ptrEq`).
pub fn record_theorem_with_bad_keys_ported(
    m: &mut SimpM<'_>,
    thm: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
) -> R<()> {
    use lean_types::lean::meta::tactic::simp::types::DiagnosticsApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    if diag_enabled(m) {
        m.modify_simp_state(|s| {
            let diag = s.diag().clone();
            let thms: lean_types::lean::data::persistent_array::PersistentArray<
                lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
            > = lean_obj::Value::from_obj(diag.thms_with_bad_keys().clone());
            let present = thms.foldl(false, |acc, t| acc || t.as_obj().ptr_eq(thm.as_obj()));
            if present {
                return s;
            }
            let diag = diag.with_thms_with_bad_keys(lean_obj::Value::into_obj(thms.push(thm)));
            s.with_diag(diag)
        });
    }
    Ok(())
}

/// `s.contains thmId`.
pub fn used_simps_contains(s: &UsedSimps, thm_id: &Origin) -> bool {
    use lean_types::lean::meta::tactic::simp::types::UsedSimpsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    origin_nat_map(s.map()).contains(thm_id)
}

/// `Result.getProof r`.
pub fn result_get_proof(m: &mut MetaM<'_>, r: &SimpResult) -> R<Expr> {
    match proof_of(r) {
        Some(p) => Ok(p),
        None => crate::meta::app_builder::exports::mk_eq_refl(m, r.expr().clone()),
    }
}

/// `Result.getProof' source r`.
pub fn result_get_proof_prime(m: &mut MetaM<'_>, source: &Expr, r: &SimpResult) -> R<Expr> {
    match proof_of(r) {
        Some(p) => Ok(p),
        None => {
            if m.is_def_eq(source.clone(), r.expr().clone())? {
                crate::meta::app_builder::exports::mk_eq_refl(m, r.expr().clone())
            } else {
                let refl = crate::meta::app_builder::exports::mk_eq_refl(m, r.expr().clone())?;
                let eq =
                    crate::meta::app_builder::exports::mk_eq(m, source.clone(), r.expr().clone())?;
                crate::meta::app_builder::exports::mk_expected_type_hint(m, refl, eq)
            }
        }
    }
}

/// `Result.mkCast r e`.
pub fn result_mk_cast(m: &mut MetaM<'_>, r: &SimpResult, e: Expr) -> R<Expr> {
    let p = result_get_proof(m, r)?;
    crate::meta::app_builder::exports::mk_app_m(
        m,
        N_CAST.get().clone(),
        LArray::from_vec(vec![p, e]),
    )
}

/// `Result.mkEqMPR r e`.
pub fn result_mk_eq_mpr(m: &mut MetaM<'_>, r: &SimpResult, e: Expr) -> R<Expr> {
    if proof_of(r).is_none() && r.expr() == &e {
        Ok(e)
    } else {
        let p = result_get_proof(m, r)?;
        crate::meta::app_builder::exports::mk_eq_mpr(m, p, e)
    }
}

/// `Result.mkEqMP r e`.
pub fn result_mk_eq_mp(m: &mut MetaM<'_>, r: &SimpResult, e: Expr) -> R<Expr> {
    if proof_of(r).is_none() && r.expr() == &e {
        Ok(e)
    } else {
        let p = result_get_proof(m, r)?;
        crate::meta::app_builder::exports::mk_eq_mp(m, p, e)
    }
}

/// `mkCongrFun r a`.
pub fn mk_congr_fun(m: &mut MetaM<'_>, r: &SimpResult, a: Expr) -> R<SimpResult> {
    let e = Expr::app(r.expr().clone(), a.clone());
    match proof_of(r) {
        None => Ok(mk_result(e, None, true)),
        Some(h) => Ok(mk_result(
            e,
            Some(crate::meta::app_builder::exports::mk_congr_fun(m, h, a)?),
            true,
        )),
    }
}

/// `mkCongrArg f r`.
pub fn mk_congr_arg(m: &mut MetaM<'_>, f: Expr, r: &SimpResult) -> R<SimpResult> {
    let e = Expr::app(f.clone(), r.expr().clone());
    match proof_of(r) {
        None => Ok(mk_result(e, None, true)),
        Some(h) => Ok(mk_result(
            e,
            Some(crate::meta::app_builder::exports::mk_congr_arg(m, f, h)?),
            true,
        )),
    }
}

/// `mkCongr r₁ r₂`.
pub fn mk_congr(m: &mut MetaM<'_>, r1: &SimpResult, r2: &SimpResult) -> R<SimpResult> {
    let e = Expr::app(r1.expr().clone(), r2.expr().clone());
    match (proof_of(r1), proof_of(r2)) {
        (None, None) => Ok(mk_result(e, None, true)),
        (Some(h), None) => Ok(mk_result(
            e,
            Some(crate::meta::app_builder::exports::mk_congr_fun(
                m,
                h,
                r2.expr().clone(),
            )?),
            true,
        )),
        (None, Some(h)) => Ok(mk_result(
            e,
            Some(crate::meta::app_builder::exports::mk_congr_arg(
                m,
                r1.expr().clone(),
                h,
            )?),
            true,
        )),
        (Some(h1), Some(h2)) => Ok(mk_result(
            e,
            Some(crate::meta::app_builder::exports::mk_congr(m, h1, h2)?),
            true,
        )),
    }
}

/// `mkImpCongr src r₁ r₂`.
pub fn mk_imp_congr(
    m: &mut MetaM<'_>,
    src: &Expr,
    r1: &SimpResult,
    r2: &SimpResult,
) -> R<SimpResult> {
    let e = src.update_forall(r1.expr().clone(), r2.expr().clone());
    match (proof_of(r1), proof_of(r2)) {
        (None, None) => Ok(mk_result(e, None, true)),
        _ => {
            let p1 = result_get_proof(m, r1)?;
            let p2 = result_get_proof(m, r2)?;
            Ok(mk_result(
                e,
                Some(crate::meta::app_builder::exports::mk_imp_congr(m, p1, p2)?),
                true,
            ))
        }
    }
}

fn is_dummy_eq_rec(e: &Expr) -> bool {
    (crate::data::vocab::expr::is_app_of_arity(e, N_EQ_REC.get(), Nat::small(6))
        || crate::data::vocab::expr::is_app_of_arity(e, N_EQ_NDREC.get(), Nat::small(6)))
        && crate::data::vocab::expr::is_app_of(
            &crate::data::vocab::expr::app_arg_bang(e),
            N_EQ_REFL.get(),
        )
}

fn elim_dummy_eq_rec(e: &Expr) -> Expr {
    let mut e = e.clone();
    while is_dummy_eq_rec(&e) {
        e = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(&e),
        ));
    }
    e
}

/// `removeUnnecessaryCasts e`.
pub fn remove_unnecessary_casts(e: &Expr) -> Expr {
    let mut args = e.get_app_args();
    let mut modified = false;
    for a in args.iter_mut() {
        if is_dummy_eq_rec(a) {
            *a = elim_dummy_eq_rec(a);
            modified = true;
        }
    }
    if modified {
        args.iter()
            .fold(e.get_app_fn().clone(), |f, a| Expr::app(f, a.clone()))
    } else {
        e.clone()
    }
}

/// `Simp.simp e` (`@[extern "lean_simp"]`): `simpImpl` directly (no round trip through the
/// exported entry).
pub fn simp(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    crate::simp::main::simp_impl(m, e)
}

/// `Simp.dsimp e` (`@[extern "lean_dsimp"]`).
pub fn dsimp(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    crate::simp::dsimp::dsimp_impl(m, e)
}

fn whnf_d_type_is_arrow(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let t = m.infer_type(e.clone())?;
    let t = m.whnf_d(t)?;
    Ok(crate::data::vocab::expr::is_arrow(&t))
}

fn trace_app(m: &mut SimpM<'_>, i: usize, n: usize, a: &Expr, fwd: bool) -> R<()> {
    if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP.get()) {
        let msg = m!(
            "app [",
            i.to_string(),
            "] ",
            n.to_string(),
            " ",
            a.clone(),
            " hasFwdDeps: ",
            if fwd { "true" } else { "false" }
        );
        add_trace(m.meta_m(), C_DEBUG_SIMP.get(), msg)?;
    }
    Ok(())
}

/// `congrArgs r args`.
pub fn congr_args(m: &mut SimpM<'_>, r: SimpResult, args: &[Expr]) -> R<SimpResult> {
    if args.is_empty() {
        return Ok(r);
    }
    let cfg = m.simp_ctx().config().clone();
    let infos = crate::meta::fun_info::exports::get_fun_info_n_args(
        m.meta_m(),
        r.expr().clone(),
        Nat::small(args.len()),
    )?
    .param_info()
    .clone();
    let mut r = r;
    for (i, arg) in args.iter().enumerate() {
        if let Some(info) = infos.get(i) {
            trace_app(m, i, infos.len(), arg, info.has_fwd_deps())?;
            if info.is_instance() && (!cfg.instances() || cfg.ground()) {
                r = mk_congr_fun(m.meta_m(), &r, arg.clone())?;
            } else if !info.has_fwd_deps() {
                let ra = simp(m, arg.clone())?;
                r = mk_congr(m.meta_m(), &r, &ra)?;
            } else if whnf_d_type_is_arrow(m.meta_m(), r.expr())? {
                let ra = simp(m, arg.clone())?;
                r = mk_congr(m.meta_m(), &r, &ra)?;
            } else {
                let a = dsimp(m, arg.clone())?;
                r = mk_congr_fun(m.meta_m(), &r, a)?;
            }
        } else if whnf_d_type_is_arrow(m.meta_m(), r.expr())? {
            let ra = simp(m, arg.clone())?;
            r = mk_congr(m.meta_m(), &r, &ra)?;
        } else {
            let a = dsimp(m, arg.clone())?;
            r = mk_congr_fun(m.meta_m(), &r, a)?;
        }
    }
    Ok(r)
}

fn mk_const2(n: &Name, u: Level, v: Level) -> Expr {
    Expr::r#const(n.clone(), List::cons(u, List::cons(v, List::nil())))
}

fn app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `mkCongrFun' e r a`.
fn mk_congr_fun_prime(m: &mut MetaM<'_>, e: &Expr, r: &SimpResult, a: Expr) -> R<SimpResult> {
    let e2 = e.update_app(r.expr().clone(), a.clone());
    match proof_of(r) {
        None => Ok(mk_result(e2, None, true)),
        Some(hf) => {
            let alpha = m.infer_type(a.clone())?;
            let u = crate::meta::infer_type::get_level(m, &alpha)?;
            let te = m.infer_type(e.clone())?;
            let v = crate::meta::infer_type::get_level(m, &te)?;
            let f = crate::data::vocab::expr::app_fn_bang(e);
            let tf = m.infer_type(f.clone())?;
            let tf = m.whnf_d(tf)?;
            let ExprView::ForallE {
                binder_name: x,
                body: beta_x,
                ..
            } = tf.view()
            else {
                return crate::meta::imports::throw_error_meta(
                    m,
                    m!(
                        "failed to build congruence proof, function expected",
                        indent_expr(&f)
                    ),
                );
            };
            let beta = Expr::lam(
                x.clone(),
                alpha.clone(),
                beta_x.clone(),
                BinderInfo::Default,
            );
            let p = app_n(
                mk_const2(N_CONGR_FUN.get(), u, v),
                vec![alpha, beta, f, r.expr().clone(), hf, a],
            );
            Ok(mk_result(e2, Some(p), true))
        }
    }
}

/// `mkCongrPrefix declName e`.
fn mk_congr_prefix(m: &mut MetaM<'_>, decl_name: &Name, e: &Expr) -> R<Expr> {
    let alpha = m.infer_type(crate::data::vocab::expr::app_arg_bang(e))?;
    let u = crate::meta::infer_type::get_level(m, &alpha)?;
    let beta = m.infer_type(e.clone())?;
    let v = crate::meta::infer_type::get_level(m, &beta)?;
    Ok(app_n(mk_const2(decl_name, u, v), vec![alpha, beta]))
}

/// `mkCongrArg' e f r` (unused in Lean too).
#[allow(dead_code)]
fn mk_congr_arg_prime(m: &mut MetaM<'_>, e: &Expr, f: Expr, r: &SimpResult) -> R<SimpResult> {
    let e2 = e.update_app(f.clone(), r.expr().clone());
    match proof_of(r) {
        None => Ok(mk_result(e2, None, true)),
        Some(ha) => {
            let h = mk_congr_prefix(m, N_CONGR_ARG.get(), e)?;
            Ok(mk_result(
                e2,
                Some(app_n(
                    h,
                    vec![
                        crate::data::vocab::expr::app_arg_bang(e),
                        r.expr().clone(),
                        f,
                        ha,
                    ],
                )),
                true,
            ))
        }
    }
}

/// `mkCongr' e r₁ r₂`.
fn mk_congr_prime(m: &mut MetaM<'_>, e: &Expr, r1: &SimpResult, r2: &SimpResult) -> R<SimpResult> {
    let e2 = e.update_app(r1.expr().clone(), r2.expr().clone());
    match (proof_of(r1), proof_of(r2)) {
        (None, None) => Ok(mk_result(e2, None, true)),
        (Some(hf), None) => {
            let h = mk_congr_prefix(m, N_CONGR_FUN_PRIME.get(), e)?;
            Ok(mk_result(
                e2,
                Some(app_n(
                    h,
                    vec![
                        crate::data::vocab::expr::app_fn_bang(e),
                        r1.expr().clone(),
                        hf,
                        r2.expr().clone(),
                    ],
                )),
                true,
            ))
        }
        (None, Some(ha)) => {
            let h = mk_congr_prefix(m, N_CONGR_ARG.get(), e)?;
            Ok(mk_result(
                e2,
                Some(app_n(
                    h,
                    vec![
                        crate::data::vocab::expr::app_arg_bang(e),
                        r2.expr().clone(),
                        r1.expr().clone(),
                        ha,
                    ],
                )),
                true,
            ))
        }
        (Some(hf), Some(ha)) => {
            let h = mk_congr_prefix(m, N_CONGR.get(), e)?;
            Ok(mk_result(
                e2,
                Some(app_n(
                    h,
                    vec![
                        crate::data::vocab::expr::app_fn_bang(e),
                        r1.expr().clone(),
                        crate::data::vocab::expr::app_arg_bang(e),
                        r2.expr().clone(),
                        hf,
                        ha,
                    ],
                )),
                true,
            ))
        }
    }
}

/// `simpAppUsingCongr e`.
pub fn simp_app_using_congr(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let f = e.get_app_fn().clone();
    let num_args = e.get_app_num_args();
    let cfg = m.simp_ctx().config().clone();
    let infos = crate::meta::fun_info::exports::get_fun_info_n_args(
        m.meta_m(),
        f.clone(),
        Nat::small(num_args),
    )?
    .param_info()
    .clone();
    simp_app_visit(m, &f, &cfg, &infos, e, num_args)
}

fn simp_app_visit(
    m: &mut SimpM<'_>,
    f: &Expr,
    cfg: &SimpConfig,
    infos: &LArray<lean_types::lean::meta::basic::ParamInfo>,
    e: &Expr,
    i: usize,
) -> R<SimpResult> {
    if i == 0 {
        return simp(m, f.clone());
    }
    m.meta_m().check_system("simp")?;
    let i = i - 1;
    let Some((fe, a)) = app_parts(e) else {
        unreachable!("simpAppUsingCongr: an application")
    };
    let (fe, a) = (fe.clone(), a.clone());
    let fr = simp_app_visit(m, f, cfg, infos, &fe, i)?;
    if let Some(info) = infos.get(i) {
        trace_app(m, i, infos.len(), &a, info.has_fwd_deps())?;
        if info.is_instance() && (!cfg.instances() || cfg.ground()) {
            mk_congr_fun_prime(m.meta_m(), e, &fr, a)
        } else if !info.has_fwd_deps() {
            let ra = simp(m, a)?;
            mk_congr_prime(m.meta_m(), e, &fr, &ra)
        } else if whnf_d_type_is_arrow(m.meta_m(), &fe)? {
            let ra = simp(m, a)?;
            mk_congr_prime(m.meta_m(), e, &fr, &ra)
        } else {
            let a2 = dsimp(m, a)?;
            mk_congr_fun_prime(m.meta_m(), e, &fr, a2)
        }
    } else if whnf_d_type_is_arrow(m.meta_m(), &fe)? {
        let ra = simp(m, a)?;
        mk_congr_prime(m.meta_m(), e, &fr, &ra)
    } else {
        let a2 = dsimp(m, a)?;
        mk_congr_fun_prime(m.meta_m(), e, &fr, a2)
    }
}

/// `mkCongrSimp? f` (Lean's: its `profileitM` category and congruence cache).
pub fn mk_congr_simp_q(
    m: &mut SimpM<'_>,
    f: Expr,
) -> R<Option<lean_types::lean::meta::congr_theorems::CongrTheorem>> {
    mk_congr_simp_q_ported(m, f)
}

thread_local! {
    /// The actions of this thread's `profileit_simp` calls in progress, innermost last, as
    /// slean-meta's `profileit_meta` keeps them: the Lean closure captures no Lean value
    /// (spec 003 FR13).
    static PROFILE_ACTIONS_SIMP: std::cell::RefCell<
        Vec<Box<dyn Fn(&mut SimpM<'_>) -> Result<lean_obj::Obj, lean_obj::Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// `profileitM Exception category opts x` in `SimpM`: `x` timed under `category` when the
/// profiler is on (Lean's `profileitIOUnsafe` over the action applied to the handle's context),
/// as slean-meta's `profileit_meta` does for `MetaM`; with the profiler off, `x` runs directly.
pub fn profileit_simp<T: lean_obj::Value>(
    m: &mut SimpM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    x: impl Fn(&mut SimpM<'_>) -> R<Option<T>> + 'static,
) -> R<Option<T>> {
    use lean_obj::closure::Closure;
    if !crate::meta::imports::get_profiler(opts) {
        return x(m);
    }
    let depth = PROFILE_ACTIONS_SIMP.with(|s| {
        let mut s = s.borrow_mut();
        s.push(Box::new(move |m| match x(m) {
            Ok(v) => Ok(lean_types::Option::from_option(v).into_obj()),
            Err(e) => Err(e.into_obj()),
        }));
        s.len()
    });
    let action = Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(0, |m, _| {
        let f = PROFILE_ACTIONS_SIMP
            .with(|s| s.borrow_mut().pop())
            .expect("profileit_simp: the action of this thread's profileitIOUnsafe call");
        f(m)
    });
    // The action applied to the handle's context arguments: an `EIO Exception (Option T)`.
    let n = <SimpM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).clone().apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_types::Option<T>, lean_types::lean::exception::Exception> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &lean_obj::LString::new(category),
            opts,
            eio,
            Name::anonymous(),
        ));
    PROFILE_ACTIONS_SIMP.with(|s| s.borrow_mut().truncate(depth - 1));
    r.map(|o| o.get().cloned())
}

/// `mkCongrSimp?.go?`: no theorem when every argument is fixed or rewritten by `Eq`, else
/// `mkCongrSimpCore?` over the function's congruence kinds.
fn mk_congr_simp_go_q(
    m: &mut MetaM<'_>,
    f: &Expr,
    congr_consts: bool,
) -> R<Option<lean_types::lean::meta::congr_theorems::CongrTheorem>> {
    use lean_types::lean::meta::congr_theorems::{CongrArgKind as K, CongrTheoremApi as _};
    let info = crate::meta::fun_info::get_fun_info(m, f, None)?;
    let kinds = crate::meta::congr_theorems::get_congr_simp_kinds(m, f, &info)?;
    if kinds.iter().all(|k| matches!(k, K::Fixed | K::Eq)) {
        return Ok(None);
    }
    let core = |m: &mut MetaM<'_>, kinds: &[K]| {
        crate::meta::congr_theorems::mk_congr_simp_core_q(m, f, &info, kinds, true)
    };
    if !congr_consts {
        return core(m, &kinds);
    }
    let ExprView::Const { decl_name, us } = f.view() else {
        return core(m, &kinds);
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    let Some(thm) =
        crate::meta::congr_theorems::mk_congr_simp_for_const_q(m, decl_name.clone(), us)?
    else {
        return core(m, &kinds);
    };
    let same = thm.arg_kinds().len() == kinds.len()
        && thm
            .arg_kinds()
            .iter()
            .zip(&kinds)
            .all(|(a, b)| a.get() == *b);
    if same {
        if is_tracing_enabled_for(m.inner(), C_CONGR_THM.get()) {
            let msg = m!(
                "used global `",
                crate::data::vocab::expr::get_app_fn(thm.proof()),
                "`"
            );
            add_trace(m, C_CONGR_THM.get(), msg)?;
        }
        Ok(Some(thm))
    } else {
        if is_tracing_enabled_for(m.inner(), C_CONGR_THM.get()) {
            let msg = m!(
                "argKind mismatch while generating congr_simp theorem for `",
                decl_name,
                "`"
            );
            add_trace(m, C_CONGR_THM.get(), msg)?;
        }
        core(m, &kinds)
    }
}

/// `mkCongrSimp? f`, ported: none for a matcher application (simple congruence for those), else
/// the cached or newly built congruence theorem, under `profileitM "congr simp thm"`.
pub fn mk_congr_simp_q_ported(
    m: &mut SimpM<'_>,
    f: Expr,
) -> R<Option<lean_types::lean::meta::congr_theorems::CongrTheorem>> {
    use lean_types::lean::meta::tactic::simp::types::StateApi as _;
    use slean_rt::containers::HashMapExt as _;
    let opts = crate::core::rt::core_m::CoreOps::options(m.meta_m().inner()).clone();
    type CongrCache = lean_types::lean_std::data::hash_map::basic::HashMap<
        Expr,
        lean_types::Option<lean_types::lean::meta::congr_theorems::CongrTheorem>,
    >;
    let r = profileit_simp(m, "congr simp thm", &opts, move |m| {
        if let ExprView::Const { decl_name, .. } = f.view() {
            let is_matcher = m
                .meta_m()
                .with_env_ref(|env| crate::meta::imports::is_matcher_core(env, decl_name));
            if is_matcher {
                return Ok(Some(lean_types::Option::none()));
            }
        }
        let cache: CongrCache =
            lean_obj::Value::from_obj(m.with_simp_state(|s| s.congr_cache().clone()));
        if let Some(thm_q) = cache.get(&f) {
            return Ok(Some(thm_q.clone()));
        }
        drop(cache);
        let congr_consts = {
            use lean_types::init::meta_types::SimpConfigApi as _;
            m.simp_ctx().config().congr_consts()
        };
        let thm_q =
            lean_types::Option::from_option(mk_congr_simp_go_q(m.meta_m(), &f, congr_consts)?);
        let key = f.clone();
        let value = thm_q.clone();
        m.modify_simp_state(|s| {
            let cache: CongrCache = lean_obj::Value::from_obj(s.congr_cache().clone());
            s.with_congr_cache(lean_obj::Value::into_obj(cache.insert(key, value)))
        });
        Ok(Some(thm_q))
    })?;
    Ok(r.expect("profileitM: the action's result").get().cloned())
}

/// `tryAutoCongrTheorem? e`.
pub fn try_auto_congr_theorem_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<SimpResult>> {
    use lean_types::lean::meta::congr_theorems::{CongrArgKind as K, CongrTheoremApi};
    let f = e.get_app_fn().clone();
    let Some(cgr_thm) = mk_congr_simp_q(m, f.clone())? else {
        return Ok(None);
    };
    let kinds: Vec<K> = cgr_thm.arg_kinds().iter().map(|k| k.get()).collect();
    if kinds.len() != e.get_app_num_args() {
        return Ok(None);
    }
    let args = e.get_app_args();
    let infos = crate::meta::fun_info::exports::get_fun_info_n_args(
        m.meta_m(),
        f.clone(),
        Nat::small(args.len()),
    )?
    .param_info()
    .clone();
    let ground = m.simp_ctx().config().ground();
    let mut simplified = false;
    let mut has_proof = false;
    let mut has_cast = false;
    let mut args_new: Vec<Expr> = Vec::with_capacity(args.len());
    let mut arg_results: Vec<SimpResult> = Vec::new();
    for (i, (arg, kind)) in args.iter().zip(kinds.iter()).enumerate() {
        if ground && i < infos.len() && infos.get(i).expect("in range").is_instance() {
            args_new.push(arg.clone());
            continue;
        }
        match kind {
            K::Fixed => {
                let arg_new = dsimp(m, arg.clone())?;
                if arg != &arg_new {
                    simplified = true;
                }
                args_new.push(arg_new);
            }
            K::Cast => {
                has_cast = true;
                args_new.push(arg.clone());
            }
            K::SubsingletonInst => args_new.push(arg.clone()),
            K::Eq => {
                let r = simp(m, arg.clone())?;
                args_new.push(r.expr().clone());
                if proof_of(&r).is_some() {
                    has_proof = true;
                }
                if arg != r.expr() {
                    simplified = true;
                }
                arg_results.push(r);
            }
            _ => {
                unreachable!("tryAutoCongrTheorem?: an argument kind of a simp congruence theorem")
            }
        }
    }
    if !simplified {
        return Ok(Some(result_of(e.clone())));
    }
    if !has_proof && !has_cast {
        return Ok(Some(result_of(app_n(f, args_new))));
    }
    let mut proof = cgr_thm.proof().clone();
    let mut ty = cgr_thm.r#type().clone();
    let mut j = 0;
    let mut subst: Vec<Expr> = Vec::new();
    for ((arg, arg_new), kind) in args.iter().zip(args_new.iter()).zip(kinds.iter()) {
        proof = Expr::app(proof, arg.clone());
        ty = crate::data::vocab::expr::binding_body_bang(&ty);
        match kind {
            K::Fixed => subst.push(arg_new.clone()),
            K::Cast => subst.push(arg.clone()),
            K::SubsingletonInst => {
                subst.push(arg.clone());
                let cls_new = slean_leanobj::instantiate::instantiate_rev(
                    &crate::data::vocab::expr::binding_domain_bang(&ty),
                    &LArray::from_vec(subst.clone()),
                );
                let t_arg = m.meta_m().infer_type(arg.clone())?;
                let inst_new = if m.meta_m().is_def_eq(t_arg, cls_new.clone())? {
                    arg.clone()
                } else {
                    match crate::meta::synth_instance::exports::try_synth_instance(
                        m.meta_m(),
                        cls_new.clone(),
                        lean_types::Option::from_option(None),
                    )?
                    .view()
                    {
                        lean_types::lean::data::l_option::LOptionView::Some { a0 } => a0.clone(),
                        _ => {
                            if is_tracing_enabled_for(m.meta_m().inner(), C_SIMP_CONGR.get()) {
                                add_trace(
                                    m.meta_m(),
                                    C_SIMP_CONGR.get(),
                                    m!("failed to synthesize instance", indent_expr(&cls_new)),
                                )?;
                            }
                            return Ok(None);
                        }
                    }
                };
                proof = Expr::app(proof, inst_new.clone());
                subst.push(inst_new);
                ty = crate::data::vocab::expr::binding_body_bang(&ty);
            }
            K::Eq => {
                subst.push(arg.clone());
                let r = arg_results[j].clone();
                let arg_proof = result_get_proof_prime(m.meta_m(), arg, &r)?;
                j += 1;
                proof = Expr::app(Expr::app(proof, r.expr().clone()), arg_proof.clone());
                subst.push(r.expr().clone());
                subst.push(arg_proof);
                ty = crate::data::vocab::expr::binding_body_bang(
                    &crate::data::vocab::expr::binding_body_bang(&ty),
                );
            }
            _ => {
                unreachable!("tryAutoCongrTheorem?: an argument kind of a simp congruence theorem")
            }
        }
    }
    let inst = slean_leanobj::instantiate::instantiate_rev(&ty, &LArray::from_vec(subst));
    let Some(eq) = crate::data::util::recognizers::eq_q(&inst).get().cloned() else {
        unreachable!("tryAutoCongrTheorem?: an equality")
    };
    let rhs = eq.snd().snd().clone();
    let rhs = if has_cast {
        remove_unnecessary_casts(&rhs)
    } else {
        rhs
    };
    if has_proof {
        Ok(Some(mk_result(rhs, Some(proof), true)))
    } else {
        Ok(Some(result_of(rhs)))
    }
}

/// `Result.addExtraArgs r extraArgs`.
pub fn result_add_extra_args(
    m: &mut MetaM<'_>,
    r: &SimpResult,
    extra_args: &[Expr],
) -> R<SimpResult> {
    let e = app_n(r.expr().clone(), extra_args.to_vec());
    match proof_of(r) {
        None => Ok(result_of(e)),
        Some(proof) => {
            let mut proof = proof;
            for a in extra_args {
                proof = crate::meta::app_builder::exports::mk_congr_fun(m, proof, a.clone())?;
            }
            Ok(mk_result(e, Some(proof), true))
        }
    }
}

/// `Step.addExtraArgs s extraArgs`.
pub fn step_add_extra_args(m: &mut MetaM<'_>, s: &Step, extra_args: &[Expr]) -> R<Step> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    Ok(match s.view() {
        V::Visit { e: r } => Step::visit(result_add_extra_args(m, r, extra_args)?),
        V::Done { r } => Step::done(result_add_extra_args(m, r, extra_args)?),
        V::Continue { e_q } => match e_q.get() {
            None => Step::r#continue(lean_types::Option::from_option(None)),
            Some(r) => Step::r#continue(lean_types::Option::from_option(Some(
                result_add_extra_args(m, r, extra_args)?,
            ))),
        },
    })
}

fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

/// `Result.addLambdas r xs`.
pub fn result_add_lambdas(m: &mut MetaM<'_>, r: &SimpResult, xs: &[Expr]) -> R<SimpResult> {
    if xs.is_empty() {
        return Ok(r.clone());
    }
    let e_new = mk_lambda_fvars(m, xs, r.expr().clone())?;
    match proof_of(r) {
        None => Ok(result_of(e_new)),
        Some(h) => {
            let mut p = h;
            for x in xs.iter().rev() {
                let l = mk_lambda_fvars(m, std::slice::from_ref(x), p)?;
                p = crate::meta::app_builder::exports::mk_fun_ext(m, l)?;
            }
            Ok(mk_result(e_new, Some(p), true))
        }
    }
}

/// `Result.addForalls r xs`.
pub fn result_add_foralls(m: &mut MetaM<'_>, r: &SimpResult, xs: &[Expr]) -> R<SimpResult> {
    if xs.is_empty() {
        return Ok(r.clone());
    }
    let e_new = mk_forall_fvars(m, xs, r.expr().clone())?;
    match proof_of(r) {
        None => Ok(result_of(e_new)),
        Some(h) => {
            let mut p = h;
            for x in xs.iter().rev() {
                let l = mk_lambda_fvars(m, std::slice::from_ref(x), p)?;
                p = crate::meta::app_builder::exports::mk_forall_congr(m, l)?;
            }
            Ok(mk_result(e_new, Some(p), true))
        }
    }
}

/// `Simp.pre e`: the methods' `pre` simproc on `e`.
pub fn pre(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
    let f = lean_obj::closure::Closure::cast_ref(m.methods().pre()).clone();
    let r = f
        .call(m, vec![e.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(Step::from_obj(r))
}

/// `Simp.post e`: the methods' `post` simproc on `e`.
pub fn post(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
    let f = lean_obj::closure::Closure::cast_ref(m.methods().post()).clone();
    let r = f
        .call(m, vec![e.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(Step::from_obj(r))
}

/// `c.setZetaDeltaSet zetaDeltaSet initUsedZetaDelta`.
pub fn context_set_zeta_delta_set(
    c: Context,
    zeta_delta_set: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    init_used_zeta_delta: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
) -> Context {
    c.with_zeta_delta_set(zeta_delta_set)
        .with_init_used_zeta_delta(init_used_zeta_delta)
}

/// `c.setLctxInitIndices`: the current local context's `numIndices`.
pub fn context_set_lctx_init_indices(m: &mut MetaM<'_>, c: Context) -> Context {
    let n = crate::data::vocab::local_context::num_indices(m.lctx().clone());
    c.with_lctx_init_indices(n)
}

/// `s.toArray`: the used origins in insertion order (their indices are distinct).
pub fn used_simps_to_array(s: &UsedSimps) -> LArray<Origin> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::simp::types::UsedSimpsApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let map =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Origin, Nat>::cast_ref(
            s.map(),
        );
    let mut v: Vec<(Origin, Nat)> = map.foldl(Vec::new(), |mut v, k: &Origin, i: &Nat| {
        v.push((k.clone(), i.clone()));
        v
    });
    v.sort_by(|a, b| a.1.cmp(&b.1));
    LArray::from_vec(v.into_iter().map(|(o, _)| o).collect())
}

crate::static_name! {
    N_EQ_OF_TO_NORM_POLY_EQ = "Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq";
}

/// `updateArith c` (private): `arith` stays on only once the linear arithmetic support theorems
/// exist (bootstrapping).
pub fn update_arith(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    c: lean_types::init::meta_types::SimpConfig,
) -> lean_types::init::meta_types::SimpConfig {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    if !c.arith() {
        return c;
    }
    if crate::env::environment::contains(m.env(), N_EQ_OF_TO_NORM_POLY_EQ.get().clone(), true) {
        c
    } else {
        c.with_arith(false)
    }
}

/// The current Meta configuration with the reduction flags of `c`, reducible transparency and
/// the projection mode `proj`, keyed (`mkIndexConfig`/`mkMetaConfig`).
fn simp_meta_config(
    m: &mut MetaM<'_>,
    c: &lean_types::init::meta_types::SimpConfig,
    proj: lean_types::lean::meta::basic::ProjReductionKind,
) -> lean_types::lean::meta::basic::ConfigWithKey {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::basic::ConfigApi as _;
    let curr = crate::meta::basic::MetaOps::config_ref(m).clone();
    let cfg = curr
        .with_beta(c.beta())
        .with_iota(c.iota())
        .with_zeta(c.zeta())
        .with_zeta_have(c.zeta_have())
        .with_zeta_unused(c.zeta_unused())
        .with_zeta_delta(c.zeta_delta())
        .with_eta_struct(c.eta_struct())
        .with_proj(proj)
        .with_transparency(lean_types::init::meta_types::TransparencyMode::Reducible);
    crate::meta::basic_state::exports::config_to_config_with_key(cfg)
}

/// `mkIndexConfig c` (private): indexing never reduces projections.
pub fn mk_index_config(
    m: &mut MetaM<'_>,
    c: &lean_types::init::meta_types::SimpConfig,
) -> lean_types::lean::meta::basic::ConfigWithKey {
    simp_meta_config(m, c, lean_types::lean::meta::basic::ProjReductionKind::No)
}

/// `mkMetaConfig c` (private): projections reduce (with delta) when `c.proj`.
pub fn mk_meta_config(
    m: &mut MetaM<'_>,
    c: &lean_types::init::meta_types::SimpConfig,
) -> lean_types::lean::meta::basic::ConfigWithKey {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let proj = if c.proj() {
        lean_types::lean::meta::basic::ProjReductionKind::YesWithDelta
    } else {
        lean_types::lean::meta::basic::ProjReductionKind::No
    };
    simp_meta_config(m, c, proj)
}

/// `mkContext config simpTheorems congrTheorems userConfig`: the configuration with `arith`
/// checked and `backward.dsimp.instances` applied, its Meta and index configurations, every
/// other field its default (`maxDischargeDepth` clamped to `UInt32`).
pub fn mk_context(
    m: &mut MetaM<'_>,
    config: lean_types::init::meta_types::SimpConfig,
    simp_theorems: LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
    congr_theorems: lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
    user_config: lean_types::lean::data::options::Options,
) -> lean_types::lean::meta::tactic::simp::types::Context {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let config = update_arith(m.inner_mut(), config);
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::simp::types::INSTANCES.get(),
    );
    let config = if crate::data::data::options::get_bool(m.inner().options(), &name, default) {
        config.with_instances(true)
    } else {
        config
    };
    let meta_config = mk_meta_config(m, &config);
    let index_config = mk_index_config(m, &config);
    let max_discharge_depth = config
        .max_discharge_depth()
        .to_u64()
        .map_or(u32::MAX, |n| n.min(u32::MAX as u64) as u32);
    lean_types::lean::meta::tactic::simp::types::Context::mk(
        config,
        user_config,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        meta_config,
        index_config,
        max_discharge_depth,
        simp_theorems,
        congr_theorems,
        lean_types::Option::none(),
        0,
        Nat::small(0),
        false,
    )
}

/// `context.setConfig config`: the configuration and its Meta and index configurations.
pub fn context_set_config(
    m: &mut MetaM<'_>,
    context: lean_types::lean::meta::tactic::simp::types::Context,
    config: lean_types::init::meta_types::SimpConfig,
) -> lean_types::lean::meta::tactic::simp::types::Context {
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    let meta_config = mk_meta_config(m, &config);
    let index_config = mk_index_config(m, &config);
    context
        .with_config(config)
        .with_meta_config(meta_config)
        .with_index_config(index_config)
}

crate::static_name! {
    C_SIMP_NUM_STEPS = "Meta.Tactic.simp.numSteps";
}

/// `withResetZetaDeltaFVarIds x` (Meta.Basic, private): an empty `zetaDeltaFVarIds` during `x`,
/// the saved set put back after it (also when it throws).
fn with_reset_zeta_delta_fvar_ids<T>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::StateApi as _;
    let saved =
        m.with_state(|s: &lean_types::lean::meta::basic::State| s.zeta_delta_f_var_ids().clone());
    m.state()
        .update(|s| s.with_zeta_delta_f_var_ids(slean_rt::containers::TreeSetExt::empty()));
    let r = k(m);
    m.state().update(|s| s.with_zeta_delta_f_var_ids(saved));
    r
}

/// `withTrackingZetaDeltaSet s x` (Meta.Basic): an empty `s` stops tracking; otherwise a fresh
/// cache with `zetaDeltaSet := s` and tracking on; `zetaDeltaFVarIds` reset in both cases.
fn with_tracking_zeta_delta_set<T>(
    m: &mut MetaM<'_>,
    set: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
    use slean_rt::containers::TreeSetExt as _;
    if set.is_empty() {
        let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_track_zeta_delta(false);
        return m.with_ctx(&ctx, |m| with_reset_zeta_delta_fvar_ids(m, k));
    }
    let cache_saved = m.with_state(|s: &lean_types::lean::meta::basic::State| s.cache().clone());
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.state().update(|s| s.with_cache(empty));
    let ctx = crate::core::rt::core_m::copy_of(m.ctx())
        .with_zeta_delta_set(set)
        .with_track_zeta_delta(true);
    let r = m.with_ctx(&ctx, |m| with_reset_zeta_delta_fvar_ids(m, k));
    m.state().update(|s| s.with_cache(cache_saved));
    r
}

/// `updateUsedSimpsWithZetaDeltaCore s zetaDeltaSet usedZetaDelta` (private): each variable of
/// `zetaDeltaSet` (in order) that `usedZetaDelta` holds becomes a used `.fvar` origin.
fn update_used_simps_with_zeta_delta_core(
    s: UsedSimps,
    zeta_delta_set: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    used: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
) -> UsedSimps {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    use slean_rt::containers::TreeSetExt as _;
    zeta_delta_set.foldl(s, |s, fvar_id| {
        if crate::meta::imports::fvar_id_set_contains(used, fvar_id) {
            used_simps_insert_ported(s, Origin::fvar(fvar_id.clone()))
        } else {
            s
        }
    })
}

/// `SimpM.run ctx s methods k`: `k` run over the methods, the context (its local-context
/// indices set) and the state, inside `withSimpContext` (the context's `etaStruct`, its
/// zeta-delta set tracked, reducible transparency); the final state's used theorems also get
/// the zeta-delta variables used.
pub fn simp_m_run_with<T>(
    m: &mut MetaM<'_>,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
    k: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<(T, lean_types::lean::meta::tactic::simp::types::State)> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::basic::ConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::{ContextApi as _, StateApi as _};
    let ctx = context_set_lctx_init_indices(m, ctx);
    let cfg = m
        .config_ref()
        .clone()
        .with_eta_struct(ctx.config().eta_struct());
    let zeta_delta_set = ctx.zeta_delta_set().clone();
    crate::meta::imports::with_config(m, cfg, |m| {
        with_tracking_zeta_delta_set(m, zeta_delta_set, |m| {
            m.with_reducible(|m| {
                let (r, s) = lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |layer| {
                    let mut sm = lean_obj::monad::ReaderLayer::new(&methods, layer.reborrow());
                    k(&mut sm)
                });
                let r = r?;
                if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_SIMP_NUM_STEPS.get())
                {
                    let msg = crate::core::rt::message::of_format(
                        lean_types::init::data::format::basic::FormatApi::text(
                            lean_obj::LString::new(&s.num_steps().to_string()),
                        ),
                    );
                    add_trace(m, C_SIMP_NUM_STEPS.get(), msg)?;
                }
                let used = s.used_theorems().clone();
                let used = update_used_simps_with_zeta_delta_core(
                    used,
                    ctx.zeta_delta_set(),
                    ctx.init_used_zeta_delta(),
                );
                let used = update_used_simps_with_zeta_delta_core(
                    used,
                    ctx.zeta_delta_set(),
                    &crate::meta::basic_misc::get_zeta_delta_fvar_ids(m),
                );
                let diag = s.diag().clone();
                Ok((r, s.with_diag(diag).with_used_theorems(used)))
            })
        })
    })
}

/// `SimpM.run ctx s methods k` for a compiled `SimpM` action `k`.
pub fn simp_m_run(
    m: &mut MetaM<'_>,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
    k: lean_obj::Obj,
) -> R<(
    lean_obj::Obj,
    lean_types::lean::meta::tactic::simp::types::State,
)> {
    simp_m_run_with(m, ctx, s, methods, |sm| {
        lean_obj::closure::Closure::cast_ref(&k)
            .call(sm, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `instance : Inhabited (SimpM α) := ⟨fun _ _ _ => default⟩`'s function
    /// (`instInhabitedSimpM._redArg._lam_0`, over the methods, context and state references and
    /// MetaM's four): `throw default`, the exception `.error .missing default`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedSimpM._redArg._lam_0", world, boxed)]
    pub fn inst_inhabited_simp_m_lam(
        _methods: &Obj,
        _ctx: &Obj,
        _sref: &Obj,
        _mctx: &Obj,
        _msref: &Obj,
        _cctx: &Obj,
        _csref: &Obj,
    ) -> Obj {
        use lean_types::lean::exception::ExceptionApi as _;
        let ex = lean_types::lean::exception::Exception::error(
            lean_types::init::prelude::Syntax::from_obj(Obj::boxed(0)),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone(),
        );
        lean_obj::closure::est_out(Err(ex.into_obj()))
    }

    lean_obj::import! {
        // The instance's function: the lambda above (a Rust export once switched on).
        pap fn inst_inhabited_simp_m_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Simp_instInhabitedSimpM___redArg___lam__0___boxed" / 8;
    }

    /// `instInhabitedSimpM._redArg`: the instance's `default`, the lambda above.
    #[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedSimpM._redArg", world, boxed)]
    pub fn inst_inhabited_simp_m_red_arg() -> Obj {
        inst_inhabited_simp_m_pap().into_obj()
    }

    /// `instance : Inhabited (SimpM α)` (the structure is its one field, unboxed).
    #[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedSimpM", erased = [0])]
    pub fn inst_inhabited_simp_m() -> lean_types::init::prelude::Inhabited<Obj> {
        lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_simp_m_red_arg())
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.mkCongrSimp?", monad = MetaSimpM, boxed)]
    pub fn mk_congr_simp_q_e(
        m: &mut SimpM<'_>,
        f: Expr,
    ) -> R<lean_types::Option<lean_types::lean::meta::congr_theorems::CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_congr_simp_q_ported(m, f)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.SimpM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn simp_m_run(
        m: &mut MetaM<'_>,
        ctx: Context,
        s: lean_types::lean::meta::tactic::simp::types::State,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
        k: lean_obj::Obj,
    ) -> R<lean_types::Prod<lean_obj::Obj, lean_types::lean::meta::tactic::simp::types::State>>
    {
        let (r, s) = super::simp_m_run(m, ctx, s, methods, k)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Methods.toMethodsRefImpl", boxed)]
    pub fn methods_to_methods_ref_impl(
        methods: &lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> lean_obj::Obj {
        methods.clone().into_obj()
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.MethodsRef.toMethodsImpl", boxed)]
    pub fn methods_ref_to_methods_impl(
        r: &lean_obj::Obj,
    ) -> lean_types::lean::meta::tactic::simp::types::Methods {
        lean_types::lean::meta::tactic::simp::types::Methods::from_obj(r.clone())
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.updateArith", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn update_arith(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        c: lean_types::init::meta_types::SimpConfig,
    ) -> R<lean_types::init::meta_types::SimpConfig> {
        Ok(super::update_arith(m, c))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkIndexConfig", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn mk_index_config(
        m: &mut MetaM<'_>,
        c: &lean_types::init::meta_types::SimpConfig,
    ) -> R<lean_types::lean::meta::basic::ConfigWithKey> {
        Ok(super::mk_index_config(m, c))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkMetaConfig", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn mk_meta_config(
        m: &mut MetaM<'_>,
        c: &lean_types::init::meta_types::SimpConfig,
    ) -> R<lean_types::lean::meta::basic::ConfigWithKey> {
        Ok(super::mk_meta_config(m, c))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkContext", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn mk_context(
        m: &mut MetaM<'_>,
        config: lean_types::init::meta_types::SimpConfig,
        simp_theorems: LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
        congr_theorems: lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
        user_config: lean_types::lean::data::options::Options,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
        Ok(super::mk_context(
            m,
            config,
            simp_theorems,
            congr_theorems,
            user_config,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setConfig", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn context_set_config(
        m: &mut MetaM<'_>,
        context: lean_types::lean::meta::tactic::simp::types::Context,
        config: lean_types::init::meta_types::SimpConfig,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
        Ok(super::context_set_config(m, context, config))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.recordTriedSimpTheorem", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn record_tried_simp_theorem_e(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
        super::record_tried_simp_theorem_ported(m, thm_id)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.recordCongrTheorem", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn record_congr_theorem_e(m: &mut SimpM<'_>, decl_name: Name) -> R<()> {
        super::record_congr_theorem_ported(m, decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.recordTheoremWithBadKeys", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn record_theorem_with_bad_keys_e(
        m: &mut SimpM<'_>,
        thm: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
    ) -> R<()> {
        super::record_theorem_with_bad_keys_ported(m, thm)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.UsedSimps.contains", boxed)]
    pub fn used_simps_contains(s: &UsedSimps, thm_id: &Origin) -> bool {
        super::used_simps_contains(s, thm_id)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.pre", monad = MetaSimpM, boxed)]
    pub fn pre(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
        super::pre(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.post", monad = MetaSimpM, boxed)]
    pub fn post(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
        super::post(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setZetaDeltaSet")]
    pub fn context_set_zeta_delta_set(
        c: Context,
        zeta_delta_set: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
        init_used_zeta_delta: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    ) -> Context {
        super::context_set_zeta_delta_set(c, zeta_delta_set, init_used_zeta_delta)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setLctxInitIndices", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn context_set_lctx_init_indices(m: &mut MetaM<'_>, c: Context) -> MetaResult<Context> {
        Ok(super::context_set_lctx_init_indices(m, c))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.UsedSimps.toArray", boxed)]
    pub fn used_simps_to_array(s: &UsedSimps) -> LArray<Origin> {
        super::used_simps_to_array(s)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.UsedSimps.insert")]
    pub fn used_simps_insert_e(s: UsedSimps, thm_id: Origin) -> UsedSimps {
        super::used_simps_insert_ported(s, thm_id)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.recordSimpTheorem", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn record_simp_theorem_e(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
        super::record_simp_theorem_ported(m, thm_id)
    }

    // The module's sweep: helpers and accessors.

    use lean_types::init::meta_types::SimpConfig;
    use lean_types::lean::meta::tactic::simp::types::Context;
    use lean_types::lean::meta::transform::{TransformStep, TransformStepView};

    #[lean_obj::lean_export("Lean.Meta.Simp.Result.mkEqSymm", boxed)]
    pub fn result_mk_eq_symm_e(m: &mut MetaM<'_>, e: Expr, r: SimpResult) -> Res {
        super::result_mk_eq_symm(m, e, r)
    }
    #[lean_obj::lean_export("Lean.TransformStep.toStep")]
    pub fn transform_step_to_step_e(s: TransformStep) -> Step {
        super::transform_step_to_step(&s)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.mkCast", boxed)]
    pub fn result_mk_cast_e(m: &mut MetaM<'_>, r: SimpResult, e: Expr) -> R<Expr> {
        super::result_mk_cast(m, &r, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.mkEqMPR", boxed)]
    pub fn result_mk_eq_mpr_e(m: &mut MetaM<'_>, r: SimpResult, e: Expr) -> R<Expr> {
        super::result_mk_eq_mpr(m, &r, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.mkEqMP", boxed)]
    pub fn result_mk_eq_mp_e(m: &mut MetaM<'_>, r: SimpResult, e: Expr) -> R<Expr> {
        super::result_mk_eq_mp(m, &r, e)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.removeUnnecessaryCasts.isDummyEqRec",
        boxed
    )]
    pub fn is_dummy_eq_rec_e(e: &Expr) -> bool {
        super::is_dummy_eq_rec(e)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.removeUnnecessaryCasts.elimDummyEqRec"
    )]
    pub fn elim_dummy_eq_rec_e(e: Expr) -> Expr {
        super::elim_dummy_eq_rec(&e)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkCongrFun'",
        boxed
    )]
    pub fn mk_congr_fun_prime_e(m: &mut MetaM<'_>, e: Expr, r: SimpResult, a: Expr) -> Res {
        super::mk_congr_fun_prime(m, &e, &r, a)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkCongrPrefix",
        boxed
    )]
    pub fn mk_congr_prefix_e(m: &mut MetaM<'_>, decl_name: Name, e: Expr) -> R<Expr> {
        super::mk_congr_prefix(m, &decl_name, &e)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkCongrArg'",
        boxed
    )]
    pub fn mk_congr_arg_prime_e(m: &mut MetaM<'_>, e: Expr, f: Expr, r: SimpResult) -> Res {
        super::mk_congr_arg_prime(m, &e, f, &r)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.mkCongr'",
        boxed
    )]
    pub fn mk_congr_prime_e(m: &mut MetaM<'_>, e: Expr, r1: SimpResult, r2: SimpResult) -> Res {
        super::mk_congr_prime(m, &e, &r1, &r2)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getContext", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_context(m: &mut SimpM<'_>) -> R<Context> {
        Ok(m.simp_ctx().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getConfig", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_config(m: &mut SimpM<'_>) -> R<SimpConfig> {
        Ok(m.simp_ctx().config().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getSimpTheorems", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_simp_theorems(
        m: &mut SimpM<'_>,
    ) -> R<LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>> {
        Ok(m.simp_ctx().simp_theorems().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getSimpCongrTheorems", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_simp_congr_theorems(
        m: &mut SimpM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems> {
        Ok(m.simp_ctx().congr_theorems().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.inDSimp", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn in_dsimp(m: &mut SimpM<'_>) -> R<bool> {
        Ok(m.simp_ctx().in_d_simp())
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setSimpTheorems")]
    pub fn context_set_simp_theorems(
        c: Context,
        simp_theorems: LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
    ) -> Context {
        c.with_simp_theorems(simp_theorems)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setAutoUnfold")]
    pub fn context_set_auto_unfold(c: Context) -> Context {
        let cfg = c.config().clone().with_auto_unfold(true);
        c.with_config(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setFailIfUnchanged", boxed)]
    pub fn context_set_fail_if_unchanged(c: Context, flag: bool) -> Context {
        let cfg = c.config().clone().with_fail_if_unchanged(flag);
        c.with_config(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setMemoize", boxed)]
    pub fn context_set_memoize(c: Context, flag: bool) -> Context {
        let cfg = c.config().clone().with_memoize(flag);
        c.with_config(cfg)
    }
    /// `ctx.simpTheorems.isDeclToUnfold declName`: any of the sets.
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.isDeclToUnfold", boxed)]
    pub fn context_is_decl_to_unfold(ctx: &Context, decl_name: &Name) -> bool {
        ctx.simp_theorems()
            .iter()
            .any(|d| crate::simp::simp_theorems::is_decl_to_unfold(d, decl_name))
    }
    /// `DStep.addExtraArgs s extraArgs`.
    #[lean_obj::lean_export("Lean.Meta.Simp.DStep.addExtraArgs", boxed)]
    pub fn dstep_add_extra_args(s: TransformStep, extra_args: &LArray<Expr>) -> TransformStep {
        let app = |e: &Expr| {
            extra_args
                .iter()
                .fold(e.clone(), |f, a| Expr::app(f, a.clone()))
        };
        match s.view() {
            TransformStepView::Visit { e } => TransformStep::visit(app(e)),
            TransformStepView::Done { e } => TransformStep::done(app(e)),
            TransformStepView::Continue { e_q } => match e_q.get() {
                None => TransformStep::r#continue(lean_types::Option::from_option(None)),
                Some(e) => TransformStep::r#continue(lean_types::Option::from_option(Some(app(e)))),
            },
            _ => unreachable!(),
        }
    }
    use super::*;
    type Res = R<SimpResult>;

    #[lean_obj::lean_export("Lean.Meta.Simp.congrArgs", monad = MetaSimpM, boxed)]
    pub fn congr_args(m: &mut SimpM<'_>, r: SimpResult, args: &LArray<Expr>) -> Res {
        let args: Vec<Expr> = args.iter().cloned().collect();
        super::congr_args(m, r, &args)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpAppUsingCongr", monad = MetaSimpM, boxed)]
    pub fn simp_app_using_congr(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_app_using_congr(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.tryAutoCongrTheorem?", monad = MetaSimpM, boxed)]
    pub fn try_auto_congr_theorem_q(
        m: &mut SimpM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(
            super::try_auto_congr_theorem_q(m, &e)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkEqTransOptProofResult", boxed)]
    pub fn mk_eq_trans_opt_proof_result(
        m: &mut MetaM<'_>,
        h: lean_types::Option<Expr>,
        cache: bool,
        r: SimpResult,
    ) -> Res {
        super::mk_eq_trans_opt_proof_result(m, h.get().cloned(), cache, r)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkEqTransResultStep", boxed)]
    pub fn mk_eq_trans_result_step(m: &mut MetaM<'_>, r: SimpResult, s: Step) -> R<Step> {
        super::mk_eq_trans_result_step(m, &r, s)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.mkEqTrans", boxed)]
    pub fn result_mk_eq_trans(m: &mut MetaM<'_>, r1: SimpResult, r2: SimpResult) -> Res {
        super::result_mk_eq_trans(m, &r1, r2)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.getProof", boxed)]
    pub fn result_get_proof(m: &mut MetaM<'_>, r: SimpResult) -> R<Expr> {
        super::result_get_proof(m, &r)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.getProof'", boxed)]
    pub fn result_get_proof_prime(m: &mut MetaM<'_>, source: Expr, r: SimpResult) -> R<Expr> {
        super::result_get_proof_prime(m, &source, &r)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkCongrFun", boxed)]
    pub fn mk_congr_fun(m: &mut MetaM<'_>, r: SimpResult, a: Expr) -> Res {
        super::mk_congr_fun(m, &r, a)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkCongrArg", boxed)]
    pub fn mk_congr_arg(m: &mut MetaM<'_>, f: Expr, r: SimpResult) -> Res {
        super::mk_congr_arg(m, f, &r)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkCongr", boxed)]
    pub fn mk_congr(m: &mut MetaM<'_>, r1: SimpResult, r2: SimpResult) -> Res {
        super::mk_congr(m, &r1, &r2)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkImpCongr", boxed)]
    pub fn mk_imp_congr(m: &mut MetaM<'_>, src: Expr, r1: SimpResult, r2: SimpResult) -> Res {
        super::mk_imp_congr(m, &src, &r1, &r2)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.addExtraArgs", boxed)]
    pub fn result_add_extra_args(
        m: &mut MetaM<'_>,
        r: SimpResult,
        extra_args: &LArray<Expr>,
    ) -> Res {
        let v: Vec<Expr> = extra_args.iter().cloned().collect();
        super::result_add_extra_args(m, &r, &v)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Step.addExtraArgs", boxed)]
    pub fn step_add_extra_args(m: &mut MetaM<'_>, s: Step, extra_args: &LArray<Expr>) -> R<Step> {
        let v: Vec<Expr> = extra_args.iter().cloned().collect();
        super::step_add_extra_args(m, &s, &v)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.addLambdas", boxed)]
    pub fn result_add_lambdas(m: &mut MetaM<'_>, r: SimpResult, xs: &LArray<Expr>) -> Res {
        let v: Vec<Expr> = xs.iter().cloned().collect();
        super::result_add_lambdas(m, &r, &v)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Result.addForalls", boxed)]
    pub fn result_add_foralls(m: &mut MetaM<'_>, r: SimpResult, xs: &LArray<Expr>) -> Res {
        let v: Vec<Expr> = xs.iter().cloned().collect();
        super::result_add_foralls(m, &r, &v)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.removeUnnecessaryCasts", boxed)]
    pub fn remove_unnecessary_casts(_m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        Ok(super::remove_unnecessary_casts(&e))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_simp_instinhabitedmethods_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instInhabitedMethods_default___lam__0___boxed" / 9;
        pap fn p_l_lean_meta_simp_instinhabitedmethods_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instInhabitedMethods_default___lam__1___boxed" / 9;
        pap fn p_l_lean_meta_simp_instinhabitedmethods_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instInhabitedMethods_default___lam__2___boxed" / 9;
        pap fn p_l_lean_meta_simp_instinhabitedmethods_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instInhabitedMethods_default___lam__3___boxed" / 9;
        pap fn p_l_lean_meta_simp_instinhabitedmethods_default_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instInhabitedMethods_default___lam__4___boxed" / 9;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods", module = "Lean.Meta.Tactic.Simp.Types")] pub c_l_lean_meta_simp_instinhabitedmethods "Lean.Meta.Simp.instInhabitedMethods" = { c_l_lean_meta_simp_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.instInhabitedMethods.default", module = "Lean.Meta.Tactic.Simp.Types")] pub c_l_lean_meta_simp_instinhabitedmethods_default "Lean.Meta.Simp.instInhabitedMethods.default" = {
        let v1065_x_1 = 1u8;
        let v1065_x_2 = obj(p_l_lean_meta_simp_instinhabitedmethods_default_lam_4_boxed_0());
        let v1065_x_3 = obj(p_l_lean_meta_simp_instinhabitedmethods_default_lam_3_boxed_0());
        let v1065_x_4 = obj(p_l_lean_meta_simp_instinhabitedmethods_default_lam_2_boxed_0());
        let v1065_x_5 = obj(p_l_lean_meta_simp_instinhabitedmethods_default_lam_1_boxed_0());
        let v1065_x_6 = obj(p_l_lean_meta_simp_instinhabitedmethods_default_lam_0_boxed_0());
        ctor(0, [v1065_x_6.clone(), v1065_x_5.clone(), v1065_x_4.clone(), v1065_x_3.clone(), v1065_x_2.clone()], 1).u8(0, v1065_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.MethodsRefPointed", module = "Lean.Meta.Tactic.Simp.Types")] pub c_l_private_lean_meta_tactic_simp_types_0_lean_meta_simp_methodsrefpointed "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.MethodsRefPointed" = { boxed(0) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "types/derived.rs"]
pub mod derived;
