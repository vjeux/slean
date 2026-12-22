<<<<<<< branch
//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Simp.Result` and `Step` combinators, the theorem usage
//! records, the congruence steps (`congrArgs`, `simpAppUsingCongr`, `tryAutoCongrTheorem?`) and
//! the proofs they build.
||||||| base
//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Simp.Result` and `Step` combinators, the theorem usage
//! records, the congruence steps (`congrArgs`, `simpAppUsingCongr`, `tryAutoCongrTheorem?`) and
//! the proofs they build.
=======
//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Simp.Result` and `Step` combinators and the proofs they
//! build, the theorem usage records, `mkCongrSimp?`, and `SimpM`'s context and run. The congruence
//! steps (`congrArgs`, `simpAppUsingCongr`, `tryAutoCongrTheorem?`) are the native engine's (spec
//! 027 FR27).
>>>>>>> main

use crate::core::rt::trace::add_trace;
use crate::core::rt::views::*;
use crate::simp::runtime::*;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::simp::simp_theorems::Origin;
use lean_types::lean::meta::tactic::simp::types::UsedSimps;

crate::static_name! {
    C_CONGR_THM = "congr.thm";
    N_CAST = "cast";
    N_EQ_REC = "Eq.rec";
    N_EQ_NDREC = "Eq.ndrec";
    N_EQ_REFL = "Eq.refl";
    N_CONGR_ARG = "congrArg";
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

/// `Simp.simp e` (`@[extern "lean_simp"]`): `simpImpl`, the native engine's.
pub fn simp(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    crate::simp::main::simp_impl(m, e)
}

/// `Simp.dsimp e` (`@[extern "lean_dsimp"]`): `dsimpImpl`, the native engine's.
pub fn dsimp(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    crate::simp::dsimp::exports::dsimp_impl(m, e)
}

fn mk_const2(n: &Name, u: Level, v: Level) -> Expr {
    Expr::r#const(n.clone(), List::cons(u, List::cons(v, List::nil())))
}

fn app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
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

thread_local! {
    /// The actions of this thread's `profileit_simp` calls in progress, innermost last, as
    /// slean-meta's `profileit_meta` keeps them: the Lean closure captures no Lean value
    /// (spec 003 FR13).
    static PROFILE_ACTIONS_SIMP: std::cell::RefCell<
        Vec<Box<dyn Fn(&mut SimpM<'_>) -> Result<lean_obj::Obj, lean_obj::Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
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
    pub fn used_simps_contains(s: &UsedSimps, thm_id: &Origin) -> bool {
        super::used_simps_contains(s, thm_id)
    }

    pub fn pre(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
        super::pre(m, e)
    }
    pub fn post(m: &mut SimpM<'_>, e: Expr) -> MetaResult<Step> {
        super::post(m, e)
    }
    pub fn context_set_zeta_delta_set(
        c: Context,
        zeta_delta_set: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
        init_used_zeta_delta: lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    ) -> Context {
        super::context_set_zeta_delta_set(c, zeta_delta_set, init_used_zeta_delta)
    }
    pub fn used_simps_to_array(s: &UsedSimps) -> LArray<Origin> {
        super::used_simps_to_array(s)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.recordSimpTheorem", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn record_simp_theorem_e(m: &mut SimpM<'_>, thm_id: Origin) -> R<()> {
        super::record_simp_theorem_ported(m, thm_id)
    }

    // The module's sweep: helpers and accessors.

    use lean_types::init::meta_types::SimpConfig;
    use lean_types::lean::meta::tactic::simp::types::Context;

    pub fn result_mk_eq_mpr_e(m: &mut MetaM<'_>, r: SimpResult, e: Expr) -> R<Expr> {
        super::result_mk_eq_mpr(m, &r, e)
    }
    pub fn get_context(m: &mut SimpM<'_>) -> R<Context> {
        Ok(m.simp_ctx().clone())
    }
    pub fn get_config(m: &mut SimpM<'_>) -> R<SimpConfig> {
        Ok(m.simp_ctx().config().clone())
    }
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
    pub fn context_set_auto_unfold(c: Context) -> Context {
        let cfg = c.config().clone().with_auto_unfold(true);
        c.with_config(cfg)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.setFailIfUnchanged", boxed)]
    pub fn context_set_fail_if_unchanged(c: Context, flag: bool) -> Context {
        let cfg = c.config().clone().with_fail_if_unchanged(flag);
        c.with_config(cfg)
    }
    pub fn context_set_memoize(c: Context, flag: bool) -> Context {
        let cfg = c.config().clone().with_memoize(flag);
        c.with_config(cfg)
    }
    use super::*;
    type Res = R<SimpResult>;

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
    pub fn mk_congr_fun(m: &mut MetaM<'_>, r: SimpResult, a: Expr) -> Res {
        super::mk_congr_fun(m, &r, a)
    }
    pub fn mk_congr_arg(m: &mut MetaM<'_>, f: Expr, r: SimpResult) -> Res {
        super::mk_congr_arg(m, f, &r)
    }
    pub fn mk_congr(m: &mut MetaM<'_>, r1: SimpResult, r2: SimpResult) -> Res {
        super::mk_congr(m, &r1, &r2)
    }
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
    pub fn result_add_lambdas(m: &mut MetaM<'_>, r: SimpResult, xs: &LArray<Expr>) -> Res {
        let v: Vec<Expr> = xs.iter().cloned().collect();
        super::result_add_lambdas(m, &r, &v)
    }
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
