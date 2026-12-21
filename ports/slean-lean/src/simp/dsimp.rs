//! Port of Lean v4.36.0's `dsimp` traversal on SAFETY.md's safe API (Copyright Lean FRO and
//! Microsoft Corporation, Apache 2.0):
//! - `src/Lean/Meta/Tactic/Simp/Main.lean`: `dsimpImpl` (`@[export lean_dsimp]`) and its
//!   dsimprocs `dsimpReduce`, `doNotVisitProofs`, `doNotVisit` (`doNotVisitOfNat`,
//!   `doNotVisitOfScientific`, `doNotVisitCharLit`), composed by `dandThen`
//!   (`src/Lean/Meta/Tactic/Simp/Types.lean`), and `withInDSimpWithCache`;
//! - `src/Lean/Meta/Transform.lean`: `Meta.transformWithCache` at `SimpM`, as the compiled code
//!   specializes it for `dsimpImpl`, over `Simp.State.dsimpCache` itself (a `Std.HashMap` keyed by
//!   `ExprStructEq`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::transform::Step;
use crate::simp::runtime::*;
use crate::simp::types::R;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr};
use slean_rt::containers::key::KeyOps;

/// `ExprStructEq`'s `Hashable` (`Expr.hash`) and `BEq` (`Expr.equal`) on the cache's keys.
struct ExprStructEqOps;

impl KeyOps for ExprStructEqOps {
    fn hash(&self, k: &Obj) -> u64 {
        lean_types::expr_data::ExprDataApi::hash(Expr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.addr() == b.addr()
            || slean_leanobj::expr_eq::expr_equal(Expr::cast_ref(a), Expr::cast_ref(b))
    }
}

/// `cache.insert e r` on a `dsimp` cache (`Simp.State.dsimpCache`, an `ExprStructMap Expr`).
pub(crate) fn dsimp_cache_insert(cache: Obj, e: &Expr, r: &Expr) -> Obj {
    slean_rt::containers::hash_map::raw::insert(
        &ExprStructEqOps,
        cache,
        e.clone().into_obj(),
        r.clone().into_obj(),
        true,
    )
}

/// The `pre`/`post` dsimprocs of [`transform_with_cache`].
type SimpFn<'f> = dyn FnMut(&mut SimpM<'_>, &Expr) -> R<Step> + 'f;

/// spec 001 FR5: the heartbeats of a subterm `dsimp` visits beyond what the Rust walk allocates
/// itself (Lean's `transformWithCache` at `SimpM` allocates per visit: monadic frames, the `DStep`s,
/// `withApp`'s arrays). Measured in tests/lean/simp/heartbeat_simp.lean; a visit charges 36 and
/// a cache hit 4, under Lean's count in every shape measured.
const DSIMP_VISIT_HEARTBEATS: u64 = 36;
const DSIMP_HIT_HEARTBEATS: u64 = 4;

/// `Meta.transformWithCache` at `SimpM` (`skipConstInApp` off).
struct SimpT<'a, 'f> {
    pre: &'a mut SimpFn<'f>,
    post: &'a mut SimpFn<'f>,
    used_let_only: bool,
    skip_instances: bool,
    /// `Std.HashMap ExprStructEq Expr`.
    cache: Obj,
}

impl SimpT<'_, '_> {
    /// `visit e`: `checkCache`, then `Meta.withIncRecDepth` and `Core.checkSystem "transform"`.
    fn visit(&mut self, m: &mut SimpM<'_>, e: &Expr) -> R<Expr> {
        if let Some((_, v)) = slean_rt::containers::hash_map::raw::find_entry(
            &ExprStructEqOps,
            &self.cache,
            e.as_obj(),
        ) {
            slean_leanobj::abi::add_heartbeats(DSIMP_HIT_HEARTBEATS);
            return Ok(Expr::cast_ref(v).clone());
        }
        slean_leanobj::abi::add_heartbeats(DSIMP_VISIT_HEARTBEATS);
        let r = m.with_inc_rec_depth(|m| {
            crate::core::rt::core_m::CoreOps::check_system(m.meta_m().inner_mut(), "transform")?;
            match (self.pre)(m, e)? {
                Step::Done(e) => Ok(e),
                Step::Visit(e) => self.visit(m, &e),
                Step::Continue(e2) => {
                    let e = e2.unwrap_or_else(|| e.clone());
                    match e.view() {
                        ExprView::ForallE { .. } => self.visit_forall(m, Vec::new(), &e),
                        ExprView::Lam { .. } => self.visit_lambda(m, Vec::new(), &e),
                        ExprView::LetE { .. } => self.visit_let(m, Vec::new(), &e),
                        ExprView::App { .. } => self.visit_app(m, &e),
                        ExprView::Mdata { expr, .. } => {
                            let b = self.visit(m, expr)?;
                            self.visit_post(
                                m,
                                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(
                                    e.clone(),
                                    b,
                                ),
                            )
                        }
                        ExprView::Proj { r#struct, .. } => {
                            let b = self.visit(m, r#struct)?;
                            self.visit_post(
                                m,
                                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(
                                    e.clone(),
                                    b,
                                ),
                            )
                        }
                        _ => self.visit_post(m, e.clone()),
                    }
                }
            }
        })?;
        let cache = std::mem::replace(&mut self.cache, Obj::boxed(0));
        self.cache = slean_rt::containers::hash_map::raw::insert(
            &ExprStructEqOps,
            cache,
            e.clone().into_obj(),
            r.clone().into_obj(),
            true,
        );
        Ok(r)
    }

    /// `visitPost e`.
    fn visit_post(&mut self, m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        match (self.post)(m, &e)? {
            Step::Done(e) => Ok(e),
            Step::Visit(e) => self.visit(m, &e),
            Step::Continue(e2) => Ok(e2.unwrap_or(e)),
        }
    }

    /// `visitLambda fvars e`.
    fn visit_lambda(&mut self, m: &mut SimpM<'_>, mut fvars: Vec<Expr>, e: &Expr) -> R<Expr> {
        match e.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let d = self.visit(
                    m,
                    &slean_leanobj::instantiate::instantiate_rev(binder_type, &xs),
                )?;
                let body = body.clone();
                crate::simp::main::with_local_decl(
                    m,
                    binder_name.clone(),
                    binder_info,
                    d,
                    |m, x| {
                        fvars.push(x);
                        self.visit_lambda(m, fvars, &body)
                    },
                )
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                let r = crate::meta::imports::mk_lambda_fvars(
                    m.meta_m(),
                    &xs,
                    b,
                    false,
                    self.used_let_only,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    /// `visitForall fvars e`.
    fn visit_forall(&mut self, m: &mut SimpM<'_>, mut fvars: Vec<Expr>, e: &Expr) -> R<Expr> {
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let d = self.visit(
                    m,
                    &slean_leanobj::instantiate::instantiate_rev(binder_type, &xs),
                )?;
                let body = body.clone();
                crate::simp::main::with_local_decl(
                    m,
                    binder_name.clone(),
                    binder_info,
                    d,
                    |m, x| {
                        fvars.push(x);
                        self.visit_forall(m, fvars, &body)
                    },
                )
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                let r = crate::meta::imports::mk_forall_fvars(
                    m.meta_m(),
                    &xs,
                    b,
                    false,
                    self.used_let_only,
                    true,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    /// `visitLet fvars e`.
    fn visit_let(&mut self, m: &mut SimpM<'_>, mut fvars: Vec<Expr>, e: &Expr) -> R<Expr> {
        match e.view() {
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let xs = LArray::from_vec(fvars.clone());
                let t = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(r#type, &xs))?;
                let v = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(value, &xs))?;
                let body = body.clone();
                crate::simp::main::with_let_decl(m, decl_name.clone(), t, v, nondep, |m, x| {
                    fvars.push(x);
                    self.visit_let(m, fvars, &body)
                })
            }
            _ => {
                let xs = LArray::from_vec(fvars);
                let b = self.visit(m, &slean_leanobj::instantiate::instantiate_rev(e, &xs))?;
                // `mkLetFVars (usedLetOnly := usedLetOnly) (generalizeNondepLet := false)`.
                let r = crate::meta::imports::mk_lambda_fvars(
                    m.meta_m(),
                    &xs,
                    b,
                    false,
                    self.used_let_only,
                    false,
                    false,
                    BinderInfo::Implicit,
                )?;
                self.visit_post(m, r)
            }
        }
    }

    /// `visitApp e`: the function, then the arguments (instance parameters skipped under
    /// `skipInstances`, by the function's `ParamInfo.isInstance`).
    fn visit_app(&mut self, m: &mut SimpM<'_>, e: &Expr) -> R<Expr> {
        let f0 = e.get_app_fn().clone();
        let args: Vec<Expr> = e.get_app_args().to_vec();
        let f = self.visit(m, &f0)?;
        let mut out = args.clone();
        if self.skip_instances {
            let info = crate::meta::fun_info::exports::get_fun_info_n_args(
                m.meta_m(),
                f.clone(),
                Nat::small(args.len()),
            )?;
            let infos = {
                use lean_types::lean::meta::basic::FunInfoApi as _;
                info.param_info().clone()
            };
            for (i, arg) in args.iter().enumerate() {
                if let Some(pi) = infos.get(i) {
                    use lean_types::lean::meta::basic::ParamInfoApi as _;
                    if pi.is_instance() {
                        continue;
                    }
                }
                out[i] = self.visit(m, arg)?;
            }
        } else {
            for (i, arg) in args.iter().enumerate() {
                out[i] = self.visit(m, arg)?;
            }
        }
        let r = out.into_iter().fold(f, Expr::app);
        self.visit_post(m, r)
    }
}

/// `transformWithCache input cache pre post usedLetOnly (skipInstances := skipInstances)` at
/// `SimpM`: the result and the cache afterwards.
fn transform_with_cache(
    m: &mut SimpM<'_>,
    input: &Expr,
    cache: Obj,
    pre: &mut SimpFn<'_>,
    post: &mut SimpFn<'_>,
    used_let_only: bool,
    skip_instances: bool,
) -> R<(Expr, Obj)> {
    let mut t = SimpT {
        pre,
        post,
        used_let_only,
        skip_instances,
        cache,
    };
    let r = t.visit(m, input)?;
    Ok((r, t.cache))
}

/// A `DStep` (`TransformStep`) as the transformer's step.
fn step_of(s: &lean_types::lean::meta::transform::TransformStep) -> Step {
    use lean_types::lean::meta::transform::TransformStepView;
    match s.view() {
        TransformStepView::Done { e } => Step::Done(e.clone()),
        TransformStepView::Visit { e } => Step::Visit(e.clone()),
        TransformStepView::Continue { e_q } => Step::Continue(e_q.get().cloned()),
        _ => unreachable!("TransformStep: not a step"),
    }
}

/// A dsimproc of the methods (`dpre`, `dpost`) applied to `e`.
fn call_dsimproc(m: &mut SimpM<'_>, f: &Obj, e: &Expr) -> R<Step> {
    let f = lean_obj::closure::Closure::cast_ref(f).clone();
    let r = f
        .call(m, vec![e.clone().into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(step_of(
        &lean_types::lean::meta::transform::TransformStep::from_obj(r),
    ))
}

/// `dandThen f g e`: `g` on `e` (or `f`'s new expression) when `f` continues.
fn dand_then(
    m: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
) -> R<Step> {
    match f(m, e)? {
        Step::Done(e_new) => Ok(Step::Done(e_new)),
        Step::Continue(None) => g(m, e),
        Step::Continue(Some(e_new)) => g(m, &e_new),
        Step::Visit(e_new) => Ok(Step::Visit(e_new)),
    }
}

/// `dsimpReduce e`: `e` reduced (a free variable through `reduceFVar`); `.visit` when it
/// changed (`Expr.eqv`), else `.done`.
fn dsimp_reduce(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    let mut e_new = crate::simp::main::reduce(m, e.clone())?;
    if e_new.is_fvar() {
        e_new = crate::simp::main::reduce_fvar(m, e_new)?;
    }
    if !slean_leanobj::expr_eq::expr_eqv(&e_new, e) {
        Ok(Step::Visit(e_new))
    } else {
        Ok(Step::Done(e.clone()))
    }
}

/// `doNotVisitProofs e`: proofs are not visited unless `backward.dsimp.proofs` is set.
fn do_not_visit_proofs(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if crate::meta::infer_type::is_proof(m.meta_m(), e)? {
        let opts = m.meta_m().options().clone();
        if !crate::simp::main::option_bool(
            &opts,
            crate::lean_globals::lean::meta::tactic::simp::main::PROOFS.get(),
        ) {
            return Ok(Step::Done(e.clone()));
        }
    }
    Ok(Step::Continue(Some(e.clone())))
}

/// `doNotVisit pred declName e`: a literal (`pred`) is not visited unless `declName` is to be
/// unfolded, but the methods' `dpost` (a user's `rfl` theorem on the literal) still applies.
fn do_not_visit(m: &mut SimpM<'_>, pred: fn(&Expr) -> bool, decl_name: &Name, e: &Expr) -> R<Step> {
    if !pred(e) {
        return Ok(Step::Continue(Some(e.clone())));
    }
    if crate::simp::types::exports::context_is_decl_to_unfold(m.simp_ctx(), decl_name) {
        return Ok(Step::Continue(Some(e.clone())));
    }
    let dpost = m.methods().dpost().clone();
    match call_dsimproc(m, &dpost, e)? {
        Step::Continue(None) => Ok(Step::Done(e.clone())),
        r => Ok(r),
    }
}

crate::static_name! {
    N_OF_NAT_OF_NAT_DSIMP = "OfNat.ofNat";
    N_OF_SCIENTIFIC_DSIMP = "OfScientific.ofScientific";
    N_CHAR_OF_NAT_DSIMP = "Char.ofNat";
}

/// `dsimpImpl e` (`@[export lean_dsimp]`): unless `dsimp` is off, `e` transformed with the
/// methods' `dpre` then the literal and proof guards before, and `dpost` then `dsimpReduce`
/// after, over the state's dsimp cache (`withInDSimpWithCache`), zeta-used lets kept only when
/// used, instances skipped unless `instances`.
pub fn dsimp_impl(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let cfg = m.simp_ctx().config().clone();
    if !cfg.dsimp() {
        return Ok(e);
    }
    let dpre = m.methods().dpre().clone();
    let dpost = m.methods().dpost().clone();
    let mut pre = |m: &mut SimpM<'_>, e: &Expr| -> R<Step> {
        dand_then(
            m,
            e,
            |m, e| call_dsimproc(m, &dpre, e),
            |m, e| {
                dand_then(
                    m,
                    e,
                    |m, e| {
                        do_not_visit(
                            m,
                            crate::simp::main::is_of_nat_nat_lit,
                            N_OF_NAT_OF_NAT_DSIMP.get(),
                            e,
                        )
                    },
                    |m, e| {
                        dand_then(
                            m,
                            e,
                            |m, e| {
                                do_not_visit(
                                    m,
                                    crate::simp::main::is_of_scientific_lit,
                                    N_OF_SCIENTIFIC_DSIMP.get(),
                                    e,
                                )
                            },
                            |m, e| {
                                dand_then(
                                    m,
                                    e,
                                    |m, e| {
                                        do_not_visit(
                                            m,
                                            crate::simp::main::is_char_lit,
                                            N_CHAR_OF_NAT_DSIMP.get(),
                                            e,
                                        )
                                    },
                                    do_not_visit_proofs,
                                )
                            },
                        )
                    },
                )
            },
        )
    };
    let mut post = |m: &mut SimpM<'_>, e: &Expr| -> R<Step> {
        dand_then(m, e, |m, e| call_dsimproc(m, &dpost, e), dsimp_reduce)
    };
    // `withInDSimpWithCache`: the cache taken out of the state (left empty), the transformation
    // in `inDSimp`, the new cache put back.
    let cache = m.with_simp_state(|s| s.dsimp_cache().clone());
    m.modify_simp_state(|s| s.with_dsimp_cache(slean_rt::containers::hash_map::raw::empty(8)));
    let ctx = m.simp_ctx().clone().with_in_d_simp(true);
    let used_let_only = cfg.zeta() || cfg.zeta_unused();
    let skip_instances = !cfg.instances();
    let (r, cache) = m.with_simp_ctx(&ctx, |m| {
        transform_with_cache(
            m,
            &e,
            cache,
            &mut pre,
            &mut post,
            used_let_only,
            skip_instances,
        )
    })?;
    m.modify_simp_state(|s| s.with_dsimp_cache(cache));
    Ok(r)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `withInDSimpWithCache k`: the state's dsimp cache taken out (left empty), `k` (a Lean
    /// function of it) run in `inDSimp`, its returned cache put back.
    #[lean_obj::lean_export("Lean.Meta.Simp.withInDSimpWithCache", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_in_dsimp_with_cache(m: &mut SimpM<'_>, k: Obj) -> R<Obj> {
        let cache = m.with_simp_state(|s| s.dsimp_cache().clone());
        m.modify_simp_state(|s| s.with_dsimp_cache(slean_rt::containers::hash_map::raw::empty(8)));
        let ctx = m.simp_ctx().clone().with_in_d_simp(true);
        let r = m.with_simp_ctx(&ctx, |m| {
            lean_obj::closure::Closure::from_obj(k)
                .call(m, vec![cache.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })?;
        let r: lean_types::Prod<Obj, Obj> = lean_obj::Value::from_obj(r);
        let x = r.fst().clone();
        let cache = lean_obj::Value::from_obj(r.snd().clone());
        m.modify_simp_state(|s| s.with_dsimp_cache(cache));
        Ok(x)
    }

    /// `dsimpImpl e` (`@[export lean_dsimp]`). A call Lean's code makes (a simproc's or a
    /// tactic's `Simp.dsimp` on a term, from a closure the native simp runs or not) is answered
    /// by the native engine as `Simp.dsimpMain`'s are (spec 027 FR27); this port's loop answers
    /// its own `dsimp`s and the calls the engine declines.
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.dsimpImpl", symbol = "lean_dsimp", monad = MetaSimpM, owned_slots = [0, 1, 2, 3, 4, 5, 6], boxed)]
    pub fn dsimp_impl(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        use crate::meta::whnf_shadow::simp_native;
        if !crate::simp::main::in_obj_loop() && !simp_native::shadow_enabled() {
            if let Some(p) = simp_native::promote_dsimp(m, &e)? {
                return simp_native::apply_dsimp(m, p);
            }
        }
        crate::simp::main::on_obj_loop(|| super::dsimp_impl(m, e))
    }
}
