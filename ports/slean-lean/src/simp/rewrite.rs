//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Rewrite.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: the methods' constructors (`mkMethods`,
//! `mkDefaultMethodsCore`, `mkSEvalMethods`), the steps' combinators (`andThen`, `dandThen`,
//! `withPreservedCache`), `simpGround` and `seval`, and the dischargers Lean's code runs for the
//! native engine (`dischargeUsingAssumption?`, `dischargeEqnThmHypothesis?`). The steps themselves
//! (`rewrite?`, `tryTheorem?`, `preDefault`, `dischargeDefault?`, ...) are the native engine's
//! (spec 027 FR27).

use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::main::with_simp_meta_config;
use crate::simp::runtime::*;
use crate::simp::simproc::SimprocsArray;
use crate::simp::types::{self as st, R};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem};
use lean_types::lean::meta::transform::{TransformStep, TransformStepView};

crate::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    C_GROUND = "Meta.Tactic.simp.ground";
    N_TRUE = "True";
    N_FALSE = "False";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_NAT = "Nat";
    N_INT = "Int";
    N_RFL = "rfl";
    N_EQ_MPR = "Eq.mpr";
}

/// `Simp.State.cache`'s index, and `SMap`'s fields (`map₁`, `map₂`, the byte `stage₁`).
const STATE_CACHE: usize = 0;

/// `withPreservedCache x`: the cache switched to stage 2 while `x` runs, its `map₂` and `stage₁`
/// put back afterwards (whatever happens).
fn with_preserved_cache<T>(m: &mut SimpM<'_>, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    let (saved_map2, saved_stage1) = m.with_simp_state(|s| {
        let c = s.cache().ctor().expect("SMap: a constructor");
        (c.field(1).clone(), c.u8(0))
    });
    m.modify_simp_state(|s| {
        set_cache(s, |c| {
            let cc = c.ctor().expect("SMap: a constructor");
            Obj::new_ctor(0, [cc.field(0).clone(), cc.field(1).clone()], 1)
                .u8(0, 0)
                .finish()
        })
    });
    let r = f(m);
    m.modify_simp_state(|s| {
        set_cache(s, |c| {
            let cc = c.ctor().expect("SMap: a constructor");
            Obj::new_ctor(0, [cc.field(0).clone(), saved_map2], 1)
                .u8(0, saved_stage1)
                .finish()
        })
    });
    r
}

fn set_cache(s: State, f: impl FnOnce(&Obj) -> Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut sm = o.make_mut().expect("Simp.State: a constructor");
        let c = sm.take(STATE_CACHE);
        sm.set(STATE_CACHE, f(&c));
    }
    State::from_obj(o)
}

/// `rewrite? e s erased tag rflOnly`.
pub fn rewrite_q(
    m: &mut SimpM<'_>,
    e: &Expr,
    s: &DiscrTree<SimpTheorem>,
    erased: &Obj,
    tag: &str,
    rfl_only: bool,
) -> R<Option<SimpResult>> {
    // `tag` names only `Debug` traces, which the engine does not make.
    let _ = tag;
    // A tactic's code (`norm_cast`'s squash step, `Simp.rewrite?`'s callers) is answered by the
    // native engine (spec 027 FR27).
    let op = crate::meta::whnf_shadow::simp_native::Op::Rewrite {
        tree: s.as_obj().clone(),
        erased: erased.clone(),
        rfl_only,
    };
    let r = exports::native_step::<lean_types::Option<SimpResult>>(m, e, op)?;
    Ok(r.get().cloned())
}

// ---------------------------------------------------------------------------------------------
// The default simprocs and dischargers.

fn step_continue() -> Step {
    Step::r#continue(lean_types::Option::from_option(None))
}

/// `andThen f g e` (`f >> g` on `Simproc`s).
pub fn and_then(
    m: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<Step>,
) -> R<Step> {
    use lean_types::lean::meta::tactic::simp::types::StepView as V;
    let s = f(m, e)?;
    match s.view() {
        V::Done { .. } | V::Visit { .. } => Ok(s),
        V::Continue { e_q } => match e_q.get() {
            None => g(m, e),
            Some(r) => {
                let r = r.clone();
                let s2 = g(m, r.expr())?;
                st::mk_eq_trans_result_step(m.meta_m(), &r, s2)
            }
        },
    }
}

/// `dandThen f g e` (`f >> g` on `DSimproc`s).
pub fn dand_then(
    m: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<TransformStep>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> R<TransformStep>,
) -> R<TransformStep> {
    let s = f(m, e)?;
    match s.view() {
        TransformStepView::Done { .. } | TransformStepView::Visit { .. } => Ok(s),
        TransformStepView::Continue { e_q } => match e_q.get() {
            None => g(m, e),
            Some(e_new) => {
                let e_new = e_new.clone();
                g(m, &e_new)
            }
        },
    }
}

/// `seval e`.
pub fn seval(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    use lean_types::lean::meta::tactic::simp::types::UsedSimpsApi as _;
    let methods = crate::simp::rewrite::exports::mk_seval_methods(m.meta_m().inner_mut())?;
    let ctx = crate::simp::rewrite::exports::mk_seval_context(m.meta_m())?;
    let (cache_saved, used_saved) =
        m.with_simp_state(|s| (s.cache().clone(), s.used_theorems().clone()));
    let r = m.with_methods(&methods, |m| {
        m.with_simp_ctx(&ctx, |m| {
            m.modify_simp_state(|s| {
                let s = set_cache(s, |_| {
                    use slean_rt::containers::SMapExt;
                    lean_types::lean::data::s_map::SMap::<Expr, SimpResult>::empty().into_obj()
                });
                let empty_map = {
                    use slean_rt::containers::PersistentHashMapExt;
                    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty().into_obj()
                };
                let empty_used = lean_types::lean::meta::tactic::simp::types::UsedSimps::mk(empty_map, Nat::small(0));
                s.with_used_theorems(empty_used)
            });
            st::simp(m, e.clone())
        })
    });
    m.modify_simp_state(|s| set_cache(s, |_| cache_saved).with_used_theorems(used_saved));
    r
}

fn is_matcher(m: &mut SimpM<'_>, n: &Name) -> bool {
    m.meta_m()
        .with_env_ref(|env| crate::meta::imports::is_matcher_core(env, n))
}

fn origin_decl(n: &Name) -> Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    Origin::decl(n.clone(), true, false)
}

/// `simpGround e`.
pub fn simp_ground(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !m.simp_ctx().config().ground() {
        return Ok(step_continue());
    }
    if !(!e.has_expr_mvar() && !e.has_fvar()) {
        return Ok(step_continue());
    }
    let Some(decl_name) = e.get_app_fn().const_name().cloned() else {
        return Ok(step_continue());
    };
    let thms = m.simp_ctx().simp_theorems().clone();
    if crate::simp::simp_theorems::simp_theorems_array_is_erased(&thms, &origin_decl(&decl_name)) {
        return Ok(step_continue());
    }
    if is_matcher(m, &decl_name) {
        return Ok(step_continue());
    }
    let e2 = e.clone();
    let mut t = SimpTrace(m);
    let r = with_trace_node(
        &mut t,
        C_GROUND.get(),
        default_trace_result,
        |_, r: &R<SimpResult>| {
            Ok(match r {
                Ok(r) => m!("seval: ", e2.clone(), " => ", r.expr().clone()),
                Err(err) => m!(
                    "seval: ",
                    e2.clone(),
                    " => ",
                    crate::core::rt::imports::exception_to_message_data(err.clone())
                ),
            })
        },
        |t| seval(t.0, e),
        true,
        "",
    )?;
    Ok(Step::done(r))
}

/// `isEqnThmHypothesis e`.
pub fn is_eqn_thm_hypothesis(e: &Expr) -> bool {
    fn go(e: &Expr) -> bool {
        match e.view() {
            ExprView::ForallE {
                binder_type: d,
                body: b,
                ..
            } => {
                (crate::data::util::recognizers::is_eq(d)
                    || crate::data::util::recognizers::is_heq(d)
                    || slean_leanobj::loose_bvars::has_loose_bvar_at(b, &Nat::small(0)))
                    && go(b)
            }
            _ => crate::data::vocab::expr2::is_false(e.clone()),
        }
    }
    e.is_forall() && go(e)
}

/// `dischargeUsingAssumption? e`.
pub(crate) fn discharge_using_assumption_q(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Expr>> {
    let lctx_init_indices = m
        .simp_ctx()
        .lctx_init_indices()
        .to_small()
        .unwrap_or(usize::MAX);
    let contextual = m.simp_ctx().config().contextual();
    // `(← getLCtx).findDeclRevM?`: the declarations from the last.
    let decls = {
        use lean_types::lean::local_context::LocalContextApi as _;
        m.meta_m().lctx().decls().clone()
    };
    let n = slean_rt::containers::PersistentArrayExt::size(&decls);
    for i in (0..n).rev() {
        let decl = {
            match slean_rt::containers::PersistentArrayExt::get(&decls, i).and_then(|d| d.get()) {
                Some(d) => d.clone(),
                None => continue,
            }
        };
        if crate::data::vocab::local_context::is_implementation_detail(&decl) {
            continue;
        }
        let index = crate::data::vocab::local_context::index(&decl)
            .to_small()
            .unwrap_or(usize::MAX);
        if !contextual && index >= lctx_init_indices {
            continue;
        }
        let ty = crate::data::vocab::local_context::ty(&decl);
        if with_simp_meta_config(m, |m| m.meta_m().is_def_eq(e.clone(), ty.clone()))? {
            return Ok(Some(crate::data::vocab::local_context::to_expr(decl)));
        }
    }
    Ok(None)
}

/// `dischargeEqnThmHypothesis?.go? mvarId`: introduce the next hypothesis and unify it when it is
/// an equation (`unifyEq?`, closing the goal when that fails), until an exception leaves the goal
/// open (returned).
pub fn discharge_eqn_thm_hypothesis_go_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<Option<MVarId>> {
    let mvar_id0 = mvar_id.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
            let (fvar_id, mvar_id) = (r.fst().clone(), r.snd().clone());
            m.with_mvar_context(&mvar_id.clone(), |m| {
                use crate::meta::basic::LocalDeclExt as _;
                let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
                let ty = decl.type_().clone();
                if crate::data::util::recognizers::is_eq(&ty)
                    || crate::data::util::recognizers::is_heq(&ty)
                {
                    let acyclic = lean_obj::closure::Closure::from_monadic_fn::<
                        lean_types::monad::MetaFamily,
                    >(2, |_, _| Ok(lean_obj::Obj::boxed(0)));
                    let empty = lean_types::lean::meta::tactic::f_var_subst::FVarSubst::from_obj(
                        lean_obj::Obj::boxed(0),
                    );
                    match crate::meta::meta_tactic::unify_eq::exports::unify_eq_q(
                        m,
                        mvar_id,
                        fvar_id,
                        empty,
                        acyclic.into_obj(),
                        lean_types::Option::none(),
                    )?
                    .get()
                    {
                        Some(res) => {
                            use lean_types::lean::meta::tactic::unify_eq::UnifyEqResultApi as _;
                            let g = res.mvar_id().clone();
                            discharge_eqn_thm_hypothesis_go_q(m, g)
                        }
                        None => Ok(None),
                    }
                } else {
                    discharge_eqn_thm_hypothesis_go_q(m, mvar_id)
                }
            })
        },
        |_, _| Ok(Some(mvar_id0)),
    )
}

/// `dischargeEqnThmHypothesis? e`: `e` (an equation-theorem hypothesis, asserted) proved by
/// introducing and unifying its hypotheses in a synthetic opaque goal, matchers unfoldable; the
/// instantiated proof when the goal closes.
pub fn discharge_eqn_thm_hypothesis_q(m: &mut MetaM<'_>, e: Expr) -> R<Option<Expr>> {
    use lean_types::init::prelude::InhabitedApi as _;
    if !is_eqn_thm_hypothesis(&e) {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Meta.Tactic.Simp.Rewrite"),
            &lean_obj::LString::new("Lean.Meta.Simp.dischargeEqnThmHypothesis?"),
            Nat::small(596),
            Nat::small(2),
            &lean_obj::LString::new("assertion violation: isEqnThmHypothesis e\n  "),
        );
        let _: Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
            msg,
        );
        return Err(
            crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                .get()
                .default()
                .clone(),
        );
    }
    let mvar = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
        m,
        e,
        Name::anonymous(),
    )?;
    let ctx = crate::core::rt::core_m::copy_of(m.context());
    let keyed =
        crate::meta::imports::config_with_key_with_can_unfold_at_matcher_pred(ctx.keyed_config());
    let ctx = ctx
        .with_custom_can_unfold_predicate_q(lean_types::Option::none())
        .with_keyed_config(keyed);
    m.with_meta_ctx(&ctx, |m| {
        let g = crate::data::vocab::expr::mvar_id_bang(&mvar);
        match discharge_eqn_thm_hypothesis_go_q(m, g)? {
            None => Ok(Some(m.instantiate_mvars(mvar.clone()))),
            Some(_) => Ok(None),
        }
    })
}

lean_obj::import! {
    pap fn pre_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_preDefault___boxed" / 10;
    pap fn post_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_postDefault___boxed" / 10;
    pap fn dpre_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dpreDefault___boxed" / 10;
    pap fn dpost_default_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dpostDefault___boxed" / 10;
    pap fn pre_seval_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_preSEval___boxed" / 10;
    pap fn post_seval_pap(s: SimprocsArray) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_postSEval___boxed" / 10;
    pap fn discharge_default_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dischargeDefault_x3f___boxed" / 9;
    pap fn discharge_ground_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Simp_dischargeGround___boxed" / 9;
}

/// `mkMethods s discharge? wellBehavedDischarge`: the default pre/post/dpre/dpost steps over the
/// simprocs `s` (`pap`s of the compiled entries, as Lean builds them).
pub fn mk_methods(
    s: SimprocsArray,
    discharge_q: Obj,
    well_behaved_discharge: bool,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    let methods = methods_of(s.clone(), discharge_q, well_behaved_discharge);
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &s, false, false);
    methods
}

/// `mkMethods s discharge? wellBehavedDischarge`'s structure.
fn methods_of(
    s: SimprocsArray,
    discharge_q: Obj,
    well_behaved_discharge: bool,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    lean_types::lean::meta::tactic::simp::types::Methods::mk(
        pre_default_pap(s.clone()).into_obj(),
        post_default_pap(s.clone()).into_obj(),
        dpre_default_pap(s.clone()).into_obj(),
        dpost_default_pap(s).into_obj(),
        discharge_q,
        well_behaved_discharge,
    )
}

/// `mkDefaultMethodsCore simprocs`: `dischargeDefault?`, well behaved.
pub fn mk_default_methods_core(
    simprocs: SimprocsArray,
) -> lean_types::lean::meta::tactic::simp::types::Methods {
    let methods = methods_of(simprocs.clone(), discharge_default_pap().into_obj(), true);
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &simprocs, true, false);
    methods
}

/// `mkDefaultMethods`: the default methods over the `simp` simprocs, none when the `simprocs`
/// option is off.
pub fn mk_default_methods(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
    use crate::core::rt::core_m::CoreOps as _;
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROCS.get(),
    );
    if crate::data::data::options::get_bool(m.options(), &name, default) {
        let s = crate::simp::simproc::exports::get_simprocs(m)?;
        Ok(mk_default_methods_core(LArray::new().push(s)))
    } else {
        Ok(mk_default_methods_core(LArray::new()))
    }
}

/// `mkSEvalMethods`: the `seval` steps over the `seval` simprocs, `dischargeGround`, well behaved.
pub fn mk_seval_methods(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
    use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
    let s = crate::simp::simproc::exports::get_seval_simprocs(m)?;
    let arr: SimprocsArray = LArray::new().push(s);
    let methods = lean_types::lean::meta::tactic::simp::types::Methods::mk(
        pre_seval_pap(arr.clone()).into_obj(),
        post_seval_pap(arr.clone()).into_obj(),
        dpre_default_pap(arr.clone()).into_obj(),
        dpost_default_pap(arr.clone()).into_obj(),
        discharge_ground_pap().into_obj(),
        true,
    );
    crate::meta::whnf_shadow::simp_native::register_methods(&methods, &arr, false, true);
    Ok(methods)
}

/// `mkSEvalContext`: the `seval` theorems and the congruence theorems, configuration
/// `{ ground := true }`.
pub fn mk_seval_context(
    m: &mut MetaM<'_>,
) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let s = crate::simp::attr::get_s_eval_theorems(m.inner_mut())?;
    let c = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let thms = LArray::new().push(s);
    let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone()
        .with_ground(true);
    Ok(crate::simp::types::mk_context(
        m,
        config,
        thms,
        c,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    ))
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `withPreservedCache x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withPreservedCache", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_preserved_cache_e(m: &mut SimpM<'_>, x: Obj) -> R<Obj> {
        super::with_preserved_cache(m, |m| {
            lean_obj::closure::Closure::cast_ref(&x)
                .call(m, Vec::new())
                .map_err(Exception::from_obj)
        })
    }

    /// `andThen f g e` with `f`, `g` Lean simprocs.
    #[lean_obj::lean_export("Lean.Meta.Simp.andThen", monad = MetaSimpM, boxed)]
    pub fn and_then_e(m: &mut SimpM<'_>, f: Obj, g: Obj, e: Expr) -> R<Step> {
        let call = |m: &mut SimpM<'_>, p: &Obj, e: &Expr| -> R<Step> {
            lean_obj::closure::Closure::cast_ref(p)
                .call(m, vec![e.clone().into_obj()])
                .map(Step::from_obj)
                .map_err(Exception::from_obj)
        };
        super::and_then(m, &e, |m, e| call(m, &f, e), |m, e| call(m, &g, e))
    }
    /// `dandThen f g e` with `f`, `g` Lean dsimprocs.
    #[lean_obj::lean_export("Lean.Meta.Simp.dandThen", monad = MetaSimpM, boxed)]
    pub fn dand_then_e(m: &mut SimpM<'_>, f: Obj, g: Obj, e: Expr) -> R<TransformStep> {
        let call = |m: &mut SimpM<'_>, p: &Obj, e: &Expr| -> R<TransformStep> {
            lean_obj::closure::Closure::cast_ref(p)
                .call(m, vec![e.clone().into_obj()])
                .map(TransformStep::from_obj)
                .map_err(Exception::from_obj)
        };
        super::dand_then(m, &e, |m, e| call(m, &f, e), |m, e| call(m, &g, e))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.dischargeEqnThmHypothesis?.go?",
        boxed
    )]
    pub fn discharge_eqn_thm_hypothesis_go_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
    ) -> R<lean_types::Option<MVarId>> {
        Ok(lean_types::Option::from_option(
            super::discharge_eqn_thm_hypothesis_go_q(m, mvar_id)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeEqnThmHypothesis?", boxed)]
    pub fn discharge_eqn_thm_hypothesis_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::discharge_eqn_thm_hypothesis_q(m, e)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.mkMethods", boxed)]
    pub fn mk_methods(
        s: SimprocsArray,
        discharge_q: Obj,
        well_behaved_discharge: bool,
    ) -> lean_types::lean::meta::tactic::simp::types::Methods {
        super::mk_methods(s, discharge_q, well_behaved_discharge)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkDefaultMethodsCore")]
    pub fn mk_default_methods_core(
        simprocs: SimprocsArray,
    ) -> lean_types::lean::meta::tactic::simp::types::Methods {
        super::mk_default_methods_core(simprocs)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkDefaultMethods", boxed)]
    pub fn mk_default_methods(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        super::mk_default_methods(m)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkSEvalMethods", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn mk_seval_methods(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        super::mk_seval_methods(m)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkSEvalContext", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn mk_seval_context(
        m: &mut MetaM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Context> {
        super::mk_seval_context(m)
    }

    // The helpers' own entries (the module's sweep).

    use super::*;

    /// `tryTheorem? e thm`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.tryTheorem?", monad = MetaSimpM, boxed)]
    pub fn try_theorem_q(
        m: &mut SimpM<'_>,
        e: Expr,
        thm: SimpTheorem,
    ) -> R<lean_types::Option<SimpResult>> {
        let op = crate::meta::whnf_shadow::simp_native::Op::TryTheorem(thm);
        native_step(m, &e, op)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.rewrite?", monad = MetaSimpM, boxed)]
    pub fn rewrite_q(
        m: &mut SimpM<'_>,
        e: Expr,
        s: &DiscrTree<SimpTheorem>,
        erased: &Obj,
        tag: lean_obj::LString,
        rfl_only: bool,
    ) -> R<lean_types::Option<SimpResult>> {
        Ok(lean_types::Option::from_option(super::rewrite_q(
            m,
            &e,
            s,
            erased,
            tag.as_str(),
            rfl_only,
        )?))
    }

    type Res = R<SimpResult>;
    type St = R<Step>;
    type DSt = R<TransformStep>;
    type Opt = R<lean_types::Option<Expr>>;

    /// `dpreDefault s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dpreDefault", monad = MetaSimpM, boxed)]
    pub fn dpre_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        let op = crate::meta::whnf_shadow::simp_native::Op::DDefault {
            post: false,
            simprocs: s.clone(),
        };
        native_step(m, &e, op)
    }
    /// `dpostDefault s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dpostDefault", monad = MetaSimpM, boxed)]
    pub fn dpost_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        let op = crate::meta::whnf_shadow::simp_native::Op::DDefault {
            post: true,
            simprocs: s.clone(),
        };
        native_step(m, &e, op)
    }
    /// `preDefault s e`: a tactic's methods' call (from a closure the native simp runs or not),
    /// answered by the native engine (spec 027 FR27).
    #[lean_obj::lean_export("Lean.Meta.Simp.preDefault", monad = MetaSimpM, boxed)]
    pub fn pre_default(m: &mut SimpM<'_>, s: SimprocsArray, e: Expr) -> St {
        default_step(m, &s, &e, false)
    }
    /// `postDefault s e`, as [`pre_default`].
    #[lean_obj::lean_export("Lean.Meta.Simp.postDefault", monad = MetaSimpM, boxed)]
    pub fn post_default(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        default_step(m, s, &e, true)
    }
    /// [`pre_default`]'s and [`post_default`]'s step: the native engine's.
    fn default_step(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr, post: bool) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::Default {
            post,
            simprocs: s.clone(),
            seval: false,
        };
        native_step(m, e, op)
    }
    /// The native engine's answer to the step `op` a tactic's code takes at `e` (spec 027 FR27).
    pub(super) fn native_step<T: Value>(
        m: &mut SimpM<'_>,
        e: &Expr,
        op: crate::meta::whnf_shadow::simp_native::Op,
    ) -> R<T> {
        use crate::meta::whnf_shadow::simp_native;
        let p = simp_native::promote_op(m, e, op)?;
        simp_native::apply_op(m, p)
    }
    /// `simpMatchCore matcherName e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.simpMatchCore", monad = MetaSimpM, boxed)]
    pub fn simp_match_core(m: &mut SimpM<'_>, matcher_name: Name, e: Expr) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::SimpMatchCore(matcher_name);
        native_step(m, &e, op)
    }
    /// `simpMatchDiscrs? info e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.simpMatchDiscrs?", monad = MetaSimpM, boxed)]
    pub fn simp_match_discrs_q(
        m: &mut SimpM<'_>,
        info: lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
        e: Expr,
    ) -> R<lean_types::Option<SimpResult>> {
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let small = |n: &lean_obj::Nat| n.to_small().unwrap_or(usize::MAX);
        let op = crate::meta::whnf_shadow::simp_native::Op::SimpMatchDiscrs {
            prefix: small(info.num_params()).saturating_add(1),
            ndiscrs: small(info.num_discrs()),
            arity: crate::meta_match::match_::matcher_info::arity(&info),
        };
        native_step(m, &e, op)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpGround", monad = MetaSimpM, boxed)]
    pub fn simp_ground(m: &mut SimpM<'_>, e: Expr) -> St {
        super::simp_ground(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.seval", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn seval(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::seval(m, &e)
    }
    /// `preSEval s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.preSEval", monad = MetaSimpM, boxed)]
    pub fn pre_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::Default {
            post: false,
            simprocs: s.clone(),
            seval: true,
        };
        native_step(m, &e, op)
    }
    /// `postSEval s e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.postSEval", monad = MetaSimpM, boxed)]
    pub fn post_seval(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        let op = crate::meta::whnf_shadow::simp_native::Op::Default {
            post: true,
            simprocs: s.clone(),
            seval: true,
        };
        native_step(m, &e, op)
    }
    /// `dischargeGround e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeGround", monad = MetaSimpM, boxed)]
    pub fn discharge_ground(m: &mut SimpM<'_>, e: Expr) -> Opt {
        let op = crate::meta::whnf_shadow::simp_native::Op::Discharge { ground: true };
        native_step(m, &e, op)
    }
    /// `dischargeDefault? e`: the native engine's step ([`native_step`]). `e` is borrowed by
    /// v4.37's compiled signature (as in `isEqnThmHypothesis`) and owned before.
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeDefault?", monad = MetaSimpM, boxed, types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn discharge_default_q(m: &mut SimpM<'_>, e: impl std::borrow::Borrow<Expr>) -> Opt {
        let op = crate::meta::whnf_shadow::simp_native::Op::Discharge { ground: false };
        native_step(m, e.borrow(), op)
    }
    /// `dischargeRfl e`: the native engine's step ([`native_step`]).
    #[lean_obj::lean_export("Lean.Meta.Simp.dischargeRfl", monad = MetaSimpM, boxed)]
    pub fn discharge_rfl(m: &mut SimpM<'_>, e: Expr) -> Opt {
        let op = crate::meta::whnf_shadow::simp_native::Op::DischargeRfl;
        native_step(m, &e, op)
    }
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.isEqnThmHypothesis",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_eqn_thm_hypothesis(e: impl std::borrow::Borrow<Expr>) -> bool {
        super::is_eqn_thm_hypothesis(e.borrow())
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "rewrite/derived.rs"]
pub mod derived;
