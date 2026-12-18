//! Lean/DefEqAttrib.lean: validating the `@[defeq]`/`@[backward_defeq]` attributes
//! (`validateDefEqAttr`) and inferring them for generated theorems with a `rfl` proof
//! (`inferDefEqAttr`). The attributes themselves and the option are the module's startup code.

use crate::core::rt::core_m::{CoreM, CoreOps, CoreResult};
use crate::core::rt::message::{indent_d, indent_expr, of_name, of_str};
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::TagAttribute;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::ConstantValApi;
use lean_types::lean::environment::{LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::exception::{Exception, MonadError};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::MetaFamily;
use lean_types::prelude::*;
use lean_types::{List, ProdApi};

crate::static_name! {
    SMART_UNFOLDING = "smartUnfolding";
    EQ = "Eq";
    EQ_REFL = "Eq.refl";
    RFL = "rfl";
    EQ_SYMM = "Eq.symm";
}

/// `withOptions f x` in `MetaM`: `f` replaced by the violation report inside a computation that
/// records its dependencies, as `MonadWithOptions CoreM` does.
fn with_options<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(Options) -> Options,
    k: &dyn Fn(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    if lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx()) {
        return crate::meta::synth_instance::with_options_unrestricted_meta(
            m,
            crate::env::globals::core_report_violation,
            k,
        );
    }
    crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
}

/// `smartUnfolding.set · false`.
fn no_smart_unfolding(o: Options) -> Options {
    crate::data::data::options::set_bool(o, SMART_UNFOLDING.get().clone(), false)
}

/// `isDefEqCareful e1 e2`: without smart unfolding, at default transparency, else at `.all`
/// (some definitional equalities hold only there, others run out of cycles there).
#[lean_obj::lean_export("_private.Lean.DefEqAttrib.0.Lean.isDefEqCareful", boxed)]
pub fn is_def_eq_careful(m: &mut MetaM<'_>, e1: Expr, e2: Expr) -> MetaResult<bool> {
    with_options(m, no_smart_unfolding, &|m| {
        let (a, b) = (e1.clone(), e2.clone());
        if m.with_transparency(TransparencyMode::Default, |m| m.is_def_eq(a, b))? {
            return Ok(true);
        }
        let (a, b) = (e1.clone(), e2.clone());
        m.with_transparency(TransparencyMode::All, |m| m.is_def_eq(a, b))
    })
}

/// `withEqLhsRhs type k` over a Rust continuation: at `.all` transparency, `type`'s conclusion
/// (after its foralls and `whnf`) must be an equality, whose sides `k` gets.
fn with_eq_lhs_rhs_core<T>(
    m: &mut MetaM<'_>,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr, Expr) -> MetaResult<T>,
) -> MetaResult<T> {
    m.with_transparency(TransparencyMode::All, |m| {
        m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
            let ty = m.whnf(ty)?;
            let Some(eq) = crate::data::util::recognizers::eq_q(&ty).get().cloned() else {
                let msg = MessageData::compose(
                    of_str(
                        "Not a definitional equality: the conclusion should be an equality, but is",
                    ),
                    crate::data::vocab::message_inline::inline_expr(ty, Nat::small(30)),
                );
                return crate::meta::synth_instance::throw_error(m, msg);
            };
            let sides = eq.snd();
            k(m, sides.fst().clone(), sides.snd().clone())
        })
    })
}

/// `withEqLhsRhs type k` (the export: `k` a `MetaM` closure over the two sides).
#[lean_obj::lean_export("_private.Lean.DefEqAttrib.0.Lean.withEqLhsRhs", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn with_eq_lhs_rhs(m: &mut MetaM<'_>, ty: Expr, k: Obj) -> MetaResult<Obj> {
    with_eq_lhs_rhs_core(m, ty, |m, lhs, rhs| {
        Closure::cast_ref(&k)
            .call(m, vec![lhs.into_obj(), rhs.into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    core: &mut CoreM<'_>,
    f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> CoreResult<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

const V436: bool = true;

/// The explanation `validateDefEqAttr` throws, computed when the message is printed
/// (`MessageData.ofLazyM`): the two sides with the implicit arguments that differ made explicit,
/// and, for an exported theorem that holds privately, a note that the definitions must be exposed.
fn explanation(lhs: Expr, rhs: Expr, config: Obj) -> MessageData {
    let es = LArray::from_vec(vec![lhs.clone(), rhs.clone()]);
    let f = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![lhs.into_obj(), rhs.into_obj(), config],
        0,
        |m, c, _| {
            let lhs = Expr::cast_ref(&c[0]).clone();
            let rhs = Expr::cast_ref(&c[1]).clone();
            let config = crate::meta::imports::MetaConfig::cast_ref(&c[2]).clone();
            // From v4.36 the explanation runs under the check's config and without smart
            // unfolding (`withConfig`, `withOptions (smartUnfolding.set · false)`); v4.35 and
            // earlier run it as the message is printed (spec 036 FR5).
            let body = |m: &mut MetaM<'_>| {
                let (lhs, rhs) = if V436 {
                    with_options(m, no_smart_unfolding, &|m| {
                        crate::meta::check::add_pp_explicit_to_expose_diff(
                            m,
                            lhs.clone(),
                            rhs.clone(),
                        )
                    })?
                } else {
                    crate::meta::check::add_pp_explicit_to_expose_diff(m, lhs.clone(), rhs.clone())?
                };
                let mut msg = crate::m!(
                    of_str("Not a definitional equality: the left-hand side"),
                    indent_expr(&lhs),
                    of_str("\nis not definitionally equal to the right-hand side"),
                    indent_expr(&rhs)
                );
                if m.env().is_exporting() {
                    let ok_privately = crate::meta::imports::without_exporting(m, |m| {
                        is_def_eq_careful(m, lhs.clone(), rhs.clone())
                    })?;
                    if ok_privately {
                        msg = MessageData::compose(
                            msg,
                            crate::data::vocab::message::message_note(of_str(
                                "This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.",
                            )),
                        );
                    }
                }
                Ok(msg.into_obj())
            };
            if V436 {
                crate::meta::imports::with_config(m, config, body)
            } else {
                body(m)
            }
            .map_err(|e| e.into_obj())
        },
    );
    crate::meta::basic_misc::exports::message_data_of_lazy_m(f.into_obj(), es)
}

/// `validateDefEqAttr declName`: `declName`'s type must be an equality whose sides are
/// definitionally equal (`isDefEqCareful`), else the lazily explained error.
#[lean_obj::lean_export("Lean.validateDefEqAttr", boxed)]
pub fn validate_def_eq_attr(core: &mut CoreM<'_>, decl_name: Name) -> CoreResult<()> {
    let act = crate::env::monad_env::get_const_val(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
            .get()
            .clone(),
        CORE_MONAD_ERROR.get().clone(),
        decl_name,
    );
    let info = lean_types::lean::declaration::ConstantVal::from_obj(
        Closure::cast_ref(&act)
            .call(core, Vec::new())
            .map_err(Exception::from_obj)?,
    );
    let ty = info.r#type().clone();
    run_meta(core, |m| {
        with_eq_lhs_rhs_core(m, ty, |m, lhs, rhs| {
            if is_def_eq_careful(m, lhs.clone(), rhs.clone())? {
                return Ok(());
            }
            let config = m.config().into_obj();
            crate::meta::synth_instance::throw_error(m, explanation(lhs, rhs, config))
        })
    })
}

/// `TagAttribute.hasTag attr env decl`.
fn has_tag(attr: &TagAttribute, env: &LeanEnvironment, decl: Name) -> bool {
    crate::env::attributes::has_tag(attr, env.clone(), decl)
}

/// `isRflProofCore type proof`: through the foralls (lambdas in the proof), an equality proved by
/// `Eq.refl`/`rfl`, `Eq.symm` of such a proof, or an application of a `@[defeq]` or
/// `@[backward_defeq]` theorem.
fn is_rfl_proof(env: &LeanEnvironment, ty: &Expr, proof: &Expr) -> bool {
    use crate::data::vocab::expr as ex;
    if let ExprView::ForallE { body, .. } = ty.view() {
        return match proof.view() {
            ExprView::Lam { body: p, .. } => is_rfl_proof(env, body, p),
            _ => false,
        };
    }
    if !ex::is_app_of_arity(ty, EQ.get(), Nat::small(3)) {
        return false;
    }
    if ex::is_app_of_arity(proof, EQ_REFL.get(), Nat::small(2))
        || ex::is_app_of_arity(proof, RFL.get(), Nat::small(2))
    {
        return true;
    }
    if ex::is_app_of_arity(proof, EQ_SYMM.get(), Nat::small(4)) {
        return is_rfl_proof(env, ty, &ex::app_arg_bang(proof));
    }
    let f = ex::get_app_fn(proof);
    if !matches!(f.view(), ExprView::Const { .. }) {
        return false;
    }
    let c = ex::const_name(&f);
    has_tag(
        crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get(),
        env,
        c.clone(),
    ) || has_tag(
        crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR.get(),
        env,
        c,
    )
}

/// `isRflProofCore type proof` (the export).
#[lean_obj::lean_export("_private.Lean.DefEqAttrib.0.Lean.isRflProofCore", boxed, red_arg(x0 borrowed, x1, x3 borrowed, void), red_arg_boxed)]
pub fn is_rfl_proof_core(core: &mut CoreM<'_>, ty: &Expr, proof: Expr) -> CoreResult<bool> {
    Ok(is_rfl_proof(&core.env(), ty, &proof))
}

/// `CoreM`'s `MonadError` (a class abbreviation over three instances), built once.
static CORE_MONAD_ERROR: LeanLazy<MonadError<Obj>> = LeanLazy::new(|| {
    use lean_types::lean::exception::MonadErrorApi as _;
    let cm = &crate::lean_globals::lean::core_m::INST_MONAD_CORE_M;
    MonadError::mk(
        crate::lean_globals::lean::core_m::INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_REF_CORE_M
            .get()
            .clone(),
        crate::env::exception::inst_add_error_message_context(
            crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
                .get()
                .clone(),
            cm.get().clone(),
        ),
    )
});

/// `attr.setTag decl` from `MetaM`: the `CoreM` action, then the Meta caches reset as `MonadEnv
/// MetaM`'s `modifyEnv` does.
fn set_tag(m: &mut MetaM<'_>, attr: &TagAttribute, decl: Name) -> MetaResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::basic::StateApi as _;
    // slean-env's `TagAttribute.setTag` at `CoreM` (its checks, then `modifyEnv`)
    crate::env::attributes::tag_attribute_set_tag_check(m.inner_mut(), attr, &decl)?;
    m.inner_mut()
        .modify_env(|env| crate::env::attributes::tag_attribute_set_tag_entry(attr, env, &decl));
    let cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    crate::meta::whnf_memo::cache_replaced();
    m.state().update(|s| s.with_cache(cache));
    Ok(())
}

/// `inferDefEqAttr declName`: for a theorem with a `rfl` proof, `@[defeq]` when it holds at
/// `.implicit` transparency and `@[backward_defeq]` in any case. A theorem that fails the legacy
/// validation and the strict check gets the legacy error logged.
#[lean_obj::lean_export("Lean.inferDefEqAttr", boxed)]
pub fn infer_def_eq_attr(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
    crate::meta::imports::without_exporting(m, |m| {
        let info = crate::core::rt::monad_env::get_const_info(m.inner_mut(), decl_name.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        let is_rfl = match crate::data::vocab::declaration::value_q(info, true).get() {
            Some(value) => is_rfl_proof(&m.env(), &ty, value),
            None => false,
        };
        if !is_rfl {
            return Ok(());
        }
        let strict = with_eq_lhs_rhs_core(m, ty, |m, lhs, rhs| {
            m.with_transparency(TransparencyMode::Implicit, |m| m.is_def_eq(lhs, rhs))
        })?;
        let exporting = !crate::core::private_name::is_private_name(&decl_name);
        let n = decl_name.clone();
        lean_obj::except::try_catch(
            m,
            |m| {
                crate::meta::imports::with_exporting(m, exporting, |m| {
                    validate_def_eq_attr(m.inner_mut(), n)
                })
            },
            |m, e: Exception| {
                if !strict {
                    let msg = crate::m!(
                        of_str("Theorem "),
                        of_name(&decl_name),
                        of_str(
                            " has a `rfl`-proof but could not be validated as a definitional equality:"
                        ),
                        indent_d(crate::core::rt::imports::exception_to_message_data(e))
                    );
                    crate::core::rt::log::log_error(m, msg)?;
                }
                Ok(())
            },
        )?;
        if strict {
            set_tag(
                m,
                crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get(),
                decl_name.clone(),
            )?;
        }
        set_tag(
            m,
            crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR.get(),
            decl_name.clone(),
        )
    })
}

#[allow(unused)]
fn _unused(_: List<Obj>) {}
