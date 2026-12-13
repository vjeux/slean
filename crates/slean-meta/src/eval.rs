//! Port of Lean v4.36.0's `src/Lean/Meta/Eval.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: `evalExprCore`, `evalExpr'` and `evalExpr`, which compile a closed
//! term as an auxiliary definition and evaluate it. `evalConst` is the compiled `MetaM`
//! specialization at `evalExprCore` (calls-aux.txt); the result is the boxed value.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionVal,
    DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
};
use lean_types::lean::environment::LeanEnvironmentApi as _;
use lean_types::lean::exception::Exception;
use slean_core::m;
use slean_core::rt::views::*;

type R<T> = MetaResult<T>;

slean_core::static_name! {
    N_TMP = "_tmp";
    O_ELAB_ASYNC = "Elab.async";
    O_POSTPONE_COMPILE = "compiler.postponeCompile";
    O_RELAXED_META_CHECK = "compiler.relaxedMetaCheck";
}

/// `withOptions (·.setBool name v) k` in `MetaM` (see `native::with_bool_option`).
fn with_bool_option<T>(
    m: &mut MetaM<'_>,
    name: &Name,
    v: bool,
    k: &dyn Fn(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::core_m::ContextApi as _;
    let recording = m.inner().ctx().is_recording_deps();
    let name = name.clone();
    crate::synth_instance::with_options_unrestricted_meta(
        m,
        move |o| {
            if recording {
                slean_env::globals::core_report_violation(o)
            } else {
                slean_data::data::options::set_bool(o, name, v)
            }
        },
        k,
    )
}

/// `evalExprCore α value checkType safety checkMeta`: the evaluated value, boxed.
pub fn eval_expr_core(
    m: &mut MetaM<'_>,
    value: &Expr,
    check_type: &dyn Fn(&mut MetaM<'_>, &Expr) -> R<()>,
    safety: u8,
    check_meta: bool,
) -> R<Obj> {
    // `withoutModifyingEnv do …`.
    let env0 = m.env();
    let r = (|| -> R<Obj> {
        let env = m.env();
        let consts = slean_data::util::fold_consts::get_used_constants(value.clone());
        if consts
            .iter()
            .all(|c| slean_env::environment::is_imported_const(&env, c))
        {
            crate::imports::meta_modify_env(m, |env| {
                slean_env::environment::import_env_q(env.clone())
                    .get()
                    .cloned()
                    .unwrap_or(env)
            });
        }
        let fresh = slean_env::core_m_ops::mk_fresh_user_name(m.core_mut(), N_TMP.get().clone())?;
        let name = lc::modifiers::mk_private_name(&m.env(), fresh);
        let value = m.instantiate_mvars(value.clone());
        let us: Vec<Name> = {
            use lean_types::lean::util::collect_level_params::StateApi as _;
            slean_data::util::collect_level_params::collect_level_params(
                crate::native::empty_collect_state(),
                value.clone(),
            )
            .params()
            .iter()
            .cloned()
            .collect()
        };
        if value.has_mvar() {
            let msg = m!(
                "failed to evaluate expression, it contains metavariables",
                slean_core::rt::message::indent_expr(&value)
            );
            return crate::imports::throw_error_meta(m, msg);
        }
        let ty = m.infer_type(value.clone())?;
        check_type(m, &ty)?;
        let decl = Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(name.clone(), List::from_vec(us), ty),
            value,
            ReducibilityHints::opaque(),
            lean_types::lean::declaration::DefinitionSafety::from_repr(safety),
            List::cons(name.clone(), List::nil()),
        ));
        let n = name.clone();
        crate::imports::meta_modify_env(m, |env| lc::compiler::meta_attr::mark_meta(env, n));
        let checked = m.env().checked().clone();
        lc::core_m::trace_block::<Obj>(
            m.core_mut(),
            LString::new("compiler env"),
            Value::from_obj(checked.into_obj()),
        )?;
        with_bool_option(m, O_ELAB_ASYNC.get(), false, &|m| {
            with_bool_option(m, O_POSTPONE_COMPILE.get(), false, &|m| {
                with_bool_option(m, O_RELAXED_META_CHECK.get(), true, &|m| {
                    slean_env::add_decl::add_and_compile(m.core_mut(), decl.clone(), true, false)?;
                    crate::imports::eval_const_meta(m, name.clone(), check_meta)
                })
            })
        })
    })();
    crate::imports::meta_modify_env(m, |_| env0);
    r
}

/// `evalExpr' α typeName value safety checkMeta`.
pub fn eval_expr_prime(
    m: &mut MetaM<'_>,
    type_name: &Name,
    value: &Expr,
    safety: u8,
    check_meta: bool,
) -> R<Obj> {
    let tn = type_name.clone();
    eval_expr_core(
        m,
        value,
        &move |m, ty| {
            let ty = crate::imports::whnf_d(m, ty.clone())?;
            if !matches!(ty.view(), ExprView::Const { decl_name, .. } if *decl_name == tn) {
                let msg = m!(
                    "unexpected type at evalExpr",
                    slean_core::rt::message::indent_expr(&ty)
                );
                return crate::imports::throw_error_meta(m, msg);
            }
            Ok(())
        },
        safety,
        check_meta,
    )
}

/// `evalExpr α expectedType value safety checkMeta`.
pub fn eval_expr(
    m: &mut MetaM<'_>,
    expected_type: &Expr,
    value: &Expr,
    safety: u8,
    check_meta: bool,
) -> R<Obj> {
    let et = expected_type.clone();
    eval_expr_core(
        m,
        value,
        &move |m, ty| {
            if !m.is_def_eq(ty.clone(), et.clone())? {
                let detail = crate::check::exports::mk_has_type_but_is_expected_msg(
                    m,
                    ty.clone(),
                    et.clone(),
                    lean_types::Option::none(),
                    &LArray::new(),
                )?;
                let msg = m!("unexpected type at `evalExpr` ", detail);
                return crate::imports::throw_error_meta(m, msg);
            }
            Ok(())
        },
        safety,
        check_meta,
    )
}

/// The compiled entries (the value of type `α` is boxed).
pub mod exports {
    use super::*;

    pub fn eval_expr_core(
        m: &mut MetaM<'_>,
        value: Expr,
        check_type: Obj,
        safety: lean_types::lean::declaration::DefinitionSafety,
        check_meta: bool,
    ) -> R<Obj> {
        let c = Closure::from_obj(check_type);
        super::eval_expr_core(
            m,
            &value,
            &move |m, ty| {
                c.call(m, vec![ty.clone().into_obj()])
                    .map_err(Exception::from_obj)?;
                Ok(())
            },
            safety as u8,
            check_meta,
        )
    }
    pub fn eval_expr_prime(
        m: &mut MetaM<'_>,
        type_name: Name,
        value: Expr,
        safety: lean_types::lean::declaration::DefinitionSafety,
        check_meta: bool,
    ) -> R<Obj> {
        super::eval_expr_prime(m, &type_name, &value, safety as u8, check_meta)
    }
    pub fn eval_expr(
        m: &mut MetaM<'_>,
        expected_type: Expr,
        value: Expr,
        safety: lean_types::lean::declaration::DefinitionSafety,
        check_meta: bool,
    ) -> R<Obj> {
        super::eval_expr(m, &expected_type, &value, safety as u8, check_meta)
    }
}
