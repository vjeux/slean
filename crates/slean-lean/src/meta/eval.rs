//! Port of Lean v4.36.0's `src/Lean/Meta/Eval.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: `evalExprCore`, `evalExpr'` and `evalExpr`, which compile a closed
//! term as an auxiliary definition and evaluate it. `evalConst` is the compiled `MetaM`
//! specialization at `evalExprCore` (calls-aux.txt); the result is the boxed value.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionVal,
    DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
};
use lean_types::lean::environment::LeanEnvironmentApi as _;
use lean_types::lean::exception::Exception;

type R<T> = MetaResult<T>;

crate::static_name! {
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
    let recording = lean_types::compat::core_ctx_is_recording_deps(m.inner().ctx());
    let name = name.clone();
    crate::meta::synth_instance::with_options_unrestricted_meta(
        m,
        move |o| {
            if recording {
                crate::env::globals::core_report_violation(o)
            } else {
                crate::data::data::options::set_bool(o, name, v)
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
        let consts = crate::data::util::fold_consts::get_used_constants(value.clone());
        if consts
            .iter()
            .all(|c| crate::env::environment::is_imported_const(&env, c))
        {
            crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::environment::import_env_q(env.clone())
                    .get()
                    .cloned()
                    .unwrap_or(env)
            });
        }
        let fresh = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), N_TMP.get().clone())?;
        let name = crate::core::modifiers::mk_private_name(&m.env(), fresh);
        let value = m.instantiate_mvars(value.clone());
        let us: Vec<Name> = {
            use lean_types::lean::util::collect_level_params::StateApi as _;
            crate::data::util::collect_level_params::collect_level_params(
                crate::meta::native::empty_collect_state(),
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
                crate::core::rt::message::indent_expr(&value)
            );
            return crate::meta::imports::throw_error_meta(m, msg);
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
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::compiler_ir::compiler::meta_attr::mark_meta(env, n)
        });
        let checked = m.env().checked().clone();
        crate::env::core_m_ops::trace_block(
            m.core_mut(),
            LString::new("compiler env"),
            Value::from_obj(checked.into_obj()),
        )?;
        with_bool_option(m, O_ELAB_ASYNC.get(), false, &|m| {
            with_bool_option(m, O_POSTPONE_COMPILE.get(), false, &|m| {
                with_bool_option(m, O_RELAXED_META_CHECK.get(), true, &|m| {
                    crate::env::add_decl::add_and_compile(m.core_mut(), decl.clone(), true, false)?;
                    crate::meta::imports::eval_const_meta(m, name.clone(), check_meta)
                })
            })
        })
    })();
    crate::meta::imports::meta_modify_env(m, |_| env0);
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
            let ty = crate::meta::imports::whnf_d(m, ty.clone())?;
            if !matches!(ty.view(), ExprView::Const { decl_name, .. } if *decl_name == tn) {
                let msg = m!(
                    "unexpected type at evalExpr",
                    crate::core::rt::message::indent_expr(&ty)
                );
                return crate::meta::imports::throw_error_meta(m, msg);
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
                let detail = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                    m,
                    ty.clone(),
                    et.clone(),
                    lean_types::Option::none(),
                    &LArray::new(),
                )?;
                let msg = m!("unexpected type at `evalExpr` ", detail);
                return crate::meta::imports::throw_error_meta(m, msg);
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

    #[lean_obj::lean_export("Lean.Meta.evalExprCore", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x3 = u8))]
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
    #[lean_obj::lean_export("Lean.Meta.evalExpr'", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x3 = u8))]
    pub fn eval_expr_prime(
        m: &mut MetaM<'_>,
        type_name: Name,
        value: Expr,
        safety: lean_types::lean::declaration::DefinitionSafety,
        check_meta: bool,
    ) -> R<Obj> {
        super::eval_expr_prime(m, &type_name, &value, safety as u8, check_meta)
    }
    #[lean_obj::lean_export("Lean.Meta.evalExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x3 = u8))]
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
