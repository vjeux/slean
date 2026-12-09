//! Port of Lean v4.36.0's `src/Lean/Elab/App.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the application elaborator's helpers in `TermElabM`/`MetaM` (named arguments, argument type
//! checks, projections, instance arguments). `ElabAppArgs` and `ElabElim` (their own monads), the
//! hint-building errors and the `app`/`ident`/... elaborators stay compiled for now.

use crate::options::name_of;
use lean_calls::lean::message::{indent_expr, string_to_message_data};
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::arg::{NamedArg, NamedArgApi};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static PROJ_NON_PROP_FROM_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "projNonPropFromProp"]));

/// `hasElabWithoutExpectedType env declName`: the declaration has `elab_without_expected_type`.
pub fn has_elab_without_expected_type(env: LeanEnvironment, decl_name: Name) -> bool {
    lean_calls::lean::attributes::has_tag(
        lean_calls::lean::elab::app::ELAB_WITHOUT_EXPECTED_TYPE_ATTR.get(),
        env,
        decl_name,
    )
}

/// `ensureArgType f arg expectedType`: `arg` coerced to `expectedType`; a failure becomes `sorry`
/// when errors may.
pub fn ensure_arg_type(m: &mut TermM<'_>, f: Expr, arg: Expr, expected_type: Expr) -> Result<Expr> {
    let r = lean_calls::lean::elab::term::term_elab_m::ensure_has_type(
        m,
        LOption::some(expected_type.clone()),
        arg,
        LOption::none(),
        LOption::some(f),
    );
    match r {
        Ok(e) => Ok(e),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            if matches!(ex.view(), ExceptionView::Error { .. }) && m.ctx().err_to_sorry() {
                crate::term::term_elab_m::exception_to_sorry(m, ex, LOption::some(expected_type))
            } else {
                Err(ex)
            }
        }
    }
}

/// `mkProjAndCheck structName idx e`: the projection, refused when it would project a
/// non-proposition out of a proof.
pub fn mk_proj_and_check(m: &mut MetaM<'_>, struct_name: Name, idx: Nat, e: Expr) -> Result<Expr> {
    use lean_calls::lean::meta::basic::infer_type;
    use lean_calls::lean::meta::infer_type::is_prop;
    let r = lean_calls::lean::expr::mk_proj(struct_name, idx, e.clone());
    let e_type = infer_type(m, e.clone())?;
    if is_prop(m, e_type.clone())? {
        let r_type = infer_type(m, r.clone())?;
        if !is_prop(m, r_type.clone())? {
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                text(
                                    "Invalid projection: Cannot project a value of non-propositional type",
                                ),
                                indent_expr(r_type),
                            ),
                            text("\nfrom the expression"),
                        ),
                        indent_expr(e),
                    ),
                    text("\nwhich has propositional type"),
                ),
                indent_expr(e_type),
            );
            return lean_calls::lean::elab::app::throw_named_error_at_mk_proj_and_check(
                m,
                PROJ_NON_PROP_FROM_PROP.get().clone(),
                msg,
            )
            .map(|_| unreachable!("throwNamedError returns no value"));
        }
    }
    Ok(r)
}

/// `synthesizeAppInstMVars instMVars app`: the instance arguments synthesized now, or registered
/// as synthetic metavariables to synthesize later.
pub fn synthesize_app_inst_mvars(
    m: &mut TermM<'_>,
    inst_mvars: &LArray<MVarId>,
    app: Expr,
) -> Result<()> {
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    for mvar_id in inst_mvars.iter() {
        if !lean_calls::lean::elab::term::term_elab_m::synthesize_inst_m_var_core(
            m,
            mvar_id.clone(),
            LOption::none(),
            &LOption::none(),
        )? {
            crate::term::term_elab_m::register_synthetic_mvar_with_curr_ref(
                m,
                mvar_id.clone(),
                SyntheticMVarKind::type_class(LOption::none()),
            )?;
            let r = m.inner().inner().ctx().r#ref().clone();
            crate::term::term_elab_m::register_mvar_error_implicit_arg_info(
                m,
                mvar_id.clone(),
                r,
                app.clone(),
            )?;
        }
    }
    Ok(())
}

/// `findNamedArg? namedArgs binderName`.
pub fn find_named_arg_q(named_args: &List<NamedArg>, binder_name: &Name) -> LOption<NamedArg> {
    match named_args.iter().find(|a| name_beq(a.name(), binder_name)) {
        Some(a) => LOption::some(a.clone()),
        None => LOption::none(),
    }
}

/// `eraseNamedArg namedArgs binderName`.
pub fn erase_named_arg(named_args: List<NamedArg>, binder_name: &Name) -> List<NamedArg> {
    let v: Vec<NamedArg> = named_args
        .iter()
        .filter(|a| !name_beq(a.name(), binder_name))
        .cloned()
        .collect();
    List::from_vec(v)
}

/// `hasOptAutoParams type`: whether some parameter is an `optParam` or `autoParam`.
pub fn has_opt_auto_params(m: &mut MetaM<'_>, r#type: Expr) -> Result<bool> {
    let k = Closure::from_monadic_fn::<MetaFamily>(2, |m, args| {
        let xs = LArray::<Expr>::cast_ref(&args[0]).clone();
        (|| -> Result<Obj> {
            for x in xs.iter() {
                let x_type = lean_calls::lean::meta::basic::infer_type(m, x.clone())?;
                if lean_calls::lean::expr::is_opt_param(&x_type)
                    || lean_calls::lean::expr::is_auto_param(&x_type)
                {
                    return Ok(Obj::boxed(1));
                }
            }
            Ok(Obj::boxed(0))
        })()
        .map_err(|e| e.into_obj())
    });
    let r = lean_calls::lean::elab::app::forall_telescope_reducing_at_has_opt_auto_params(
        m,
        r#type,
        k.into_obj(),
        false,
        false,
    )?;
    Ok(r.unbox() == Some(1))
}
