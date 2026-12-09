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

static PROPAGATE_EXPECTED_TYPE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "app", "propagateExpectedType"]));
static TERM_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static TERM_SYNTHETIC_HOLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "syntheticHole"]));
static TERM_BY_TACTIC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "byTactic"]));

/// `m!"{n}"` for a natural number.
fn nat_msg(n: &Nat) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::text(LString::new(&n.to_string())))
}

/// `findNamedArgDependsOn? fType namedArgs`: a named argument whose parameter's type depends on
/// the next parameter.
pub fn find_named_arg_depends_on_q(
    m: &mut MetaM<'_>,
    f_type: Expr,
    named_args: List<NamedArg>,
) -> Result<LOption<NamedArg>> {
    if lean_calls::lean::expr::is_arrow(&f_type) {
        return Ok(LOption::none());
    }
    let k = Closure::from_monadic_fn::<MetaFamily>(2, move |m, args| {
        let xs = LArray::<Expr>::cast_ref(&args[0]).clone();
        let named_args = named_args.clone();
        (|| -> Result<Obj> {
            let curr = xs
                .get(0)
                .cloned()
                .expect("findNamedArgDependsOn?: no parameter");
            let curr_id = fvar_id_of(&curr);
            let mut named: Vec<NamedArg> = named_args.iter().cloned().collect();
            for x in xs.iter().skip(1) {
                let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(m, fvar_id_of(x))?;
                let user_name = lean_calls::lean::local_context::user_name(&decl);
                if let Some(arg) = named
                    .iter()
                    .find(|a| name_beq(a.name(), &user_name))
                    .cloned()
                {
                    let ty = lean_calls::lean::expr::cleanup_annotations(
                        lean_calls::lean::local_context::r_type(&decl),
                    );
                    if lean_calls::lean::elab::app::expr_depends_on_at_find_named_arg_depends_on(
                        m,
                        ty,
                        curr_id.clone(),
                    )? {
                        return Ok(LOption::some(arg).into_obj());
                    }
                    named.retain(|a| !name_beq(a.name(), &user_name));
                }
            }
            Ok(LOption::<NamedArg>::none().into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let r = lean_calls::lean::elab::app::forall_telescope_reducing_at_has_opt_auto_params(
        m,
        f_type,
        k.into_obj(),
        false,
        false,
    )?;
    Ok(LOption::from_obj(r))
}

fn fvar_id_of(e: &Expr) -> lean_types::lean::expr::FVarId {
    match e.view() {
        lean_types::lean::expr::ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("fvarId!: not a free variable"),
    }
}

/// `getResultingTypeCore? explicit ellipsis numImplicitParams paramIdx numArgs namedArgs fType`:
/// the application's type, simulating `ElabAppArgs.main` without elaborating, when it is known.
#[allow(clippy::too_many_arguments)]
pub fn get_resulting_type_core_q(
    m: &mut TermM<'_>,
    explicit: bool,
    ellipsis: bool,
    num_implicit_params: &Nat,
    param_idx: Nat,
    num_args: Nat,
    named_args: List<NamedArg>,
    f_type: Expr,
) -> Result<LOption<Expr>> {
    let len = Nat::from_u64(named_args.iter().count() as u64);
    let (na, l) = (num_args.clone(), len);
    slean_core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(text("numArgs: "), nat_msg(&na)),
                text(", namedArgs.length: "),
            ),
            nat_msg(&l),
        )
    })?;
    let ft = f_type.clone();
    slean_core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
        MessageData::compose(text("fType: "), lean_calls::lean::message::of_expr(ft))
    })?;
    get_resulting_type_core_q_main_prime(
        m,
        explicit,
        ellipsis,
        num_implicit_params,
        param_idx,
        num_args,
        named_args,
        f_type,
    )
}

/// `getResultingTypeCore?.main'`.
#[allow(clippy::too_many_arguments)]
pub fn get_resulting_type_core_q_main_prime(
    m: &mut TermM<'_>,
    explicit: bool,
    ellipsis: bool,
    num_implicit_params: &Nat,
    param_idx: Nat,
    num_args: Nat,
    named_args: List<NamedArg>,
    f_type: Expr,
) -> Result<LOption<Expr>> {
    use lean_calls::lean::expr::{has_loose_b_vars, is_auto_param, is_opt_param};
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let (mut param_idx, mut num_args, mut named_args, mut f_type) =
        (param_idx, num_args, named_args, f_type);
    let one = Nat::from_u64(1);
    loop {
        let f_type1 =
            if matches!(f_type.view(), ExprView::ForallE { .. }) || has_loose_b_vars(&f_type) {
                f_type.clone()
            } else {
                lean_calls::lean::meta::basic::whnf_forall(m.inner_mut(), f_type.clone())?
            };
        let trace_postponed = |m: &mut TermM<'_>, s: &'static str, e: Option<Expr>| -> Result<()> {
            slean_core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || match e {
                Some(e) => MessageData::compose(text(s), lean_calls::lean::message::of_expr(e)),
                None => text(s),
            })
        };
        let ExprView::ForallE {
            binder_name,
            binder_type: param_type,
            body: f_type_body,
            binder_info: bi,
        } = f_type1.view()
        else {
            if num_args > Nat::from_u64(0) || !named_args.is_nil() {
                trace_postponed(
                    m,
                    "propogation postponed, currently more arguments than parameters",
                    None,
                )?;
                return Ok(LOption::none());
            }
            return get_resulting_type_core_q_finalize_prime(m.inner_mut(), f_type);
        };
        let (binder_name, param_type, f_type_body) =
            (binder_name.clone(), param_type.clone(), f_type_body.clone());
        if find_named_arg_q(&named_args, &binder_name).get().is_some() {
            param_idx = param_idx.add(&one);
            named_args = erase_named_arg(named_args, &binder_name);
            f_type = f_type_body;
            continue;
        }
        let is_explicit_bi = bi == BinderInfo::Default;
        if !explicit
            && bi == BinderInfo::StrictImplicit
            && num_args == Nat::from_u64(0)
            && named_args.is_nil()
        {
            return get_resulting_type_core_q_finalize_prime(m.inner_mut(), f_type);
        }
        let implicit_step = !explicit && !is_explicit_bi || param_idx < *num_implicit_params;
        if implicit_step {
            param_idx = param_idx.add(&one);
            f_type = f_type_body;
            continue;
        }
        if num_args > Nat::from_u64(0) {
            param_idx = param_idx.add(&one);
            num_args = num_args.sub(&one);
            f_type = f_type_body;
            continue;
        }
        if ellipsis || !explicit && (is_auto_param(&param_type) || is_opt_param(&param_type)) {
            param_idx = param_idx.add(&one);
            f_type = f_type_body;
            continue;
        }
        if has_loose_b_vars(&f_type1) {
            trace_postponed(
                m,
                "propogation postponed, resulting type depends on arguments that have not yet been elaborated: ",
                Some(f_type1.clone()),
            )?;
            return Ok(LOption::none());
        }
        if !named_args.is_nil() {
            if find_named_arg_depends_on_q(m.inner_mut(), f_type1.clone(), named_args.clone())?
                .get()
                .is_some()
            {
                param_idx = param_idx.add(&one);
                f_type = f_type_body;
                continue;
            }
            trace_postponed(
                m,
                "propogation postponed, there are still named arguments, and need to use eta arguments",
                None,
            )?;
            return Ok(LOption::none());
        }
        if !explicit && has_opt_auto_params(m.inner_mut(), f_type1.clone())? {
            trace_postponed(
                m,
                "propagation postponed, resulting type has opt-params or auto-params: ",
                Some(f_type1.clone()),
            )?;
            return Ok(LOption::none());
        }
        return get_resulting_type_core_q_finalize_prime(m.inner_mut(), f_type);
    }
}

/// `getResultingTypeCore?.finalize' fType`: the type, unless it depends on arguments not yet
/// elaborated.
pub fn get_resulting_type_core_q_finalize_prime(
    m: &mut MetaM<'_>,
    f_type: Expr,
) -> Result<LOption<Expr>> {
    if lean_calls::lean::expr::has_loose_b_vars(&f_type) {
        let ft = f_type.clone();
        slean_core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
            MessageData::compose(
                text(
                    "propagation postponed, resulting type depends on arguments that have not yet been elaborated: ",
                ),
                lean_calls::lean::message::of_expr(ft),
            )
        })?;
        return Ok(LOption::none());
    }
    Ok(LOption::some(f_type))
}

/// `shouldPropagateExpectedTypeFor nextArg`: an argument still to elaborate that is not a hole or a
/// tactic block.
pub fn should_propagate_expected_type_for(next_arg: lean_types::lean::elab::arg::Arg) -> bool {
    use lean_types::lean::elab::arg::ArgView;
    match next_arg.view() {
        ArgView::Expr { .. } => false,
        ArgView::Stx { val } => {
            let k = lean_calls::init::prelude::get_kind(val.clone());
            !name_beq(&k, TERM_HOLE.get())
                && !name_beq(&k, TERM_SYNTHETIC_HOLE.get())
                && !name_beq(&k, TERM_BY_TACTIC.get())
        }
        _ => unreachable!("Arg has two constructors"),
    }
}
