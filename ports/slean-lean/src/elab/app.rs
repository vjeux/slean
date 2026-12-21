//! Port of Lean v4.37.0's `src/Lean/Elab/App.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the application elaborator's helpers in `TermElabM`/`MetaM` (named arguments, argument type
//! checks, projections, instance arguments). `ElabAppArgs` and `ElabElim` (their own monads), the
//! hint-building errors and the `app`/`ident`/... elaborators stay compiled for now.

use crate::elab::options::name_of;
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
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static PROJ_NON_PROP_FROM_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "projNonPropFromProp"]));

/// `hasElabWithoutExpectedType env declName`: the declaration has `elab_without_expected_type`.
#[lean_obj::lean_export("Lean.Elab.Term.hasElabWithoutExpectedType", boxed)]
pub fn has_elab_without_expected_type(env: LeanEnvironment, decl_name: Name) -> bool {
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::app::ELAB_WITHOUT_EXPECTED_TYPE_ATTR.get(),
        env,
        decl_name,
    )
}

/// `ensureArgType f arg expectedType`: `arg` coerced to `expectedType`; a failure becomes `sorry`
/// when errors may.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ensureArgType", boxed)]
pub fn ensure_arg_type(m: &mut TermM<'_>, f: Expr, arg: Expr, expected_type: Expr) -> Result<Expr> {
    let r = crate::elab::term::term_elab_m::ensure_has_type(
        m,
        LOption::some(expected_type.clone()),
        arg,
        LOption::none(),
        LOption::some(f),
    );
    match r {
        Ok(e) => Ok(e),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            if matches!(ex.view(), ExceptionView::Error { .. }) && m.ctx().err_to_sorry() {
                crate::elab::term::term_elab_m::exception_to_sorry(
                    m,
                    ex,
                    LOption::some(expected_type),
                )
            } else {
                Err(ex)
            }
        }
    }
}

/// `mkProjAndCheck structName idx e`: the projection, refused when it would project a
/// non-proposition out of a proof.
/// `Lean.Elab.Term.mkProjUsingRec` (Lean v4.38 `Lean/Elab/App.lean`): builds a projection from a
/// propositional structure that does not support kernel `.proj` (`hasProjections == false`) via
/// its recursor `Struct.rec`.
fn mk_proj_using_rec(
    m: &mut MetaM<'_>,
    e_type: Expr,
    idx: usize,
    e: &Expr,
) -> Result<Option<Expr>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::declaration::{
        ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let e_type = m.instantiate_mvars(e_type);
    let e_type = m.whnf(e_type)?;
    let fn_ = crate::data::vocab::expr::get_app_fn_prime(&e_type);
    let Some((struct_val, struct_lvls, ctor_val)) =
        crate::meta::imports::match_const_structure(m, &fn_)?
    else {
        return Ok(None);
    };
    if struct_val.has_projections() {
        return Ok(None);
    }
    let struct_name = struct_val.to_constant_val().name().clone();
    let rec_name = crate::data::vocab::declaration::mk_rec_name(struct_name);
    let num_params = struct_val.num_params().to_small().unwrap_or(usize::MAX);
    let ctor_name = ctor_val.to_constant_val().name().clone();

    fn mk_type(
        m: &mut MetaM<'_>,
        e_type: &Expr,
        prevs: &[Expr],
        struct_lvls: &lean_types::List<lean_types::lean::level::Level>,
        num_params: usize,
        ctor_name: &Name,
        idx: usize,
        e: &Expr,
    ) -> Result<Option<Expr>> {
        use crate::meta::basic::MetaOps as _;
        use lean_types::lean::expr::ExprView;
        let struct_args = crate::data::vocab::expr::get_app_args(e_type.clone());
        if struct_args.len() < num_params {
            return Ok(None);
        }
        let param_args = LArray::from_vec(struct_args.iter().take(num_params).cloned().collect());
        let ctor_const = Expr::r#const(ctor_name.clone(), struct_lvls.clone());
        let mut ctor_type =
            crate::meta::infer_type::exports::infer_app_type(m, ctor_const, &param_args)?;
        for prev in prevs.iter().take(idx) {
            ctor_type = m.whnf(ctor_type)?;
            match ctor_type.view() {
                ExprView::ForallE { body, .. } => {
                    ctor_type = if crate::data::vocab::expr::has_loose_bvars(body) {
                        slean_leanobj::instantiate::instantiate1(body, prev)
                    } else {
                        body.clone()
                    };
                }
                _ => return Ok(None),
            }
        }
        ctor_type = m.whnf(ctor_type)?;
        match ctor_type.view() {
            ExprView::ForallE { binder_type, .. } => {
                let d = crate::data::vocab::expr2::consume_type_annotations(binder_type.clone());
                let ka = crate::meta::kabstract::exports::kabstract(
                    m,
                    d,
                    e.clone(),
                    lean_types::init::meta_types::Occurrences::all(),
                )?;
                Ok(Some(ka))
            }
            _ => Ok(None),
        }
    }

    fn mk_proj(
        m: &mut MetaM<'_>,
        e_type: &Expr,
        struct_lvls: &lean_types::List<lean_types::lean::level::Level>,
        num_params: usize,
        ctor_name: &Name,
        rec_name: &Name,
        idx: usize,
        ty: Expr,
        e: &Expr,
    ) -> Result<Option<Expr>> {
        let motive = Expr::lam(
            name_of(&["e"]),
            e_type.clone(),
            ty,
            lean_types::lean::expr::BinderInfo::Default,
        );
        let params: Vec<Expr> = crate::data::vocab::expr::get_app_args(e_type.clone())
            .iter()
            .cloned()
            .collect();
        let cinfo = crate::core::rt::monad_env::get_const_info(m, ctor_name.clone())?;
        let ctor_ty = crate::env::environment::instantiate_type_level_params(&cinfo, struct_lvls);
        let params_cl = params.clone();
        let minor =
            crate::meta::basic::MetaOps::forall_telescope(m, ctor_ty, false, |m, xs, _| {
                if num_params + idx >= xs.len() {
                    return Ok(None);
                }
                let tail = LArray::from_vec(xs[num_params..].to_vec());
                let lam = crate::meta::binding::exports::mk_lambda_fvars(
                    m,
                    &tail,
                    xs[num_params + idx].clone(),
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Default,
                )?;
                let replaced = crate::meta::basic_misc::replace_fvars_m(
                    m,
                    lam,
                    &LArray::from_vec(xs[..num_params].to_vec()),
                    &LArray::from_vec(params_cl.iter().take(num_params).cloned().collect()),
                )?;
                Ok(Some(replaced))
            })?;
        let Some(minor) = minor else {
            return Ok(None);
        };
        let mut all_args = params;
        all_args.push(motive);
        all_args.push(minor);
        all_args.push(e.clone());
        Ok(Some(crate::data::vocab::expr::mk_app_n(
            Expr::r#const(rec_name.clone(), struct_lvls.clone()),
            &LArray::from_vec(all_args),
        )))
    }

    #[allow(clippy::too_many_arguments)]
    fn go(
        m: &mut MetaM<'_>,
        e_type: &Expr,
        prevs: Vec<Expr>,
        struct_lvls: &lean_types::List<lean_types::lean::level::Level>,
        num_params: usize,
        ctor_name: &Name,
        rec_name: &Name,
        i: usize,
        idx: usize,
        e: &Expr,
    ) -> Result<Option<Expr>> {
        let Some(ty) = mk_type(m, e_type, &prevs, struct_lvls, num_params, ctor_name, i, e)? else {
            return Ok(None);
        };
        if i < idx {
            let Some(prev) = mk_proj(
                m,
                e_type,
                struct_lvls,
                num_params,
                ctor_name,
                rec_name,
                i,
                ty,
                e,
            )?
            else {
                return Ok(None);
            };
            let prev_ty = crate::meta::infer_type::exports::infer_type_imp(m, prev.clone())?;
            crate::meta::basic::MetaOps::with_let_decl(
                m,
                name_of(&["p"]),
                prev_ty,
                prev,
                false,
                0,
                |m, p| {
                    let mut next = prevs;
                    next.push(p);
                    go(
                        m,
                        e_type,
                        next,
                        struct_lvls,
                        num_params,
                        ctor_name,
                        rec_name,
                        i + 1,
                        idx,
                        e,
                    )
                },
            )
        } else {
            let Some(proj) = mk_proj(
                m,
                e_type,
                struct_lvls,
                num_params,
                ctor_name,
                rec_name,
                i,
                ty.clone(),
                e,
            )?
            else {
                return Ok(None);
            };
            let r_type = slean_leanobj::instantiate::instantiate1(&ty, e);
            if !crate::meta::infer_type::exports::is_prop(m, r_type.clone())? {
                let msg = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    text(
                                        "Invalid projection: Cannot project a value of non-propositional type",
                                    ),
                                    crate::data::vocab::message_format::indent_expr_port(r_type),
                                ),
                                text("\nfrom the expression"),
                            ),
                            crate::data::vocab::message_format::indent_expr_port(e.clone()),
                        ),
                        text("\nwhich has propositional type"),
                    ),
                    crate::data::vocab::message_format::indent_expr_port(e_type.clone()),
                );
                return crate::elab::app::throw_named_error_meta_spec(
                    m,
                    ::lean_obj::retype(PROJ_NON_PROP_FROM_PROP.get().clone()),
                    ::lean_obj::retype(msg),
                )
                .map(|_| unreachable!("throwNamedError returns no value"));
            }
            let res = crate::meta::binding::exports::mk_let_fvars(
                m,
                &LArray::from_vec(prevs),
                proj,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Default,
            )?;
            Ok(Some(res))
        }
    }

    go(
        m,
        &e_type,
        Vec::new(),
        &struct_lvls,
        num_params,
        &ctor_name,
        &rec_name,
        0,
        idx,
        e,
    )
}

#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.mkProjAndCheck", boxed)]
pub fn mk_proj_and_check(m: &mut MetaM<'_>, struct_name: Name, idx: Nat, e: Expr) -> Result<Expr> {
    let e_type = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    if crate::meta::infer_type::exports::is_prop(m, e_type.clone())? {
        if let Some(idx_u) = idx.to_small()
            && let Some(fake_proj) = mk_proj_using_rec(m, e_type.clone(), idx_u, &e)?
        {
            return Ok(fake_proj);
        }
        let r = crate::data::vocab::expr::mk_proj(struct_name, idx, e.clone());
        let r_type = crate::meta::infer_type::exports::infer_type_imp(m, r.clone())?;
        if !crate::meta::infer_type::exports::is_prop(m, r_type.clone())? {
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                text(
                                    "Invalid projection: Cannot project a value of non-propositional type",
                                ),
                                crate::data::vocab::message_format::indent_expr_port(r_type),
                            ),
                            text("\nfrom the expression"),
                        ),
                        crate::data::vocab::message_format::indent_expr_port(e),
                    ),
                    text("\nwhich has propositional type"),
                ),
                crate::data::vocab::message_format::indent_expr_port(e_type),
            );
            return crate::elab::app::throw_named_error_meta_spec(
                m,
                ::lean_obj::retype(PROJ_NON_PROP_FROM_PROP.get().clone()),
                ::lean_obj::retype(msg),
            )
            .map(|_| unreachable!("throwNamedError returns no value"));
        }
        return Ok(r);
    }
    Ok(crate::data::vocab::expr::mk_proj(struct_name, idx, e))
}

/// `synthesizeAppInstMVars instMVars app`: the instance arguments synthesized now, or registered
/// as synthetic metavariables to synthesize later.
#[lean_obj::lean_export("Lean.Elab.Term.synthesizeAppInstMVars", boxed)]
pub fn synthesize_app_inst_mvars(
    m: &mut TermM<'_>,
    inst_mvars: &LArray<MVarId>,
    app: Expr,
) -> Result<()> {
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    for mvar_id in inst_mvars.iter() {
        if !crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
            m,
            mvar_id.clone(),
            LOption::none(),
            &LOption::none(),
        )? {
            crate::elab::term::term_elab_m::register_synthetic_mvar_with_curr_ref(
                m,
                mvar_id.clone(),
                SyntheticMVarKind::type_class(LOption::none()),
            )?;
            let r = m.inner().inner().ctx().r#ref().clone();
            crate::elab::term::term_elab_m::register_mvar_error_implicit_arg_info(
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
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.findNamedArg?", boxed)]
pub fn find_named_arg_q(named_args: &List<NamedArg>, binder_name: &Name) -> LOption<NamedArg> {
    match named_args.iter().find(|a| name_beq(a.name(), binder_name)) {
        Some(a) => LOption::some(a.clone()),
        None => LOption::none(),
    }
}

/// `eraseNamedArg namedArgs binderName`.
#[lean_obj::lean_export("Lean.Elab.Term.eraseNamedArg", boxed)]
pub fn erase_named_arg(named_args: List<NamedArg>, binder_name: &Name) -> List<NamedArg> {
    let v: Vec<NamedArg> = named_args
        .iter()
        .filter(|a| !name_beq(a.name(), binder_name))
        .cloned()
        .collect();
    List::from_vec(v)
}

/// `hasOptAutoParams type`: whether some parameter is an `optParam` or `autoParam`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.hasOptAutoParams", boxed)]
pub fn has_opt_auto_params(m: &mut MetaM<'_>, r#type: Expr) -> Result<bool> {
    let k = Closure::from_monadic_fn::<MetaFamily>(2, |m, args| {
        let xs = LArray::<Expr>::cast_ref(&args[0]).clone();
        (|| -> Result<Obj> {
            for x in xs.iter() {
                let x_type = crate::meta::infer_type::exports::infer_type_imp(m, x.clone())?;
                if crate::data::vocab::expr2::is_opt_param(&x_type)
                    || crate::data::vocab::expr2::is_auto_param(&x_type)
                {
                    return Ok(Obj::boxed(1));
                }
            }
            Ok(Obj::boxed(0))
        })()
        .map_err(|e| e.into_obj())
    });
    let r = crate::elab::term::term_elab_m::meta_forall_telescope_reducing(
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
    crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
}

/// `findNamedArgDependsOn? fType namedArgs`: a named argument whose parameter's type depends on
/// the next parameter.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.findNamedArgDependsOn?",
    boxed
)]
pub fn find_named_arg_depends_on_q(
    m: &mut MetaM<'_>,
    f_type: Expr,
    named_args: List<NamedArg>,
) -> Result<LOption<NamedArg>> {
    if crate::data::vocab::expr::is_arrow(&f_type) {
        return Ok(LOption::none());
    }
    let k = Closure::from_monadic_fn_local::<MetaFamily>(2, move |m, args| {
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
                let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id_of(x))?;
                let user_name = crate::data::vocab::local_context::user_name(&decl);
                if let Some(arg) = named
                    .iter()
                    .find(|a| name_beq(a.name(), &user_name))
                    .cloned()
                {
                    let ty = crate::data::vocab::expr2::cleanup_annotations(
                        crate::data::vocab::local_context::ty(&decl),
                    );
                    if crate::meta::expr_def_eq::expr_depends_on(m, &ty, &curr_id)? {
                        return Ok(LOption::some(arg).into_obj());
                    }
                    named.retain(|a| !name_beq(a.name(), &user_name));
                }
            }
            Ok(LOption::<NamedArg>::none().into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let r = crate::elab::term::term_elab_m::meta_forall_telescope_reducing(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getResultingTypeCore?",
    boxed
)]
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
    crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(text("numArgs: "), nat_msg(&na)),
                text(", namedArgs.length: "),
            ),
            nat_msg(&l),
        )
    })?;
    let ft = f_type.clone();
    crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
        MessageData::compose(
            text("fType: "),
            crate::data::vocab::message_format::of_expr_port(ft),
        )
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getResultingTypeCore?.main'",
    boxed
)]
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
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let (mut param_idx, mut num_args, mut named_args, mut f_type) =
        (param_idx, num_args, named_args, f_type);
    let one = Nat::from_u64(1);
    loop {
        let f_type1 = if matches!(f_type.view(), ExprView::ForallE { .. })
            || crate::data::vocab::expr::has_loose_bvars(&f_type)
        {
            f_type.clone()
        } else {
            crate::meta::meta_basic::exports::whnf_forall(m.inner_mut(), f_type.clone())?
        };
        let trace_postponed = |m: &mut TermM<'_>, s: &'static str, e: Option<Expr>| -> Result<()> {
            crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || match e {
                Some(e) => MessageData::compose(
                    text(s),
                    crate::data::vocab::message_format::of_expr_port(e),
                ),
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
        if ellipsis
            || !explicit
                && (crate::data::vocab::expr2::is_auto_param(&param_type)
                    || crate::data::vocab::expr2::is_opt_param(&param_type))
        {
            param_idx = param_idx.add(&one);
            f_type = f_type_body;
            continue;
        }
        if crate::data::vocab::expr::has_loose_bvars(&f_type1) {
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getResultingTypeCore?.finalize'",
    boxed
)]
pub fn get_resulting_type_core_q_finalize_prime(
    m: &mut MetaM<'_>,
    f_type: Expr,
) -> Result<LOption<Expr>> {
    if crate::data::vocab::expr::has_loose_bvars(&f_type) {
        let ft = f_type.clone();
        crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
            MessageData::compose(
                text(
                    "propagation postponed, resulting type depends on arguments that have not yet been elaborated: ",
                ),
                crate::data::vocab::message_format::of_expr_port(ft),
            )
        })?;
        return Ok(LOption::none());
    }
    Ok(LOption::some(f_type))
}

/// `shouldPropagateExpectedTypeFor nextArg`: an argument still to elaborate that is not a hole or a
/// tactic block.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.shouldPropagateExpectedTypeFor",
    boxed
)]
pub fn should_propagate_expected_type_for(next_arg: lean_types::lean::elab::arg::Arg) -> bool {
    use lean_types::lean::elab::arg::ArgView;
    match next_arg.view() {
        ArgView::Expr { .. } => false,
        ArgView::Stx { val } => {
            let k = slean_init::core_data::init::prelude::syntax_get_kind(val.clone());
            !name_beq(&k, TERM_HOLE.get())
                && !name_beq(&k, TERM_SYNTHETIC_HOLE.get())
                && !name_beq(&k, TERM_BY_TACTIC.get())
        }
        _ => unreachable!("Arg has two constructors"),
    }
}

// ---------------------------------------------------------------------------------------------
// `ElabAppArgs`: the default application elaborator, in `ElabAppArgs.M := ReaderT Context
// (StateRefT State TermElabM)`.

use lean_types::lean::elab::app::{ElabAppArgsContextApi, ElabAppArgsState, ElabAppArgsStateApi};
use lean_types::lean::elab::arg::{Arg, ArgView};
use lean_types::monad::ElabAppArgsM;

static ELAB_APP_ARGS: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "app", "args"]));

fn st<R>(m: &ElabAppArgsM<'_>, f: impl FnOnce(&ElabAppArgsState) -> R) -> R {
    m.with_state(f)
}

fn modify(m: &mut ElabAppArgsM<'_>, f: impl FnOnce(ElabAppArgsState) -> ElabAppArgsState) {
    m.state().update(f)
}

/// `State.getFType s`: `fType` with its loose bound variables instantiated with `fArgs`.
fn state_get_f_type(s: &ElabAppArgsState) -> Expr {
    crate::meta::infer_type::exports::instantiate_beta_rev_range(
        s.f_type().clone(),
        &Nat::from_u64(0),
        &Nat::from_u64(s.f_args().len() as u64),
        s.f_args(),
    )
}

/// `fTypeIsForall`: whether `fType` is a function type, after `whnf` if needed (updating `fType`);
/// the domain has no loose bound variables afterwards.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.fTypeIsForall", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn f_type_is_forall(m: &mut ElabAppArgsM<'_>) -> Result<bool> {
    use lean_types::lean::expr::{ExprApi, ExprView};
    // Only fields are cloned (not the state object), so the updates below stay in place.
    let (f_type, f_args) = st(m, |s| (s.f_type().clone(), s.f_args().clone()));
    let n = Nat::from_u64(f_args.len() as u64);
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = f_type.view()
    {
        if crate::data::vocab::expr::has_loose_bvars(binder_type) {
            let d = crate::meta::infer_type::exports::instantiate_beta_rev_range(
                binder_type.clone(),
                &Nat::from_u64(0),
                &n,
                &f_args,
            );
            let f_type = Expr::forall_e(binder_name.clone(), d, body.clone(), binder_info);
            modify(m, move |s| s.with_f_type(f_type));
        }
        return Ok(true);
    }
    let t = crate::meta::infer_type::exports::instantiate_beta_rev_range(
        f_type,
        &Nat::from_u64(0),
        &n,
        &f_args,
    );
    drop(f_args);
    let f_type = crate::meta::meta_basic::exports::whnf_forall(m.inner_mut().inner_mut(), t)?;
    let is_forall = matches!(f_type.view(), ExprView::ForallE { .. });
    modify(m, move |s| s.with_f_type(f_type));
    Ok(is_forall)
}

/// `getParamName`: the current parameter's name (after `fTypeIsForall`).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getParamName", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_param_name(m: &mut ElabAppArgsM<'_>) -> Result<Name> {
    Ok(crate::data::vocab::expr::binding_name_bang(&st(m, |s| {
        s.f_type().clone()
    })))
}

/// `getParamType`: the current parameter's type (after `fTypeIsForall`).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getParamType", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_param_type(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    Ok(crate::data::vocab::expr::binding_domain_bang(&st(m, |s| {
        s.f_type().clone()
    })))
}

/// `getParamInfo`: the current parameter's binder annotation (after `fTypeIsForall`).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getParamInfo", boxed, red_arg(x1 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn get_param_info(m: &mut ElabAppArgsM<'_>) -> Result<u8> {
    Ok(crate::data::vocab::expr::binding_info_bang(&st(m, |s| s.f_type().clone())) as u8)
}

/// `getArgExpectedType`: the current parameter's type without type annotations.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getArgExpectedType", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_arg_expected_type(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    let t = get_param_type(m)?;
    Ok(crate::data::vocab::expr2::consume_type_annotations(t))
}

/// `getFType`: `fType` with loose bound variables instantiated (cached).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getFType", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_f_type(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    modify(m, |s| {
        let t = state_get_f_type(&s);
        s.with_f_type(t)
    });
    Ok(st(m, |s| s.f_type().clone()))
}

/// `getFType'`: `fType` with loose bound variables and metavariables instantiated (cached).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getFType'", boxed)]
pub fn get_f_type_prime(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    let t = get_f_type(m)?;
    let t = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
        m.inner_mut(),
        t,
    )?);
    modify(m, move |s| s.with_f_type(t));
    Ok(st(m, |s| s.f_type().clone()))
}

/// `hasArgsToProcess`: positional or named arguments remain.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.hasArgsToProcess", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn has_args_to_process(m: &mut ElabAppArgsM<'_>) -> Result<bool> {
    Ok(st(m, |s| !s.args().is_nil() || !s.named_args().is_nil()))
}

/// `nextArgHole?`: the next positional argument when it is `_`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.nextArgHole?", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn next_arg_hole_q(
    m: &mut ElabAppArgsM<'_>,
) -> Result<LOption<lean_types::init::prelude::Syntax>> {
    use lean_types::init::prelude::SyntaxView;
    Ok(st(m, |s| match s.args().iter().next().map(|a| a.view()) {
        Some(ArgView::Stx { val }) => match val.view() {
            SyntaxView::Node { kind, .. } if name_beq(kind, TERM_HOLE.get()) => {
                LOption::some(val.clone())
            }
            _ => LOption::none(),
        },
        _ => LOption::none(),
    }))
}

/// `eraseNamedArg binderName` (in `M`).
#[lean_obj::lean_export("Lean.Elab.Term.ElabAppArgs.eraseNamedArg", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_app_args_erase_named_arg(m: &mut ElabAppArgsM<'_>, binder_name: &Name) -> Result<()> {
    let n = binder_name.clone();
    modify(m, move |s| {
        let named = erase_named_arg(s.named_args().clone(), &n);
        s.with_named_args(named)
    });
    Ok(())
}

/// `pushFoundNamedArg name`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.pushFoundNamedArg", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn push_found_named_arg(m: &mut ElabAppArgsM<'_>, name: Name) -> Result<()> {
    modify(m, move |s| {
        let a = s.found_named_args().clone().push(name);
        s.with_found_named_args(a)
    });
    Ok(())
}

/// `getFoundNamedArgs`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getFoundNamedArgs", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_found_named_args(m: &mut ElabAppArgsM<'_>) -> Result<LArray<Name>> {
    Ok(st(m, |s| s.found_named_args().clone()))
}

/// `findNamedArgDependsOnCurrent?`: a named argument that depends on the next parameter.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.findNamedArgDependsOnCurrent?", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn find_named_arg_depends_on_current_q(m: &mut ElabAppArgsM<'_>) -> Result<LOption<NamedArg>> {
    if st(m, |s| s.named_args().is_nil()) {
        return Ok(LOption::none());
    }
    if crate::data::vocab::expr::is_arrow(&st(m, |s| s.f_type().clone())) {
        return Ok(LOption::none());
    }
    let f_type = get_f_type(m)?;
    let named = st(m, |s| s.named_args().clone());
    find_named_arg_depends_on_q(m.inner_mut().inner_mut(), f_type, named)
}

/// `trySynthesizeAppInstMVars`: the instance arguments whose types are known synthesized; the
/// others stay pending.
#[lean_obj::lean_export("Lean.Elab.Term.ElabAppArgs.trySynthesizeAppInstMVars", boxed)]
pub fn try_synthesize_app_inst_mvars(m: &mut ElabAppArgsM<'_>) -> Result<()> {
    use lean_types::lean::expr::{ExprApi, ExprView};
    let inst_mvars = st(m, |s| s.inst_m_vars().clone());
    let mut keep = Vec::new();
    for mvar_id in inst_mvars.iter() {
        let t = crate::meta::infer_type::exports::infer_type_imp(
            m.inner_mut().inner_mut(),
            Expr::mvar(mvar_id.clone()),
        )?;
        let t = crate::elab::term::term_elab_m::instantiate_mvars_spec(m.inner_mut(), t)?;
        if !matches!(t.view(), ExprView::Mvar { .. }) {
            match crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
                m.inner_mut(),
                mvar_id.clone(),
                LOption::none(),
                &LOption::none(),
            ) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(e)
                    if crate::env::exception::is_interrupt(&e)
                        || crate::env::core_m::is_runtime(e.clone()) =>
                {
                    return Err(e);
                }
                Err(_) => {}
            }
        }
        keep.push(mvar_id.clone());
    }
    let inst_mvars = LArray::from_vec(keep);
    modify(m, move |s| s.with_inst_m_vars(inst_mvars));
    Ok(())
}

/// `synthesizeAppInstMVars` (in `M`): the instance arguments synthesized or registered.
#[lean_obj::lean_export("Lean.Elab.Term.ElabAppArgs.synthesizeAppInstMVars", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_app_args_synthesize_app_inst_mvars(m: &mut ElabAppArgsM<'_>) -> Result<()> {
    let (inst_mvars, f) = st(m, |s| (s.inst_m_vars().clone(), s.f().clone()));
    synthesize_app_inst_mvars(m.inner_mut(), &inst_mvars, f)?;
    modify(m, |s| s.with_inst_m_vars(LArray::new()));
    Ok(())
}

/// `addInstMVar mvarId`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.addInstMVar", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn add_inst_mvar(m: &mut ElabAppArgsM<'_>, mvar_id: MVarId) -> Result<()> {
    modify(m, move |s| {
        let a = s.inst_m_vars().clone().push(mvar_id);
        s.with_inst_m_vars(a)
    });
    Ok(())
}

/// `addNewArg argName arg`: `f := f arg`, with `fType` moved past the parameter.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.addNewArg", boxed)]
pub fn add_new_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name, arg: Expr) -> Result<()> {
    use lean_types::lean::expr::ExprView;
    let param_idx = st(m, |s| s.f_args().len() as u64);
    let (n2, a2) = (arg_name.clone(), arg.clone());
    crate::core::rt::trace::trace(m, ELAB_APP_ARGS.get(), move || {
        let name_part = if slean_init::core_data::init::prelude::name_has_macro_scopes(&n2) {
            text("")
        } else {
            MessageData::compose(
                MessageData::compose(text(" ("), crate::data::vocab::message::message_of_name(n2)),
                text(")"),
            )
        };
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(text("arg "), nat_msg(&Nat::from_u64(param_idx + 1))),
                    name_part,
                ),
                text(": "),
            ),
            crate::data::vocab::message_format::of_expr_port(a2),
        )
    })?;
    let a3 = arg.clone();
    modify(m, move |s| {
        let f = crate::data::vocab::expr::mk_app(s.f().clone(), a3.clone());
        let f_args = s.f_args().clone().push(a3);
        let f_type = crate::data::vocab::expr::binding_body_bang(s.f_type());
        s.with_f(f).with_f_args(f_args).with_f_type(f_type)
    });
    if let ExprView::Mvar { mvar_id } = arg.view() {
        crate::elab::term::term_elab_m::register_mvar_arg_name(
            m.inner_mut(),
            mvar_id.clone(),
            arg_name,
        )?;
    }
    Ok(())
}

/// `elabAndAddNewArg argName arg`: the argument elaborated (when still syntax) and coerced to the
/// parameter's type, then added.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.elabAndAddNewArg",
    boxed
)]
pub fn elab_and_add_new_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name, arg: Arg) -> Result<()> {
    let f = st(m, |s| s.f().clone());
    let expected_type = get_arg_expected_type(m)?;
    let arg = match arg.view() {
        ArgView::Expr { val } => ensure_arg_type(m.inner_mut(), f, val.clone(), expected_type)?,
        ArgView::Stx { val: stx } => {
            let stx = stx.clone();
            let val = crate::elab::term::term_elab_m::elab_term(
                m.inner_mut(),
                stx.clone(),
                LOption::some(expected_type.clone()),
                true,
                true,
            )?;
            crate::elab::term::term_elab_m::with_ref(m.inner_mut(), &stx, |m| {
                ensure_arg_type(m, f, val, expected_type)
            })?
        }
        _ => unreachable!("Arg has two constructors"),
    };
    add_new_arg(m, arg_name, arg)
}

/// `isNextOutParamOfLocalInstanceAndResult.isResultType type i`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.isNextOutParamOfLocalInstanceAndResult.isResultType",
    boxed
)]
pub fn is_result_type(r#type: &Expr, i: Nat) -> bool {
    use lean_types::lean::expr::ExprView;
    let mut t = r#type.clone();
    let mut i = i;
    loop {
        match t.view() {
            ExprView::ForallE { body, .. } => {
                let b = body.clone();
                t = b;
                i = i.add(&Nat::from_u64(1));
            }
            ExprView::Bvar { de_bruijn_index } => return *de_bruijn_index == i,
            _ => return false,
        }
    }
}

/// `isNextOutParamOfLocalInstanceAndResult.hasLocalInstanceWithOutParams env type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.isNextOutParamOfLocalInstanceAndResult.hasLocalInstanceWithOutParams",
    boxed
)]
pub fn has_local_instance_with_out_params(env: LeanEnvironment, r#type: &Expr) -> bool {
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let mut t = r#type.clone();
    loop {
        let ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = t.view()
        else {
            return false;
        };
        if binder_info == BinderInfo::InstImplicit {
            if let ExprView::Const { decl_name, .. } =
                crate::data::vocab::expr::get_app_fn(binder_type).view()
            {
                if crate::env::class::has_out_params(env.clone(), decl_name) {
                    return true;
                }
            }
        }
        let b = body.clone();
        t = b;
    }
}

/// `isNextOutParamOfLocalInstanceAndResult.isOutParamOf x i args cType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.isNextOutParamOfLocalInstanceAndResult.isOutParamOf",
    boxed
)]
pub fn is_out_param_of(
    m: &mut MetaM<'_>,
    x: &Expr,
    i: Nat,
    args: &LArray<Expr>,
    c_type: Expr,
) -> Result<bool> {
    use lean_types::lean::expr::ExprView;
    let (mut i, mut c_type) = (i, c_type);
    loop {
        let Some(k) = i.to_u64().map(|k| k as usize).filter(|k| *k < args.len()) else {
            return Ok(false);
        };
        let w = crate::meta::whnf::exports::whnf_imp(m, c_type.clone())?;
        let ExprView::ForallE {
            binder_type, body, ..
        } = w.view()
        else {
            return Ok(false);
        };
        if expr_eq_app(&args.get(k).cloned().expect("in bounds"), x)
            && crate::data::vocab::expr2::is_out_param(binder_type)
        {
            return Ok(true);
        }
        let b = body.clone();
        c_type = b;
        i = i.add(&Nat::from_u64(1));
    }
}

fn expr_eq_app(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `isNextOutParamOfLocalInstanceAndResult.isOutParamOfLocalInstance x type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.isNextOutParamOfLocalInstanceAndResult.isOutParamOfLocalInstance",
    boxed
)]
pub fn is_out_param_of_local_instance(m: &mut MetaM<'_>, x: &Expr, r#type: Expr) -> Result<bool> {
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let mut t = r#type;
    loop {
        let ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = t.view()
        else {
            return Ok(false);
        };
        let (d, b) = (binder_type.clone(), body.clone());
        if binder_info == BinderInfo::InstImplicit {
            let c = crate::data::vocab::expr::get_app_fn(&d);
            if let ExprView::Const { decl_name, .. } = c.view() {
                let env = m.inner().with_state(|s| {
                    use lean_types::lean::core_m::StateApi as _;
                    s.env().clone()
                });
                if crate::env::class::has_out_params(env, decl_name) {
                    let c_type = crate::meta::infer_type::exports::infer_type_imp(m, c.clone())?;
                    let args = crate::data::vocab::expr::get_app_args(d.clone());
                    if is_out_param_of(m, x, Nat::from_u64(0), &args, c_type)? {
                        return Ok(true);
                    }
                }
            }
        }
        t = b;
    }
}

/// `isNextOutParamOfLocalInstanceAndResult`: the next argument is the result type and an output
/// parameter of a local instance (with `resultIsOutParamSupport`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.isNextOutParamOfLocalInstanceAndResult",
    boxed
)]
pub fn is_next_out_param_of_local_instance_and_result(m: &mut ElabAppArgsM<'_>) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    if !(m.ctx().result_is_out_param_support()
        && st(m, |s| s.result_type_out_param_q().get().is_none()))
    {
        return Ok(false);
    }
    let r#type = crate::data::vocab::expr::binding_body_bang(&st(m, |s| s.f_type().clone()));
    if !is_result_type(&r#type, Nat::from_u64(0)) {
        return Ok(false);
    }
    let env = m.inner().inner().inner().with_state(|s| s.env().clone());
    if has_local_instance_with_out_params(env, &r#type) {
        let id = {
            use crate::core::rt::trace::MetaStack as _;
            use crate::meta::basic::MetaOps as _;
            m.meta_m_mut().mk_fresh_fvar_id()
        };
        let x = crate::data::vocab::expr::mk_fvar(id);
        let t = slean_leanobj::instantiate::instantiate1(&r#type, &x);
        is_out_param_of_local_instance(m.inner_mut().inner_mut(), &x, t)
    } else {
        Ok(false)
    }
}

/// `addImplicitArg argName`: a fresh metavariable for the implicit argument, then the main loop.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.addImplicitArg",
    boxed
)]
pub fn add_implicit_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    use lean_types::lean::metavar_context::MetavarKind;
    let arg_type = get_arg_expected_type(m)?;
    let arg = if is_next_out_param_of_local_instance_and_result(m)? {
        let arg = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m.inner_mut().inner_mut(),
            LOption::some(arg_type),
            MetavarKind::Natural,
            Name::anonymous(),
        )?;
        let id = mvar_id_of(&arg);
        modify(m, move |s| {
            s.with_result_type_out_param_q(LOption::some(id))
                .with_propagate_expected(false)
        });
        crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), || {
            text("result type is an output parameter, propagation disabled")
        })?;
        arg
    } else {
        crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m.inner_mut().inner_mut(),
            LOption::some(arg_type),
            MetavarKind::Natural,
            Name::anonymous(),
        )?
    };
    let id = mvar_id_of(&arg);
    modify(m, move |s| {
        let a = s.to_set_error_ctx().clone().push(id);
        s.with_to_set_error_ctx(a)
    });
    add_new_arg(m, arg_name, arg)?;
    elab_app_args_main(m)
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        lean_types::lean::expr::ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => panic!("mvarId!: not a metavariable"),
    }
}

/// `processImplicitArg argName`: `{x : A} → B x`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.processImplicitArg",
    boxed
)]
pub fn process_implicit_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    if m.ctx().explicit() {
        process_explicit_arg(m, arg_name)
    } else {
        add_implicit_arg(m, arg_name)
    }
}

/// `processStrictImplicitArg argName`: `⦃x : A⦄ → B x`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.processStrictImplicitArg",
    boxed
)]
pub fn process_strict_implicit_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    if m.ctx().explicit() {
        process_explicit_arg(m, arg_name)
    } else if has_args_to_process(m)? {
        add_implicit_arg(m, arg_name)
    } else {
        elab_app_args_finalize(m)
    }
}

/// `processInstImplicitArg.mkInstMVar argName ty`: a synthetic metavariable for the instance,
/// recorded and added.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.processInstImplicitArg.mkInstMVar",
    boxed
)]
pub fn process_inst_implicit_arg_mk_inst_mvar(
    m: &mut ElabAppArgsM<'_>,
    arg_name: Name,
    ty: Expr,
) -> Result<Expr> {
    use lean_types::lean::metavar_context::MetavarKind;
    let arg = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut().inner_mut(),
        LOption::some(ty),
        MetavarKind::Synthetic,
        Name::anonymous(),
    )?;
    add_inst_mvar(m, mvar_id_of(&arg))?;
    add_new_arg(m, arg_name, arg.clone())?;
    Ok(arg)
}

/// `processInstImplicitArg argName`: `[x : A] → B x`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.processInstImplicitArg",
    boxed
)]
pub fn process_inst_implicit_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    if m.ctx().explicit() {
        if let Some(stx) = next_arg_hole_q(m)?.get().cloned() {
            let ty = get_arg_expected_type(m)?;
            let arg = process_inst_implicit_arg_mk_inst_mvar(m, arg_name, ty.clone())?;
            crate::elab::term::term_elab_m::add_term_info_prime(
                m.inner_mut(),
                stx,
                arg,
                LOption::some(ty),
                LOption::none(),
                Name::anonymous(),
                false,
                false,
            )?;
            modify(m, |s| {
                let tail = match s.args().view() {
                    lean_types::containers::ListView::Cons { tail, .. } => tail.clone(),
                    lean_types::containers::ListView::Nil => panic!("tail!: empty list"),
                };
                s.with_args(tail)
            });
            elab_app_args_main(m)
        } else {
            process_explicit_arg(m, arg_name)
        }
    } else {
        let ty = get_arg_expected_type(m)?;
        process_inst_implicit_arg_mk_inst_mvar(m, arg_name, ty)?;
        elab_app_args_main(m)
    }
}

/// `main`: the arguments elaborated, parameter by parameter.
#[lean_obj::lean_export("Lean.Elab.Term.ElabAppArgs.main", boxed)]
pub fn elab_app_args_main(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    use lean_types::lean::expr::BinderInfo;
    loop {
        if f_type_is_forall(m)? {
            let binder_name = get_param_name(m)?;
            let (named_args, f) = st(m, |s| (s.named_args().clone(), s.f().clone()));
            let named_arg_q = match find_named_arg_q(&named_args, &binder_name).get() {
                Some(a) => LOption::some(a.clone()),
                None => crate::elab::app::find_deprecated_binder_name_q(
                    m.inner_mut(),
                    &named_args,
                    &f,
                    binder_name.clone(),
                )?,
            };
            if let Some(named_arg) = named_arg_q.get().cloned() {
                propagate_expected_type(m, named_arg.val().clone())?;
                elab_app_args_erase_named_arg(m, named_arg.name())?;
                elab_and_add_new_arg(m, binder_name, named_arg.val().clone())?;
                continue;
            }
            if !slean_init::core_data::init::prelude::name_has_macro_scopes(&binder_name) {
                push_found_named_arg(m, binder_name.clone())?;
            }
            let bi = get_param_info(m)?;
            return if bi == BinderInfo::Implicit as u8 {
                process_implicit_arg(m, binder_name)
            } else if bi == BinderInfo::InstImplicit as u8 {
                process_inst_implicit_arg(m, binder_name)
            } else if bi == BinderInfo::StrictImplicit as u8 {
                process_strict_implicit_arg(m, binder_name)
            } else {
                process_explicit_arg(m, binder_name)
            };
        } else if has_args_to_process(m)? {
            crate::elab::app::synthesize_pending_and_normalize_fun_type(m)?;
            continue;
        } else {
            return elab_app_args_finalize(m);
        }
    }
}

static ELAB_APP_FINALIZE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "app", "finalize"]));

fn loption_trace_result(r: &Result<LOption<Expr>>) -> crate::core::rt::trace::TraceResultKind {
    use crate::core::rt::trace::TraceResultKind;
    match r {
        Ok(o) if o.get().is_some() => TraceResultKind::Success,
        Ok(_) => TraceResultKind::Failure,
        Err(_) => TraceResultKind::Error, // classifying, not catching
    }
}

/// `ToMessageData (Option Expr)`.
fn option_expr_msg(o: &LOption<Expr>) -> MessageData {
    match o.get() {
        Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
        None => text("<not-available>"),
    }
}

fn defeq_msg(a: &Expr, b: &Expr) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::of_expr_port(a.clone()),
            text(" =?= "),
        ),
        crate::data::vocab::message_format::of_expr_port(b.clone()),
    )
}

/// `getResultingType?`: the application's type when enough is known (see
/// `getResultingTypeCore?`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.getResultingType?",
    boxed
)]
pub fn get_resulting_type_q(m: &mut ElabAppArgsM<'_>) -> Result<LOption<Expr>> {
    crate::core::rt::trace::with_trace_node(
        m,
        PROPAGATE_EXPECTED_TYPE.get(),
        loption_trace_result,
        |m, r| match r {
            Ok(t) => Ok(MessageData::compose(
                text("resulting type: "),
                option_expr_msg(t),
            )),
            Err(ex) => {
                let msg = crate::env::exception::to_message_data(ex.clone());
                let _ = m;
                Ok(MessageData::compose(text("resulting type failed: "), msg))
            }
        },
        |m| {
            let f_type = get_f_type_prime(m)?;
            let (explicit, ellipsis, nip) = (
                m.ctx().explicit(),
                m.ctx().ellipsis(),
                m.ctx().num_implicit_params().clone(),
            );
            let (param_idx, num_args, named_args) = st(m, |s| {
                (
                    Nat::from_u64(s.f_args().len() as u64),
                    Nat::from_u64(s.args().iter().count() as u64),
                    s.named_args().clone(),
                )
            });
            get_resulting_type_core_q(
                m.inner_mut(),
                explicit,
                ellipsis,
                &nip,
                param_idx,
                num_args,
                named_args,
                f_type,
            )
        },
        true,
        "",
    )
}

/// `propagateExpectedType arg`: before the first explicit argument, unify the expected type with
/// the application's resulting type when it is known (not for `Prop`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.propagateExpectedType",
    boxed
)]
pub fn propagate_expected_type(m: &mut ElabAppArgsM<'_>, arg: Arg) -> Result<()> {
    if !should_propagate_expected_type_for(arg) {
        return Ok(());
    }
    let (eta_empty, propagate, expected_type_q) = st(m, |s| {
        (
            s.eta_args().len() == 0,
            s.propagate_expected(),
            s.expected_type_q().clone(),
        )
    });
    if !eta_empty || !propagate {
        return Ok(());
    }
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return Ok(());
    };
    let expected_type =
        crate::elab::term::term_elab_m::instantiate_mvars_spec(m.inner_mut(), expected_type)?;
    if crate::data::vocab::expr::is_prop(&expected_type) {
        modify(m, |s| s.with_propagate_expected(false));
        return crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), || {
            text("expected type is Prop, propagation disabled")
        });
    }
    let Some(f_type_body) = get_resulting_type_q(m)?.get().cloned() else {
        return Ok(());
    };
    try_synthesize_app_inst_mvars(m)?;
    let (e1, b1) = (expected_type.clone(), f_type_body.clone());
    crate::core::rt::trace::with_trace_node_before(
        m,
        PROPAGATE_EXPECTED_TYPE.get(),
        crate::core::rt::trace::bool_trace_result,
        move |_| Ok(defeq_msg(&e1, &b1)),
        move |m| {
            if crate::meta::meta_basic::exports::is_expr_def_eq(
                m.inner_mut().inner_mut(),
                expected_type.clone(),
                f_type_body.clone(),
            )? {
                modify(m, |s| s.with_propagate_expected(false));
                let (e2, b2) = (expected_type.clone(), f_type_body.clone());
                crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), move || {
                    MessageData::compose(text("propagated: "), defeq_msg(&e2, &b2))
                })?;
                Ok(true)
            } else {
                crate::core::rt::trace::trace(m, PROPAGATE_EXPECTED_TYPE.get(), || {
                    text(
                        "propagation pending, unification of expected type and resulting type failed",
                    )
                })?;
                Ok(false)
            }
        },
        true,
        "",
    )?;
    Ok(())
}

/// `finalize`: after the arguments, the application (eta-expanded over `etaArgs`), with the
/// expected type propagated and the instance arguments synthesized.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.finalize", boxed)]
pub fn elab_app_args_finalize(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    crate::core::rt::trace::with_trace_node(
        m,
        ELAB_APP_FINALIZE.get(),
        crate::core::rt::trace::default_trace_result,
        |m, r| match r {
            Ok(e) => {
                let ty = crate::meta::infer_type::exports::infer_type_imp(
                    m.inner_mut().inner_mut(),
                    e.clone(),
                )?;
                Ok(MessageData::compose(
                    MessageData::compose(
                        crate::data::vocab::message_format::of_expr_port(e.clone()),
                        text(" : "),
                    ),
                    crate::data::vocab::message_format::of_expr_port(ty),
                ))
            }
            Err(ex) => {
                let f = st(m, |s| s.f().clone());
                Ok(MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("error finalizing"),
                            crate::data::vocab::message::indent_d(
                                crate::data::vocab::message_format::of_expr_port(f),
                            ),
                        ),
                        text("\n"),
                    ),
                    crate::env::exception::to_message_data(ex.clone()),
                ))
            }
        },
        elab_app_args_finalize_body,
        true,
        "",
    )
}

fn elab_app_args_finalize_body(m: &mut ElabAppArgsM<'_>) -> Result<Expr> {
    use lean_types::lean::expr::ExprView;
    // Only fields are cloned (not the state object), so later state updates stay in place.
    let (f0, to_set_error_ctx, eta_args, result_type_out_param_q, expected_type_q) = st(m, |s| {
        (
            s.f().clone(),
            s.to_set_error_ctx().clone(),
            s.eta_args().clone(),
            s.result_type_out_param_q().clone(),
            s.expected_type_q().clone(),
        )
    });
    let mut e = f0.clone();
    let e0 = e.clone();
    crate::core::rt::trace::trace(m, ELAB_APP_FINALIZE.get(), move || {
        MessageData::compose(
            text("initial: "),
            crate::data::vocab::message_format::of_expr_port(e0),
        )
    })?;
    let r = m.inner().inner().inner().ctx().r#ref().clone();
    for mvar_id in to_set_error_ctx.iter() {
        crate::elab::term::term_elab_m::register_mvar_error_implicit_arg_info(
            m.inner_mut(),
            mvar_id.clone(),
            r.clone(),
            e.clone(),
        )?;
    }
    if eta_args.len() != 0 {
        use lean_types::ProdApi;
        let xs: LArray<Expr> = LArray::from_vec(eta_args.iter().map(|p| p.snd().clone()).collect());
        e = crate::meta::binding::exports::mk_lambda_fvars(
            m.inner_mut().inner_mut(),
            &xs,
            e,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        let names: Vec<LOption<Name>> = eta_args
            .iter()
            .map(|p| LOption::some(p.fst().clone()))
            .collect();
        e = crate::data::vocab::expr2::update_binder_names(e, List::from_vec(names));
        let e1 = e.clone();
        crate::core::rt::trace::trace(m, ELAB_APP_FINALIZE.get(), move || {
            MessageData::compose(
                text("after etaArgs, "),
                crate::data::vocab::message_format::of_expr_port(e1),
            )
        })?;
    }
    let e_type =
        crate::meta::infer_type::exports::infer_type_imp(m.inner_mut().inner_mut(), e.clone())?;
    if let Some(out_param_mvar_id) = result_type_out_param_q.get().cloned() {
        elab_app_args_synthesize_app_inst_mvars(m)?;
        let assigned = crate::elab::term::term_elab_m::mvar_id_is_assigned_typed(
            m.inner_mut(),
            &out_param_mvar_id,
        )?;
        if !assigned {
            if let ExprView::Mvar { mvar_id } = e_type.view() {
                if mvar_id_eq(mvar_id, &out_param_mvar_id) {
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(
                        m.inner_mut(),
                    )?;
                }
            }
        }
        return Ok(e);
    }
    if let Some(expected_type) = expected_type_q.get().cloned() {
        try_synthesize_app_inst_mvars(m)?;
        let (a, b) = (expected_type.clone(), e_type.clone());
        crate::core::rt::trace::with_trace_node_before(
            m,
            ELAB_APP_FINALIZE.get(),
            crate::core::rt::trace::bool_trace_result,
            move |_| {
                Ok(MessageData::compose(
                    text("propagating expected type: "),
                    defeq_msg(&a, &b),
                ))
            },
            move |m| {
                if crate::meta::meta_basic::exports::is_expr_def_eq(
                    m.inner_mut().inner_mut(),
                    expected_type.clone(),
                    e_type.clone(),
                )? {
                    let (a2, b2) = (expected_type.clone(), e_type.clone());
                    crate::core::rt::trace::trace(m, ELAB_APP_FINALIZE.get(), move || {
                        MessageData::compose(text("propagated: "), defeq_msg(&a2, &b2))
                    })?;
                    Ok(true)
                } else {
                    Ok(false)
                }
            },
            true,
            "",
        )?;
    }
    elab_app_args_synthesize_app_inst_mvars(m)?;
    Ok(e)
}

/// `addEtaArg argName`: a fresh local for the parameter, recorded in `etaArgs` and added, then the
/// main loop inside its scope.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.addEtaArg", boxed)]
pub fn add_eta_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    let r#type = get_arg_expected_type(m)?;
    let user_name = crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut().inner_mut().inner_mut(),
        arg_name.clone(),
    )?;
    with_local_decl_d_app_args(m, user_name, r#type, move |m, x| {
        use lean_types::ProdApi;
        let (n, x2) = (arg_name.clone(), x.clone());
        modify(m, move |s| {
            let a = s.eta_args().clone().push(lean_types::Prod::new(n, x2));
            s.with_eta_args(a)
        });
        add_new_arg(m, arg_name, x)?;
        elab_app_args_main(m)
    })
}

/// `processExplicitArg argName`: `(x : A) → B x`: the next positional argument, or (when there is
/// none) a default value, an `autoParam` tactic block, an implicit argument, an eta argument, or
/// the end of the application.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.processExplicitArg",
    boxed
)]
pub fn process_explicit_arg(m: &mut ElabAppArgsM<'_>, arg_name: Name) -> Result<Expr> {
    use lean_types::init::prelude::{ExceptView, Syntax, SyntaxApi};
    use lean_types::lean::elab::term::term_elab_m::{
        ContextApi as _, TacticMVarKind, TacticMVarKindApi,
    };
    use lean_types::lean::expr::ExprView;
    let param_idx = st(m, |s| Nat::from_u64(s.f_args().len() as u64));
    if param_idx < *m.ctx().num_implicit_params() {
        return add_implicit_arg(m, arg_name);
    }
    let next = st(m, |s| match s.args().view() {
        lean_types::containers::ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
        lean_types::containers::ListView::Nil => None,
    });
    if let Some((arg, args)) = next {
        propagate_expected_type(m, arg.clone())?;
        modify(m, move |s| s.with_args(args));
        elab_and_add_new_arg(m, arg_name, arg)?;
        return elab_app_args_main(m);
    }
    if m.ctx().ellipsis() && m.inner().ctx().in_pattern() {
        return add_implicit_arg(m, arg_name);
    }
    let param_type = get_param_type(m)?;
    let explicit = m.ctx().explicit();
    if !explicit {
        if let Some(def_val) = crate::data::vocab::expr2::get_opt_param_default_q(&param_type)
            .get()
            .cloned()
        {
            add_new_arg(m, arg_name, def_val)?;
            return elab_app_args_main(m);
        }
        if let Some(tactic) = crate::data::vocab::expr2::get_auto_param_tactic_q(&param_type)
            .get()
            .cloned()
        {
            let ExprView::Const {
                decl_name: tactic_decl,
                ..
            } = tactic.view()
            else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("Internal error when elaborating function application: autoParam `"),
                        crate::data::vocab::message::message_of_name(arg_name),
                    ),
                    text("` is not a constant"),
                );
                return crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)
                    .map(|_| unreachable!("throwError returns no value"));
            };
            let tactic_decl = tactic_decl.clone();
            let core = m.inner().inner().inner();
            let env = core.with_state(|s| {
                use lean_types::lean::core_m::StateApi as _;
                s.env().clone()
            });
            let opts = crate::env::core_m_ops::checked_options(core.ctx());
            let r: lean_types::init::prelude::Except<LString, Syntax> =
                lean_types::init::prelude::Except::from_obj(
                    crate::elab::util::eval_syntax_constant_unsafe(env, &opts, tactic_decl),
                );
            let tactic_syntax = match r.view() {
                ExceptView::Error { a0: err } => {
                    let msg = crate::data::vocab::message_format::string_to_message_data_port(
                        err.clone(),
                    );
                    return crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)
                        .map(|_| unreachable!("throwError returns no value"));
                }
                ExceptView::Ok { a0 } => a0.clone(),
                _ => unreachable!("Except has two constructors"),
            };
            // `(by $(⟨tacticSyntax⟩))`, then every node's info replaced (`rewriteBottomUp`).
            let r#ref = m.inner().inner().inner().ctx().r#ref().clone();
            let info0 = slean_init::core_data::init::prelude::source_info_from_ref(&r#ref, false);
            let by_atom = Syntax::atom(info0.clone(), LString::new("by"));
            let tactic_block = slean_init::core_data::init::prelude::syntax_node2(
                info0,
                TERM_BY_TACTIC.get().clone(),
                by_atom,
                tactic_syntax,
            );
            let info = crate::data::vocab::syntax::non_canonical_synthetic(
                slean_init::core_data::init::prelude::syntax_get_head_info(&r#ref),
            );
            let tactic_block = rewrite_bottom_up_set_info(&info, &tactic_block);
            let arg_expected_type = get_arg_expected_type(m)?;
            let mvar = crate::elab::term::term_elab_m::mk_tactic_mvar(
                m.inner_mut(),
                arg_expected_type,
                tactic_block.clone(),
                TacticMVarKind::auto_param(arg_name.clone()),
                false,
            )?;
            crate::elab::term::term_elab_m::add_term_info_prime(
                m.inner_mut(),
                tactic_block,
                mvar.clone(),
                LOption::none(),
                LOption::none(),
                Name::anonymous(),
                false,
                false,
            )?;
            add_new_arg(m, arg_name, mvar)?;
            return elab_app_args_main(m);
        }
    }
    if m.ctx().ellipsis() {
        return add_implicit_arg(m, arg_name);
    }
    if !st(m, |s| s.named_args().is_nil()) {
        if let Some(dep) = find_named_arg_depends_on_current_q(m)?.get().cloned() {
            let n = dep.name().clone();
            crate::core::rt::trace::trace(m, ELAB_APP_ARGS.get(), move || {
                MessageData::compose(
                    MessageData::compose(
                        text("named arg `"),
                        crate::data::vocab::message::message_of_name(n),
                    ),
                    text("` depends on this one, adding implicit"),
                )
            })?;
            return add_implicit_arg(m, arg_name);
        }
        crate::core::rt::trace::trace(m, ELAB_APP_ARGS.get(), || {
            text("using eta arg since there are still named arguments")
        })?;
        return add_eta_arg(m, arg_name);
    }
    if !explicit {
        let f_type = get_f_type(m)?;
        if has_opt_auto_params(m.inner_mut().inner_mut(), f_type)? {
            crate::core::rt::trace::trace(m, ELAB_APP_ARGS.get(), || {
                text("using eta arg since there are still optParams or autoParams")
            })?;
            return add_eta_arg(m, arg_name);
        }
    }
    elab_app_args_finalize(m)
}

/// `MVarId`'s `BEq`: the names are equal.
fn mvar_id_eq(a: &MVarId, b: &MVarId) -> bool {
    use lean_types::lean::expr::MVarIdApi;
    name_beq(a.name(), b.name())
}

// ---------------------------------------------------------------------------------------------
// `ElabElim`: the `elab_as_elim` application elaborator, in `ElabElim.M := ReaderT Context
// (StateRefT State TermElabM)`.

use lean_types::lean::data::l_option::{LOption as LOpt, LOptionApi, LOptionView};
use lean_types::lean::elab::app::{
    ElabElimContextApi, ElabElimInfoApi, ElabElimState, ElabElimStateApi,
};
use lean_types::monad::ElabElimM;

fn est<R>(m: &ElabElimM<'_>, f: impl FnOnce(&ElabElimState) -> R) -> R {
    m.with_state(f)
}

fn emodify(m: &mut ElabElimM<'_>, f: impl FnOnce(ElabElimState) -> ElabElimState) {
    m.state().update(f)
}

/// `ElabElim.getNextArg? binderName binderInfo`: the named argument for the parameter, else the
/// next positional one for an explicit parameter (`undef` when there is none), else `none`.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.getNextArg?", boxed, red_arg(x0 borrowed, x1, x3 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn elab_elim_get_next_arg_q(
    m: &mut ElabElimM<'_>,
    binder_name: &Name,
    binder_info: lean_types::lean::expr::BinderInfo,
) -> Result<LOpt<Arg>> {
    use lean_types::lean::expr::BinderInfo;
    let named = est(m, |s| s.named_args().clone());
    if let Some(named_arg) = find_named_arg_q(&named, binder_name).get().cloned() {
        let n = binder_name.clone();
        emodify(m, move |s| {
            let rest = erase_named_arg(s.named_args().clone(), &n);
            s.with_named_args(rest)
        });
        return Ok(LOpt::some(named_arg.val().clone()));
    }
    if binder_info != BinderInfo::Default {
        return Ok(LOpt::none());
    }
    let next = est(m, |s| match s.args().view() {
        lean_types::containers::ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
        lean_types::containers::ListView::Nil => None,
    });
    match next {
        None => Ok(LOpt::undef()),
        Some((arg, args)) => {
            emodify(m, move |s| s.with_args(args));
            Ok(LOpt::some(arg))
        }
    }
}

/// `ElabElim.setMotive motive`.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.setMotive", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn elab_elim_set_motive(m: &mut ElabElimM<'_>, motive: Expr) -> Result<()> {
    emodify(m, move |s| s.with_motive_q(LOption::some(motive)));
    Ok(())
}

/// `ElabElim.elabArg arg argExpectedType`: the argument elaborated (when still syntax) and coerced
/// to the parameter's type.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabElim.elabArg", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn elab_elim_elab_arg(
    m: &mut ElabElimM<'_>,
    arg: Arg,
    arg_expected_type: Expr,
) -> Result<Expr> {
    match arg.view() {
        ArgView::Expr { val } => {
            let f = est(m, |s| s.f().clone());
            ensure_arg_type(m.inner_mut(), f, val.clone(), arg_expected_type)
        }
        ArgView::Stx { val: stx } => {
            let stx = stx.clone();
            let val = crate::elab::term::term_elab_m::elab_term(
                m.inner_mut(),
                stx.clone(),
                LOption::some(arg_expected_type.clone()),
                true,
                true,
            )?;
            let f = est(m, |s| s.f().clone());
            crate::elab::term::term_elab_m::with_ref(m.inner_mut(), &stx, |m| {
                ensure_arg_type(m, f, val, arg_expected_type)
            })
        }
        _ => unreachable!("Arg has two constructors"),
    }
}

/// `ElabElim.saveArgInfo arg binderName`: the argument's name for error messages.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.saveArgInfo", boxed, red_arg(x0 borrowed, x1, x5 borrowed, void), red_arg_boxed)]
pub fn elab_elim_save_arg_info(m: &mut ElabElimM<'_>, arg: &Expr, binder_name: Name) -> Result<()> {
    if let lean_types::lean::expr::ExprView::Mvar { mvar_id } = arg.view() {
        crate::elab::term::term_elab_m::register_mvar_arg_name(
            m.inner_mut(),
            mvar_id.clone(),
            binder_name,
        )?;
    }
    Ok(())
}

/// `ElabElim.mkImplicitArg argExpectedType bi`: a fresh metavariable (synthetic for an instance,
/// recorded in `instMVars`).
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.mkImplicitArg", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn elab_elim_mk_implicit_arg(
    m: &mut ElabElimM<'_>,
    arg_expected_type: Expr,
    bi: lean_types::lean::expr::BinderInfo,
) -> Result<Expr> {
    use lean_types::lean::expr::BinderInfo;
    use lean_types::lean::metavar_context::MetavarKind;
    let inst = bi == BinderInfo::InstImplicit;
    let kind = if inst {
        MetavarKind::Synthetic
    } else {
        MetavarKind::Natural
    };
    let arg = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut().inner_mut(),
        LOption::some(arg_expected_type),
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
        Name::anonymous(),
    )?;
    if inst {
        let id = mvar_id_of(&arg);
        emodify(m, move |s| {
            let a = s.inst_m_vars().clone().push(id);
            s.with_inst_m_vars(a)
        });
    }
    Ok(arg)
}

/// `ElabElim.main`: the motive, the major premises and the other arguments, parameter by
/// parameter, then `finalize`.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.main", boxed)]
pub fn elab_elim_main(m: &mut ElabElimM<'_>) -> Result<Expr> {
    use lean_types::lean::expr::ExprView;
    loop {
        let f_type = est(m, |s| s.f_type().clone());
        let w = crate::meta::meta_basic::exports::whnf_forall(m.inner_mut().inner_mut(), f_type)?;
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = w.view()
        else {
            return elab_elim_finalize(m);
        };
        let (binder_name, binder_type, body, bi) = (
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        );
        let idx = est(m, |s| s.idx().clone());
        let (motive_pos, is_major) = {
            let info = m.ctx().elim_info();
            (
                info.motive_pos().clone(),
                info.majors_pos().iter().any(|p| *p == idx),
            )
        };
        let arg = if motive_pos == idx {
            let next = elab_elim_get_next_arg_q(m, &binder_name, bi)?;
            let motive = match next.view() {
                LOptionView::Some { a0 } => elab_elim_elab_arg(m, a0.clone(), binder_type)?,
                _ => elab_elim_mk_implicit_arg(m, binder_type, bi)?,
            };
            elab_elim_set_motive(m, motive.clone())?;
            motive
        } else if is_major {
            let next = elab_elim_get_next_arg_q(m, &binder_name, bi)?;
            match next.view() {
                LOptionView::Some { a0 } => elab_elim_elab_arg(m, a0.clone(), binder_type)?,
                LOptionView::Undef => return elab_elim_finalize(m),
                _ => elab_elim_mk_implicit_arg(m, binder_type, bi)?,
            }
        } else {
            let next = elab_elim_get_next_arg_q(m, &binder_name, bi)?;
            match next.view() {
                LOptionView::Some { a0 } => match a0.view() {
                    ArgView::Stx { val: stx } => {
                        crate::elab::term::term_elab_m::postpone_elab_term(
                            m.inner_mut(),
                            stx.clone(),
                            LOption::some(binder_type),
                        )?
                    }
                    ArgView::Expr { val } => {
                        let f = est(m, |s| s.f().clone());
                        ensure_arg_type(m.inner_mut(), f, val.clone(), binder_type)?
                    }
                    _ => unreachable!("Arg has two constructors"),
                },
                LOptionView::Undef => return elab_elim_finalize(m),
                _ => elab_elim_mk_implicit_arg(m, binder_type, bi)?,
            }
        };
        // `addArgAndContinue arg`.
        let a2 = arg.clone();
        emodify(m, move |s| {
            let idx = s.idx().add(&Nat::from_u64(1));
            let f = crate::data::vocab::expr::mk_app(s.f().clone(), a2.clone());
            let f_type = crate::meta::infer_type::exports::instantiate_beta_rev_range(
                body,
                &Nat::from_u64(0),
                &Nat::from_u64(1),
                &LArray::from_vec(vec![a2]),
            );
            s.with_idx(idx).with_f(f).with_f_type(f_type)
        });
        elab_elim_save_arg_info(m, &arg, binder_name)?;
    }
}

/// `shouldElabAsElim declName`: recursors, `casesOn`/`brecOn`/`recOn`, and `elab_as_elim`
/// declarations are elaborated as eliminators.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.shouldElabAsElim", boxed)]
pub fn should_elab_as_elim(m: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    if crate::env::monad_env::is_rec_core(env.clone(), decl_name.clone()) {
        return Ok(true);
    }
    if crate::core::aux_recursor::is_cases_on_recursor(env.clone(), decl_name.clone())
        || crate::core::aux_recursor::is_b_rec_on_recursor(env.clone(), decl_name.clone())
        || crate::core::aux_recursor::is_rec_on_recursor(env.clone(), decl_name.clone())
    {
        return Ok(true);
    }
    Ok(crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::app::ELAB_AS_ELIM.get(),
        env,
        decl_name,
    ))
}

/// `propagateExpectedTypeFor f`: unless the head constant has `elab_without_expected_type`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.propagateExpectedTypeFor", boxed, red_arg(x0 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn propagate_expected_type_for(m: &mut TermM<'_>, f: &Expr) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::expr::ExprView;
    match crate::data::vocab::expr::get_app_fn(f).view() {
        ExprView::Const { decl_name, .. } => {
            let env = m.inner().inner().with_state(|s| s.env().clone());
            Ok(!has_elab_without_expected_type(env, decl_name.clone()))
        }
        _ => Ok(true),
    }
}

/// `getElabElimInfo elimName`.
#[lean_obj::lean_export("Lean.Elab.Term.getElabElimInfo", boxed)]
pub fn get_elab_elim_info(
    m: &mut MetaM<'_>,
    elim_name: Name,
) -> Result<lean_types::lean::elab::app::ElabElimInfo> {
    let e = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, elim_name)?;
    crate::elab::app::get_elab_elim_expr_info(m, e)
}

/// `ElabElim.mkMotive discrs expectedType`: the motive, abstracting the discriminants
/// (`kabstract`) from the expected type, last first.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.mkMotive", boxed)]
pub fn elab_elim_mk_motive(
    m: &mut MetaM<'_>,
    discrs: &LArray<Expr>,
    expected_type: Expr,
) -> Result<Expr> {
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
    use lean_types::lean::expr::{BinderInfo, ExprApi};
    let mut motive = expected_type;
    let ds: Vec<Expr> = discrs.iter().cloned().collect();
    for discr in ds.into_iter().rev() {
        let discr = crate::elab::app::instantiate_mvars_meta_spec(m, discr)?;
        let motive_body = crate::meta::kabstract::exports::kabstract(
            m,
            motive,
            discr.clone(),
            Occurrences::all(),
        )?;
        // Lean v4.38 (`Lean/Elab/App.lean`, lean4#16703): eta-reduce motive when possible.
        if let lean_types::lean::expr::ExprView::App { r#fn, arg } = motive_body.view()
            && matches!(
                arg.view(),
                lean_types::lean::expr::ExprView::Bvar { de_bruijn_index }
                    if de_bruijn_index.to_small() == Some(0)
            )
            && !crate::data::vocab::expr::has_loose_bvars(r#fn)
        {
            motive = r#fn.clone();
            continue;
        }
        let t = crate::meta::infer_type::exports::infer_type_imp(m, discr)?;
        let t = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, t)?);
        // transform t (usedLetOnly := true) with the default callbacks
        let discr_type = crate::meta::transform::transform(
            m,
            &t,
            &mut crate::meta::transform::meta_continue,
            &mut crate::meta::transform::meta_done,
            true,
            false,
        )?;
        let n = ::lean_obj::retype(crate::elab::app::mk_fresh_binder_name_core_spec(
            m.inner_mut(),
        )?);
        motive = Expr::lam(n, discr_type, motive_body, BinderInfo::Default);
    }
    Ok(motive)
}

/// `ElabElim.revertArgs args f expectedType`: an over-applied eliminator's extra arguments
/// generalized in the expected type (last first); the function applied to them and the new
/// expected type.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.revertArgs", boxed)]
pub fn elab_elim_revert_args(
    m: &mut TermM<'_>,
    args: List<Arg>,
    f: Expr,
    expected_type: Expr,
) -> Result<lean_types::Prod<Expr, Expr>> {
    use lean_types::ProdApi;
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
    use lean_types::lean::expr::{BinderInfo, ExprApi};
    let mut xs: Vec<Expr> = Vec::new();
    let mut expected_type = expected_type;
    let all: Vec<Arg> = args.iter().cloned().collect();
    for arg in all.into_iter().rev() {
        let val = match arg.view() {
            ArgView::Expr { val } => val.clone(),
            ArgView::Stx { val: stx } => crate::elab::term::term_elab_m::elab_term(
                m,
                stx.clone(),
                LOption::none(),
                true,
                true,
            )?,
            _ => unreachable!("Arg has two constructors"),
        };
        let val = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, val)?;
        let expected_type_body = crate::meta::kabstract::exports::kabstract(
            m.inner_mut(),
            expected_type,
            val.clone(),
            Occurrences::all(),
        )?;
        let t = crate::meta::infer_type::exports::infer_type_imp(
            m.inner_mut(),
            ::lean_obj::retype(val.clone()),
        )?;
        let t = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m, t,
        )?);
        let val_type = crate::meta::transform::transform(
            m.inner_mut(),
            &t,
            &mut crate::meta::transform::meta_continue,
            &mut crate::meta::transform::meta_done,
            true,
            false,
        )?;
        let n = crate::elab::app::mk_fresh_binder_name_typed(m.inner_mut().inner_mut())?;
        expected_type = Expr::forall_e(n, val_type, expected_type_body, BinderInfo::Default);
        xs.push(val);
    }
    // `xs` was built by consing, so it is in argument order once reversed.
    let mut f = f;
    for x in xs.into_iter().rev() {
        f = Expr::app(f, x);
    }
    Ok(lean_types::Prod::new(f, expected_type))
}

// ---------------------------------------------------------------------------------------------
// `elabAppArgs`: the entry point of the application elaborators.

static INTERNAL_COE_M: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Internal", "coeM"]));

/// `ToMessageData Arg`.
fn arg_msg(a: &Arg) -> MessageData {
    match a.view() {
        ArgView::Stx { val } => crate::data::vocab::message_format::of_syntax(val.clone()),
        ArgView::Expr { val } => crate::data::vocab::message_format::of_expr_port(val.clone()),
        _ => unreachable!("Arg has two constructors"),
    }
}

/// `ToMessageData NamedArg`: `({name} := {val})`.
fn named_arg_msg(a: &NamedArg) -> MessageData {
    MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("("),
                    crate::data::vocab::message::message_of_name(a.name().clone()),
                ),
                text(" := "),
            ),
            arg_msg(a.val()),
        ),
        text(")"),
    )
}

/// `ToMessageData (Array α)` from the elements' messages.
fn array_msg(items: Vec<MessageData>) -> MessageData {
    crate::data::vocab::message::message_of_list(List::from_vec(items))
}

fn bool_msg(b: bool) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(if b {
        "true"
    } else {
        "false"
    })))
}

/// `elabAppArgs.elabAsElim?`: the eliminator info when `f` is applied as an eliminator (its
/// motive not given, or given as `_`).
fn elab_as_elim_q(
    m: &mut TermM<'_>,
    f: &Expr,
    named_args: &LArray<NamedArg>,
    args: &LArray<Arg>,
    explicit: bool,
    ellipsis: bool,
) -> Result<LOption<lean_types::lean::elab::app::ElabElimInfo>> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::{BinderInfo, ExprView};
    if !m.ctx().heed_elab_as_elim() || explicit || ellipsis {
        return Ok(LOption::none());
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(LOption::none());
    };
    if !should_elab_as_elim(m.inner_mut().inner_mut(), decl_name.clone())? {
        return Ok(LOption::none());
    }
    let elim_info = get_elab_elim_info(m.inner_mut(), decl_name.clone())?;
    let f_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), f.clone())?;
    let (named0, args0, info0) = (named_args.clone(), args.clone(), elim_info.clone());
    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(2, move |m, a| {
        let xs = LArray::<Expr>::cast_ref(&a[0]).clone();
        (|| -> Result<Obj> {
            let motive_pos = info0.motive_pos().to_u64().expect("motive position fits") as usize;
            let mut args: Vec<Arg> = args0.iter().cloned().collect();
            let mut args_off = 0usize;
            let mut named: List<NamedArg> = List::from_vec(named0.iter().cloned().collect());
            for x in xs.iter().take(motive_pos) {
                let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                    m.inner_mut(),
                    fvar_id_of(x),
                )?;
                let user_name = crate::data::vocab::local_context::user_name(&decl);
                if find_named_arg_q(&named, &user_name).get().is_some() {
                    named = erase_named_arg(named, &user_name);
                } else if (crate::data::vocab::local_context::binder_info(&decl) as u8)
                    == BinderInfo::Default as u8
                {
                    // `args.tailD []`
                    if args_off < args.len() {
                        args_off += 1;
                    }
                }
            }
            let x = xs
                .get(motive_pos)
                .cloned()
                .expect("elabAsElim?: the motive is a parameter");
            let decl =
                crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id_of(&x))?;
            let user_name = crate::data::vocab::local_context::user_name(&decl);
            let none =
                || Ok(LOption::<lean_types::lean::elab::app::ElabElimInfo>::none().into_obj());
            if find_named_arg_q(&named, &user_name).get().is_some() {
                return none();
            }
            let explicit_motive = (crate::data::vocab::local_context::binder_info(&decl) as u8)
                == BinderInfo::Default as u8;
            args.drain(..args_off);
            if explicit_motive {
                if let Some(first) = args.first() {
                    match first.view() {
                        ArgView::Expr { .. } => return none(),
                        ArgView::Stx { val } => {
                            return if slean_init::core_data::init::prelude::syntax_is_of_kind(
                                val.clone(),
                                TERM_HOLE.get(),
                            ) {
                                Ok(LOption::some(info0.clone()).into_obj())
                            } else {
                                none()
                            };
                        }
                        _ => unreachable!("Arg has two constructors"),
                    }
                }
            }
            Ok(LOption::some(info0.clone()).into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let r = crate::elab::term::term_elab_m::forall_telescope_reducing(
        m,
        f_type,
        k.into_obj(),
        false,
        false,
    )?;
    Ok(LOption::from_obj(r))
}

/// `elabAppArgs f namedArgs args expectedType? explicit ellipsis resultIsOutParamSupport`: the
/// application of `f` to the arguments, by `ElabElim` for eliminators and `ElabAppArgs` otherwise.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Term.elabAppArgs", boxed)]
pub fn elab_app_args(
    m: &mut TermM<'_>,
    f: Expr,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    result_is_out_param_support: bool,
) -> Result<Expr> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let result_is_out_param_support =
        crate::env::environment::contains(env, INTERNAL_COE_M.get().clone(), false)
            && result_is_out_param_support
            && !explicit;
    let f_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), f.clone())?;
    let f_type = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
        m, f_type,
    )?);
    let (nargs, nnamed, f2) = (args.len(), named_args.len(), f.clone());
    crate::core::rt::trace::with_trace_node_before(
        m,
        ELAB_APP_ARGS.get(),
        crate::core::rt::trace::default_trace_result,
        move |_| {
            let mut msgs = Vec::new();
            if explicit {
                msgs.push(text("explicit"));
            }
            if ellipsis {
                msgs.push(text("ellipsis"));
            }
            let count = |n: usize, what: &str| {
                MessageData::compose(
                    MessageData::compose(text("("), nat_msg(&Nat::from_u64(n as u64))),
                    text(what),
                )
            };
            if nargs > 0 {
                msgs.push(count(nargs, " args)"));
            }
            if nnamed > 0 {
                msgs.push(count(nnamed, " namedArgs)"));
            }
            let joined =
                crate::data::vocab::message::message_join_sep(List::from_vec(msgs), text(" "));
            Ok(MessageData::compose(
                MessageData::compose(text("elabAppArgs "), joined),
                crate::data::vocab::message_inline::inline_expr_trailing(f2, Nat::from_u64(30)),
            ))
        },
        move |m| {
            elab_app_args_body(
                m,
                f,
                named_args,
                args,
                expected_type_q,
                explicit,
                ellipsis,
                result_is_out_param_support,
                f_type,
            )
        },
        true,
        "",
    )
}

#[allow(clippy::too_many_arguments)]
fn elab_app_args_body(
    m: &mut TermM<'_>,
    f: Expr,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    result_is_out_param_support: bool,
    f_type: Expr,
) -> Result<Expr> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::app::{
        ElabAppArgsContext, ElabAppArgsContextApi as _, ElabElimContext, ElabElimContextApi as _,
        ElabElimStateApi as _,
    };
    if !(named_args.len() == 0 && args.len() == 0) {
        crate::elab::term::term_elab_m::try_postpone_if_mvar(m, f_type.clone())?;
    }
    let tr = |m: &mut TermM<'_>, msg: Box<dyn FnOnce() -> MessageData>| {
        crate::core::rt::trace::trace(m, ELAB_APP_ARGS.get(), msg)
    };
    let ft = f_type.clone();
    tr(
        m,
        Box::new(move || {
            MessageData::compose(
                text("fType: "),
                crate::data::vocab::message_format::of_expr_port(ft),
            )
        }),
    )?;
    let et = expected_type_q.clone();
    tr(
        m,
        Box::new(move || MessageData::compose(text("expectedType: "), option_expr_msg(&et))),
    )?;
    let na = named_args.clone();
    tr(
        m,
        Box::new(move || {
            MessageData::compose(
                text("namedArgs: "),
                array_msg(na.iter().map(named_arg_msg).collect()),
            )
        }),
    )?;
    let aa = args.clone();
    tr(
        m,
        Box::new(move || {
            MessageData::compose(text("args: "), array_msg(aa.iter().map(arg_msg).collect()))
        }),
    )?;
    tr(
        m,
        Box::new(move || {
            let parts = [
                (text("explicit: "), bool_msg(explicit)),
                (text(", ellipsis: "), bool_msg(ellipsis)),
                (
                    text(", resultIsOutParamSupport: "),
                    bool_msg(result_is_out_param_support),
                ),
            ];
            parts.into_iter().fold(text(""), |acc, (l, v)| {
                MessageData::compose(MessageData::compose(acc, l), v)
            })
        }),
    )?;
    if let Some(elim_info) = elab_as_elim_q(m, &f, &named_args, &args, explicit, ellipsis)?
        .get()
        .cloned()
    {
        crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
        let ei = elim_info.clone();
        tr(
            m,
            Box::new(move || {
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("Using ElabAsElim procedure. motivePos: "),
                            nat_msg(ei.motive_pos()),
                        ),
                        text(", majorPos: "),
                    ),
                    array_msg(ei.majors_pos().iter().map(nat_msg).collect()),
                )
            }),
        )?;
        let not_available = "failed to elaborate eliminator, expected type is not available";
        let Some(expected_type) = expected_type_q.get().cloned() else {
            return crate::elab::term::term_elab_m::throw_error_spec(m, text(not_available))
                .map(|_| unreachable!("throwError returns no value"));
        };
        let expected_type =
            crate::elab::term::term_elab_m::instantiate_mvars_spec(m, expected_type)?;
        if matches!(
            crate::data::vocab::expr::get_app_fn(&expected_type).view(),
            lean_types::lean::expr::ExprView::Mvar { .. }
        ) {
            return crate::elab::term::term_elab_m::throw_error_spec(m, text(not_available))
                .map(|_| unreachable!("throwError returns no value"));
        }
        let ctx = ElabElimContext::mk(elim_info, expected_type);
        let s = lean_types::lean::elab::app::ElabElimState::mk(
            f,
            f_type,
            List::from_vec(named_args.iter().cloned().collect()),
            List::from_vec(args.iter().cloned().collect()),
            LArray::new(),
            Nat::from_u64(0),
            LOption::none(),
        );
        let (r, _) = lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            elab_elim_main(&mut m3)
        });
        return r;
    }
    let num_implicit_params = named_args
        .iter()
        .map(|a| a.num_implicit_params().clone())
        .fold(Nat::from_u64(0), |acc, n| if n > acc { n } else { acc });
    if num_implicit_params > Nat::from_u64(0) {
        let n = num_implicit_params.clone();
        tr(
            m,
            Box::new(move || {
                MessageData::compose(
                    MessageData::compose(text("the first "), nat_msg(&n)),
                    text(" parameters are overridden to be implicit"),
                )
            }),
        )?;
    }
    let propagate_expected = propagate_expected_type_for(m, &f)?;
    let ctx = ElabAppArgsContext::mk(
        ellipsis,
        explicit,
        result_is_out_param_support,
        num_implicit_params,
    );
    let s = lean_types::lean::elab::app::ElabAppArgsState::mk(
        f,
        f_type,
        LArray::new(),
        List::from_vec(args.iter().cloned().collect()),
        List::from_vec(named_args.iter().cloned().collect()),
        expected_type_q,
        LArray::new(),
        LArray::new(),
        LArray::new(),
        propagate_expected,
        LOption::none(),
        LArray::new(),
    );
    let (r, _) = lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        elab_app_args_main(&mut m3)
    });
    r
}

// ---------------------------------------------------------------------------------------------
// The `app`, `ident`, ... elaborators.

use lean_types::init::prelude::Syntax;

/// `annotateIfRec stx e`: a recursive application (of an auxiliary declaration) annotated with its
/// syntax, for `WF`/`Structural`'s error positions, when `saveRecAppSyntax` is on.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.annotateIfRec", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn annotate_if_rec(m: &mut TermM<'_>, stx: Syntax, e: Expr) -> Result<Expr> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    if m.ctx().save_rec_app_syntax() {
        if let ExprView::Fvar { fvar_id } = crate::data::vocab::expr::get_app_fn(&e).view() {
            let decl =
                crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id.clone())?;
            if crate::data::vocab::local_context::is_aux_decl(&decl) {
                return Ok(crate::elab::rec_app_syntax::mk_rec_app_with_syntax(e, stx));
            }
        }
    }
    Ok(e)
}

/// `elabApp`: `f args` (with named arguments and `..`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.app",
    decl = "Lean.Elab.Term.elabApp",
    lean_src = "Lean/Elab/App.lean:1492",
    range = "1492:25-1495:90",
    selection = "1492:29-1492:36"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabApp", boxed)]
pub fn elab_app(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use lean_types::{BoxedApi, ProdApi};
    let r = crate::elab::arg::expand_app(m.inner_mut(), &stx)?;
    let (f, named_args, args, ellipsis) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().fst().clone(),
        r.snd().snd().snd().get(),
    );
    let e = crate::elab::app::elab_app_aux(m, f, named_args, args, ellipsis, expected_type_q)?;
    let a = annotate_if_rec(m, stx, e)?;
    // `universeConstraintsCheckpoint`.
    crate::meta::meta_basic::exports::process_postponed(m.inner_mut(), true, true)?;
    Ok(a)
}

/// `elabAtom`: an identifier, field access, dotted identifier, ... as an application without
/// arguments.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAtom", boxed)]
pub fn elab_atom(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let e = crate::elab::app::elab_app_aux(
        m,
        stx.clone(),
        LArray::new(),
        LArray::new(),
        false,
        expected_type_q,
    )?;
    annotate_if_rec(m, stx, e)
}

/// `elabIdent` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "ident",
    decl = "Lean.Elab.Term.elabIdent",
    lean_src = "Lean/Elab/App.lean:1500",
    range = "1500:27-1500:63",
    selection = "1500:31-1500:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabIdent", boxed)]
pub fn elab_ident(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

/// `elabNamedPattern` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.namedPattern",
    decl = "Lean.Elab.Term.elabNamedPattern",
    lean_src = "Lean/Elab/App.lean:1501",
    range = "1501:34-1501:77",
    selection = "1501:38-1501:54"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabNamedPattern", boxed)]
pub fn elab_named_pattern(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

/// `elabDotIdent` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.dotIdent",
    decl = "Lean.Elab.Term.elabDotIdent",
    lean_src = "Lean/Elab/App.lean:1502",
    range = "1502:30-1502:69",
    selection = "1502:34-1502:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDotIdent", boxed)]
pub fn elab_dot_ident(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

/// `elabExplicitUniv` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.explicitUniv",
    decl = "Lean.Elab.Term.elabExplicitUniv",
    lean_src = "Lean/Elab/App.lean:1503",
    range = "1503:34-1503:77",
    selection = "1503:38-1503:54"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabExplicitUniv", boxed)]
pub fn elab_explicit_univ(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

/// `elabChoice` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "choice",
    decl = "Lean.Elab.Term.elabChoice",
    lean_src = "Lean/Elab/App.lean:1519",
    range = "1519:28-1519:65",
    selection = "1519:32-1519:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabChoice", boxed)]
pub fn elab_choice(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

/// `elabProj` (`elabAtom`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.proj",
    decl = "Lean.Elab.Term.elabProj",
    lean_src = "Lean/Elab/App.lean:1520",
    range = "1520:26-1520:61",
    selection = "1520:30-1520:38"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabProj", boxed)]
pub fn elab_proj(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_atom(m, stx, expected_type_q)
}

// ---------------------------------------------------------------------------------------------
// Field notation: `e.f`, `e.1`, ...

#[allow(unused_imports)] // the view reads lvals in the v4.36 bodies (v4.37 forwards them)
use lean_types::lean::elab::app::{LValResolution, LValResolutionView};
use lean_types::lean::elab::term::term_elab_m::LVal;

static IDENT_PROJ_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "identProj"]));

static SELF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["self"]));

/// `consumeImplicits stx e eType hasArgs`: `e` applied to fresh metavariables for its leading
/// implicit (and, with arguments, strict implicit) and instance parameters, and to the defaults of
/// its leading `optParam`s.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.consumeImplicits", boxed)]
pub fn consume_implicits(
    m: &mut TermM<'_>,
    stx: Syntax,
    e: Expr,
    e_type: Expr,
    has_args: bool,
) -> Result<lean_types::Prod<Expr, Expr>> {
    use lean_types::ProdApi;
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let (mut e, mut e_type) = (e, e_type);
    loop {
        e_type = crate::meta::whnf::exports::whnf_core(m.inner_mut(), e_type)?;
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            binder_info: bi,
            ..
        } = e_type.view()
        else {
            return Ok(lean_types::Prod::new(e, e_type));
        };
        let (d, b) = (d.clone(), b.clone());
        if bi == BinderInfo::Implicit || (has_args && bi == BinderInfo::StrictImplicit) {
            let mvar = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                m.inner_mut(),
                LOption::some(d),
                lean_types::lean::metavar_context::MetavarKind::Natural,
                Name::anonymous(),
            )?;
            crate::elab::term::term_elab_m::register_mvar_error_hole_info(
                m,
                mvar_id_of(&mvar),
                stx.clone(),
            )?;
            e = crate::data::vocab::expr::mk_app(e, mvar.clone());
            e_type = slean_leanobj::instantiate::instantiate1(&b, &mvar);
        } else if bi == BinderInfo::InstImplicit {
            let mvar = crate::elab::term::term_elab_m::mk_inst_mvar(m, d, LOption::none())?;
            let r = crate::data::vocab::expr::mk_app(e, mvar.clone());
            crate::elab::term::term_elab_m::register_mvar_error_implicit_arg_info(
                m,
                mvar_id_of(&mvar),
                stx.clone(),
                r.clone(),
            )?;
            e = r;
            e_type = slean_leanobj::instantiate::instantiate1(&b, &mvar);
        } else if let Some(def_val) = crate::data::vocab::expr2::get_opt_param_default_q(&d)
            .get()
            .cloned()
        {
            e = crate::data::vocab::expr::mk_app(e, def_val.clone());
            e_type = slean_leanobj::instantiate::instantiate1(&b, &def_val);
        } else {
            return Ok(lean_types::Prod::new(e, e_type));
        }
    }
}

/// `resolveLValLoop lval e eType hasArgs`: the field resolved on `e`'s type, unfolding the type's
/// head definition while resolution fails.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveLValLoop", boxed)]
pub fn resolve_lval_loop(
    m: &mut TermM<'_>,
    lval: LVal,
    e: Expr,
    e_type: Expr,
    has_args: bool,
) -> Result<lean_types::Prod<Expr, LValResolution>> {
    use lean_types::ProdApi;
    let (mut e, mut e_type) = (e, e_type);
    loop {
        let r = consume_implicits(
            m,
            crate::elab::term::term_elab_m::lval_get_ref(&lval),
            e,
            e_type,
            has_args,
        )?;
        let (e1, t1) = (r.fst().clone(), r.snd().clone());
        crate::elab::term::term_elab_m::try_postpone_if_mvar(m, t1.clone())?;
        if crate::elab::term::term_elab_m::is_mvar_app(m, t1.clone())? {
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
        }
        let t1 = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, t1)?;
        match crate::elab::app::resolve_lval_aux(m, e1.clone(), t1.clone(), lval.clone()) {
            Ok(res) => return Ok(lean_types::Prod::new(e1, res)),
            Err(ex) => {
                // `try`/`catch` in `TermElabM` rethrows interrupts and runtime exceptions (`Core.tryCatch`).
                if !matches!(ex.view(), ExceptionView::Error { .. })
                    || crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                match crate::meta::whnf::exports::unfold_definition_q(m.inner_mut(), t1, false)?
                    .get()
                    .cloned()
                {
                    Some(t) => {
                        e = e1;
                        e_type = t;
                    }
                    None => return Err(ex),
                }
            }
        }
    }
}

/// `resolveLVal e lval hasArgs`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveLVal", boxed)]
pub fn resolve_lval(
    m: &mut TermM<'_>,
    e: Expr,
    lval: LVal,
    has_args: bool,
) -> Result<lean_types::Prod<Expr, LValResolution>> {
    let e_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
    resolve_lval_loop(m, lval, e, e_type, has_args)
}

/// `mkBaseProjections baseStructName structName e`: `e`'s projections to the parent structure
/// `baseStructName`.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.mkBaseProjections", boxed)]
pub fn mk_base_projections(
    m: &mut TermM<'_>,
    base_struct_name: &Name,
    struct_name: Name,
    e: Expr,
) -> Result<Expr> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::expr::ExprView;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let Some(path) =
        crate::env::structure::get_path_to_base_structure_q(env, base_struct_name, struct_name)
            .get()
            .cloned()
    else {
        panic!("Internal error: Failed to access field in parent structure");
    };
    let mut e = e;
    for proj_fn in path.iter() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
        let ty = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), ty)?;
        let head = crate::data::vocab::expr::get_app_fn(&ty);
        let ExprView::Const { us, .. } = head.view() else {
            panic!("Type of structure value cannot be reduced to a constant application");
        };
        let params = crate::data::vocab::expr::get_app_args(ty.clone());
        let f =
            crate::data::vocab::expr::mk_app_n(Expr::r#const(proj_fn.clone(), us.clone()), &params);
        e = crate::data::vocab::expr::mk_app(f, e);
    }
    Ok(e)
}

/// `addProjTermInfo stx e expectedType? lctx? elaborator isBinder force isDisplayableTerm`: term
/// info for a projection, on an `identProj` node around `stx`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.addProjTermInfo", boxed)]
pub fn add_proj_term_info(
    m: &mut TermM<'_>,
    stx: Syntax,
    e: Expr,
    expected_type_q: LOption<Expr>,
    lctx_q: LOption<lean_types::lean::local_context::LocalContext>,
    elaborator: Name,
    is_binder: bool,
    force: bool,
    is_displayable_term: bool,
) -> Result<Expr> {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    let node = Syntax::node(
        SourceInfo::none(),
        IDENT_PROJ_KIND.get().clone(),
        LArray::from_vec(vec![stx]),
    );
    crate::elab::term::term_elab_m::add_term_info(
        m,
        node,
        e,
        expected_type_q,
        lctx_q,
        elaborator,
        is_binder,
        force,
        is_displayable_term,
    )
}

fn add_proj_term_info_default(m: &mut TermM<'_>, stx: Syntax, e: Expr) -> Result<Expr> {
    add_proj_term_info(
        m,
        stx,
        e,
        LOption::none(),
        LOption::none(),
        Name::anonymous(),
        false,
        false,
        false,
    )
}

/// `checkDeprecatedField ref constName` (private): `constName`, used through field notation at
/// the field `ref`, reported if it is deprecated; when the replacement is in the same namespace,
/// the hint offers to replace the field by it.
pub fn check_deprecated_field(m: &mut TermM<'_>, r: &Syntax, const_name: &Name) -> Result<()> {
    let mk = crate::elab::linter::deprecated::same_namespace_field_hint(r, const_name, "");
    crate::elab::term::term_elab_m::with_ref(m, r, |m| {
        use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
        crate::elab::term::term_elab_m::check_deprecated_core(
            m,
            const_name.clone(),
            DeprecationHint::custom(mk.into_obj()),
        )
    })
}

/// `checkDeprecatedDotIdent ref e` (private): the constant `e` resolved from the leading-dot
/// identifier `ref` reported if it is deprecated; the hint offers a leading-dot identifier for
/// the replacement when it is in the same namespace, else its shortest name.
pub fn check_deprecated_dot_ident(m: &mut TermM<'_>, r: &Syntax, e: &Expr) -> Result<()> {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(());
    };
    let decl_name = decl_name.clone();
    let caps = vec![decl_name.clone().into_obj(), r.clone().into_obj()];
    let mk =
        Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(caps, 1, |m, caps, args| {
            let decl_name = Name::cast_ref(&caps[0]);
            let r = Syntax::cast_ref(&caps[1]);
            let new_name = Name::from_obj(args[0].clone());
            let msg = (|| {
                if crate::data::data::name::get_prefix(&new_name)
                    == crate::data::data::name::get_prefix(decl_name)
                {
                    let field = crate::data::data::name::get_string_bang(&new_name);
                    return crate::elab::linter::deprecated::mk_replacement_hint(
                        m,
                        r,
                        LString::new(&format!(".{}", field.as_str())),
                    );
                }
                match crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals_q(
                    m, &new_name, false,
                )? {
                    Some(replacement) => crate::elab::linter::deprecated::mk_replacement_hint(
                        m,
                        r,
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            replacement,
                            true,
                        ),
                    ),
                    None => Ok(crate::lean_globals::lean::message::NIL.get().clone()),
                }
            })();
            msg.map(Value::into_obj).map_err(|e| e.into_obj())
        });
    crate::elab::term::term_elab_m::with_ref(m, r, |m| {
        use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
        crate::elab::term::term_elab_m::check_deprecated_core(
            m,
            decl_name,
            DeprecationHint::custom(mk.into_obj()),
        )
    })
}

/// Port entries of the field and leading-dot deprecation checks.
pub mod deprecated_entries {
    use super::*;

    /// `checkDeprecatedField ref constName` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.checkDeprecatedField", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn check_deprecated_field(m: &mut TermM<'_>, r: Syntax, const_name: Name) -> Result<()> {
        super::check_deprecated_field(m, &r, &const_name)
    }
    /// `checkDeprecatedDotIdent ref e` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.checkDeprecatedDotIdent", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn check_deprecated_dot_ident(m: &mut TermM<'_>, r: Syntax, e: &Expr) -> Result<()> {
        super::check_deprecated_dot_ident(m, &r, e)
    }
}

/// `elabAppLValsAux.loop namedArgs args expectedType? explicit ellipsis f lvals`: the field
/// accesses applied one by one, then the arguments.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppLValsAux.loop", boxed)]
pub fn elab_app_lvals_aux_loop(
    m: &mut TermM<'_>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    f: Expr,
    lvals: List<LVal>,
) -> Result<Expr> {
    {
        use lean_types::ProdApi;
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::elab::term::term_elab_m::LValView;
        let (mut f, mut lvals) = (f, lvals);
        loop {
            let (lval, rest) = match lvals.view() {
                lean_types::containers::ListView::Nil => {
                    return elab_app_args(
                        m,
                        f,
                        named_args,
                        args,
                        expected_type_q,
                        explicit,
                        ellipsis,
                        true,
                    );
                }
                lean_types::containers::ListView::Cons { head, tail } => {
                    (head.clone(), tail.clone())
                }
            };
            if let LValView::FieldName { r#ref, .. } = lval.view() {
                crate::elab::term::term_elab_m::add_dot_completion_info(
                    m,
                    r#ref.clone(),
                    f.clone(),
                    expected_type_q.clone(),
                )?;
            }
            let has_args = named_args.len() != 0 || args.len() != 0;
            let r = resolve_lval(m, f, lval.clone(), has_args)?;
            let (f1, lval_res) = (r.fst().clone(), r.snd().clone());
            let lref = crate::elab::term::term_elab_m::lval_get_ref(&lval);
            let last = rest.is_nil();
            match lval_res.view() {
                LValResolutionView::ProjIdx { struct_name, idx } => {
                    let p = mk_proj_and_check(m.inner_mut(), struct_name.clone(), idx.clone(), f1)?;
                    f = crate::elab::term::term_elab_m::add_term_info(
                        m,
                        lref,
                        p,
                        LOption::none(),
                        LOption::none(),
                        Name::anonymous(),
                        false,
                        false,
                        false,
                    )?;
                    lvals = rest;
                }
                LValResolutionView::ProjFn {
                    base_struct_name,
                    struct_name,
                    field_name,
                    levels,
                } => {
                    let fb = mk_base_projections(m, base_struct_name, struct_name.clone(), f1)?;
                    let env = m.inner().inner().with_state(|s| s.env().clone());
                    let info = crate::env::structure::get_field_info_q(
                        env,
                        base_struct_name.clone(),
                        field_name.clone(),
                    )
                    .get()
                    .cloned()
                    .expect("elabAppLValsAux: the field's info exists");
                    use lean_types::lean::structure::StructureFieldInfoApi;
                    let proj_fn_name = info.proj_fn().clone();
                    if crate::elab::term::term_elab_m::is_inaccessible_private_name(
                        m,
                        &proj_fn_name,
                    )? {
                        let msg = MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    MessageData::compose(
                                        text("Field `"),
                                        crate::data::vocab::message::message_of_name(
                                            field_name.clone(),
                                        ),
                                    ),
                                    text("` from structure `"),
                                ),
                                crate::data::vocab::message::message_of_name(struct_name.clone()),
                            ),
                            text("` is private"),
                        );
                        return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                            .map(|_| unreachable!("throwError returns no value"));
                    }
                    let levels = levels.clone();
                    let pf = proj_fn_name.clone();
                    let proj_fn = crate::elab::term::term_elab_m::with_ref(m, &lref, |m| {
                        crate::elab::term::term_elab_m::without_check_deprecated(m, |m| {
                            crate::elab::term::term_elab_m::mk_const(m, pf, levels)
                        })
                    })?;
                    check_deprecated_field(m, &lref, &proj_fn_name)?;
                    let proj_fn = add_proj_term_info_default(m, lref, proj_fn)?;
                    let induct = crate::elab::term::term_elab_m::get_const_info_induct(
                        m,
                        base_struct_name.clone(),
                    )?;
                    use lean_types::lean::declaration::InductiveValApi;
                    let named_arg = NamedArg::mk(
                        Syntax::missing(),
                        SELF.get().clone(),
                        Arg::expr(fb),
                        induct.num_params().clone(),
                    );
                    if last {
                        let named_args =
                            crate::elab::arg::add_named_arg(m.inner_mut(), named_args, named_arg)?;
                        return elab_app_args(
                            m,
                            proj_fn,
                            named_args,
                            args,
                            expected_type_q,
                            explicit,
                            ellipsis,
                            true,
                        );
                    }
                    f = elab_app_args(
                        m,
                        proj_fn,
                        LArray::from_vec(vec![named_arg]),
                        LArray::new(),
                        LOption::none(),
                        false,
                        false,
                        true,
                    )?;
                    lvals = rest;
                }
                LValResolutionView::Const {
                    base_struct_name,
                    struct_name,
                    const_name,
                    levels,
                } => {
                    let fb = if !name_beq(base_struct_name, struct_name) {
                        mk_base_projections(m, base_struct_name, struct_name.clone(), f1)?
                    } else {
                        f1
                    };
                    let (cn, lv) = (const_name.clone(), levels.clone());
                    let proj_fn = crate::elab::term::term_elab_m::with_ref(m, &lref, |m| {
                        crate::elab::term::term_elab_m::without_check_deprecated(m, |m| {
                            crate::elab::term::term_elab_m::mk_const(m, cn, lv)
                        })
                    })?;
                    check_deprecated_field(m, &lref, const_name)?;
                    let proj_fn = add_proj_term_info_default(m, lref, proj_fn)?;
                    if last {
                        let r = crate::elab::app::add_lval_arg(
                            m.inner_mut(),
                            base_struct_name.clone(),
                            fb,
                            args.clone(),
                            named_args.clone(),
                            proj_fn.clone(),
                            explicit,
                        )?;
                        return elab_app_args(
                            m,
                            proj_fn,
                            r.snd().clone(),
                            r.fst().clone(),
                            expected_type_q,
                            explicit,
                            ellipsis,
                            true,
                        );
                    }
                    let r = crate::elab::app::add_lval_arg(
                        m.inner_mut(),
                        base_struct_name.clone(),
                        fb,
                        LArray::new(),
                        LArray::new(),
                        proj_fn.clone(),
                        false,
                    )?;
                    f = elab_app_args(
                        m,
                        proj_fn,
                        r.snd().clone(),
                        r.fst().clone(),
                        LOption::none(),
                        false,
                        false,
                        true,
                    )?;
                    lvals = rest;
                }
                LValResolutionView::LocalRec { base_name, fvar } => {
                    let fvar = add_proj_term_info_default(m, lref, fvar.clone())?;
                    if last {
                        let r = crate::elab::app::add_lval_arg(
                            m.inner_mut(),
                            base_name.clone(),
                            f1,
                            args.clone(),
                            named_args.clone(),
                            fvar.clone(),
                            explicit,
                        )?;
                        return elab_app_args(
                            m,
                            fvar,
                            r.snd().clone(),
                            r.fst().clone(),
                            expected_type_q,
                            explicit,
                            ellipsis,
                            true,
                        );
                    }
                    let r = crate::elab::app::add_lval_arg(
                        m.inner_mut(),
                        base_name.clone(),
                        f1,
                        LArray::new(),
                        LArray::new(),
                        fvar.clone(),
                        false,
                    )?;
                    f = elab_app_args(
                        m,
                        fvar,
                        r.snd().clone(),
                        r.fst().clone(),
                        LOption::none(),
                        false,
                        false,
                        true,
                    )?;
                    lvals = rest;
                }
                _ => unreachable!("LValResolution has four constructors"),
            }
        }
    }
}

/// `elabAppLValsAux namedArgs args expectedType? explicit ellipsis f lvals`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppLValsAux", boxed)]
pub fn elab_app_lvals_aux(
    m: &mut TermM<'_>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    f: Expr,
    lvals: List<LVal>,
) -> Result<Expr> {
    elab_app_lvals_aux_loop(
        m,
        named_args,
        args,
        expected_type_q,
        explicit,
        ellipsis,
        f,
        lvals,
    )
}

/// `elabAppLVals f lvals namedArgs args expectedType? explicit ellipsis`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppLVals", boxed)]
pub fn elab_app_lvals(
    m: &mut TermM<'_>,
    f: Expr,
    lvals: List<LVal>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
) -> Result<Expr> {
    elab_app_lvals_aux_loop(
        m,
        named_args,
        args,
        expected_type_q,
        explicit,
        ellipsis,
        f,
        lvals,
    )
}

/// `elabExplicitUnivs lvls`: the universe levels of `.{u, v}`.
#[lean_obj::lean_export("Lean.Elab.Term.elabExplicitUnivs", boxed)]
pub fn elab_explicit_univs(
    m: &mut TermM<'_>,
    lvls: &LArray<Syntax>,
) -> Result<List<lean_types::lean::level::Level>> {
    let items: Vec<Syntax> = lvls.iter().cloned().collect();
    let mut out = Vec::with_capacity(items.len());
    // `foldrM`: the last level is elaborated first.
    for stx in items.into_iter().rev() {
        out.push(crate::elab::term::term_elab_m::elab_level(m, stx)?);
    }
    out.reverse();
    Ok(List::from_vec(out))
}

/// `elabAppFnResolutions fRef fns lvals namedArgs args expectedType? explicit ellipsis overloaded
/// acc forceTermInfo isDotIdent`: one `observing` candidate per resolution of the function's name,
/// its trailing name components turned into field accesses (a leading-dot identifier's
/// deprecation reported by `checkDeprecatedDotIdent`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFnResolutions", boxed)]
pub fn elab_app_fn_resolutions(
    m: &mut TermM<'_>,
    f_ref: Syntax,
    fns: List<
        lean_types::Prod<
            Expr,
            lean_types::Prod<
                Syntax,
                lean_types::Prod<List<Syntax>, List<lean_types::lean::level::Level>>,
            >,
        >,
    >,
    lvals: List<LVal>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    overloaded: bool,
    acc: LArray<Obj>,
    force_term_info: bool,
    is_dot_ident: bool,
) -> Result<LArray<Obj>> {
    use lean_types::ProdApi;
    use lean_types::lean::elab::term::term_elab_m::{ContextApi as _, LValApi};
    let n_fns = fns.iter().count();
    let overloaded = overloaded || n_fns > 1;
    let ctx = m.ctx().clone();
    let err_to_sorry = n_fns == 1 && ctx.err_to_sorry();
    let ctx = ctx.with_err_to_sorry(err_to_sorry);
    m.with_ctx(&ctx, |m| {
        let mut acc = acc;
        for r in fns.iter() {
            let f = r.fst().clone();
            let f_ident = r.snd().fst().clone();
            let fields = r.snd().snd().fst().clone();
            let proj_levels = r.snd().snd().snd().clone();
            let fields_v: Vec<Syntax> = fields.iter().cloned().collect();
            let last_idx = fields_v.len().saturating_sub(1);
            let mut lvals2: Vec<LVal> = Vec::with_capacity(fields_v.len());
            for (idx, field) in fields_v.iter().enumerate() {
                let suffix_q = if idx == 0 {
                    LOption::some(crate::elab::app::elab_app_fn_resolutions_to_name(
                        fields.clone(),
                    ))
                } else {
                    LOption::none()
                };
                let levels = if idx == last_idx {
                    proj_levels.clone()
                } else {
                    List::from_vec(vec![])
                };
                let name = crate::data::data::name::get_string_bang(
                    &slean_init::core_data::init::prelude::syntax_get_id(field),
                );
                lvals2.push(LVal::field_name(
                    field.clone(),
                    name,
                    levels,
                    suffix_q,
                    f_ref.clone(),
                ));
            }
            lvals2.extend(lvals.iter().cloned());
            let all_lvals = List::from_vec(lvals2);
            let (na, aa, et) = (named_args.clone(), args.clone(), expected_type_q.clone());
            let x =
                Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
                    (|| -> Result<Obj> {
                        if is_dot_ident {
                            check_deprecated_dot_ident(m, &f_ident, &f)?;
                        } else {
                            crate::elab::term::term_elab_m::check_deprecated(m, &f_ident, &f)?;
                        }
                        let f = crate::elab::term::term_elab_m::add_term_info(
                            m,
                            f_ident.clone(),
                            f.clone(),
                            et.clone(),
                            LOption::none(),
                            Name::anonymous(),
                            false,
                            force_term_info,
                            false,
                        )?;
                        let e = elab_app_lvals(
                            m,
                            f,
                            all_lvals.clone(),
                            na.clone(),
                            aa.clone(),
                            et.clone(),
                            explicit,
                            ellipsis,
                        )?;
                        if overloaded {
                            Ok(crate::elab::term::term_elab_m::ensure_has_type(
                                m,
                                et.clone(),
                                e,
                                LOption::none(),
                                LOption::none(),
                            )?
                            .into_obj())
                        } else {
                            Ok(e.into_obj())
                        }
                    })()
                    .map_err(|e| e.into_obj())
                });
            let s = crate::elab::term::term_elab_m::observing(m, x.into_obj())?;
            acc = acc.push(s);
        }
        Ok(acc)
    })
}

/// A `TermElabResult`'s value and saved state when it is `.ok`.
fn term_result_ok(
    r: &Obj,
) -> Option<(
    Expr,
    lean_types::lean::elab::term::term_elab_m::TermSavedState,
)> {
    let c = r.ctor()?;
    if c.tag() != 0 {
        return None;
    }
    Some((
        Expr::from_obj(c.field(0).clone()),
        lean_types::lean::elab::term::term_elab_m::TermSavedState::from_obj(c.field(1).clone()),
    ))
}

/// `try x catch _ => false` in `TermElabM` (interrupts and runtime exceptions propagate).
fn try_or_false(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> Result<bool>) -> Result<bool> {
    match x(m) {
        Ok(b) => Ok(b),
        Err(e)
            if crate::env::exception::is_interrupt(&e)
                || crate::env::core_m::is_runtime(e.clone()) =>
        {
            Err(e)
        }
        Err(_) => Ok(false),
    }
}

/// `getSuccesses candidates`: the successful candidates, narrowed (when more than one) to those
/// whose result is not a pending coercion, then to those whose pending problems all resolve.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.getSuccesses", boxed)]
pub fn get_successes(m: &mut TermM<'_>, candidates: &LArray<Obj>) -> Result<LArray<Obj>> {
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    use lean_types::lean::elab::term::term_elab_m::{
        SyntheticMVarDeclApi as _, SyntheticMVarKindView,
    };
    let r1: Vec<Obj> = candidates
        .iter()
        .filter(|c| term_result_ok(c).is_some())
        .cloned()
        .collect();
    if r1.len() <= 1 {
        return Ok(LArray::from_vec(r1));
    }
    let mut r2 = Vec::new();
    for c in candidates.iter() {
        let Some((e, s)) = term_result_ok(c) else {
            continue;
        };
        let keep = if is_mvar_expr(&e) {
            try_or_false(m, |m| {
                crate::elab::term::term_elab_m::saved_state_restore(m, s, false)?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                    m,
                    PostponeBehavior::Yes,
                    false,
                )?;
                let e = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                    m, e,
                )?);
                if is_mvar_expr(&e) {
                    if let Some(decl) = crate::elab::term::term_elab_m::get_synthetic_mvar_decl_q(
                        m,
                        &mvar_id_of(&e),
                    )?
                    .get()
                    {
                        if matches!(decl.kind().view(), SyntheticMVarKindView::Coe { .. }) {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            })?
        } else {
            true
        };
        if keep {
            r2.push(c.clone());
        }
    }
    if r2.is_empty() {
        return Ok(LArray::from_vec(r1));
    }
    if r2.len() == 1 {
        return Ok(LArray::from_vec(r2));
    }
    let mut r3 = Vec::new();
    for c in candidates.iter() {
        let Some((_, s)) = term_result_ok(c) else {
            continue;
        };
        let keep = try_or_false(m, |m| {
            crate::elab::term::term_elab_m::saved_state_restore(m, s, false)?;
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                m,
                PostponeBehavior::No,
                false,
            )?;
            Ok(true)
        })?;
        if keep {
            r3.push(c.clone());
        }
    }
    if r3.is_empty() {
        return Ok(LArray::from_vec(r1));
    }
    Ok(LArray::from_vec(r3))
}

fn is_mvar_expr(e: &Expr) -> bool {
    matches!(e.view(), lean_types::lean::expr::ExprView::Mvar { .. })
}

/// `elabAppFnId fIdent fExplicitUnivs lvals namedArgs args expectedType? explicit ellipsis
/// overloaded acc`: the candidates for an identifier in function position, one per resolution.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFnId", boxed)]
pub fn elab_app_fn_id(
    m: &mut TermM<'_>,
    f_ident: Syntax,
    f_explicit_univs: List<lean_types::lean::level::Level>,
    lvals: List<LVal>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    overloaded: bool,
    acc: LArray<Obj>,
) -> Result<LArray<Obj>> {
    use lean_types::ProdApi;
    let (fi, et) = (f_ident.clone(), expected_type_q.clone());
    let r = crate::elab::term::term_elab_m::with_ref(m, &f_ident, move |m| {
        crate::elab::term::term_elab_m::resolve_name_prime(m, fi, f_explicit_univs, et)
    })?;
    let (n, f_res) = (r.fst().clone(), r.snd().clone());
    if f_res.is_nil() {
        crate::elab::app::elab_app_fn_id_throw_unknown_id_with_suggestions(m, &f_ident, n)?;
    }
    elab_app_fn_resolutions(
        m,
        f_ident,
        f_res,
        lvals,
        named_args,
        args,
        expected_type_q,
        explicit,
        ellipsis,
        overloaded,
        acc,
        false,
        false,
    )
}

// ---------------------------------------------------------------------------------------------
// Base-name matching, choice resolution info and overload failures.

/// `withTransparency mode x` in `MetaM` (a new context unless the mode is already `mode`).
pub(crate) fn with_transparency_m<R>(
    m: &mut MetaM<'_>,
    mode: lean_types::init::meta_types::TransparencyMode,
    f: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::meta::basic::{ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _};
    let ctx = m.ctx().clone();
    if ctx.keyed_config().config().transparency() == mode {
        return f(m);
    }
    let kc = crate::meta::basic_state::exports::config_with_key_set_transparency(
        lean_types::init::meta_types::TransparencyMode::from_repr(mode as u8),
        ctx.keyed_config().clone(),
    );
    let ctx = ctx.with_keyed_config(kc);
    m.with_ctx(&ctx, f)
}

static FUNCTION: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Function"]));

/// `typeMatchesBaseName type baseName`: whether `type` (unfolded with instance transparency) is
/// an application of `baseName` (`Function`: a pi type).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.typeMatchesBaseName", boxed)]
pub fn type_matches_base_name(m: &mut MetaM<'_>, ty: Expr, base_name: &Name) -> Result<bool> {
    with_transparency_m(
        m,
        lean_types::init::meta_types::TransparencyMode::Instances,
        |m| {
            if lean_types::externs::init::prelude::name_beq(base_name, FUNCTION.get()) {
                let w = crate::meta::whnf::exports::whnf_imp(m, ty)?;
                return Ok(crate::data::vocab::expr::is_forall(&w));
            }
            if crate::data::vocab::expr::is_app_of(
                &crate::data::vocab::expr2::cleanup_annotations(ty.clone()),
                base_name,
            ) {
                return Ok(true);
            }
            let ty = crate::meta::whnf::exports::whnf_core(m, ty)?;
            if crate::data::vocab::expr::is_app_of(&ty, base_name) {
                return Ok(true);
            }
            match crate::meta::whnf::exports::unfold_definition_q(m, ty, false)?
                .get()
                .cloned()
            {
                Some(t) => type_matches_base_name(m, t, base_name),
                None => Ok(false),
            }
        },
    )
}

/// `addChoiceResolutionInfo choiceStx chosenAltIdx r`: a successful candidate records which
/// alternative of the choice node it stems from (when info trees are enabled).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.addChoiceResolutionInfo")]
pub fn add_choice_resolution_info(choice_stx: Syntax, chosen_alt_idx: Nat, r: Obj) -> Obj {
    let _ = (&choice_stx, &chosen_alt_idx);

    {
        use lean_types::lean::core_m::{SavedStateApi as _, StateApi as _};
        use lean_types::lean::elab::info_tree::types::{
            ChoiceResolutionInfo, ChoiceResolutionInfoApi, Info, InfoApi, InfoStateApi, InfoTree,
            InfoTreeApi,
        };
        use lean_types::lean::elab::term::term_elab_m::TermSavedStateApi;
        use lean_types::lean::meta::basic::SavedStateApi as _;
        let Some((e, s)) = term_result_ok(&r) else {
            return r;
        };
        let meta = s.meta().clone();
        let core = meta.core().clone();
        let st = core.to_state().clone();
        let info_state = st.info_state().clone();
        if !info_state.enabled() {
            return r;
        }
        let tree = InfoTree::node(
            Info::of_choice_resolution_info(ChoiceResolutionInfo::mk(choice_stx, chosen_alt_idx)),
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        );
        let trees = crate::data::data::persistent_array::push(info_state.trees().clone(), tree);
        let st = st.with_info_state(info_state.with_trees(trees));
        let s = s.with_meta(meta.with_core(core.with_to_state(st)));
        use lean_types::init::prelude::{Result as EResult, ResultApi};
        EResult::<Exception, lean_types::lean::elab::term::term_elab_m::TermSavedState, Expr>::ok(
            e, s,
        )
    }
    .into_obj()
}

/// `elabExplicit`: `@f`: an identifier, projection or dotted identifier elaborated as an atom
/// (with explicit arguments); any other term elaborated without implicit lambdas.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.explicit",
    decl = "Lean.Elab.Term.elabExplicit",
    lean_src = "Lean/Elab/App.lean:1511",
    range = "1511:30-1517:50",
    selection = "1511:34-1511:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabExplicit", boxed)]
pub fn elab_explicit(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let term = |s: &str| crate::elab::options::name_of(&["Lean", "Parser", "Term", s]);
    let ident = crate::elab::options::name_of(&["ident"]);
    let n = |i: u64| Nat::from_u64(i);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &term("explicit")) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let a = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1));
    let is = |s: &Syntax, k: &Name| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
    };
    // Whether `@a` names a constant (an atom); otherwise `Some(t)` is the term to elaborate.
    let atom: bool;
    let mut inner = a.clone();
    if is(&a, &ident) {
        atom = true;
    } else if is(&a, &term("explicitUniv")) {
        let b = slean_init::core_data::init::prelude::syntax_get_arg(&a, &n(0));
        atom = if is(&b, &ident) {
            true
        } else if is(&b, &term("proj")) {
            is(
                &slean_init::core_data::init::prelude::syntax_get_arg(&b, &n(2)),
                &ident,
            )
        } else if is(&b, &term("dotIdent")) {
            is(
                &slean_init::core_data::init::prelude::syntax_get_arg(&b, &n(1)),
                &ident,
            )
        } else {
            false
        };
    } else if is(&a, &term("proj")) {
        let c = slean_init::core_data::init::prelude::syntax_get_arg(&a, &n(2));
        atom = is(&c, &crate::elab::options::name_of(&["fieldIdx"])) || is(&c, &ident);
    } else if is(&a, &term("dotIdent")) {
        atom = is(
            &slean_init::core_data::init::prelude::syntax_get_arg(&a, &n(1)),
            &ident,
        );
    } else {
        atom = false;
        if is(&a, &term("paren")) {
            let p0 = slean_init::core_data::init::prelude::syntax_get_arg(&a, &n(0));
            if is(&p0, &term("hygienicLParen")) {
                let h = slean_init::core_data::init::prelude::syntax_get_arg(&p0, &n(1));
                if is(&h, &crate::elab::options::name_of(&["hygieneInfo"]))
                    && slean_init::core_data::init::prelude::syntax_matches_ident(
                        &slean_init::core_data::init::prelude::syntax_get_arg(&h, &n(0)),
                        &<Name as lean_types::init::prelude::NameApi>::anonymous(),
                    )
                {
                    inner = slean_init::core_data::init::prelude::syntax_get_arg(&a, &n(1));
                }
            }
        }
    }
    if atom {
        elab_atom(m, stx, expected_type_q)
    } else {
        crate::elab::term::term_elab_m::elab_term(m, inner, expected_type_q, true, false)
    }
}

/// `mkTupleHint.prodArity type`: the number of nested `Prod`s in `type`'s second components.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.mkTupleHint.prodArity", boxed)]
pub fn mk_tuple_hint_prod_arity(ty: &Expr) -> Nat {
    use lean_types::ProdApi;
    let mut n: u64 = 0;
    let mut t = ty.clone();
    while let Some(p) = crate::data::util::recognizers::prod_q(&t).get().cloned() {
        n += 1;
        t = p.snd().clone();
    }
    Nat::from_u64(n)
}

/// `getElabElimExprInfo elimExpr`: the motive position and the major parameter positions of an
/// `elab_as_elim` eliminator.
#[lean_obj::lean_export("Lean.Elab.Term.getElabElimExprInfo", boxed)]
pub fn get_elab_elim_expr_info(
    m: &mut MetaM<'_>,
    elim_expr: Expr,
) -> Result<lean_types::lean::elab::app::ElabElimInfo> {
    let cls = name_of(&["Elab", "app", "elab_as_elim"]);
    let elim_type = crate::meta::infer_type::exports::infer_type_imp(m, elim_expr.clone())?;
    let (e1, t1) = (elim_expr.clone(), elim_type.clone());
    crate::core::rt::trace::trace(m, &cls, move || {
        [
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "eliminator ",
            )),
            crate::data::vocab::message_format::indent_expr_port(e1),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "\nhas type",
            )),
            crate::data::vocab::message_format::indent_expr_port(t1),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty")
    })?;
    let (e2, t2) = (elim_expr, elim_type.clone());
    let k = Closure::from_monadic_fn_local::<MetaFamily>(2, move |m, args| {
        let xs = LArray::<Expr>::from_obj(args[0].clone());
        let ty = Expr::from_obj(args[1].clone());
        elab_elim_expr_info_body(m, &e2, &t2, xs, ty)
            .map(Value::into_obj)
            .map_err(|e| e.into_obj())
    });
    let r = crate::elab::term::term_elab_m::meta_forall_telescope_reducing(
        m,
        elim_type,
        k.into_obj(),
        false,
        false,
    )?;
    Ok(lean_types::lean::elab::app::ElabElimInfo::from_obj(r))
}

/// The body of `getElabElimExprInfo` under the eliminator's parameters `xs`.
fn elab_elim_expr_info_body(
    m: &mut MetaM<'_>,
    elim_expr: &Expr,
    elim_type: &Expr,
    xs: LArray<Expr>,
    ty: Expr,
) -> Result<lean_types::lean::elab::app::ElabElimInfo> {
    use lean_types::lean::elab::app::{ElabElimInfo, ElabElimInfoApi};
    use lean_types::lean::expr::{FVarId, FVarIdApi as _};
    use lean_types::lean::util::collect_f_vars::StateApi as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let cls = name_of(&["Elab", "app", "elab_as_elim"]);
    let throw = |m: &mut MetaM<'_>, s: &str, e: Expr| -> Result<ElabElimInfo> {
        let msg = MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(s)),
            crate::data::vocab::message_format::indent_expr_port(e),
        );
        crate::elab::app::throw_error_meta_spec(
            m,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg)),
        )?;
        unreachable!("throwError returns no value")
    };
    let motive = crate::data::vocab::expr::get_app_fn(&ty);
    let motive_args = crate::data::vocab::expr::get_app_args(ty.clone());
    if !(crate::data::vocab::expr::is_fvar(&motive) && !motive_args.is_empty()) {
        return throw(m, "unexpected eliminator resulting type", ty);
    }
    let motive_type = crate::meta::infer_type::exports::infer_type_imp(m, motive.clone())?;
    let (n_args, mt) = (motive_args.len(), motive_type.clone());
    let check = Closure::from_monadic_fn_local::<MetaFamily>(2, move |m, args| {
        let params = LArray::<Expr>::from_obj(args[0].clone());
        let result = Expr::from_obj(args[1].clone());
        let fail = |m: &mut MetaM<'_>, s: &str| -> core::result::Result<Obj, Obj> {
            let msg = MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(s)),
                crate::data::vocab::message_format::indent_expr_port(mt.clone()),
            );
            match crate::elab::app::throw_error_meta_spec(
                m,
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg)),
            ) {
                Ok(_) => unreachable!("throwError returns no value"),
                Err(e) => Err(e.into_obj()),
            }
        };
        if params.len() != n_args {
            return fail(m, "unexpected number of arguments at motive type");
        }
        if !crate::data::vocab::expr::is_sort(&result) {
            return fail(m, "motive result type must be a sort");
        }
        Ok(Obj::boxed(0))
    });
    crate::elab::term::term_elab_m::meta_forall_telescope_reducing(
        m,
        motive_type,
        check.into_obj(),
        false,
        false,
    )?;
    let Some(motive_pos) = xs
        .iter()
        .position(|x| slean_leanobj::expr_eq::expr_eqv(x, &motive))
    else {
        return throw(m, "unexpected eliminator type", elim_type.clone());
    };
    // The transitive closure of the free variables in the motive's arguments.
    let mut s = crate::meta::imports::collect_fvars_state_default();
    for a in motive_args.iter() {
        s = crate::data::util::collect_fvars::collect_fvars(s, a.clone());
    }
    let fvar_cmp =
        |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name());
    for x in xs.iter().collect::<Vec<_>>().into_iter().rev() {
        if s.fvar_set()
            .contains(fvar_cmp, &crate::data::vocab::expr::fvar_id_bang(x))
        {
            let x_ty = crate::meta::infer_type::exports::infer_type_imp(m, x.clone())?;
            s = crate::data::util::collect_fvars::collect_fvars(s, x_ty);
        }
    }
    let fvar_set = s.fvar_set().clone();
    let mut majors = Vec::new();
    for (i, x) in xs.iter().enumerate() {
        if i == motive_pos {
            continue;
        }
        let fvar = crate::data::vocab::expr::fvar_id_bang(x);
        let x_ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar.clone())?;
        let not_first_order = Closure::from_fn(1, |args| {
            let e = Expr::cast_ref(&args[0]);
            let r = crate::data::vocab::expr::is_app(e)
                && !crate::data::vocab::expr::is_const(&crate::data::vocab::expr::get_app_fn(e));
            Obj::boxed(r as usize)
        });
        let fs = fvar_set.clone();
        let mentions_motive_fvar = Closure::from_fn_local(1, move |args| {
            let e = Expr::cast_ref(&args[0]);
            let r = crate::data::vocab::expr::is_fvar(e)
                && fs.contains(fvar_cmp, &crate::data::vocab::expr::fvar_id_bang(e));
            Obj::boxed(r as usize)
        });
        let first_order = crate::data::util::find_expr::find_q(&not_first_order.into_obj(), &x_ty)
            .get()
            .is_none();
        if fvar_set.contains(fvar_cmp, &fvar)
            || (first_order
                && crate::data::util::find_expr::find_q(&mentions_motive_fvar.into_obj(), &x_ty)
                    .get()
                    .is_some())
        {
            majors.push(Nat::from_u64(i as u64));
        }
    }
    let nat_msg = |n: usize| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
    };
    crate::core::rt::trace::trace(m, &cls, move || {
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "motivePos: ",
            )),
            nat_msg(motive_pos),
        )
    })?;
    let majors_msg: Vec<MessageData> = majors
        .iter()
        .map(|n| nat_msg(n.to_u64().unwrap_or(0) as usize))
        .collect();
    crate::core::rt::trace::trace(m, &cls, move || {
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "majorsPos: ",
            )),
            crate::data::vocab::message::message_of_list(List::from_vec(majors_msg)),
        )
    })?;
    Ok(ElabElimInfo::mk(
        elim_expr.clone(),
        elim_type.clone(),
        Nat::from_u64(motive_pos as u64),
        LArray::from_vec(majors),
    ))
}

/// `elabAppFnResolutions.toName fields` (private in Lean): the dotted name the field syntaxes
/// spell, each component its identifier's string.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFnResolutions.toName")]
pub fn elab_app_fn_resolutions_to_name(fields: List<lean_types::init::prelude::Syntax>) -> Name {
    elab_app_fn_resolutions_to_name_go(&List::from_vec(
        fields
            .iter()
            .cloned()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect(),
    ))
}

/// `elabAppFnResolutions.toName.go`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFnResolutions.toName.go",
    boxed
)]
pub fn elab_app_fn_resolutions_to_name_go(
    fields: &List<lean_types::init::prelude::Syntax>,
) -> Name {
    let mut out = <Name as lean_types::init::prelude::NameApi>::anonymous();
    for field in fields.iter().collect::<Vec<_>>().into_iter().rev() {
        let s = slean_init::core_data::init::data::to_string::name::name_to_string(
            slean_init::core_data::init::prelude::syntax_get_id(field),
            true,
        );
        out = slean_init::core_data::init::prelude::name_mk_str(out, s);
    }
    out
}

/// `addLValArg.funMsg fPreCoercion? f` (private in Lean): the function named for a field notation
/// error (and what it was coerced from).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.addLValArg.funMsg", boxed)]
pub fn add_lval_arg_fun_msg(f_pre_coercion_q: &LOption<Expr>, f: &Expr) -> MessageData {
    let msg = |e: &Expr| -> MessageData {
        let e = crate::data::vocab::expr3::eta(crate::data::vocab::expr::get_app_fn(e));
        let tick =
            || crate::data::vocab::message_format::string_to_message_data_port(LString::new("`"));
        let inner = match e.view() {
            lean_types::lean::expr::ExprView::Const { decl_name, .. } => {
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
            }
            _ => crate::data::vocab::message_format::of_expr_port(e.clone()),
        };
        MessageData::compose(MessageData::compose(tick(), inner), tick())
    };
    match f_pre_coercion_q.get() {
        Some(pre) => MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    msg(f),
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        " (coerced from ",
                    )),
                ),
                msg(pre),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(")")),
        ),
        None => msg(f),
    }
}

/// `addLValArg.throwUnusableParameter fPreCoercion? f allowNamed xDecl` (private in Lean): the
/// error for a field notation whose target parameter cannot be used.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.addLValArg.throwUnusableParameter",
    boxed,
    types(ret = "()")
)]
pub fn add_lval_arg_throw_unusable_parameter(
    m: &mut MetaM<'_>,
    f_pre_coercion_q: &LOption<Expr>,
    f: &Expr,
    allow_named: bool,
    x_decl: lean_types::lean::metavar_context::MetavarDecl,
) -> Result<Obj> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let fmsg = add_lval_arg_fun_msg(f_pre_coercion_q, f);
    let user_name = x_decl.user_name().clone();
    let hygienic = slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name);
    let note_msg = if !allow_named && !hygienic {
        crate::data::vocab::message::message_note(MessageData::compose(
            MessageData::compose(
                text("Field notation cannot refer to parameter `"),
                crate::data::vocab::message::message_of_name(user_name),
            ),
            text("` by name because that constant was coerced to a function"),
        ))
    } else if allow_named {
        let param = if hygienic {
            crate::lean_globals::lean::message::NIL.get().clone()
        } else {
            MessageData::compose(
                MessageData::compose(
                    text(" `"),
                    crate::data::vocab::message::message_of_name(user_name),
                ),
                text("`"),
            )
        };
        crate::data::vocab::message::message_note(MessageData::compose(
            MessageData::compose(text("The parameter"), param),
            text(
                " cannot be referred to by name because that function has a preceding parameter of the same name",
            ),
        ))
    } else {
        crate::lean_globals::lean::message::NIL.get().clone()
    };
    let extra = if allow_named {
        text(" or changing the parameter names of the function to avoid this conflict")
    } else {
        crate::lean_globals::lean::message::NIL.get().clone()
    };
    let hint = crate::data::vocab::message::message_hint_prime(MessageData::compose(
        text(
            "Consider rewriting this application without field notation (e.g., `C.f x` instead of `x.f`)",
        ),
        extra,
    ));
    let msg = [
        text("Invalid field notation: "),
        fmsg,
        text(" has a parameter with expected type"),
        crate::data::vocab::message_format::indent_expr_port(x_decl.r#type().clone()),
        text("\nbut it cannot be used"),
        note_msg,
        hint,
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    crate::elab::app::throw_error_meta_spec(
        m,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg)),
    )
}

/// `elabAppAux f namedArgs args ellipsis expectedType?` (private in Lean): the application
/// elaborated; with several successful interpretations, an ambiguity error (their info trees kept
/// under a choice node), with none, the merged failures.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppAux", boxed)]
pub fn elab_app_aux(
    m: &mut TermM<'_>,
    f: lean_types::init::prelude::Syntax,
    named_args: LArray<NamedArg>,
    args: LArray<lean_types::lean::elab::arg::Arg>,
    ellipsis: bool,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ChoiceInfo, ElabInfo, ElabInfoApi, Info, InfoApi,
    };
    let candidates = elab_app_fn(
        m,
        f.clone(),
        List::nil(),
        named_args,
        args,
        expected_type_q.clone(),
        false,
        ellipsis,
        false,
        LArray::new(),
    )?;
    if candidates.len() == 1 {
        return crate::elab::term::term_elab_m::apply_result(
            m,
            candidates.iter().next().cloned().expect("one candidate"),
        )
        .map(Expr::from_obj);
    }
    let successes = get_successes(m, &candidates)?;
    if successes.len() == 1 {
        return crate::elab::term::term_elab_m::apply_result(
            m,
            successes.iter().next().cloned().expect("one success"),
        )
        .map(Expr::from_obj);
    }
    if successes.is_empty() {
        let f2 = f.clone();
        return ::lean_obj::retype_result(crate::elab::term::term_elab_m::with_ref(
            m,
            &f2,
            move |m| crate::elab::app::merge_failures(m, candidates.clone()),
        ));
    }
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let anonymous = <Name as lean_types::init::prelude::NameApi>::anonymous();
    let (et, f3) = (expected_type_q, f);
    let body = move |m: &mut TermM<'_>| -> Result<Expr> {
        let mut msgs = Vec::new();
        for success in successes.iter() {
            let (tree_q, msg) = ambiguous_candidate_info(m, success, &et)?;
            if let Some(tree) = tree_q {
                crate::elab::info_tree::main::push_info_tree(m, tree);
            }
            msgs.push(msg);
        }
        let msg = [
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Ambiguous term",
            )),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
                f3.clone(),
            )),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "\nPossible interpretations:",
            )),
            crate::data::vocab::message_format::to_message_list(LArray::from_vec(msgs)),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty");
        crate::elab::app::throw_error_at_term_spec(
            m,
            ::lean_obj::retype_ref(&f3),
            ::lean_obj::retype(msg),
        )?;
        unreachable!("throwErrorAt returns no value")
    };
    crate::elab::info_tree::main::with_info_context(m, body, move |_m| {
        Ok(Info::of_choice_info(ChoiceInfo::from_obj(
            ElabInfo::mk(anonymous, r#ref).into_obj(),
        )))
    })
}

/// One successful interpretation of an ambiguous application: its message `e : type` and its info
/// trees (choice resolutions dropped) under a context and partial-term node, computed in the
/// candidate's state without keeping it.
fn ambiguous_candidate_info(
    m: &mut TermM<'_>,
    success: &Obj,
    expected_type_q: &LOption<Expr>,
) -> Result<(
    Option<lean_types::lean::elab::info_tree::types::InfoTree>,
    MessageData,
)> {
    use lean_types::init::prelude::ResultView;
    use lean_types::lean::core_m::{ContextApi as _, SavedStateApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi, ElabInfo, ElabInfoApi, Info, InfoApi,
        InfoStateApi as _, InfoTree, InfoTreeApi, InfoTreeView, InfoView, PartialContextInfo,
        PartialContextInfoApi, PartialTermInfo, PartialTermInfoApi,
    };
    use lean_types::lean::elab::term::term_elab_m::{TermSavedState, TermSavedStateApi as _};
    use lean_types::lean::meta::basic::SavedStateApi as _;
    let r = lean_types::init::prelude::Result::<Exception, TermSavedState, Expr>::from_obj(
        success.clone(),
    );
    let (e, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        _ => unreachable!("getSuccesses keeps successes only"),
    };
    let saved = crate::elab::term::term_elab_m::save_state(m)?;
    let out = (|| -> Result<(Option<InfoTree>, MessageData)> {
        crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), false)?;
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
        let msg = MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::of_expr_port(e.clone()),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " : ",
                )),
            ),
            crate::data::vocab::message_format::of_expr_port(ty),
        );
        let msg = crate::elab::term::term_elab_m::add_message_context_full(m.inner_mut(), msg);
        let all = crate::data::data::persistent_array::to_array(
            s.meta().core().to_state().info_state().trees(),
        );
        let kept: Vec<InfoTree> = all
            .iter()
            .filter(|t| {
                let _ = t;

                    !matches!(t.view(), InfoTreeView::Node { i, .. } if matches!(i.view(), InfoView::OfChoiceResolutionInfo { .. }))

            })
            .cloned()
            .collect();
        if kept.is_empty() {
            return Ok((None, msg));
        }
        let cold = m.inner().inner().ctx().to_cold().clone();
        let (env, ngen) = m
            .inner()
            .inner()
            .with_state(|s| (s.env().clone(), s.ngen().clone()));
        let mctx = m.inner().with_state(|s| {
            use lean_types::lean::meta::basic::StateApi as _;
            s.mctx().clone()
        });
        use lean_types::lean::core_m::ColdApi as _;
        let ctx = CommandContextInfo::mk(
            env,
            LOption::none(),
            cold.file_map().clone(),
            mctx,
            cold.options().clone(),
            cold.curr_namespace().clone(),
            cold.open_decls().clone(),
            ngen,
        );
        let r#ref = m.inner().inner().ctx().r#ref().clone();
        let lctx = m.inner().ctx().lctx().clone();
        let anonymous = <Name as lean_types::init::prelude::NameApi>::anonymous();
        let node = InfoTree::node(
            Info::of_partial_term_info(PartialTermInfo::mk(
                ElabInfo::mk(anonymous, r#ref),
                lctx,
                expected_type_q.clone(),
            )),
            lean_obj::retype(crate::data::data::persistent_array::list_to_p_array(
                lean_obj::retype(List::from_vec(kept)),
            )),
        );
        Ok((
            Some(InfoTree::context(
                PartialContextInfo::command_ctx(ctx),
                node,
            )),
            msg,
        ))
    })();
    crate::elab::term::term_elab_m::saved_state_restore(m, saved, false)?;
    out
}

/// `findMethod? structName fieldName` (private in Lean): the structure in `structName`'s
/// resolution order whose namespace has a declaration `fieldName` (and that declaration).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.findMethod?", boxed)]
pub fn find_method_q(
    m: &mut MetaM<'_>,
    struct_name: Name,
    field_name: Name,
) -> Result<LOption<lean_types::Prod<Name, Name>>> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().with_state(|s| s.env().clone());
    if let Some(r) = find_method_in(m, &struct_name, &field_name)? {
        return Ok(LOption::some(r));
    }
    let order = if crate::env::structure::is_structure(env, struct_name.clone()) {
        crate::env::structure::direct::get_structure_resolution_order(m, &struct_name)
    } else {
        LArray::from_vec(vec![struct_name])
    };
    for ns in order.iter().skip(1) {
        if let Some(r) = find_method_in(m, ns, &field_name)? {
            return Ok(LOption::some(r));
        }
    }
    Ok(LOption::none())
}

/// `findMethod?.find? structName'`: the unique declaration `structName'.fieldName` (resolved
/// without the current namespace).
fn find_method_in(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    field_name: &Name,
) -> Result<Option<lean_types::Prod<Name, Name>>> {
    use lean_types::ProdApi as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let full = slean_init::core_data::init::prelude::name_append(
        crate::core::private_name::private_to_user_name(struct_name.clone()),
        field_name.clone(),
    );
    let core_ctx = m.inner().ctx().clone();
    let anonymous = <Name as lean_types::init::prelude::NameApi>::anonymous();
    let new_ctx = core_ctx
        .clone()
        .with_to_cold(core_ctx.to_cold().clone().with_curr_namespace(anonymous));
    let full2 = full.clone();
    let resolved = m.with_inner(
        |core| core.reborrow_with_ctx(&new_ctx),
        |meta| resolve_global_name(meta, &full2, true),
    )?;
    let candidates: Vec<Name> = resolved
        .iter()
        .filter(|p| p.snd().iter().next().is_none())
        .map(|p| p.fst().clone())
        .collect();
    match candidates.len() {
        0 => Ok(None),
        1 => Ok(Some(lean_types::Prod::new(
            struct_name.clone(),
            candidates[0].clone(),
        ))),
        _ => {
            let text = |s: &str| {
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
            };
            let shown = crate::data::vocab::message::message_join_sep(
                List::from_vec(
                    candidates
                        .into_iter()
                        .map(|c| {
                            MessageData::compose(
                                MessageData::compose(
                                    text("`"),
                                    crate::data::vocab::message_format::of_const_name_port(
                                        c, false,
                                    ),
                                ),
                                text("`"),
                            )
                        })
                        .collect(),
                ),
                text(", "),
            );
            let msg = [
                text("Field name `"),
                crate::data::vocab::message::message_of_name(field_name.clone()),
                text("` is ambiguous: `"),
                crate::data::vocab::message::message_of_name(full),
                text("` has possible interpretations "),
                shown,
            ]
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty");
            crate::elab::app::throw_error_meta_spec(
                m,
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg)),
            )?;
            unreachable!("throwError returns no value")
        }
    }
}

/// `elabAppArgs.elabAsElim?` (private in Lean): the eliminator info to elaborate `f args` with
/// when `f` is an `elab_as_elim` constant whose motive the arguments do not provide.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppArgs.elabAsElim?",
    boxed
)]
pub fn elab_app_args_elab_as_elim_q(
    m: &mut TermM<'_>,
    f: Expr,
    named_args: LArray<NamedArg>,
    args: LArray<lean_types::lean::elab::arg::Arg>,
    explicit: bool,
    ellipsis: bool,
) -> Result<LOption<lean_types::lean::elab::app::ElabElimInfo>> {
    use lean_types::lean::elab::app::{ElabElimInfo, ElabElimInfoApi as _};
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    if !m.ctx().heed_elab_as_elim() || explicit || ellipsis {
        return Ok(LOption::none());
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(LOption::none());
    };
    let decl_name = decl_name.clone();
    if !should_elab_as_elim(m.inner_mut().inner_mut(), decl_name.clone())? {
        return Ok(LOption::none());
    }
    let elim_info = get_elab_elim_info(m.inner_mut(), decl_name)?;
    let fty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), f)?;
    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(2, move |m, a| {
        let xs = LArray::<Expr>::from_obj(a[0].clone());
        let r = (|| -> Result<LOption<ElabElimInfo>> {
            let motive_pos = elim_info.motive_pos().to_u64().unwrap_or(u64::MAX) as usize;
            let mut args: Vec<lean_types::lean::elab::arg::Arg> = args.iter().cloned().collect();
            let mut args_from = 0usize;
            let mut named: List<NamedArg> = List::from_vec(named_args.iter().cloned().collect());
            let decl_of = |m: &mut TermM<'_>, x: &Expr| {
                let fvar_id = crate::data::vocab::expr::fvar_id_bang(x);
                crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id)
            };
            for x in xs.iter().take(motive_pos) {
                let decl = decl_of(m, x)?;
                if find_named_arg_q(&named, &crate::data::vocab::local_context::user_name(&decl))
                    .get()
                    .is_some()
                {
                    named = erase_named_arg(
                        named,
                        &crate::data::vocab::local_context::user_name(&decl),
                    );
                } else if (crate::data::vocab::local_context::binder_info(&decl) as u8) == 0 {
                    args_from = (args_from + 1).min(args.len());
                }
            }
            let rest = args.split_off(args_from);
            let Some(x) = xs.iter().nth(motive_pos) else {
                unreachable!("motivePos < xs.size by construction of the eliminator info")
            };
            let decl = decl_of(m, x)?;
            if find_named_arg_q(&named, &crate::data::vocab::local_context::user_name(&decl))
                .get()
                .is_some()
            {
                return Ok(LOption::none());
            }
            use lean_types::lean::elab::arg::ArgView;
            match (
                (crate::data::vocab::local_context::binder_info(&decl) as u8) == 0,
                rest.first().map(|a| a.view()),
            ) {
                (true, Some(ArgView::Expr { .. })) => Ok(LOption::none()),
                (true, Some(ArgView::Stx { val })) => {
                    if slean_init::core_data::init::prelude::syntax_is_of_kind(
                        val.clone(),
                        TERM_HOLE.get(),
                    ) {
                        Ok(LOption::some(elim_info.clone()))
                    } else {
                        Ok(LOption::none())
                    }
                }
                _ => Ok(LOption::some(elim_info.clone())),
            }
        })();
        r.map(Value::into_obj).map_err(|e| e.into_obj())
    });
    let r = crate::elab::term::term_elab_m::forall_telescope_reducing(
        m,
        fty,
        k.into_obj(),
        false,
        false,
    )?;
    Ok(LOption::from_obj(r))
}

/// `resolveLValAux e eType lval` (private in Lean): how the field notation `lval` applies to `e
/// : eType` (a projection function or index, a namespace function, or a local recursive
/// call), or the error explaining why it does not.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveLValAux", boxed)]
pub fn resolve_lval_aux(
    m: &mut TermM<'_>,
    e: Expr,
    e_type: Expr,
    lval: lean_types::lean::elab::term::term_elab_m::LVal,
) -> Result<lean_types::lean::elab::app::LValResolution> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstructorValApi as _, InductiveValApi as _,
    };
    use lean_types::lean::elab::app::{LValResolution, LValResolutionApi as _};
    use lean_types::lean::elab::term::term_elab_m::LValView;
    use lean_types::lean::expr::ExprView;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let nat = |n: &Nat| {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            &n.to_string(),
        ))
    };
    let cat = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    let inline =
        |t: &Expr| crate::data::vocab::message_inline::inline_expr(t.clone(), Nat::from_u64(30));
    let throw = |m: &mut TermM<'_>, msg: MessageData| -> Result<LValResolution> {
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    };
    let invalid_field = || name_of(&["lean", "invalidField"]);
    let throw_named = |m: &mut TermM<'_>, msg: MessageData| -> Result<LValResolution> {
        crate::elab::term::term_elab_m::throw_named_error::<Obj>(m, invalid_field(), msg)?;
        unreachable!("throwNamedError returns no value")
    };
    let throw_invalid_field_at = |m: &mut TermM<'_>,
                                  r: &Syntax,
                                  field: &LString,
                                  full: Name,
                                  decl_hint: Name|
     -> Result<LValResolution> {
        resolve_lval_aux_throw_invalid_field_at(
            m,
            e.clone(),
            e_type.clone(),
            r.clone(),
            field.clone(),
            full,
            decl_hint,
        )?;
        unreachable!("throwInvalidFieldAt returns no value")
    };
    let throw_unknown = |m: &mut TermM<'_>, c: Name, full_ref: &Syntax| -> Result<LValResolution> {
        crate::elab::identifier_suggestion::throw_unknown_name_with_suggestions(
            m,
            ::lean_obj::retype(c.clone()),
            ::lean_obj::retype(LString::new("constant")),
            ::lean_obj::retype(c),
            ::lean_obj::retype(LOption::some(full_ref.clone())),
            ::lean_obj::retype(crate::lean_globals::lean::message::NIL.get().clone()),
        )?;
        unreachable!("throwUnknownNameWithSuggestions returns no value")
    };
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let fn_head = crate::data::vocab::expr::get_app_fn(&e_type);
    match (fn_head.view(), lval.view()) {
        (
            ExprView::Const {
                decl_name: struct_name,
                ..
            },
            LValView::FieldIdx {
                r#ref,
                i: idx,
                levels,
            },
        ) => {
            let struct_name = struct_name.clone();
            if idx.to_u64() == Some(0) {
                return throw(m, text("Invalid projection: Index must be greater than 0"));
            }
            let fail_k = |m: &mut TermM<'_>| {
                let msg = cat(vec![
                    text(
                        "Invalid projection: Projections extract constructor fields for one-constructor inductive types. The expression",
                    ),
                    crate::data::vocab::message_format::indent_expr_port(e.clone()),
                    text("\nhas type"),
                    inline(&e_type),
                    text("which is not a one-constructor inductive type."),
                ]);
                throw(m, msg)
            };
            // `matchConstStructure eType.getAppFn failK fun _ _ ctorVal => ...`
            let ival =
                match crate::env::environment::find_q(env.clone(), struct_name.clone(), false)
                    .get()
                    .map(|c| c.view())
                {
                    Some(ConstantInfoView::InductInfo { val }) => val.clone(),
                    _ => return fail_k(m),
                };
            let ctors: Vec<Name> = ival.ctors().iter().cloned().collect();
            let [ctor] = ctors.as_slice() else {
                return fail_k(m);
            };
            let cinfo = crate::core::rt::monad_env::get_const_info_with(
                m,
                ctor.clone(),
                &mut crate::elab::term::term_elab_m::add_error_context,
            )?;
            let ConstantInfoView::CtorInfo { val: ctor_val } = cinfo.view() else {
                return fail_k(m);
            };
            let num_fields = ctor_val.num_fields().clone();
            let idx_u = idx.to_u64().unwrap_or(u64::MAX);
            let nf = num_fields.to_u64().unwrap_or(u64::MAX);
            if idx_u - 1 < nf {
                if crate::env::structure::is_structure(env.clone(), struct_name.clone()) {
                    let field_names =
                        crate::env::structure::get_structure_fields(env, struct_name.clone());
                    let field = field_names
                        .iter()
                        .nth((idx_u - 1) as usize)
                        .cloned()
                        .unwrap_or_else(<Name as lean_types::init::prelude::NameApi>::anonymous);
                    return Ok(LValResolution::proj_fn(
                        struct_name.clone(),
                        struct_name,
                        field,
                        levels.clone(),
                    ));
                }
                if levels.iter().next().is_some() {
                    let msg = cat(vec![
                        text(
                            "Invalid projection: Explicit universe levels are only supported for inductive types defined using the `structure` command. The expression",
                        ),
                        crate::data::vocab::message_format::indent_expr_port(e.clone()),
                        text("\nhas type"),
                        inline(&e_type),
                        text("which is not a `structure`."),
                    ]);
                    return throw(m, msg);
                }
                return Ok(LValResolution::proj_idx(
                    struct_name,
                    Nat::from_u64(idx_u - 1),
                ));
            }
            if nf == 0 {
                let msg = cat(vec![
                    text(
                        "Invalid projection: Projections extract constructor fields for one-constructor inductive types. The expression",
                    ),
                    crate::data::vocab::message_format::indent_expr_port(e.clone()),
                    text("\nhas type"),
                    inline(&e_type),
                    text("which has no fields."),
                ]);
                return throw(m, msg);
            }
            let tuple_hint =
                crate::elab::app::mk_tuple_hint(m, &e_type, idx.clone(), r#ref.clone())?;
            let valid = if nf == 1 {
                "the only valid index is 1".to_string()
            } else {
                format!("it must be between 1 and {nf}")
            };
            let note = cat(vec![
                text("The expression"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                text("\nhas type"),
                inline(&e_type),
                text("which has only "),
                nat(&num_fields),
                text(" field"),
                text(if nf == 1 { "" } else { "s" }),
            ]);
            let msg = cat(vec![
                text("Invalid projection: Index `"),
                nat(idx),
                text("` is invalid for this structure; "),
                text(&valid),
                text(""),
            ]);
            let msg = MessageData::compose(
                MessageData::compose(msg, crate::data::vocab::message::message_note(note)),
                tuple_hint,
            );
            throw(m, msg)
        }
        (
            ExprView::Const {
                decl_name: struct_name,
                ..
            },
            LValView::FieldName {
                r#ref,
                name: field_name,
                levels,
                ..
            },
        ) => {
            let struct_name = struct_name.clone();
            let (r#ref, field_name, levels) = (r#ref.clone(), field_name.clone(), levels.clone());
            crate::elab::term::term_elab_m::with_ref(m, &r#ref.clone(), |m| {
                let env = m.inner().inner().with_state(|s| s.env().clone());
                let simple = name_of(&[field_name.as_str()]);
                if crate::env::structure::is_structure(env.clone(), struct_name.clone()) {
                    if let Some(base) = crate::env::structure::find_field_q(
                        env.clone(),
                        struct_name.clone(),
                        &simple,
                    )
                    .get()
                    .cloned()
                    {
                        return Ok(LValResolution::proj_fn(base, struct_name, simple, levels));
                    }
                }
                let full_name = <Name as lean_types::init::prelude::NameApi>::str(
                    crate::core::private_name::private_to_user_name(struct_name.clone()),
                    field_name.clone(),
                );
                let lctx = m.inner().ctx().lctx().clone();
                let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<
                    lean_types::lean::expr::FVarId,
                    Name,
                >::from_obj(lctx.aux_decl_to_full_name().clone());
                let decls = crate::data::data::persistent_array::to_array(lctx.decls());
                for decl in decls.iter().filter_map(|d| d.get().cloned()) {
                    if !crate::data::vocab::local_context::is_aux_decl(&decl) {
                        continue;
                    }
                    use slean_rt::containers::tree_map::TreeMapExt as _;
                    let fvar_id = crate::data::vocab::local_context::fvar_id(&decl);
                    let qc = |a: &lean_types::lean::expr::FVarId,
                              b: &lean_types::lean::expr::FVarId| {
                        use lean_types::lean::expr::FVarIdApi as _;
                        slean_rt::containers::name::quick_cmp(a.name(), b.name())
                    };
                    let Some(decl_full) = aux.get(qc, &fvar_id).cloned() else {
                        continue;
                    };
                    if name_beq(
                        &full_name,
                        &crate::core::private_name::private_to_user_name(decl_full),
                    ) {
                        if levels.iter().next().is_some() {
                            crate::elab::term::term_elab_m::throw_invalid_explicit_universes_for_local(
                                m,
                                crate::data::vocab::local_context::to_expr(decl.clone()),
                            )?;
                            unreachable!("throwError returns no value");
                        }
                        return Ok(LValResolution::local_rec(
                            struct_name,
                            crate::data::vocab::local_context::to_expr(decl),
                        ));
                    }
                }
                if let Some(r) =
                    find_method_q(m.inner_mut(), struct_name.clone(), simple.clone())?.get()
                {
                    use lean_types::ProdApi as _;
                    return Ok(LValResolution::r#const(
                        r.fst().clone(),
                        struct_name,
                        r.snd().clone(),
                        levels,
                    ));
                }
                let mut decl_hint = <Name as lean_types::init::prelude::NameApi>::anonymous();
                if env.is_exporting() {
                    let (sn, sm) = (struct_name.clone(), simple.clone());
                    let act = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                        0,
                        move |m, _| {
                            find_method_q(m.inner_mut(), sn.clone(), sm.clone())
                                .map(Value::into_obj)
                                .map_err(|e| e.into_obj())
                        },
                    );
                    match crate::elab::app::without_exporting_typed(m, act.into_obj(), true) {
                        Ok(r) => {
                            use lean_types::ProdApi as _;
                            if let Some(p) =
                                LOption::<lean_types::Prod<Name, Name>>::from_obj(r).get()
                            {
                                decl_hint = p.snd().clone();
                            }
                        }
                        Err(ex) => {
                            if crate::env::exception::is_interrupt(&ex)
                                || crate::env::core_m::is_runtime(ex.clone())
                            {
                                return Err(ex);
                            }
                        }
                    }
                }
                throw_invalid_field_at(m, &r#ref, &field_name, full_name, decl_hint)
            })
        }
        (
            ExprView::ForallE { .. },
            LValView::FieldName {
                r#ref,
                name: field_name,
                levels,
                suffix_q,
                full_ref,
            },
        ) => {
            let function = name_of(&["Function"]);
            let full_name = <Name as lean_types::init::prelude::NameApi>::str(
                function.clone(),
                field_name.clone(),
            );
            if crate::env::environment::contains(env, full_name.clone(), false) {
                return Ok(LValResolution::r#const(
                    function.clone(),
                    function,
                    full_name,
                    levels.clone(),
                ));
            }
            match (
                crate::data::vocab::expr::get_app_fn(&e).view(),
                suffix_q.get(),
            ) {
                (ExprView::Const { decl_name: c, .. }, Some(suffix)) => {
                    let c = slean_init::core_data::init::prelude::name_append(
                        c.clone(),
                        suffix.clone(),
                    );
                    throw_unknown(m, c, full_ref)
                }
                _ => throw_invalid_field_at(
                    m,
                    r#ref,
                    field_name,
                    full_name,
                    <Name as lean_types::init::prelude::NameApi>::anonymous(),
                ),
            }
        }
        (ExprView::ForallE { .. }, LValView::FieldIdx { .. }) => {
            let msg = cat(vec![
                text("Invalid projection: Projections cannot be used on functions, and"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                text("\nhas function type"),
                crate::data::vocab::message_inline::inline_expr_trailing(
                    e_type.clone(),
                    Nat::from_u64(30),
                ),
            ]);
            throw(m, msg)
        }
        (
            ExprView::Mvar { .. },
            LValView::FieldName {
                name: field_name, ..
            },
        ) => {
            let opts = reverse_field_lookup(env, field_name.clone());
            let opts: Vec<Name> = opts.iter().cloned().collect();
            let hint = match opts.as_slice() {
                [] => crate::lean_globals::lean::message::NIL.get().clone(),
                [opt] => crate::data::vocab::message::message_hint_prime(cat(vec![
                    text("Consider replacing the field projection `."),
                    crate::data::vocab::message_format::string_to_message_data_port(
                        field_name.clone(),
                    ),
                    text("` with a call to the function `"),
                    crate::data::vocab::message_format::of_const_name_port(opt.clone(), false),
                    text("`."),
                ])),
                _ => {
                    let items = List::from_vec(
                        opts.iter()
                            .map(|o| {
                                crate::data::vocab::message::indent_d(cat(vec![
                                    text("• `"),
                                    crate::data::vocab::message_format::of_const_name_port(
                                        o.clone(),
                                        false,
                                    ),
                                    text("`"),
                                ]))
                            })
                            .collect(),
                    );
                    crate::data::vocab::message::message_hint_prime(MessageData::compose(
                        text(
                            "Consider replacing the field projection with a call to one of the following:",
                        ),
                        crate::data::vocab::message::message_join_sep(
                            items,
                            crate::lean_globals::lean::message::NIL.get().clone(),
                        ),
                    ))
                }
            };
            let msg = cat(vec![
                text("Invalid field notation: Type of"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                text("\nis not known; cannot resolve field `"),
                crate::data::vocab::message_format::string_to_message_data_port(field_name.clone()),
                text("`"),
            ]);
            throw_named(m, MessageData::compose(msg, hint))
        }
        (ExprView::Mvar { .. }, LValView::FieldIdx { i, .. }) => {
            let msg = cat(vec![
                text("Invalid projection: Type of"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                text("\nis not known; cannot resolve projection `"),
                nat(i),
                text("`"),
            ]);
            throw(m, msg)
        }
        (_, lv) => match (crate::data::vocab::expr::get_app_fn(&e).view(), lv) {
            (
                ExprView::Const { decl_name: c, .. },
                LValView::FieldName {
                    suffix_q, full_ref, ..
                },
            ) if suffix_q.get().is_some() => {
                let c = slean_init::core_data::init::prelude::name_append(
                    c.clone(),
                    suffix_q.get().cloned().expect("checked"),
                );
                throw_unknown(m, c, full_ref)
            }
            (_, LValView::FieldName { .. }) => {
                let msg = cat(vec![
                    text(
                        "Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression",
                    ),
                    crate::data::vocab::message_format::indent_expr_port(e.clone()),
                    text("\nhas type"),
                    inline(&e_type),
                    text("which does not have the necessary form."),
                ]);
                throw_named(m, msg)
            }
            _ => {
                let msg = cat(vec![
                    text(
                        "Invalid projection: Projection operates on types of the form `C ...` where C is a constant. The expression",
                    ),
                    crate::data::vocab::message_format::indent_expr_port(e.clone()),
                    text("\nhas type"),
                    inline(&e_type),
                    text("which does not have the necessary form."),
                ]);
                throw(m, msg)
            }
        },
    }
}

/// `ElabAppArgs.State.paramIdx s` (private in Lean): the index of the parameter being worked on.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.State.paramIdx",
    boxed
)]
pub fn elab_app_args_state_param_idx(s: &ElabAppArgsState) -> Nat {
    Nat::from_u64(s.f_args().len() as u64)
}

/// `ElabAppArgs.State.getFType s` (private in Lean): `s.fType` with its loose bound variables
/// instantiated by the arguments so far.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.State.getFType")]
pub fn elab_app_args_state_get_f_type(s: ElabAppArgsState) -> Expr {
    state_get_f_type(&s)
}

/// `ElabAppArgs.synthesizePendingAndNormalizeFunType` (private in Lean): pending instances and
/// synthetic metavariables synthesized; a non-function `f` coerced to a function, or the error
/// (deprecated or invalid named arguments first).
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.synthesizePendingAndNormalizeFunType",
    boxed
)]
pub fn synthesize_pending_and_normalize_fun_type(m: &mut ElabAppArgsM<'_>) -> Result<()> {
    use lean_types::lean::elab::arg::ArgView;
    try_synthesize_app_inst_mvars(m)?;
    // `synthesizeSyntheticMVars` (`postpone := .yes`).
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m.inner_mut(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
        false,
    )?;
    if f_type_is_forall(m)? {
        return Ok(());
    }
    let (f, args, named_args) = st(m, |s| {
        (s.f().clone(), s.args().clone(), s.named_args().clone())
    });
    if let Some(f2) =
        crate::meta::coe::exports::coerce_to_function_q(m.inner_mut().inner_mut(), f.clone())?
            .get()
            .cloned()
    {
        let f_type = crate::meta::infer_type::exports::infer_type_imp(
            m.inner_mut().inner_mut(),
            f2.clone(),
        )?;
        modify(m, |s| s.with_f(f2).with_f_type(f_type));
        return Ok(());
    }
    // Deprecated and invalid named arguments (each iteration throws).
    named_args_not_applicable(m, &f, &named_args)?;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let extra = match args.iter().next().map(|a| a.view()) {
        Some(ArgView::Stx { val }) => {
            crate::data::vocab::message::message_note(MessageData::compose(
                text("Expected a function because this term is being applied to the argument"),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_syntax(val.clone()),
                ),
            ))
        }
        Some(ArgView::Expr { val }) => {
            crate::data::vocab::message::message_note(MessageData::compose(
                text("Expected a function because this term is being applied to the argument"),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_expr_port(val.clone()),
                ),
            ))
        }
        _ => crate::lean_globals::lean::message::NIL.get().clone(),
    };
    let f_ty =
        crate::meta::infer_type::exports::infer_type_imp(m.inner_mut().inner_mut(), f.clone())?;
    let hint = crate::elab::identifier_suggestion::hint_auto_implicit_failure(
        m.inner_mut(),
        &f,
        LString::new("a function"),
    )?;
    let msg = [
        text("Function expected at"),
        crate::data::vocab::message_format::indent_expr_port(f),
        text("\nbut this term has type"),
        crate::data::vocab::message_format::indent_expr_port(f_ty),
        extra,
        hint,
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
    unreachable!("throwError returns no value")
}

/// `elabPipeProj`: `e |>.f args` is `elabAppAux` of the field access `e |>.f` (positioned from
/// `e` to `f`) applied to `args`, under a universe-constraint checkpoint.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.pipeProj",
    decl = "Lean.Elab.Term.elabPipeProj",
    lean_src = "Lean/Elab/App.lean:1504",
    range = "1504:30-1509:34",
    selection = "1504:34-1504:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabPipeProj", boxed)]
pub fn elab_pipe_proj(
    m: &mut TermM<'_>,
    stx: lean_types::init::prelude::Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use crate::elab::quot::{arg, args, is_none, is_of_kind, matches_null, name};
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax};
    let kind = name(&["Lean", "Parser", "Term", "pipeProj"]);
    if !is_of_kind(&stx, &kind) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let (e, tk, f) = (arg(&stx, 0), arg(&stx, 1), arg(&stx, 2));
    let us_opt = arg(&stx, 3);
    let us_q: Option<Vec<Syntax>> = if is_none(&us_opt) {
        None
    } else if matches_null(&us_opt, 3) {
        Some(args(&arg(&us_opt, 1)))
    } else {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    };
    let raw_args = LArray::from_vec(args(&arg(&stx, 4)));
    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
        (|| -> Result<Expr> {
            use lean_types::{BoxedApi as _, ProdApi as _};
            let r = crate::elab::arg::expand_args(m.inner_mut(), raw_args.clone())?;
            let (named_args, rest) = (r.fst().clone(), r.snd().clone());
            let (args_v, ellipsis) = (rest.fst().clone(), rest.snd().get());
            let q = crate::elab::syntax::term_quot(m);
            let tk_atom = Syntax::atom(
                slean_init::core_data::init::prelude::source_info_from_ref(&tk, true),
                LString::new("|>."),
            );
            let univs = match &us_q {
                Some(us) => q.null(vec![q.atom(".{"), q.null(us.clone()), q.atom("}")]),
                None => q.null(vec![]),
            };
            let mut new_stx = q.node(
                kind.clone(),
                vec![e.clone(), tk_atom, f.clone(), univs, q.null(vec![])],
            );
            if let (Some(start), Some(stop)) = (
                slean_init::core_data::init::prelude::syntax_get_pos_q(&e, false)
                    .get()
                    .cloned(),
                slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&f, false)
                    .get()
                    .cloned(),
            ) {
                new_stx = slean_init::core_data::init::meta::defs::syntax_set_info(
                    SourceInfo::synthetic(start, stop, true),
                    new_stx,
                );
            }
            elab_app_aux(
                m,
                new_stx,
                named_args,
                args_v,
                ellipsis,
                expected_type_q.clone(),
            )
        })()
        .map(Value::into_obj)
        .map_err(|e| e.into_obj())
    });
    Ok(Expr::from_obj(
        crate::elab::term::term_elab_m::universe_constraints_checkpoint(m, k.into_obj())?,
    ))
}

/// `ElabElim.finalize`: the eliminator application once its arguments are processed: the expected
/// type specialized (under-application) or generalized over the extra arguments
/// (over-application), the motive computed and unified, pending instances synthesized.
#[lean_obj::lean_export("Lean.Elab.Term.ElabElim.finalize", boxed)]
pub fn elab_elim_finalize(m: &mut ElabElimM<'_>) -> Result<Expr> {
    use lean_types::lean::elab::app::{ElabElimContextApi as _, ElabElimStateApi as _};
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let cls = name_of(&["Elab", "app", "elab_as_elim"]);
    let of_list = |es: &[Expr]| {
        crate::data::vocab::message::message_of_list(List::from_vec(
            es.iter()
                .map(|e| crate::data::vocab::message_format::of_expr_port(e.clone()))
                .collect(),
        ))
    };
    let named: Vec<NamedArg> = est(m, |s| s.named_args().iter().cloned().collect());
    if !named.is_empty() {
        let names = crate::data::vocab::message::message_of_list(List::from_vec(
            named
                .iter()
                .map(|a| crate::data::vocab::message::message_of_name(a.name().clone()))
                .collect(),
        ));
        let msg = MessageData::compose(
            text("failed to elaborate eliminator, unused named arguments: "),
            names,
        );
        crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
        unreachable!("throwError returns no value")
    }
    let Some(motive) = est(m, |s| s.motive_q().get().cloned()) else {
        crate::elab::term::term_elab_m::throw_error_spec(
            m.inner_mut(),
            text("failed to elaborate eliminator, insufficient number of arguments"),
        )?;
        unreachable!("throwError returns no value")
    };
    fn trace(m: &mut ElabElimM<'_>, cls: &Name, f: &dyn Fn() -> MessageData) -> Result<()> {
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner().inner(), &cls) {
            crate::core::rt::trace::add_trace(m.inner_mut(), &cls, f())?;
        }
        Ok(())
    }
    trace(m, &cls, &|| {
        MessageData::compose(
            text("motive: "),
            crate::data::vocab::message_format::of_expr_port(motive.clone()),
        )
    })?;
    let f_type0 = est(m, |s| s.f_type().clone());
    forall_telescope_elab_elim(m, f_type0, false, move |m, xs, f_type| {
        let xs = LArray::<Expr>::from_vec(xs.to_vec());
        (|| -> Result<Expr> {
            let xs_v: Vec<Expr> = xs.iter().cloned().collect();
            trace(m, &cls, &|| {
                MessageData::compose(text("xs: "), of_list(&xs_v))
            })?;
            let mut expected_type = m.ctx().expected_type().clone();
            let et0 = expected_type.clone();
            trace(m, &cls, &|| {
                MessageData::compose(
                    text("expectedType:"),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(et0.clone()),
                    ),
                )
            })?;
            let throw_insufficient = |m: &mut ElabElimM<'_>, et: &Expr| -> Result<Expr> {
                let msg = MessageData::compose(
                    text(
                        "failed to elaborate eliminator, insufficient number of arguments, expected type:",
                    ),
                    crate::data::vocab::message_format::indent_expr_port(et.clone()),
                );
                crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
                unreachable!("throwError returns no value")
            };
            let mut f = est(m, |s| s.f().clone());
            if !xs_v.is_empty() {
                // Under-application: specialize the expected type with `xs` (`args` is empty here).
                for x in &xs_v {
                    let et = crate::meta::whnf::exports::whnf_imp(
                        m.inner_mut().inner_mut(),
                        expected_type.clone(),
                    )?;
                    let lean_types::lean::expr::ExprView::ForallE {
                        binder_type: t,
                        body: b,
                        ..
                    } = et.view()
                    else {
                        return throw_insufficient(m, &et0);
                    };
                    let (t, b) = (t.clone(), b.clone());
                    let x_ty = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut().inner_mut(),
                        x.clone(),
                    )?;
                    // `fullApproxDefEq`
                    let def_eq = Closure::from_monadic_fn_local::<lean_types::monad::MetaFamily>(
                        0,
                        move |mm, _| {
                            crate::meta::meta_basic::exports::is_expr_def_eq(
                                mm,
                                t.clone(),
                                x_ty.clone(),
                            )
                            .map(|b| Obj::boxed(b as usize))
                            .map_err(|e| e.into_obj())
                        },
                    );
                    let ok = crate::meta::scoped::exports::full_approx_def_eq_imp(
                        m.inner_mut().inner_mut(),
                        def_eq.into_obj(),
                    )
                    .map(lean_types::Boxed::<bool>::from_obj)?;
                    let ok = {
                        use lean_types::BoxedApi as _;
                        ok.get()
                    };
                    if !ok {
                        return throw_insufficient(m, &et0);
                    }
                    expected_type = slean_leanobj::instantiate::instantiate1(&b, x);
                }
                trace(m, &cls, &|| {
                    MessageData::compose(
                        text("xs after specialization of expected type: "),
                        of_list(&xs_v),
                    )
                })?;
            } else {
                // Over-application: generalize the expected type over the remaining arguments.
                use lean_types::ProdApi as _;
                let args = est(m, |s| s.args().clone());
                let r =
                    elab_elim_revert_args(m.inner_mut(), args, f.clone(), expected_type.clone())?;
                f = r.fst().clone();
                expected_type = r.snd().clone();
                if !crate::meta::check::exports::is_type_correct(
                    m.inner_mut().inner_mut(),
                    expected_type.clone(),
                )? {
                    let msg = MessageData::compose(
                        text(
                            "failed to elaborate eliminator, after generalizing over-applied arguments, expected type is type incorrect:",
                        ),
                        crate::data::vocab::message_format::indent_expr_port(expected_type.clone()),
                    );
                    crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
                    unreachable!("throwError returns no value")
                }
            }
            let et1 = expected_type.clone();
            trace(m, &cls, &|| {
                MessageData::compose(
                    text("expectedType after processing:"),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(et1.clone()),
                    ),
                )
            })?;
            let result = crate::data::vocab::expr::mk_app_n(f, &xs);
            let r1 = result.clone();
            trace(m, &cls, &|| {
                MessageData::compose(
                    text("result:"),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(r1.clone()),
                    ),
                )
            })?;
            let head = crate::data::vocab::expr::get_app_fn(&f_type);
            let motive_q = est(m, |s| s.motive_q().get().cloned());
            if !motive_q
                .as_ref()
                .is_some_and(|mv| slean_leanobj::expr_eq::expr_eqv(&head, mv))
            {
                crate::elab::term::term_elab_m::throw_error_spec(
                    m.inner_mut(),
                    text(
                        "Internal error, eliminator target type isn't an application of the motive",
                    ),
                )?;
                unreachable!("throwError returns no value")
            }
            let discrs = crate::data::vocab::expr::get_app_args(f_type);
            let dv: Vec<Expr> = discrs.iter().cloned().collect();
            trace(m, &cls, &|| {
                MessageData::compose(text("discrs: "), of_list(&dv))
            })?;
            let motive_val =
                elab_elim_mk_motive(m.inner_mut().inner_mut(), &discrs, expected_type.clone())?;
            if !crate::meta::check::exports::is_type_correct(
                m.inner_mut().inner_mut(),
                motive_val.clone(),
            )? {
                let msg = MessageData::compose(
                    text("failed to elaborate eliminator, motive is not type correct:"),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(motive_val.clone()),
                    ),
                );
                crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
                unreachable!("throwError returns no value")
            }
            if !crate::meta::meta_basic::exports::is_expr_def_eq(
                m.inner_mut().inner_mut(),
                motive.clone(),
                motive_val.clone(),
            )? {
                let msg = MessageData::compose(
                    text("failed to elaborate eliminator, invalid motive"),
                    crate::data::vocab::message_format::indent_expr_port(motive_val),
                );
                crate::elab::term::term_elab_m::throw_error_spec(m.inner_mut(), msg)?;
                unreachable!("throwError returns no value")
            }
            let inst_mvars = est(m, |s| s.inst_m_vars().clone());
            synthesize_app_inst_mvars(m.inner_mut(), &inst_mvars, result.clone())?;
            trace(m, &cls, &|| {
                MessageData::compose(
                    text("completed motive:"),
                    crate::data::vocab::message::indent_d(
                        crate::data::vocab::message_format::of_expr_port(motive.clone()),
                    ),
                )
            })?;
            let result = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                m.inner_mut().inner_mut(),
                result,
            )?;
            crate::meta::binding::exports::mk_lambda_fvars(
                m.inner_mut().inner_mut(),
                &xs,
                result,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        })()
    })
}

/// `resolveDottedIdentFn.withForallBody type k` (private in Lean): `k` applied to the body of
/// `type` under its binders, reducing with `whnfCore` (annotations unfolded) only.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn.withForallBody", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn resolve_dotted_ident_fn_with_forall_body(
    m: &mut TermM<'_>,
    ty: Expr,
    k: Obj,
) -> Result<Obj> {
    let ty = crate::meta::whnf::exports::whnf_core_unfolding_annotations(m.inner_mut(), ty)?;
    if !matches!(ty.view(), lean_types::lean::expr::ExprView::ForallE { .. }) {
        return Closure::cast_ref(&k)
            .call(m, vec![ty.into_obj()])
            .map_err(Exception::from_obj);
    }
    let body_k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(2, move |m, a| {
        resolve_dotted_ident_fn_with_forall_body(m, Expr::from_obj(a[1].clone()), k.clone())
            .map_err(|e| e.into_obj())
    });
    crate::elab::term::term_elab_m::forall_telescope(m, ty, body_k.into_obj(), false)
}

/// `throwInvalidNamedArg namedArg fn? validNames`: the invalid-argument-name error, with the valid
/// names as code-action suggestions (when the argument's name has a source position) or listed.
#[lean_obj::lean_export("Lean.Elab.Term.throwInvalidNamedArg", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_named_arg(
    m: &mut TermM<'_>,
    named_arg: NamedArg,
    fn_q: LOption<Name>,
    valid_names: LArray<Name>,
) -> Result<Obj> {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::elab::arg::NamedArgApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let n = valid_names.len();
    let r#ref = named_arg.r#ref().clone();
    let hint = if n == 0 {
        crate::lean_globals::lean::message::NIL.get().clone()
    } else {
        let span = crate::elab::quot::arg(&r#ref, 1);
        let head = slean_init::core_data::init::prelude::syntax_get_head_info(&span);
        if matches!(head.view(), SourceInfoView::Original { .. }) {
            let suggestions = named_arg_hint_suggestions(&named_arg, &span, &valid_names);
            let header = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(
                    "Perhaps you meant one of the following parameter names:",
                )),
            );
            crate::meta::hint::exports::message_data_hint(
                m.inner_mut().inner_mut(),
                header,
                &suggestions,
                LOption::none(),
                LOption::none(),
                true,
            )?
        } else {
            // validNames.map (m!"`{·}`")
            let names: Vec<MessageData> = valid_names
                .iter()
                .map(|v| {
                    MessageData::compose(
                        MessageData::compose(
                            text("`"),
                            crate::data::vocab::message::message_of_name(v.clone()),
                        ),
                        text("`"),
                    )
                })
                .collect();
            let names = crate::data::vocab::message::message_or_list(List::from_vec(names));
            crate::data::vocab::message::message_hint_prime(MessageData::compose(
                text("Perhaps you meant one of the following parameter names: "),
                names,
            ))
        }
    };
    let fn_name = match fn_q.get() {
        Some(f) => MessageData::compose(
            MessageData::compose(
                text(" `"),
                crate::data::vocab::message_format::of_const_name_port(f.clone(), false),
            ),
            text("`"),
        ),
        None => crate::lean_globals::lean::message::NIL.get().clone(),
    };
    let msg = [
        text("Invalid argument name `"),
        crate::data::vocab::message::message_of_name(named_arg.name().clone()),
        text("` for function"),
        fn_name,
        hint,
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    crate::elab::app::throw_error_at_term_spec(
        m,
        ::lean_obj::retype_ref(&r#ref),
        ::lean_obj::retype(msg),
    )?;
    unreachable!("throwErrorAt returns no value")
}

/// `resolveDottedIdentFn.throwNoExpectedType id` (private in Lean): the "expected type of `.id`
/// could not be determined" error, with the constants named `id` as suggestions.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn.throwNoExpectedType", erased = [1], boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn resolve_dotted_ident_fn_throw_no_expected_type(m: &mut TermM<'_>, id: Name) -> Result<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let field = crate::data::data::name::get_string_bang(&id);
    let suggestions = reverse_field_lookup(env, field);
    let n = suggestions.len();
    let hint = if n == 0 {
        crate::lean_globals::lean::message::NIL.get().clone()
    } else {
        let one_of_these = if n == 1 {
            let s0 = suggestions.iter().next().expect("one suggestion").clone();
            MessageData::compose(
                text("`"),
                crate::data::vocab::message_format::of_const_name_port(s0, false),
            )
        } else {
            text("one of these")
        };
        let header = MessageData::compose(
            MessageData::compose(text("Using "), one_of_these),
            text(" would be unambiguous:"),
        );
        let items = dotted_ident_hint_suggestions(&suggestions);
        crate::meta::hint::exports::message_data_hint(
            m.inner_mut().inner_mut(),
            header,
            &items,
            LOption::none(),
            LOption::none(),
            false,
        )?
    };
    let msg = [
        text("Invalid dotted identifier notation: The expected type of `."),
        crate::data::vocab::message::message_of_name(id),
        text("` could not be determined"),
        hint,
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    crate::elab::term::term_elab_m::throw_named_error::<Obj>(
        m,
        name_of(&["lean", "invalidDottedIdent"]),
        msg,
    )?;
    unreachable!("throwNamedError returns no value")
}

/// `elabAppFnId.throwUnknownIdWithSuggestions n` (private in Lean): the unknown-identifier error
/// at `fIdent`: a private name out of scope, an auto-bound implicit (when allowed), or the
/// suggestions.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFnId.throwUnknownIdWithSuggestions",
    boxed,
    types(ret = "()")
)]
pub fn elab_app_fn_id_throw_unknown_id_with_suggestions(
    m: &mut TermM<'_>,
    f_ident: &lean_types::init::prelude::Syntax,
    n: Name,
) -> Result<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let ca = crate::elab::identifier_suggestion::throw_unknown_name_with_suggestions_typed;
    let nil = || crate::lean_globals::lean::message::NIL.get().clone();
    crate::elab::term::term_elab_m::with_ref(m, f_ident, |m| {
        let env = m.inner().inner().with_state(|s| s.env().clone());
        if env.is_exporting() {
            let n2 = n.clone();
            let x =
                Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
                    resolve_global_name(m, &n2, false)
                        .map(|r| r.into_obj())
                        .map_err(|e| e.into_obj())
                });
            let r = lean_types::List::<lean_types::Prod<Name, lean_types::List<LString>>>::from_obj(
                crate::elab::app::without_exporting_typed(m, x.into_obj(), true)?,
            );
            let v: Vec<_> = r.iter().cloned().collect();
            if let [p] = v.as_slice() {
                use lean_types::ProdApi as _;
                ca(
                    m,
                    n.clone(),
                    LString::new("identifier"),
                    p.fst().clone(),
                    LOption::none(),
                    nil(),
                )?;
            }
        }
        let forbidden = Closure::cast_ref(m.ctx().auto_bound_implicit_forbidden())
            .apply1(n.clone().into_obj())
            .unbox()
            == Some(1);
        if !forbidden && m.ctx().auto_bound_implicit_context().get().is_some() {
            let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
            let allowed =
                crate::elab::options::get_bool_option(&opts, &name_of(&["autoImplicit"]), true);
            let relaxed = crate::elab::options::get_bool_option(
                &opts,
                &name_of(&["relaxedAutoImplicit"]),
                true,
            );
            use lean_types::BoxedApi as _;
            use lean_types::init::prelude::ExceptView;
            match crate::elab::auto_bound::check_valid_auto_bound_implicit_name(
                n.clone(),
                allowed,
                relaxed,
            )
            .view()
            {
                ExceptView::Ok { a0 } if a0.get() => {
                    return Err(crate::elab::exception::auto_bound_implicit_local_exception(
                        n.clone(),
                    ));
                }
                ExceptView::Ok { .. } => {
                    ca(
                        m,
                        n.clone(),
                        LString::new("identifier"),
                        n.clone(),
                        LOption::none(),
                        nil(),
                    )?;
                }
                ExceptView::Error { a0 } => {
                    ca(
                        m,
                        n.clone(),
                        LString::new("identifier"),
                        n.clone(),
                        LOption::none(),
                        a0.clone(),
                    )?;
                }
                _ => unreachable!("Except has two constructors"),
            }
        }
        ca(
            m,
            n.clone(),
            LString::new("identifier"),
            n.clone(),
            LOption::none(),
            nil(),
        )?;
        unreachable!("throwUnknownNameWithSuggestions returns no value")
    })
}

/// `findDeprecatedBinderName? namedArgs f binderName` (private in Lean): the named argument whose
/// deprecated name was renamed to `binderName`, with its deprecation warning logged
/// ([`deprecated_binder_name_loop`]).
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.findDeprecatedBinderName?",
    boxed
)]
pub fn find_deprecated_binder_name_q(
    m: &mut TermM<'_>,
    named_args: &List<NamedArg>,
    f: &Expr,
    binder_name: Name,
) -> Result<LOption<NamedArg>> {
    use lean_types::lean::core_m::StateApi as _;
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    if !crate::elab::options::get_bool_option(
        &opts,
        &name_of(&["linter", "deprecated", "arg"]),
        true,
    ) {
        return Ok(LOption::none());
    }
    let head = crate::data::vocab::expr::get_app_fn(f);
    if !matches!(head.view(), lean_types::lean::expr::ExprView::Const { .. }) {
        return Ok(LOption::none());
    }
    let decl_name = crate::data::vocab::expr::const_name_bang(&head);
    let env = m.inner().inner().with_state(|s| s.env().clone());
    deprecated_binder_name_loop(m, env, &decl_name, &binder_name, named_args)
}

/// `mkTupleHint`'s code-action title `s!"Change projection `{idx}` to `{s}`"`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.mkTupleHint._redArg._lam_0",
    boxed
)]
pub fn mk_tuple_hint_code_action_title(idx: &Obj, s: &Obj) -> Obj {
    let idx = idx.clone();
    let idx = Nat::from_obj(idx);
    let s = LString::cast_ref(s);
    LString::new(&format!("Change projection `{}` to `{}`", idx, s.as_str())).into_obj()
}

mod tuple_hint_paps {
    lean_obj::import! {
        pub pap fn code_action_title(idx: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_App_0__Lean_Elab_Term_mkTupleHint___redArg___lam__0___boxed" / 2;
    }
}

/// `Nat.toOrdinal n` (Lean/Elab/ErrorUtils.lean, public in v4.37, which compiles no symbol for
/// it): "zeroth" to "tenth", then `n` with `th` for 11-19 modulo 100, `nd` or `rd` for a last digit
/// 2 or 3, and `th` otherwise (`1` included, as Lean has it).
fn nat_to_ordinal(n: &Nat) -> LString {
    const SMALL: [&str; 11] = [
        "zeroth", "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth",
        "ninth", "tenth",
    ];
    if let Some(k) = n.to_u64().filter(|k| *k <= 10) {
        return LString::new(SMALL[k as usize]);
    }
    let m100 = n.modulo(&Nat::small(100)).to_u64().expect("below 100");
    let m10 = m100 % 10;
    let suffix = if m100 > 10 && m100 < 20 {
        "th"
    } else if m10 == 2 {
        "nd"
    } else if m10 == 3 {
        "rd"
    } else {
        "th"
    };
    LString::new(&format!("{n}{suffix}"))
}

/// `mkTupleHint eType idx ref` (private in Lean), in `CoreM`: for a projection `.idx` past the
/// components of an n-tuple, the hint (with a code action when `ref` has a source position) that
/// n-tuples are nested pairs.
fn mk_tuple_hint_core(
    m: &mut lean_types::monad::CoreM<'_>,
    e_type: &Expr,
    idx: Nat,
    r#ref: lean_types::init::prelude::Syntax,
) -> core::result::Result<MessageData, Exception> {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::meta::hint::{
        DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as _,
    };
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let arity = mk_tuple_hint_prod_arity(e_type)
        .to_u64()
        .unwrap_or(u64::MAX);
    if arity <= 1 {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let num_comps = arity.saturating_add(1);
    let idx_n = idx.to_u64().unwrap_or(u64::MAX);
    let original = matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&r#ref).view(),
        SourceInfoView::Original { .. }
    );
    if !(idx_n <= num_comps && original) {
        return Ok(crate::data::vocab::message::message_hint_prime(text(
            "n-tuples in Lean are actually nested pairs. For example, to access the \"third\" component of `(a, b, c)`, write `(a, b, c).2.2` instead of `(a, b, c).3`.",
        )));
    }
    let mut comps: Vec<&str> = vec!["2"; (idx_n - 1) as usize];
    if idx_n < num_comps {
        comps.push("1");
    }
    let proj = comps.join(".");
    let sug = Suggestion::mk(
        SuggestionText::string(LString::new(&proj)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::some(tuple_hint_paps::code_action_title(idx.clone().into_obj()).into_obj()),
    );
    let sug = HintSuggestion::mk(
        sug,
        LOption::some(r#ref),
        LOption::none(),
        DiffGranularity::Auto,
    );
    let ordinal = nat_to_ordinal(&idx);
    let msg = [
        text("n-tuples in Lean are actually nested pairs. To access the "),
        crate::data::vocab::message_format::string_to_message_data_port(ordinal),
        text(" component of this tuple, use the projection `."),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&proj)),
        text("` instead:"),
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    crate::meta::hint::exports::message_data_hint(
        m,
        msg,
        &LArray::from_vec(vec![sug]),
        LOption::none(),
        LOption::none(),
        false,
    )
}

/// `mkTupleHint eType idx ref` (private in Lean).
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.mkTupleHint", boxed, red_arg(x0 borrowed, x1, x2, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn mk_tuple_hint(
    m: &mut TermM<'_>,
    e_type: &Expr,
    idx: Nat,
    r#ref: lean_types::init::prelude::Syntax,
) -> Result<MessageData> {
    mk_tuple_hint_core(m.inner_mut().inner_mut(), e_type, idx, r#ref)
}

/// `resolveLValAux.throwInvalidFieldAt ref fieldName fullName declHint` (private in Lean): the
/// invalid-field error (an unknown-identifier message for the import code action), with the
/// `@[suggest_for]` alternatives of `fullName` in its namespace as code-action suggestions (the
/// suggestion builders stay compiled).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveLValAux.throwInvalidFieldAt", erased = [2], boxed, red_arg(x0, x1, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn resolve_lval_aux_throw_invalid_field_at(
    m: &mut TermM<'_>,
    e: Expr,
    e_type: Expr,
    r#ref: lean_types::init::prelude::Syntax,
    field_name: LString,
    full_name: Name,
    decl_hint: Name,
) -> Result<Obj> {
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let field = crate::data::vocab::message_format::string_to_message_data_port(field_name);
    let full = crate::data::vocab::message::message_of_name(full_name.clone());
    let msg = [
        text("Invalid field `"),
        field.clone(),
        text("`: The environment does not contain `"),
        full.clone(),
        text("`, so it is not possible to project the field `"),
        field,
        text("` from an expression"),
        crate::data::vocab::message_format::indent_expr_port(e),
        text("\nof type"),
        crate::data::vocab::message_inline::inline_expr_trailing(e_type, Nat::from_u64(30)),
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .expect("nonempty");
    let msg = crate::elab::term::term_elab_m::mk_unknown_identifier_message(m, msg, &decl_hint);
    let env = m.inner().inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    let all = get_suggestions(&env, &full_name);
    let prefix = crate::data::data::name::get_prefix(&full_name);
    let suggestions: Vec<Name> = all.foldl(Vec::new(), |mut v, n| {
        if name_beq(&crate::data::data::name::get_prefix(n), &prefix) {
            v.push(n.clone());
        }
        v
    });
    let n = suggestions.len();
    let hint = if n == 0 {
        crate::lean_globals::lean::message::NIL.get().clone()
    } else if n == 1 {
        let header = [
            text("Perhaps you meant `"),
            crate::data::vocab::message_format::of_const_name_port(suggestions[0].clone(), false),
            text("` in place of `"),
            full,
            text("`:"),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty");
        let items = field_hint_suggestions(&LArray::from_vec(suggestions), true);
        crate::meta::hint::exports::message_data_hint(
            m.inner_mut().inner_mut(),
            header,
            &items,
            LOption::some(r#ref.clone()),
            LOption::none(),
            false,
        )?
    } else {
        let header = [
            text("Perhaps you meant one of these in place of `"),
            full,
            text("`:"),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty");
        let items = field_hint_suggestions(&LArray::from_vec(suggestions), false);
        crate::meta::hint::exports::message_data_hint(
            m.inner_mut().inner_mut(),
            header,
            &items,
            LOption::some(r#ref.clone()),
            LOption::none(),
            false,
        )?
    };
    // throwNamedErrorAt ref name msg: withRef ref (throwNamedError name msg)
    let msg = MessageData::compose(msg, hint);
    crate::elab::term::term_elab_m::with_ref(m, &r#ref, |m| {
        crate::elab::term::term_elab_m::throw_named_error(
            m,
            name_of(&["lean", "invalidField"]),
            msg,
        )
    })
}

/// `resolveDottedIdentFn idRef id explicitUnivs expectedType?` (private in Lean): the candidates
/// for `.id`, resolved in the namespace of the expected type's head (under its binders; the
/// resolution loop `go` stays compiled), with deprecation checks left to the caller.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn", boxed)]
pub fn resolve_dotted_ident_fn(
    m: &mut TermM<'_>,
    id_ref: lean_types::init::prelude::Syntax,
    id: Name,
    explicit_univs: List<lean_types::lean::level::Level>,
    expected_type_q: LOption<Expr>,
) -> Result<Obj> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    if !crate::data::data::name::is_atomic(&id) {
        let msg = MessageData::compose(
            MessageData::compose(
                text("Invalid dotted identifier notation: The name `"),
                crate::data::vocab::message::message_of_name(id),
            ),
            text("` must be atomic"),
        );
        crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
        unreachable!("throwError returns no value")
    }
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return resolve_dotted_ident_fn_throw_no_expected_type(m, id);
    };
    let lctx = m.inner().ctx().lctx().clone();
    let info = CompletionInfo::dot_id(id_ref, id.clone(), lctx, expected_type_q);
    crate::elab::app::add_completion_info_term_spec(
        m,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(info)),
    )?;
    // `withoutCheckDeprecated`
    crate::elab::term::term_elab_m::without_check_deprecated(m, |m| {
        let et = expected_type.clone();
        let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(1, move |m, a| {
            resolve_dotted_ident_fn_go(
                m,
                id.clone(),
                explicit_univs.clone(),
                Expr::from_obj(a[0].clone()),
                et.clone(),
                LArray::<Exception>::new(),
            )
            .map_err(|e| e.into_obj())
        });
        resolve_dotted_ident_fn_with_forall_body(m, expected_type, k.into_obj())
    })
}

/// `mergeFailures failures` (private in Lean): every failed overload's info tree (in its saved
/// context) under one choice node, then the "overloaded" error with each failure nested.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.mergeFailures", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn merge_failures(m: &mut TermM<'_>, failures: LArray<Obj>) -> Result<Obj> {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ChoiceInfo, ElabInfo, ElabInfoApi as _, Info, InfoApi as _, InfoTree, InfoTreeApi as _,
    };
    let r#ref = m.inner().inner().ctx().r#ref().clone();
    let info = Info::of_choice_info(ChoiceInfo::from_obj(
        ElabInfo::mk(
            <Name as lean_types::init::prelude::NameApi>::anonymous(),
            r#ref,
        )
        .into_obj(),
    ));
    // withInfoTreeContext (its specialization in mergeFailures) over the loop
    let fs = failures.clone();
    crate::elab::info_tree::main::with_info_tree_context_with(
        m,
        |m| merge_failures_push_trees(m, &fs).map(|()| Obj::boxed(0)),
        |_, children| Ok(InfoTree::node(info, children)),
    )?;
    // `failures.map fun | .error ex _ => ex | _ => unreachable!`
    let exs: Vec<Exception> = failures
        .iter()
        .map(|f| match f.ctor().filter(|c| c.tag() == 1) {
            Some(c) => Exception::from_obj(c.field(0).clone()),
            None => lean_types::externs::init::prelude::panic_core::<Exception>(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION.get(),
                slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.App"),
                    &LString::new("_private.Lean.Elab.App.0.Lean.Elab.Term.mergeFailures"),
                    Nat::from_u64(2259),
                    Nat::from_u64(57),
                    &LString::new("unreachable code has been reached"),
                ),
            ),
        })
        .collect();
    let exs = LArray::from_vec(exs);
    let msg = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new("overloaded")),
    );
    crate::elab::term::term_elab_m::throw_error_with_nested_errors(m, msg, exs)
}

/// The type-constructor message of `addLValArg.go`'s error (its `_lam_0`, run lazily as
/// `MessageData.ofLazyM`): `baseName`, followed by ` ...` when it takes arguments.
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.addLValArg.go._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn add_lval_arg_ty_ctor_msg(m: &mut MetaM<'_>, base_name: Obj) -> Result<Obj> {
    let base_name = Name::from_obj(base_name);
    let env = m.inner().with_state(|s| s.env().clone());
    let name_msg =
        || crate::data::vocab::message_format::of_const_name_port(base_name.clone(), false);
    let msg = match crate::env::environment::find_q(env, base_name.clone(), false).get() {
        Some(decl)
            if crate::data::vocab::expr::is_forall(&crate::data::vocab::declaration::ci_type(
                decl,
            )) =>
        {
            MessageData::compose(
                name_msg(),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " ...",
                )),
            )
        }
        _ => name_msg(),
    };
    Ok(msg.into_obj())
}

mod add_lval_arg_paps {
    lean_obj::import! {
        pub pap fn ty_ctor_msg(base_name: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_App_0__Lean_Elab_Term_addLValArg_go___lam__0___boxed" / 6;
    }
}

/// `addLValArg.go baseName e args namedArgs explicit fPreCoercion? f fType argIdx
/// remainingNamedArgs unusableNamedArgs allowNamed` (private in Lean): the first parameter of `f`
/// whose type is an application of `baseName` receives `e`, positionally when it is explicit and
/// within `args`, else by name; `f`'s result type is unfolded (and coerced to a function) until
/// one does.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.addLValArg.go", owned_slots = [2], boxed)]
pub fn add_lval_arg_go(
    m: &mut MetaM<'_>,
    base_name: Name,
    e: Expr,
    args: LArray<lean_types::lean::elab::arg::Arg>,
    named_args: LArray<NamedArg>,
    explicit: bool,
    f_pre_coercion_q: LOption<Expr>,
    f: Expr,
    f_type: Expr,
    arg_idx: Nat,
    remaining_named_args: LArray<NamedArg>,
    unusable_named_args: LArray<Name>,
    allow_named: bool,
) -> Result<lean_types::Prod<LArray<lean_types::lean::elab::arg::Arg>, LArray<NamedArg>>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::elab::arg::{Arg, ArgApi as _};
    use lean_types::lean::expr::BinderInfo;
    use lean_types::lean::metavar_context::{MetavarDeclApi as _, MetavarKind};
    let name_eq = |a: &Name, b: &Name| lean_types::externs::init::prelude::name_beq(a, b);
    m.with_inc_rec_depth(|m| {
        let (xs, b_infos, f_type_rest) =
            crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(m, f_type, false, None, MetavarKind::Natural)?;
        let mut arg_idx = arg_idx;
        let mut remaining: Vec<NamedArg> = remaining_named_args.iter().cloned().collect();
        let mut unusable: Vec<Name> = unusable_named_args.iter().cloned().collect();
        for (x, b_info) in xs.iter().zip(b_infos.iter()) {
            let x_decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, mvar_id_of(x))?;
            let user_name = x_decl.user_name().clone();
            if let Some(idx) = remaining.iter().position(|a| name_eq(a.name(), &user_name)) {
                remaining.remove(idx);
                continue;
            }
            let is_explicit = explicit || *b_info == BinderInfo::Default;
            if type_matches_base_name(m, x_decl.r#type().clone(), &base_name)? {
                let fits = arg_idx.to_small().is_some_and(|i| i <= args.len());
                if fits && is_explicit {
                    let i = arg_idx.to_small().expect("checked");
                    let mut v: Vec<Arg> = args.iter().cloned().collect();
                    v.insert(i, Arg::expr(e));
                    return Ok(lean_types::Prod::new(LArray::from_vec(v), named_args));
                }
                if !allow_named || unusable.iter().any(|n| name_eq(n, &user_name)) {
                    add_lval_arg_throw_unusable_parameter(m, &f_pre_coercion_q, &f, allow_named, x_decl)?;
                    unreachable!("throwUnusableParameter throws");
                }
                let arg = NamedArg::mk(lean_types::init::prelude::Syntax::missing(), user_name, Arg::expr(e), Nat::from_u64(0));
                return Ok(lean_types::Prod::new(args, named_args.push(arg)));
            }
            if is_explicit {
                arg_idx = arg_idx.add(&Nat::from_u64(1));
            }
            unusable.push(user_name);
        }
        let fits = arg_idx.to_small().is_some_and(|i| i <= args.len());
        if allow_named || fits {
            let fa = crate::data::vocab::expr::mk_app_n(f.clone(), &LArray::from_vec(xs.clone()));
            let w = crate::meta::whnf::exports::whnf_imp(m, f_type_rest)?;
            let remaining = LArray::from_vec(remaining.clone());
            let unusable_arr = LArray::from_vec(unusable.clone());
            if crate::data::vocab::expr::is_forall(&w) {
                return add_lval_arg_go(
                    m, base_name, e, args, named_args, explicit, f_pre_coercion_q, fa, w, arg_idx, remaining, unusable_arr,
                    allow_named,
                );
            }
            if let Some(f2) = crate::meta::coe::coerce_to_function_q(m, &fa)? {
                let t = crate::meta::infer_type::exports::infer_type_imp(m, f2.clone())?;
                let pre = LOption::some(f_pre_coercion_q.get().cloned().unwrap_or_else(|| f.clone()));
                return add_lval_arg_go(
                    m, base_name, e, args, named_args, explicit, pre, f2, t, arg_idx, remaining, unusable_arr, false,
                );
            }
        }
        let text = |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
        let ty_ctor_msg = crate::meta::basic_misc::message_data_of_lazy_m(
            add_lval_arg_paps::ty_ctor_msg(base_name.into_obj()).into_obj(),
            LArray::new(),
        );
        let msg = [
            text("Invalid field notation: Function "),
            add_lval_arg_fun_msg(&f_pre_coercion_q, &f),
            text(" does not have a usable parameter of type `"),
            ty_ctor_msg,
            text("` for which to substitute"),
            crate::data::vocab::message_inline::inline_expr_trailing(e, Nat::from_u64(30)),
        ]
        .into_iter()
        .reduce(MessageData::compose)
        .expect("nonempty");
        let msg = MessageData::compose(
            msg,
            crate::data::vocab::message::message_note(text(
                "Such a parameter must be explicit, or implicit with a unique name, to be used by field notation",
            )),
        );
        crate::elab::app::throw_error_meta_spec(m, ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg))).map(|o| Value::from_obj(o))
    })
}

/// `addLValArg baseName e args namedArgs f explicit` (private in Lean): `args`/`namedArgs` with
/// `e` added for `f`'s first parameter of type `baseName …` (field notation), the metavariables
/// of the search undone.
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.addLValArg", boxed)]
pub fn add_lval_arg(
    m: &mut MetaM<'_>,
    base_name: Name,
    e: Expr,
    args: LArray<lean_types::lean::elab::arg::Arg>,
    named_args: LArray<NamedArg>,
    f: Expr,
    explicit: bool,
) -> Result<lean_types::Prod<LArray<lean_types::lean::elab::arg::Arg>, LArray<NamedArg>>> {
    use crate::meta::basic::MetaOps as _;
    let f_type = crate::meta::infer_type::exports::infer_type_imp(m, f.clone())?;
    let names = LArray::from_vec(named_args.iter().map(|a| a.name().clone()).collect());
    let s = m.save_state()?;
    let r = add_lval_arg_go(
        m,
        base_name,
        e,
        args,
        named_args.clone(),
        explicit,
        LOption::none(),
        f,
        f_type,
        Nat::from_u64(0),
        named_args,
        names,
        true,
    );
    m.restore(&s)?;
    r
}

/// `resolveDottedIdentFn.go id explicitUnivs resultType expectedType previousExceptions` (private
/// in Lean): `.id` resolved in the namespace of the head constant of the expected type's result
/// type, unfolding that type while resolution fails (the earlier failures logged when none is
/// left).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn.go",
    boxed
)]
pub fn resolve_dotted_ident_fn_go(
    m: &mut TermM<'_>,
    id: Name,
    explicit_univs: List<lean_types::lean::level::Level>,
    result_type: Expr,
    expected_type: Expr,
    previous_exceptions: LArray<Exception>,
) -> Result<Obj> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::expr::ExprView;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let result_type = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(
        m.inner_mut(),
        result_type,
    )?);
    let result_type_fn = crate::data::vocab::expr::get_app_fn(&result_type);
    let invalid_dotted_ident = || name_of(&["lean", "invalidDottedIdent"]);
    let body = |m: &mut TermM<'_>| -> Result<Obj> {
        crate::elab::term::term_elab_m::try_postpone_if_mvar(m, result_type_fn.clone())?;
        match result_type_fn.view() {
            ExprView::Const { decl_name, .. } => {
                let decl_name = decl_name.clone();
                let env = m.inner().inner().with_state(|s| s.env().clone());
                if crate::elab::term::term_elab_m::is_inaccessible_private_name(m, &decl_name)? {
                    let msg = MessageData::compose(
                        MessageData::compose(
                            text("The private declaration `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                decl_name.clone(),
                                false,
                            ),
                        ),
                        text("` is not accessible in the current context"),
                    );
                    crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
                }
                let core_ctx = m.inner().inner().ctx().clone();
                let full_name = slean_init::core_data::init::prelude::name_append(
                    crate::core::private_name::private_to_user_name(decl_name),
                    id.clone(),
                );
                let opts = crate::env::core_m_ops::checked_options(&core_ctx);
                let candidates: Vec<Name> = crate::env::resolve_name::resolve_global_name(
                    env,
                    &opts,
                    <Name as lean_types::init::prelude::NameApi>::anonymous(),
                    core_ctx.to_cold().open_decls().clone(),
                    full_name.clone(),
                )
                .iter()
                .filter(|p| p.snd().iter().next().is_none())
                .map(|p| p.fst().clone())
                .collect();
                let r#ref = core_ctx.r#ref().clone();
                if !candidates.is_empty() {
                    // candidates.mapM fun resolvedName =>
                    //   return (← mkConst resolvedName explicitUnivs, ← getRef, [], [])
                    let mut res = Vec::with_capacity(candidates.len());
                    for c in candidates {
                        let e =
                            crate::elab::term::term_elab_m::mk_const(m, c, explicit_univs.clone())?;
                        let r = m.inner().inner().ctx().r#ref().clone();
                        res.push(lean_types::Prod::new(
                            e,
                            lean_types::Prod::new(
                                r,
                                lean_types::Prod::new(
                                    List::<lean_types::init::prelude::Syntax>::nil(),
                                    List::<lean_types::lean::level::Level>::nil(),
                                ),
                            ),
                        ));
                    }
                    return Ok(List::from_vec(res).into_obj());
                }
                if let Some(local) =
                    crate::elab::term::term_elab_m::resolve_local_name(m, full_name.clone())?.get()
                {
                    if local.snd().iter().next().is_none() {
                        let fvar = local.fst().clone();
                        if explicit_univs.iter().next().is_some() {
                            crate::elab::term::term_elab_m::throw_invalid_explicit_universes_for_local(
                                m,
                                fvar.clone(),
                            )?;
                        }
                        let entry = lean_types::Prod::new(
                            fvar.into_obj(),
                            lean_types::Prod::new(
                                r#ref,
                                lean_types::Prod::new(List::<Obj>::nil(), List::<Obj>::nil()),
                            )
                            .into_obj(),
                        );
                        return Ok(List::cons(entry, List::nil()).into_obj());
                    }
                }
                let msg = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            text("Unknown constant `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                full_name.clone(),
                                false,
                            ),
                        ),
                        text("`"),
                    ),
                    crate::data::vocab::message::message_note(MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                text("Inferred this name from the expected resulting type of `."),
                                crate::data::vocab::message::message_of_name(id.clone()),
                            ),
                            text("`:"),
                        ),
                        crate::data::vocab::message_format::indent_expr_port(expected_type.clone()),
                    )),
                );
                crate::elab::term::term_elab_m::throw_unknown_identifier_at(
                    m, &r#ref, msg, &full_name,
                )
            }
            ExprView::Sort { .. } => {
                let msg = MessageData::compose(
                    text("Invalid dotted identifier notation: Not supported on type universe"),
                    crate::data::vocab::message_format::indent_expr_port(result_type_fn.clone()),
                );
                crate::elab::term::term_elab_m::throw_named_error(m, invalid_dotted_ident(), msg)
            }
            _ => {
                if crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn(
                    &expected_type,
                )) {
                    return resolve_dotted_ident_fn_throw_no_expected_type(m, id.clone());
                }
                let msg = [
                    text("Invalid dotted identifier notation: The expected type of `."),
                    crate::data::vocab::message::message_of_name(id.clone()),
                    text("`"),
                    crate::data::vocab::message_format::indent_expr_port(expected_type.clone()),
                    text("\nis not of the form `C ...` or `... → C ...` where C is a constant"),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty");
                crate::elab::term::term_elab_m::throw_named_error(m, invalid_dotted_ident(), msg)
            }
        }
    };
    crate::elab::term::term_elab_m::try_catch(m, body, |m, ex| {
        if !matches!(ex.view(), ExceptionView::Error { .. }) {
            return Err(ex);
        }
        match crate::meta::whnf::exports::unfold_definition_q(
            m.inner_mut(),
            result_type.clone(),
            false,
        )?
        .get()
        {
            Some(rt) => {
                let prev = previous_exceptions.clone().push(ex);
                let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                    vec![
                        id.clone().into_obj(),
                        explicit_univs.clone().into_obj(),
                        expected_type.clone().into_obj(),
                        prev.into_obj(),
                    ],
                    1,
                    |m, caps, a| {
                        resolve_dotted_ident_fn_go(
                            m,
                            Name::from_obj(caps[0].clone()),
                            List::from_obj(caps[1].clone()),
                            Expr::from_obj(a[0].clone()),
                            Expr::from_obj(caps[2].clone()),
                            LArray::from_obj(caps[3].clone()),
                        )
                        .map_err(|e| e.into_obj())
                    },
                );
                resolve_dotted_ident_fn_with_forall_body(m, rt.clone(), k.into_obj())
            }
            None => {
                for e in previous_exceptions.iter() {
                    crate::elab::term::term_elab_m::log_exception(m, e.clone())?;
                }
                Err(ex)
            }
        }
    })
}

/// `Lean.throwError` specialized in `getElabElimExprInfo` (`MetaM`).
#[lean_obj::lean_export(
    "Lean.throwError._at_._private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.getMVarFromUserName.spec_0._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn throw_error_meta_spec(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::elab::term::term_elab_m::meta_throw_error(
        m,
        lean_types::lean::message::MessageData::from_obj(msg),
    )
}

/// `Lean.throwNamedError` specialized in `mkProjAndCheck` (`MetaM`).
pub fn throw_named_error_meta_spec(
    m: &mut lean_types::monad::MetaM<'_>,
    name: lean_obj::Obj,
    msg: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    let msg = crate::data::vocab::message::tag_with_error_name(
        lean_types::lean::message::MessageData::from_obj(msg),
        Name::from_obj(name),
    );
    crate::elab::term::term_elab_m::meta_throw_error(m, msg)
}

/// `instantiateMVars` specialized in `ElabElim.mkMotive` (`MetaM`).
#[lean_obj::lean_export(
    "Lean.instantiateMVars._at_._private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.getMVarFromUserName.spec_1",
    via = "Lean.Meta.MetaM",
    boxed,
    types(x0 = "lean_obj::Obj")
)]
pub fn instantiate_mvars_meta_spec<E: lean_obj::Value>(
    m: &mut lean_types::monad::MetaM<'_>,
    e: E,
) -> core::result::Result<E, lean_types::lean::exception::Exception> {
    // Over any view of the expression (spec 016): callers hold an `Expr`, the glue an `Obj`.
    use crate::meta::basic::MetaOps as _;
    Ok(E::from_obj(
        m.instantiate_mvars(lean_types::lean::expr::Expr::from_obj(e.into_obj()))
            .into_obj(),
    ))
}

/// `addCompletionInfo info` specialized in `resolveDottedIdentFn` (`TermElabM`): `pushInfoLeaf (.ofCompletionInfo info)`.
#[lean_obj::lean_export(
    "Lean.Elab.addCompletionInfo._at_.Lean.Elab.Term.elabCompletion.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
#[lean_obj::lean_export(
    "Lean.Elab.addCompletionInfo._at_._private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn add_completion_info_term_spec(
    m: &mut lean_types::monad::TermM<'_>,
    info: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, Info, InfoApi as _};
    crate::elab::info_tree::main::push_info_leaf(
        m,
        Info::of_completion_info(CompletionInfo::from_obj(info)),
    );
    Ok(lean_obj::Obj::boxed(0))
}

/// [`without_exporting_term_spec`] with typed views (spec 016: Rust callers call it
/// directly).
pub fn without_exporting_typed(
    m: &mut lean_types::monad::TermM<'_>,
    x: lean_obj::Obj,
    when: bool,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    without_exporting_term_spec(m, x, u8::from(when))
}

/// [`mk_fresh_binder_name_core_spec`] with typed views (spec 016).
pub fn mk_fresh_binder_name_typed(
    m: &mut lean_types::monad::CoreM<'_>,
) -> core::result::Result<lean_types::init::prelude::Name, lean_types::lean::exception::Exception> {
    mk_fresh_binder_name_core_spec(m).map(lean_obj::Value::from_obj)
}

/// `withoutExporting x when` specialized in `resolveLValAux` (`TermElabM`): `withExporting x (isExporting := false)` when `when`, else `x`.
#[lean_obj::lean_export(
    "Lean.withoutExporting._at_.Lean.Elab.Term.elabDoubleQuotedName.spec_1._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
#[lean_obj::lean_export(
    "Lean.withoutExporting._at_._private.Lean.Elab.App.0.Lean.Elab.Term.resolveLValAux.spec_5._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn without_exporting_term_spec(
    m: &mut lean_types::monad::TermM<'_>,
    x: lean_obj::Obj,
    when: u8,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    if when != 0 {
        crate::elab::term::term_elab_m::with_exporting(m, x, false)
    } else {
        crate::elab::term::term_elab_m::run_action(m, &x)
    }
}

/// `throwErrorAt ref msg` specialized in `throwInvalidNamedArg` (`TermElabM`): `withRef ref (throwError msg)`.
#[lean_obj::lean_export(
    "Lean.throwErrorAt._at_.Lean.Elab.Term.throwInvalidNamedArg.spec_0._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn throw_error_at_term_spec(
    m: &mut lean_types::monad::TermM<'_>,
    r: &lean_obj::Obj,
    msg: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    let msg = lean_types::lean::message::MessageData::from_obj(msg);
    crate::elab::term::term_elab_m::with_ref(m, Syntax::cast_ref(r), |m| {
        crate::elab::term::term_elab_m::throw_error(m, msg)
    })
}

/// `mkFreshBinderName` in `CoreM`.
pub fn mk_fresh_binder_name_core_spec(
    m: &mut lean_types::monad::CoreM<'_>,
) -> core::result::Result<lean_obj::Obj, Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    let fresh = m.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    m.state().update(|s| s.with_next_macro_scope(next));
    let ctx = m.ctx().to_cold().quot_context().clone();
    Ok(
        slean_init::core_data::init::prelude::add_macro_scope(ctx, name_of(&["x"]), fresh)
            .into_obj(),
    )
}

/// `withLocalDeclD n type k` in `ElabAppArgs.M` (`map1MetaM` over `withLocalDeclImp` through the
/// app-arguments and term layers): `k` gets the new free variable and runs under both layers,
/// rebuilt over their contexts and states inside the `MetaM` scope; the states it leaves are
/// kept, also on error.
fn with_local_decl_d_app_args<R>(
    m: &mut ElabAppArgsM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut ElabAppArgsM<'_>, Expr) -> Result<R>,
) -> Result<R> {
    use lean_obj::monad::MonadHandle as _;
    let actx = m.ctx().clone();
    let ast0 = m.with_state(|s| s.clone());
    let tctx = m.inner().ctx().clone();
    let tst0 = m.inner().with_state(|s| s.clone());
    let (mut aout, mut tout) = (None, None);
    let r = crate::meta::scoped::with_local_decl_imp(
        m.inner_mut().inner_mut(),
        n,
        lean_types::lean::expr::BinderInfo::Default,
        ty,
        lean_types::lean::local_context::LocalDeclKind::Default as u8,
        |meta, fvar| {
            let (r, ts) = lean_obj::monad::Layer::run(&tctx, tst0, meta.reborrow(), |term| {
                let c = term.ctx();
                let mut term = term.rebind(c);
                let (r, s) = lean_obj::monad::Layer::run(&actx, ast0, term.reborrow(), |am| {
                    let c = am.ctx();
                    k(&mut am.rebind(c), fvar)
                });
                aout = Some(s);
                r
            });
            tout = Some(ts);
            r
        },
    );
    if let Some(s) = tout {
        m.inner_mut().state().set(s);
    }
    if let Some(s) = aout {
        m.state().set(s);
    }
    r
}

/// `forallTelescope type k cleanupAnnotations` in `ElabElim.M` (`map2MetaM` through the
/// eliminator and term layers): `k` gets the telescope's free variables and body and runs under
/// both layers, rebuilt over their contexts and states inside the `MetaM` scope; the states it
/// leaves are kept, also on error.
fn forall_telescope_elab_elim<R>(
    m: &mut ElabElimM<'_>,
    ty: Expr,
    cleanup: bool,
    k: impl FnOnce(&mut ElabElimM<'_>, &[Expr], Expr) -> Result<R>,
) -> Result<R> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let ectx = m.ctx().clone();
    let est0 = m.with_state(|s| s.clone());
    let tctx = m.inner().ctx().clone();
    let tst0 = m.inner().with_state(|s| s.clone());
    let (mut eout, mut tout) = (None, None);
    let r = m
        .inner_mut()
        .inner_mut()
        .forall_telescope(ty, cleanup, |meta, xs, body| {
            let (r, ts) = lean_obj::monad::Layer::run(&tctx, tst0, meta.reborrow(), |term| {
                let c = term.ctx();
                let mut term = term.rebind(c);
                let (r, s) = lean_obj::monad::Layer::run(&ectx, est0, term.reborrow(), |em| {
                    let c = em.ctx();
                    k(&mut em.rebind(c), xs, body)
                });
                eout = Some(s);
                r
            });
            tout = Some(ts);
            r
        });
    if let Some(s) = tout {
        m.inner_mut().state().set(s);
    }
    if let Some(s) = eout {
        m.state().set(s);
    }
    r
}

/// `stx.rewriteBottomUp (·.setInfo info)` (Lean/Syntax.lean): every node, atom and identifier of
/// `stx` rebuilt with `info`, children first.
pub(crate) fn rewrite_bottom_up_set_info(
    info: &lean_types::init::prelude::SourceInfo,
    stx: &lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi as _, SyntaxView};
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            let args: Vec<Syntax> = args
                .iter()
                .map(|a| rewrite_bottom_up_set_info(info, a))
                .collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
        }
        SyntaxView::Atom { val, .. } => Syntax::atom(info.clone(), val.clone()),
        SyntaxView::Ident {
            raw_val,
            val,
            preresolved,
            ..
        } => Syntax::ident(
            info.clone(),
            raw_val.clone(),
            val.clone(),
            preresolved.clone(),
        ),
        _ => Syntax::missing(),
    }
}

/// `mergeFailures`' loop: for each failure (an `.error _ s`), its first info tree, if any, in the
/// command context saved after restoring `s` (`withoutModifyingState`), pushed on the info trees.
fn merge_failures_push_trees(m: &mut TermM<'_>, failures: &LArray<Obj>) -> Result<()> {
    use lean_types::lean::core_m::{SavedStateApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        InfoStateApi as _, InfoTree, InfoTreeApi as _, PartialContextInfo,
        PartialContextInfoApi as _,
    };
    use lean_types::lean::elab::term::term_elab_m::{TermSavedState, TermSavedStateApi as _};
    use lean_types::lean::meta::basic::SavedStateApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    for f in failures.iter() {
        // `let .error _ s := failure | unreachable!`
        let Some(s) = f
            .ctor()
            .filter(|c| c.tag() == 1)
            .map(|c| c.field(1).clone())
        else {
            crate::elab::term::term_elab_m::term_panic::<()>(
                slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.App"),
                    &LString::new("_private.Lean.Elab.App.0.Lean.Elab.Term.mergeFailures"),
                    Nat::from_u64(2252),
                    Nat::from_u64(34),
                    &LString::new("unreachable code has been reached"),
                ),
            )?;
            continue;
        };
        let s = TermSavedState::from_obj(s);
        let tree = s
            .meta()
            .core()
            .to_state()
            .info_state()
            .trees()
            .get(0)
            .cloned();
        if let Some(tree) = tree {
            // withoutModifyingState do s.restore; CommandContextInfo.save
            let saved = crate::elab::term::term_elab_m::save_state(m)?;
            let r = crate::elab::term::term_elab_m::saved_state_restore(m, s.clone(), false)
                .map(|()| crate::elab::info_tree::main::command_context_info_save_meta(m.inner()));
            crate::elab::term::term_elab_m::saved_state_restore(m, saved, false)?;
            let ctx = r?;
            crate::elab::info_tree::main::push_info_tree(
                m,
                InfoTree::context(PartialContextInfo::command_ctx(ctx), tree),
            );
        }
    }
    Ok(())
}

/// `Name.isInternal` (Init/Meta): some component starts with `_`.
fn name_is_internal(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str().starts_with('_') {
                    return true;
                }
                n = pre;
            }
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `reverseFieldLookup env fieldName` (private in Lean): every constant whose last component is
/// `fieldName` and that is not internal, sorted by `Name.lt`.
pub fn reverse_field_lookup(env: LeanEnvironment, field_name: LString) -> LArray<Name> {
    reverse_field_lookup_export(&env, field_name)
}

#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.reverseFieldLookup", boxed)]
pub fn reverse_field_lookup_export(env: &LeanEnvironment, field_name: LString) -> LArray<Name> {
    let env = env.clone();
    // `env.constants.fold`: `ConstMap.fold`, `map₂.foldl f (map₁.foldl f init)` (Lean/ConstMap.lean).
    {
        use lean_types::init::prelude::NameView;
        use lean_types::lean::const_map::ConstMapApi as _;
        let field = field_name.as_str();
        let consts = crate::env::environment::constants(env);
        let step = |mut acc: Vec<Name>, n: &Name| {
            if let NameView::Str { str, .. } = n.view()
                && str.as_str() == field
                && !name_is_internal(n)
            {
                acc.push(n.clone());
            }
            acc
        };
        let acc = slean_rt::containers::const_trie::fold(
            consts.map1().as_obj(),
            Vec::new(),
            |acc, n, _| step(acc, n),
        );
        let map2 = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            Name,
            lean_types::lean::declaration::ConstantInfo,
        >::from_obj(consts.map2().clone());
        use slean_rt::containers::PersistentHashMapExt as _;
        let mut names: Vec<Name> = map2.foldl(acc, |acc, n, _| step(acc, n));
        // `qsort (lt := Name.lt)`: the names are distinct, so any sort gives Lean's order.
        names.sort_by(slean_rt::containers::name::cmp);
        LArray::from_vec(names)
    }
}

static K_CHOICE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["choice"]));
static K_PROJ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "proj"]));
static K_PIPE_PROJ: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "pipeProj"]));
static K_EXPLICIT_UNIV: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicitUniv"]));
static K_NAMED_PATTERN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "namedPattern"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static K_DOT_IDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "dotIdent"]));
static K_EXPLICIT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicit"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_FIELD_IDX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["fieldIdx"]));

/// How `elabAppFn`'s syntax match ends (the `match f with` alternatives).
enum AppFnCase {
    FieldIdx(Syntax, Syntax, Option<Syntax>),
    FieldName(Syntax, Syntax, Option<Syntax>),
    NamedPattern,
    Id(Syntax, Option<Syntax>),
    DottedIdent(Syntax, Option<Syntax>),
    Explicit,
    Unsupported,
    Hole,
    Default,
}

/// `elabAppFn`'s `match f with`: which alternative `f` takes, with the parts it binds (the
/// universes as the `.{…}` syntax whose separated arguments are elaborated).
fn elab_app_fn_case(f: &Syntax) -> AppFnCase {
    use crate::elab::quot::{arg, is_of_kind, matches_null};
    fn is(s: &Syntax, k: &'static LeanLazy<Name>) -> bool {
        is_of_kind(s, k.get())
    }
    let field = |e: Syntax, fld: Syntax, us: Option<Syntax>| {
        if is(&fld, &K_FIELD_IDX) {
            AppFnCase::FieldIdx(e, fld, us)
        } else if is(&fld, &K_IDENT) {
            AppFnCase::FieldName(e, fld, us)
        } else {
            AppFnCase::Default
        }
    };
    if is(f, &K_PROJ) {
        // `$(e).$idx:fieldIdx`, `$(e).$field:ident`
        return field(arg(f, 0), arg(f, 2), None);
    }
    if is(f, &K_PIPE_PROJ) {
        // `$e |>.$idx:fieldIdx` / `$e |>.$field:ident`, optionally `.{$us,*}`, no arguments
        let fld = arg(f, 2);
        if !is(&fld, &K_FIELD_IDX) && !is(&fld, &K_IDENT) {
            return AppFnCase::Default;
        }
        let (univs, rest) = (arg(f, 3), arg(f, 4));
        if matches_null(&univs, 0) {
            return if matches_null(&rest, 0) {
                field(arg(f, 0), fld, None)
            } else {
                AppFnCase::Default
            };
        }
        if matches_null(&univs, 3) && matches_null(&rest, 0) {
            return field(arg(f, 0), fld, Some(arg(&univs, 1)));
        }
        return AppFnCase::Default;
    }
    if is(f, &K_EXPLICIT_UNIV) {
        let head = arg(f, 0);
        let us = Some(arg(f, 2));
        if is(&head, &K_PROJ) {
            return field(arg(&head, 0), arg(&head, 2), us);
        }
        if is(&head, &K_IDENT) {
            return AppFnCase::Id(head, us);
        }
        if is(&head, &K_DOT_IDENT) {
            let id = arg(&head, 1);
            return if is(&id, &K_IDENT) {
                AppFnCase::DottedIdent(id, us)
            } else {
                AppFnCase::Default
            };
        }
        return AppFnCase::Default;
    }
    if is(f, &K_NAMED_PATTERN) {
        // `$_:ident@$_:term`
        return if is(&arg(f, 0), &K_IDENT) && matches_null(&arg(f, 2), 0) {
            AppFnCase::NamedPattern
        } else {
            AppFnCase::Default
        };
    }
    if is(f, &K_IDENT) {
        return AppFnCase::Id(f.clone(), None);
    }
    if is(f, &K_DOT_IDENT) {
        let id = arg(f, 1);
        return if is(&id, &K_IDENT) {
            AppFnCase::DottedIdent(id, None)
        } else {
            AppFnCase::Default
        };
    }
    if is(f, &K_EXPLICIT) {
        // `@$_:ident`, `@$_:ident.{…}`, `@$(_).$_:fieldIdx`, `@$(_).$_:ident`,
        // `@$(_).$_:ident.{…}`, `@.$_:ident`, `@.$_:ident.{…}`; any other `@$_` is unsupported.
        let x = arg(f, 1);
        let ok = if is(&x, &K_IDENT) {
            true
        } else if is(&x, &K_EXPLICIT_UNIV) {
            let h = arg(&x, 0);
            is(&h, &K_IDENT)
                || (is(&h, &K_PROJ) && is(&arg(&h, 2), &K_IDENT))
                || (is(&h, &K_DOT_IDENT) && is(&arg(&h, 1), &K_IDENT))
        } else if is(&x, &K_PROJ) {
            let fld = arg(&x, 2);
            is(&fld, &K_FIELD_IDX) || is(&fld, &K_IDENT)
        } else if is(&x, &K_DOT_IDENT) {
            is(&arg(&x, 1), &K_IDENT)
        } else {
            false
        };
        return if ok {
            AppFnCase::Explicit
        } else {
            AppFnCase::Unsupported
        };
    }
    if is(f, &K_HOLE) {
        return AppFnCase::Hole;
    }
    AppFnCase::Default
}

/// `elabAppFn f lvals namedArgs args expectedType? explicit ellipsis overloaded acc` (private in
/// Lean): the candidates for the function `f` (one per alternative of a choice node and per
/// resolution of a name), each an `observing` result pushed on `acc`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Elab.App.0.Lean.Elab.Term.elabAppFn", boxed)]
pub fn elab_app_fn(
    m: &mut TermM<'_>,
    f: Syntax,
    lvals: List<LVal>,
    named_args: LArray<NamedArg>,
    args: LArray<Arg>,
    expected_type_q: LOption<Expr>,
    explicit: bool,
    ellipsis: bool,
    overloaded: bool,
    acc: LArray<Obj>,
) -> Result<LArray<Obj>> {
    {
        use lean_types::OptionApi as _;
        use lean_types::lean::elab::term::term_elab_m::{ContextApi as _, LValApi as _};
        if lean_types::externs::init::prelude::name_beq(
            &slean_init::core_data::init::prelude::syntax_get_kind(f.clone()),
            K_CHOICE.get(),
        ) {
            // Choice nodes elaborate with `errToSorry := false`.
            let ctx = m.ctx().clone().with_err_to_sorry(false);
            return m.with_ctx(&ctx, |m| {
                let mut acc = acc;
                let alts: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&f)
                    .iter()
                    .cloned()
                    .collect();
                for (idx, alt) in alts.into_iter().enumerate() {
                    let start = acc.len();
                    acc = elab_app_fn(
                        m,
                        alt,
                        lvals.clone(),
                        named_args.clone(),
                        args.clone(),
                        expected_type_q.clone(),
                        explicit,
                        ellipsis,
                        true,
                        acc,
                    )?;
                    // Record which alternative each new candidate stems from.
                    let mut v: Vec<Obj> = acc.iter().cloned().collect();
                    for c in v.iter_mut().skip(start) {
                        *c = add_choice_resolution_info(
                            f.clone(),
                            Nat::from_u64(idx as u64),
                            c.clone(),
                        );
                    }
                    acc = LArray::from_vec(v);
                }
                Ok(acc)
            });
        }
        let univs = |m: &mut TermM<'_>,
                     us: Option<Syntax>|
         -> Result<List<lean_types::lean::level::Level>> {
            match us {
                None => Ok(List::nil()),
                Some(us) => elab_explicit_univs(
                    m,
                    &slean_init::core_data::init::meta::defs::syntax_get_sep_args(&us),
                ),
            }
        };
        let text = |s: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
        };
        match elab_app_fn_case(&f) {
            AppFnCase::FieldIdx(e, idx_stx, us) => {
                let us = univs(m, us)?;
                let Some(idx) =
                    slean_init::core_data::init::meta::defs::syntax_is_field_idx_q(&idx_stx)
                        .get()
                        .cloned()
                else {
                    let msg = MessageData::compose(
                        MessageData::compose(
                            text("Internal error: Unexpected field index syntax `"),
                            crate::data::vocab::message_format::of_syntax(idx_stx),
                        ),
                        text("`"),
                    );
                    return crate::elab::term::term_elab_m::throw_error(m, msg);
                };
                let lvals = List::cons(LVal::field_idx(idx_stx, idx, us), lvals);
                elab_app_fn(
                    m,
                    e,
                    lvals,
                    named_args,
                    args,
                    expected_type_q,
                    explicit,
                    ellipsis,
                    overloaded,
                    acc,
                )
            }
            AppFnCase::FieldName(e, field, us) => {
                let us = univs(m, us)?;
                let comps: Vec<Syntax> =
                    crate::data::vocab::syntax::ident_components(field, &LOption::none())
                        .iter()
                        .cloned()
                        .collect();
                let last = comps.len().saturating_sub(1);
                let mut new: Vec<LVal> = Vec::with_capacity(comps.len());
                for (i, comp) in comps.into_iter().enumerate() {
                    let levels = if i == last { us.clone() } else { List::nil() };
                    let s = crate::data::data::name::get_string_bang(
                        &slean_init::core_data::init::prelude::syntax_get_id(&comp),
                    );
                    new.push(LVal::field_name(
                        comp,
                        s,
                        levels,
                        LOption::none(),
                        f.clone(),
                    ));
                }
                let mut lvals = lvals;
                for lv in new.into_iter().rev() {
                    lvals = List::cons(lv, lvals);
                }
                elab_app_fn(
                    m,
                    e,
                    lvals,
                    named_args,
                    args,
                    expected_type_q,
                    explicit,
                    ellipsis,
                    overloaded,
                    acc,
                )
            }
            AppFnCase::NamedPattern => {
                let msg = MessageData::compose(
                    MessageData::compose(
                        text("Expected a function, but found the named pattern"),
                        crate::data::vocab::message::indent_d(
                            crate::data::vocab::message_format::of_syntax(f),
                        ),
                    ),
                    crate::data::vocab::message::message_note(text(
                        "Named patterns `<identifier>@<term>` can only be used when pattern-matching",
                    )),
                );
                crate::elab::term::term_elab_m::throw_error(m, msg)
            }
            AppFnCase::Id(id, us) => {
                let us = univs(m, us)?;
                elab_app_fn_id(
                    m,
                    id,
                    us,
                    lvals,
                    named_args,
                    args,
                    expected_type_q,
                    explicit,
                    ellipsis,
                    overloaded,
                    acc,
                )
            }
            AppFnCase::DottedIdent(id, us) => {
                let us = univs(m, us)?;
                let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &slean_init::core_data::init::prelude::syntax_get_id(&id),
                );
                let (id2, et) = (id.clone(), expected_type_q.clone());
                let res = crate::elab::term::term_elab_m::with_ref(m, &f, move |m| {
                    resolve_dotted_ident_fn(m, id2, n, us, et)
                })?;
                elab_app_fn_resolutions(
                    m,
                    f,
                    List::from_obj(res),
                    lvals,
                    named_args,
                    args,
                    expected_type_q,
                    explicit,
                    ellipsis,
                    overloaded,
                    acc,
                    true,
                    true,
                )
            }
            AppFnCase::Explicit => elab_app_fn(
                m,
                crate::elab::quot::arg(&f, 1),
                lvals,
                named_args,
                args,
                expected_type_q,
                true,
                ellipsis,
                overloaded,
                acc,
            ),
            AppFnCase::Unsupported => Err(crate::elab::exception::internal(
                crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get(),
            )),
            AppFnCase::Hole => crate::elab::term::term_elab_m::throw_error(
                m,
                text("A placeholder `_` cannot be used where a function is expected"),
            ),
            AppFnCase::Default => {
                let catch_postpone = !overloaded;
                let s = if lvals.is_nil() && named_args.len() == 0 && args.len() == 0 {
                    crate::elab::term::term_elab_m::observing_r(m, |m| {
                        if overloaded {
                            crate::elab::term::term_elab_m::elab_term_ensuring_type(
                                m,
                                f.clone(),
                                expected_type_q.clone(),
                                catch_postpone,
                                true,
                                LOption::none(),
                            )
                        } else {
                            crate::elab::term::term_elab_m::elab_term(
                                m,
                                f.clone(),
                                expected_type_q.clone(),
                                true,
                                true,
                            )
                        }
                    })?
                } else {
                    crate::elab::term::term_elab_m::observing_r(m, |m| {
                        let fe = crate::elab::term::term_elab_m::elab_term(
                            m,
                            f.clone(),
                            LOption::none(),
                            catch_postpone,
                            true,
                        )?;
                        let e = elab_app_lvals(
                            m,
                            fe,
                            lvals.clone(),
                            named_args.clone(),
                            args.clone(),
                            expected_type_q.clone(),
                            explicit,
                            ellipsis,
                        )?;
                        if overloaded {
                            crate::elab::term::term_elab_m::ensure_has_type(
                                m,
                                expected_type_q.clone(),
                                e,
                                LOption::none(),
                                LOption::none(),
                            )
                        } else {
                            Ok(e)
                        }
                    })?
                };
                Ok(acc.push(s.into_obj()))
            }
        }
    }
}

/// `resolveGlobalName id enableLog` (Lean/ResolveName.lean) in any monad over `CoreM`: slean-env's
/// direct form.
pub use crate::env::resolve_name::direct::resolve_global_name;

/// `forallTelescopeReducing type k whnfType cleanupAnnotations` as `elabAppArgs.elabAsElim?`'s
/// compiled specialization (`TermElabM`; other crates' Rust calls the symbol):
/// [`crate::elab::term::term_elab_m::forall_telescope_reducing`].
#[lean_obj::lean_export(
    "Lean.Meta.forallTelescopeReducing._at_._private.Lean.Elab.App.0.Lean.Elab.Term.elabAppArgs.elabAsElim?.spec_2._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn forall_telescope_reducing_at_elab_as_elim(
    m: &mut TermM<'_>,
    ty: Obj,
    k: Obj,
    whnf_type: u8,
    cleanup: u8,
) -> Result<Obj> {
    crate::elab::term::term_elab_m::forall_telescope_reducing(
        m,
        Expr::from_obj(ty),
        k,
        whnf_type != 0,
        cleanup != 0,
    )
}

/// `throwInvalidNamedArg`'s code-action title (its suggestions' `_lam_0`):
/// `` s!"Change argument name `{namedArg.name}` to `{s}`" `` (`tick` is the closing `` ` ``).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Elab.Term.throwInvalidNamedArg.spec_1._lam_0",
    boxed
)]
pub fn invalid_named_arg_title(named_arg: Obj, escape: u8, tick: &Obj, s: &Obj) -> Obj {
    use lean_types::lean::elab::arg::NamedArgApi as _;
    let name = NamedArg::from_obj(named_arg).name().clone();
    let name =
        slean_init::core_data::init::data::to_string::name::name_to_string(name, escape != 0);
    let t = format!(
        "Change argument name `{}` to `{}{}",
        name.as_str(),
        LString::cast_ref(s).as_str(),
        LString::cast_ref(tick).as_str()
    );
    LString::new(&t).into_obj()
}

/// `throwNoExpectedType`'s code-action title (its suggestions' `_lam_0`): `s!"Change to {s}"`.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_._private.Lean.Elab.App.0.Lean.Elab.Term.resolveDottedIdentFn.throwNoExpectedType.spec_0._lam_0",
    boxed
)]
pub fn change_to_title(s: &Obj) -> Obj {
    LString::new(&format!("Change to {}", LString::cast_ref(s).as_str())).into_obj()
}

/// `throwInvalidFieldAt`'s code-action title (its suggestions' `_lam_0`): `s!"Change to .{s}"`.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_._private.Lean.Elab.App.0.Lean.Elab.Term.resolveLValAux.throwInvalidFieldAt.spec_4._lam_0",
    boxed
)]
pub fn change_to_field_title(s: &Obj) -> Obj {
    LString::new(&format!("Change to .{}", LString::cast_ref(s).as_str())).into_obj()
}

/// `findDeprecatedBinderName?`'s code-action title (its loop's `_lam_0`):
/// `` s!"Rename argument `{entry.oldArg}` to `{s}`" ``.
#[lean_obj::lean_export(
    "List.forIn'.loop._at_._private.Lean.Elab.App.0.Lean.Elab.Term.findDeprecatedBinderName?.spec_3._redArg._lam_0",
    boxed
)]
pub fn rename_argument_title(old_arg: Obj, escape: u8, s: &Obj) -> Obj {
    let old = slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::from_obj(old_arg),
        escape != 0,
    );
    let t = format!(
        "Rename argument `{}` to `{}`",
        old.as_str(),
        LString::cast_ref(s).as_str()
    );
    LString::new(&t).into_obj()
}

/// `synthesizePendingAndNormalizeFunType`'s code-action title (its loop's `_lam_0`):
/// `` s!"Delete deprecated argument `{entry.oldArg}`" ``.
#[lean_obj::lean_export(
    "List.forIn'.loop._at_._private.Lean.Elab.App.0.Lean.Elab.Term.ElabAppArgs.synthesizePendingAndNormalizeFunType.spec_1._redArg._lam_0",
    boxed
)]
pub fn delete_argument_title(old_arg: Obj, escape: u8, _s: &Obj) -> Obj {
    let old = slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::from_obj(old_arg),
        escape != 0,
    );
    LString::new(&format!("Delete deprecated argument `{}`", old.as_str())).into_obj()
}

/// The hint suggestions' code-action titles: closures over the exported lambda symbols (their
/// Rust ports above), which header and command snapshots can compact, unlike Rust closures.
mod title_paps {
    lean_obj::import! {
        pub pap fn invalid_named_arg(named_arg: lean_obj::Obj, escape: lean_obj::Obj, tick: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_throwInvalidNamedArg_spec__1___lam__0___boxed" / 4;
        pub pap fn change_to() -> lean_obj::closure::Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_App_0__Lean_Elab_Term_resolveDottedIdentFn_throwNoExpectedType_spec__0___lam__0___boxed" / 1;
        pub pap fn change_to_field() -> lean_obj::closure::Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_App_0__Lean_Elab_Term_resolveLValAux_throwInvalidFieldAt_spec__4___lam__0___boxed" / 1;
        pub pap fn rename_argument(old_arg: lean_obj::Obj, escape: lean_obj::Obj) -> lean_obj::closure::Closure = "l_List_forIn_x27_loop___at___00__private_Lean_Elab_App_0__Lean_Elab_Term_findDeprecatedBinderName_x3f_spec__3___redArg___lam__0___boxed" / 3;
        pub pap fn delete_argument(old_arg: lean_obj::Obj, escape: lean_obj::Obj) -> lean_obj::closure::Closure = "l_List_forIn_x27_loop___at___00__private_Lean_Elab_App_0__Lean_Elab_Term_ElabAppArgs_synthesizePendingAndNormalizeFunType_spec__1___redArg___lam__0___boxed" / 3;
    }
}

/// `` m!"`{.ofConstName n}`" ``.
fn quoted_const_name(n: &Name) -> MessageData {
    let tick =
        || crate::data::vocab::message_format::string_to_message_data_port(LString::new("`"));
    MessageData::compose(
        MessageData::compose(
            tick(),
            crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
        ),
        tick(),
    )
}

/// A hint suggestion over `s` (no span, no preview span).
fn hint_suggestion(
    s: lean_types::lean::meta::try_this::Suggestion,
    span_q: LOption<Syntax>,
    granularity: lean_types::lean::meta::hint::DiffGranularity,
) -> lean_types::lean::meta::hint::Suggestion {
    use lean_types::lean::meta::hint::{Suggestion, SuggestionApi as _};
    Suggestion::mk(s, span_q, LOption::none(), granularity)
}

/// `throwInvalidNamedArg`'s suggestions: each valid name, shown as `` `name`: `` and offered as a
/// replacement of the argument name at `span`.
fn named_arg_hint_suggestions(
    named_arg: &NamedArg,
    span: &Syntax,
    names: &LArray<Name>,
) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let to_s = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
    let title = title_paps::invalid_named_arg(
        named_arg.clone().into_obj(),
        Obj::boxed(1),
        LString::new("`").into_obj(),
    );
    let v: Vec<_> = names
        .iter()
        .map(|n| {
            let s = to_s(n);
            let pre = LString::new(&format!("`{}`: ", s.as_str()));
            hint_suggestion(
                Suggestion::mk(
                    SuggestionText::string(s),
                    LOption::some(pre),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::some(title.clone().into_obj()),
                ),
                LOption::some(span.clone()),
                lean_types::lean::meta::hint::DiffGranularity::Auto,
            )
        })
        .collect();
    LArray::from_vec(v)
}

/// `resolveDottedIdentFn.throwNoExpectedType`'s suggestions: each candidate as an identifier,
/// described by its name.
fn dotted_ident_hint_suggestions(
    names: &LArray<Name>,
) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let v: Vec<_> = names
        .iter()
        .map(|n| {
            hint_suggestion(
                Suggestion::mk(
                    SuggestionText::tsyntax(
                        crate::elab::quot::name(&["ident"]),
                        slean_init::core_data::init::meta::defs::mk_ident(n.clone()),
                    ),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::some(quoted_const_name(n)),
                    LOption::some(title_paps::change_to().into_obj()),
                ),
                LOption::none(),
                lean_types::lean::meta::hint::DiffGranularity::Auto,
            )
        })
        .collect();
    LArray::from_vec(v)
}

/// `throwInvalidFieldAt`'s suggestions: each field name, as `.name` when there is one
/// (`diffGranularity := .all`) or described by its full name when there are several.
fn field_hint_suggestions(
    names: &LArray<Name>,
    one: bool,
) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    use lean_types::lean::meta::hint::DiffGranularity;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let v: Vec<_> = names
        .iter()
        .map(|n| {
            let s = crate::data::data::name::get_string_bang(n);
            let (pre, msg, granularity) = if one {
                (
                    LOption::some(LString::new(".")),
                    LOption::none(),
                    DiffGranularity::All,
                )
            } else {
                (
                    LOption::none(),
                    LOption::some(quoted_const_name(n)),
                    DiffGranularity::Auto,
                )
            };
            hint_suggestion(
                Suggestion::mk(
                    SuggestionText::string(s),
                    pre,
                    LOption::none(),
                    LOption::none(),
                    msg,
                    LOption::some(title_paps::change_to_field().into_obj()),
                ),
                LOption::none(),
                granularity,
            )
        })
        .collect();
    LArray::from_vec(v)
}

/// `synthesizePendingAndNormalizeFunType`'s loop over the named arguments when the function is
/// not a function (its first iteration throws): a deprecated argument without a replacement is an
/// error with a deletion hint, any other one an invalid argument name.
fn named_args_not_applicable(
    m: &mut ElabAppArgsM<'_>,
    f: &Expr,
    named_args: &List<NamedArg>,
) -> Result<()> {
    use lean_types::lean::elab::arg::NamedArgApi as _;
    use lean_types::lean::elab::deprecated_arg::DeprecatedArgEntryApi as _;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let Some(na) = named_args.iter().next().cloned() else {
        return Ok(());
    };
    let head = crate::data::vocab::expr::get_app_fn(f);
    let is_const = matches!(head.view(), lean_types::lean::expr::ExprView::Const { .. });
    if is_const {
        let tm = m.inner_mut();
        let env = tm.inner().inner().with_state(|s| {
            use lean_types::lean::core_m::StateApi as _;
            s.env().clone()
        });
        let opts = crate::env::core_m_ops::checked_options(tm.inner().inner().ctx());
        if crate::elab::options::get_bool_option(
            &opts,
            &name_of(&["linter", "deprecated", "arg"]),
            true,
        ) {
            let decl = crate::data::vocab::expr::const_name_bang(&head);
            if let Some(entry) =
                crate::elab::deprecated_arg::find_deprecated_arg_q(env, &decl, na.name())
                    .get()
                    .cloned()
            {
                if entry.new_arg_q().get().is_none() {
                    let msg = crate::elab::deprecated_arg::format_deprecated_arg_msg(entry.clone());
                    let r = na.r#ref().clone();
                    let original = matches!(
                        slean_init::core_data::init::prelude::syntax_get_head_info(&r).view(),
                        lean_types::init::prelude::SourceInfoView::Original { .. }
                    );
                    let hint = if original {
                        let title = title_paps::delete_argument(
                            entry.old_arg().clone().into_obj(),
                            Obj::boxed(1),
                        );
                        let s = hint_suggestion(
                            Suggestion::mk(
                                SuggestionText::string(LString::new("")),
                                LOption::none(),
                                LOption::none(),
                                LOption::none(),
                                LOption::none(),
                                LOption::some(title.into_obj()),
                            ),
                            LOption::some(r.clone()),
                            lean_types::lean::meta::hint::DiffGranularity::Auto,
                        );
                        let header = crate::data::vocab::message::message_of_format(
                            lean_types::init::data::format::basic::Format::text(LString::new(
                                "Delete this argument:",
                            )),
                        );
                        crate::meta::hint::exports::message_data_hint(
                            tm.inner_mut().inner_mut(),
                            header,
                            &LArray::from_vec(vec![s]),
                            LOption::none(),
                            LOption::none(),
                            false,
                        )?
                    } else {
                        crate::lean_globals::lean::message::NIL.get().clone()
                    };
                    let msg = MessageData::compose(msg, hint);
                    return crate::elab::term::term_elab_m::with_ref(tm, &r, |tm| {
                        crate::elab::term::term_elab_m::throw_error(tm, msg)
                    });
                }
            }
        }
    }
    let valid = get_found_named_args(m)?;
    let fn_q = if is_const {
        LOption::some(crate::data::vocab::expr::const_name_bang(&head))
    } else {
        LOption::none()
    };
    throw_invalid_named_arg(m.inner_mut(), na, fn_q, valid)?;
    Ok(())
}

/// `findDeprecatedBinderName?`'s loop: the first named argument whose deprecated name was renamed
/// to `binderName`, its deprecation warning (tagged `deprecatedArgExt`, with a rename hint)
/// logged at it.
fn deprecated_binder_name_loop(
    m: &mut TermM<'_>,
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
    binder_name: &Name,
    named_args: &List<NamedArg>,
) -> Result<LOption<NamedArg>> {
    use lean_types::lean::elab::arg::NamedArgApi as _;
    use lean_types::lean::elab::deprecated_arg::DeprecatedArgEntryApi as _;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    for na in named_args.iter() {
        let Some(entry) =
            crate::elab::deprecated_arg::find_deprecated_arg_q(env.clone(), decl_name, na.name())
                .get()
                .cloned()
        else {
            continue;
        };
        let Some(new_arg) = entry.new_arg_q().get().cloned() else {
            continue;
        };
        if !lean_types::externs::init::prelude::name_beq(&new_arg, binder_name) {
            continue;
        }
        let msg = crate::elab::deprecated_arg::format_deprecated_arg_msg(entry.clone());
        let span = crate::elab::quot::arg(na.r#ref(), 1);
        let original = matches!(
            slean_init::core_data::init::prelude::syntax_get_head_info(&span).view(),
            lean_types::init::prelude::SourceInfoView::Original { .. }
        );
        let hint = if original {
            let to_s = |n: &Name| {
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
            };
            let title =
                title_paps::rename_argument(entry.old_arg().clone().into_obj(), Obj::boxed(1));
            let s = hint_suggestion(
                Suggestion::mk(
                    SuggestionText::string(to_s(&new_arg)),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::some(title.into_obj()),
                ),
                LOption::some(span),
                lean_types::lean::meta::hint::DiffGranularity::Auto,
            );
            let header = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(LString::new(
                    "Rename this argument:",
                )),
            );
            crate::meta::hint::exports::message_data_hint(
                m.inner_mut().inner_mut(),
                header,
                &LArray::from_vec(vec![s]),
                LOption::none(),
                LOption::none(),
                false,
            )?
        } else {
            crate::lean_globals::lean::message::NIL.get().clone()
        };
        let msg = MessageData::compose(
            MessageData::tagged(name_of(&["Lean", "Elab", "deprecatedArgExt"]), msg),
            hint,
        );
        crate::core::rt::log::log_warning_at(m, na.r#ref(), msg)?;
        return Ok(LOption::some(na.clone()));
    }
    Ok(LOption::none())
}

mod identifier_suggestion_imports {
    lean_obj::global! {
        /// `identifierSuggestionsImpl` (Lean/IdentifierSuggestion.lean): the `suggest_for`
        /// extensions, existing-to-incorrect and incorrect-to-existing.
        pub static IDENTIFIER_SUGGESTIONS_IMPL: lean_obj::Obj = "l___private_Lean_IdentifierSuggestion_0__Lean_identifierSuggestionsImpl";
    }
}

/// `getSuggestions incorrectName` (Lean/IdentifierSuggestion.lean): the identifiers `suggest_for`
/// suggests for `incorrectName`, this module's then each imported module's (a binary search by
/// `Name.quickLt` in its sorted entries).
fn get_suggestions(
    env: &lean_types::lean::environment::LeanEnvironment,
    incorrect: &Name,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        PersistentEnvExtensionStateApi as _,
    };
    use slean_rt::containers::tree_map::TreeMapExt as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
    type St = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, NameSet>;
    type Entry = lean_types::Prod<Name, LArray<Name>>;
    let cmp = |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b);
    let pair = lean_types::Prod::<Obj, Obj>::cast_ref(
        identifier_suggestion_imports::IDENTIFIER_SUGGESTIONS_IMPL.get(),
    );
    let ext = PersistentEnvExtension::<Entry, Entry, St>::cast_ref(pair.snd());
    let mode = ext.to_env_extension().async_mode().clone();
    let inst: lean_types::init::prelude::Inhabited<
        lean_types::lean::environment::PersistentEnvExtensionState<Entry, St>,
    > = lean_obj::retype(
        crate::env::environment::inst_inhabited_persistent_env_extension_state(lean_obj::retype(
            lean_types::init::prelude::Inhabited::<St>::from_obj(St::empty().into_obj()),
        )),
    );
    let st = crate::env::typed::env_ext_get_state_unsafe(
        &inst,
        ext.to_env_extension(),
        env.clone(),
        &mode,
        <Name as lean_types::init::prelude::NameApi>::anonymous(),
        false,
    );
    let local: NameSet = st
        .state()
        .get(cmp, incorrect)
        .cloned()
        .unwrap_or_else(NameSet::empty);
    st.imported_entries()
        .iter()
        .fold(local, |results, entries| {
            // `entries.binSearch (incorrectName, default) (Name.quickLt ·.1 ·.1)`
            let (mut lo, mut hi) = (0usize, entries.len());
            let mut found = None;
            while lo < hi {
                let mid = (lo + hi) / 2;
                let e = entries.get(mid).expect("in bounds");
                match cmp(e.fst(), incorrect) {
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                    std::cmp::Ordering::Equal => {
                        found = Some(e.clone());
                        break;
                    }
                }
            }
            match found {
                None => results,
                Some(e) => e
                    .snd()
                    .iter()
                    .fold(results, |acc, n| acc.insert(cmp, n.clone())),
            }
        })
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "app/derived.rs"]
pub mod derived;
