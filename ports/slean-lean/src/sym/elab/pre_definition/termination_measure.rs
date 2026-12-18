//! Port of `TerminationMeasure.structuralArg`, `elab` and `delab` from Lean v4.35.0's
//! `src/Lean/Elab/PreDefinition/TerminationMeasure.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the parameter a structural termination measure picks (`structuralArg`), the
//! measure elaborated from a `termination_by` clause (`elab`) and delaborated back to one (`delab`).

use crate::core::rt::names::name as name_of;
use crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope;
use crate::sym::elab::pre_definition::util::Res;
use lean_obj::Nat;
use lean_types::lean::elab::pre_definition::termination_measure::{
    TerminationMeasure, TerminationMeasureApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

const DECL: &str = "PANIC at Lean.Elab.TerminationMeasure.structuralArg Lean.Elab.PreDefinition.TerminationMeasure";

/// `measure.structuralArg`: the index of the parameter the measure's body is.
pub fn structural_arg(m: &mut MetaM<'_>, measure: &TerminationMeasure) -> Res<Nat> {
    if !measure.structural() {
        crate::sym::sym_m::lean_panic(&format!(
            "{DECL}:90:2: assertion violation: measure.structural\n  "
        ));
    }
    lambda_telescope(m, measure.r#fn().clone(), |_, ys, e| {
        match ys
            .iter()
            .position(|y| slean_leanobj::expr_eq::expr_eqv(y, &e))
        {
            Some(i) => Ok(Nat::from_u64(i as u64)),
            None => {
                crate::sym::sym_m::lean_panic(&format!(
                    "{DECL}:93:8: TerminationMeasure.structuralArg: body not one of the parameters"
                ));
                Err(
                    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone(),
                )
            }
        }
    })
}

/// `measure.structuralArg`.
#[lean_obj::lean_export("Lean.Elab.TerminationMeasure.structuralArg", boxed)]
pub fn entry_structural_arg(m: &mut MetaM<'_>, measure: TerminationMeasure) -> Res<Nat> {
    structural_arg(m, &measure)
}

type TermM<'a> = lean_types::monad::TermM<'a>;
type MetaContext = lean_types::lean::meta::basic::Context;
use crate::core::rt::message::{indent_expr, of_expr, of_str};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::pre_definition::termination_hint::{TerminationBy, TerminationByApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::{Option as LOption, Prod, ProdApi};

const ELAB_DECL: &str =
    "PANIC at Lean.Elab.TerminationMeasure.elab Lean.Elab.PreDefinition.TerminationMeasure";

fn cat(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

/// `throwErrorAt ref msg` (`withRef ref (throwError msg)`) at `TermElabM`.
fn throw_error_at<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> Res<T> {
    use crate::core::rt::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = slean_init::core_data::init::prelude::replace_ref(r, &m.trace_core().ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `withReader (fun ctx => ...)` at the Meta layer of a `TermElabM` computation.
fn with_meta_ctx<T>(
    m: &mut TermM<'_>,
    ctx: &MetaContext,
    f: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    m.with_inner(|meta| meta.rebind(ctx), |m| f(m))
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations`'s Meta context, variables and
/// body (the continuation then runs in that context).
fn forall_bounded_telescope_ctx(
    m: &mut MetaM<'_>,
    ty: Expr,
    max: usize,
    cleanup: bool,
) -> Res<(MetaContext, LArray<Expr>, Expr)> {
    let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        Vec::new(),
        2,
        |mm, _caps, args| {
            let mut it = args.into_iter();
            let xs = it.next().expect("a telescope's free variables");
            let body = it.next().expect("a telescope's body");
            Ok(Prod::new(
                mm.ctx().clone(),
                Prod::new(LArray::<Expr>::from_obj(xs), Expr::from_obj(body)),
            )
            .into_obj())
        },
    );
    let r = crate::meta::scoped::exports::forall_bounded_telescope_imp(
        m,
        ty,
        LOption::some(Nat::from_u64(max as u64)),
        k.into_obj(),
        cleanup,
        false,
    )?;
    let p = Prod::<MetaContext, Prod<LArray<Expr>, Expr>>::from_obj(r);
    Ok((
        p.fst().clone(),
        p.snd().fst().clone(),
        p.snd().snd().clone(),
    ))
}

/// `parameters n` (the private helper): "one parameter", "{n} parameters".
fn parameters(n: usize) -> MessageData {
    if n == 1 {
        of_str("one parameter")
    } else {
        cat(
            crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
                    &n.to_string(),
                )),
            ),
            of_str(" parameters"),
        )
    }
}

fn default_exception() -> Exception {
    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone()
}

/// `TerminationMeasure.elab funName type arity extraParams hint` (`TermElabM`, under
/// `withDeclName funName`): the measure's function, abstracted over the parameters before the
/// colon, the variables `termination_by` binds and the remaining extra parameters.
#[lean_obj::lean_export("Lean.Elab.TerminationMeasure.elab", boxed)]
pub fn elab(
    m: &mut TermM<'_>,
    fun_name: Name,
    ty: Expr,
    arity: Nat,
    extra_params: Nat,
    hint: TerminationBy,
) -> Res<TerminationMeasure> {
    let caps = vec![
        fun_name.clone().into_obj(),
        ty.into_obj(),
        arity.into_obj(),
        extra_params.into_obj(),
        hint.into_obj(),
    ];
    let k =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |m, caps, _| {
            elab_core(
                m,
                Name::from_obj(caps[0].clone()),
                Expr::from_obj(caps[1].clone()),
                Nat::from_obj(caps[2].clone()),
                Nat::from_obj(caps[3].clone()),
                TerminationBy::from_obj(caps[4].clone()),
            )
            .map(|t| t.into_obj())
            .map_err(|e| e.into_obj())
        });
    let r = crate::elab::term::term_elab_m::with_decl_name(m, fun_name, k.into_obj())?;
    Ok(TerminationMeasure::from_obj(r))
}

fn elab_core(
    m: &mut TermM<'_>,
    fun_name: Name,
    ty: Expr,
    arity: Nat,
    extra_params: Nat,
    hint: TerminationBy,
) -> Res<TerminationMeasure> {
    if extra_params > arity {
        crate::sym::sym_m::lean_panic(&format!(
            "{ELAB_DECL}:54:2: assertion violation: extraParams ≤ arity\n  "
        ));
        return Err(default_exception());
    }
    let vars = LArray::<Syntax>::from_obj(hint.vars().clone());
    let extra = extra_params.to_small().unwrap_or(usize::MAX);
    if vars.len() > extra {
        let mut msg = cat(
            cat(
                parameters(vars.len()),
                of_str(" bound in `termination_by`, but the body of "),
            ),
            cat(
                cat(
                    cat(
                        crate::data::vocab::message::message_of_name(fun_name.clone()),
                        of_str(" only binds "),
                    ),
                    parameters(extra),
                ),
                of_str("."),
            ),
        );
        let first = vars.get(0).cloned().expect("nonempty");
        if slean_init::core_data::init::prelude::syntax_is_of_kind(first.clone(), &ident_kind())
            && crate::data::data::name::is_suffix_of(
                &slean_init::core_data::init::prelude::syntax_get_id(&first),
                &fun_name,
            )
        {
            msg = cat(
                cat(
                    msg,
                    of_str(" (Since Lean v4.6.0, the `termination_by` clause no longer "),
                ),
                of_str("expects the function name here.)"),
            );
        }
        return throw_error_at(m, hint.r#ref(), msg);
    }
    let caps = vec![
        ty.into_obj(),
        (arity.sub(&extra_params)).into_obj(),
        extra_params.into_obj(),
        hint.clone().into_obj(),
    ];
    let x =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |m, caps, _| {
            telescope_and_body(
                m,
                Expr::from_obj(caps[0].clone()),
                Nat::cast_ref(&caps[1]).to_small().unwrap_or(usize::MAX),
                Nat::from_obj(caps[2].clone()),
                TerminationBy::from_obj(caps[3].clone()),
            )
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
        });
    let r = Expr::from_obj(crate::elab::term::term_elab_m::without_err_to_sorry_imp(
        m,
        x.into_obj(),
    )?);
    crate::meta::check::exports::check(
        m.inner_mut(),
        r.clone(),
        lean_types::init::meta_types::TransparencyMode::from_repr(0),
    )?;
    Ok(TerminationMeasure::mk(
        hint.r#ref().clone(),
        hint.structural(),
        r,
    ))
}

/// The parameters before the colon in scope (`forallBoundedTelescope (cleanupAnnotations :=
/// true)`), then `termination_by`'s variables (`elabFunBinders`) and the body.
fn telescope_and_body(
    m: &mut TermM<'_>,
    ty: Expr,
    n: usize,
    extra_params: Nat,
    hint: TerminationBy,
) -> Res<Expr> {
    let (ctx, ys, ty2) = forall_bounded_telescope_ctx(m.inner_mut(), ty, n, true)?;
    with_meta_ctx(m, &ctx, |m| {
        let vars = LArray::<Syntax>::from_obj(hint.vars().clone());
        let caps = vec![
            ys.into_obj(),
            extra_params.into_obj(),
            hint.clone().into_obj(),
        ];
        let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            caps,
            2,
            |m, caps, mut args| {
                let ty3 = LOption::<Expr>::from_obj(args.pop().expect("the expected type"));
                let xs = LArray::<Expr>::from_obj(args.pop().expect("the binders' variables"));
                binders_body(
                    m,
                    LArray::from_obj(caps[0].clone()),
                    xs,
                    ty3,
                    Nat::from_obj(caps[1].clone()),
                    TerminationBy::from_obj(caps[2].clone()),
                )
                .map(|e| e.into_obj())
                .map_err(|e| e.into_obj())
            },
        );
        let r = crate::elab::binders::elab_fun_binders(m, &vars, LOption::some(ty2), k.into_obj())?;
        Ok(Expr::from_obj(r))
    })
}

/// Inside `termination_by`'s binders: the body elaborated (`withSynthesize`), the structural
/// check, and the measure abstracted over the remaining extra parameters.
fn binders_body(
    m: &mut TermM<'_>,
    ys: LArray<Expr>,
    xs: LArray<Expr>,
    ty: LOption<Expr>,
    extra_params: Nat,
    hint: TerminationBy,
) -> Res<Expr> {
    let caps = vec![hint.body().clone().into_obj()];
    let elab_body =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |m, caps, _| {
            crate::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                Syntax::from_obj(caps[0].clone()),
                LOption::none(),
                true,
                true,
                LOption::none(),
            )
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
        });
    // `PostponeBehavior.no`
    let body = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        elab_body.into_obj(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
    )?);
    let mut all: Vec<Expr> = ys.iter().cloned().collect();
    all.extend(xs.iter().cloned());
    if hint.structural()
        && !all
            .iter()
            .any(|e| slean_leanobj::expr_eq::expr_eqv(e, &body))
    {
        let params = crate::data::vocab::message::message_and_list(lean_types::List::from_vec(
            all.iter()
                .map(|e| cat(cat(of_str("'"), of_expr(e)), of_str("'")))
                .collect(),
        ));
        let msg = cat(
            cat(
                of_str("The termination measure of a structurally recursive "),
                cat(
                    cat(
                        cat(of_str("function must be one of the parameters "), params),
                        cat(of_str(", but"), indent_expr(&body)),
                    ),
                    of_str("\nisn't "),
                ),
            ),
            of_str("one of these."),
        );
        return throw_error_at(m, hint.r#ref(), msg);
    }
    // `type'.get!`
    let ty = match ty.get().cloned() {
        Some(t) => t,
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
            );
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone()
        }
    };
    let n_vars = LArray::<Syntax>::from_obj(hint.vars().clone()).len();
    let rest = extra_params
        .to_small()
        .unwrap_or(usize::MAX)
        .saturating_sub(n_vars);
    let (ctx, zs, _) = forall_bounded_telescope_ctx(m.inner_mut(), ty, rest, false)?;
    with_meta_ctx(m, &ctx, |m| {
        all.extend(zs.iter().cloned());
        crate::meta::binding::exports::mk_lambda_fvars(
            m.inner_mut(),
            &LArray::from_vec(all),
            body,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

fn ident_kind() -> Name {
    use lean_types::init::prelude::NameApi as _;
    Name::str(Name::anonymous(), lean_obj::LString::new("ident"))
}

type DelabM<'a> = lean_types::monad::DelabM<'a>;

fn atom(info: &lean_types::init::prelude::SourceInfo, s: &str) -> Syntax {
    use lean_types::init::prelude::SyntaxApi as _;
    Syntax::atom(info.clone(), lean_obj::LString::new(s))
}

fn node(info: &lean_types::init::prelude::SourceInfo, kind: &Name, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi as _;
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

/// `TerminationMeasure.delab arity extraParams measure`: the `termination_by` clause of the
/// measure (for `termination_by?`), its variables named after the binders after the colon.
pub fn delab(
    m: &mut MetaM<'_>,
    arity: &Nat,
    extra_params: Nat,
    measure: TerminationMeasure,
) -> Res<Syntax> {
    use slean_rt::containers::TreeMapExt;
    let n = arity.sub(&extra_params).to_small().unwrap_or(usize::MAX);
    ::lean_obj::retype_result(
        crate::sym::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
            m,
            measure.r#fn().clone(),
            n,
            |m, _ys, e| {
                let go = delab_go(measure.clone(), extra_params.clone(), LArray::new());
                let r = crate::pp::delab_basic::entries7::delab_core(
                    m,
                    e,
                    lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
                    go.into_obj(),
                )?;
                Ok(r.fst().clone())
            },
        ),
    )
}

/// `TerminationMeasure.delab arity extraParams measure` as an entry.
#[lean_obj::lean_export("Lean.Elab.TerminationMeasure.delab", boxed)]
pub fn entry_delab(
    m: &mut MetaM<'_>,
    arity: &Nat,
    extra_params: Nat,
    measure: TerminationMeasure,
) -> Res<Syntax> {
    delab(m, arity, extra_params, measure)
}

/// `delab.go measure n vars` (private) as a `DelabM` action.
fn delab_go(measure: TerminationMeasure, n: Nat, vars: LArray<Syntax>) -> Closure {
    Closure::from_monadic_fn_with::<lean_types::monad::DelabFamily>(
        vec![measure.into_obj(), n.into_obj(), vars.into_obj()],
        0,
        |m, caps, _| {
            go(
                m,
                TerminationMeasure::from_obj(caps[0].clone()),
                Nat::from_obj(caps[1].clone()),
                LArray::from_obj(caps[2].clone()),
            )
            .map(|s| s.into_obj())
            .map_err(|e| e.into_obj())
        },
    )
}

fn go(
    m: &mut DelabM<'_>,
    measure: TerminationMeasure,
    n: Nat,
    vars: LArray<Syntax>,
) -> Res<Syntax> {
    use lean_types::lean::pretty_printer::delaborator::basic::ContextApi as _;
    use lean_types::lean::sub_expr::SubExprApi as _;
    if n.is_zero() {
        return go_zero(m, &measure, vars);
    }
    let e = m.ctx().sub_expr().expr().clone();
    if !matches!(e.view(), lean_types::lean::expr::ExprView::Lam { .. }) {
        return go_zero(m, &measure, vars);
    }
    let i = n.sub(&Nat::from_u64(1));
    let k = Closure::from_monadic_fn_with::<lean_types::monad::DelabFamily>(
        vec![measure.into_obj(), i.into_obj(), vars.into_obj()],
        1,
        |m, caps, mut args| {
            let id = Syntax::from_obj(args.pop().expect("the binder's name"));
            let vars = LArray::<Syntax>::cast_ref(&caps[2]).clone().push(id);
            go(
                m,
                TerminationMeasure::from_obj(caps[0].clone()),
                Nat::from_obj(caps[1].clone()),
                vars,
            )
            .map(|s| s.into_obj())
            .map_err(|e| e.into_obj())
        },
    );
    use slean_rt::containers::TreeSetExt;
    ::lean_obj::retype_result(
        crate::pp::delab_basic::entries8::with_binding_body_unused_name(
            m,
            k.into_obj(),
            false,
            &lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        ),
    )
}

/// `go 0 vars`: the body delaborated, the variables it does not mention as holes (trailing holes
/// dropped), in the `termination_by` syntax.
fn go_zero(m: &mut DelabM<'_>, measure: &TerminationMeasure, vars: LArray<Syntax>) -> Res<Syntax> {
    use crate::core::rt::CoreOps;
    use crate::core::rt::trace::TraceM;
    let body = crate::pp::delab_basic::entries4::delab(m)?;
    let body = Syntax::from_obj(body.into_obj());
    let r = m.trace_core().ref_();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let hole_kind = name_of(&["Lean", "Parser", "Term", "hole"]);
    let hole = node(&info, &hole_kind, vec![atom(&info, "_")]);
    let mut vars: Vec<Syntax> = vars
        .iter()
        .map(|i| {
            if crate::data::vocab::syntax::has_ident(
                &slean_init::core_data::init::prelude::syntax_get_id(i),
                &body,
            ) {
                i.clone()
            } else {
                hole.clone()
            }
        })
        .collect();
    while vars.last().is_some_and(|v| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(v.clone(), &hole_kind)
    }) {
        vars.pop();
    }
    let kind = name_of(&["Lean", "Parser", "Termination", "terminationBy"]);
    let null = name_of(&["null"]);
    let structural = if measure.structural() {
        node(&info, &null, vec![atom(&info, "structural")])
    } else {
        node(&info, &null, vec![])
    };
    let binders = if vars.is_empty() {
        node(&info, &null, vec![])
    } else {
        node(
            &info,
            &null,
            vec![node(&info, &null, vars), atom(&info, "=>")],
        )
    };
    Ok(node(
        &info,
        &kind,
        vec![atom(&info, "termination_by"), structural, binders, body],
    ))
}
