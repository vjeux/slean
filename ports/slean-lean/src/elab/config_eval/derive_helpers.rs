//! Port of the `where` helpers shared by Lean v4.37.0's `src/Lean/Elab/ConfigEval/DeriveEvalTerm.lean`
//! and `DeriveEvalExpr.lean` (Copyright Lean FRO, LLC, Apache 2.0) on lean-obj's safe API:
//! `ensureEvalTerm`/`ensureEvalExpr`'s `getIndType`, `useCtor` and `extraDeps`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi as _, InductiveVal, InductiveValApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi as _};
use lean_types::lean::message::MessageData;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `getConstInfo n` at `TermElabM` (`ensureEvalExpr.getIndType`'s specialization).
fn get_const_info(m: &mut TermM<'_>, n: Name) -> Result<ConstantInfo, Exception> {
    crate::elab::term_ops::get_const_info(m, n)
}

/// `throwError msg` at `TermElabM` (`ensureEvalExpr.getIndType`'s specialization).
fn throw_error(m: &mut TermM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::elab::term::term_elab_m::throw_error(m, msg)
}

fn md(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts.into_iter().reduce(MessageData::compose).unwrap()
}

fn fail<T>(m: &mut TermM<'_>, msg: MessageData) -> R<T> {
    throw_error(m, msg)?;
    unreachable!("throwError returned")
}

fn const_msg(n: &Name, rest: &str) -> MessageData {
    cat(vec![
        md("`"),
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
        md(rest),
    ])
}

/// `getIndType typeRef type`: the inductive type `type` reduces to, without universe parameters,
/// parameters, indices, nesting or reflexivity.
pub fn get_ind_type(m: &mut TermM<'_>, type_ref: &Syntax, ty: &Expr) -> R<InductiveVal> {
    let ty = ty.clone();
    crate::elab::term::term_elab_m::with_ref(m, type_ref, |m| {
        let w = crate::meta::meta_basic::exports::whnf_r(m.inner_mut(), ty.clone())?;
        let Some(n) = crate::data::vocab::expr::const_name_q(&w).get().cloned() else {
            return fail(
                m,
                cat(vec![
                    md("`"),
                    crate::data::vocab::message_format::of_expr_port(ty.clone()),
                    md("` is not a constant"),
                ]),
            );
        };
        let info = get_const_info(m, n.clone())?;
        let ConstantInfoView::InductInfo { val } = info.view() else {
            return fail(m, const_msg(&n, "` is not an inductive type"));
        };
        let ival = val.clone();
        if !(ival
            .to_constant_val()
            .level_params()
            .iter()
            .next()
            .is_none()
            && ival.num_params().to_small() == Some(0)
            && ival.num_indices().to_small() == Some(0))
        {
            return fail(
                m,
                const_msg(&n, "` has universe parameters, parameters, or indices"),
            );
        }
        let reflexive = is_reflexive(m.inner_mut(), &ival)?;
        if ival.num_nested().to_small() != Some(0) || reflexive {
            return fail(m, const_msg(&n, "` has unsupported recursion"));
        }
        Ok(ival)
    })
}

/// `Lean.Meta.isReflexive` (Lean/Meta/RecursorInfo.lean, v4.38).
fn is_reflexive(m: &mut lean_types::monad::MetaM<'_>, ind_val: &InductiveVal) -> R<bool> {
    fn expr_mentions_any(e: &Expr, names: &[Name]) -> bool {
        match e.view() {
            lean_types::lean::expr::ExprView::Const { decl_name, .. } => {
                names.iter().any(|n| n == decl_name)
            }
            lean_types::lean::expr::ExprView::App { r#fn, arg } => {
                expr_mentions_any(r#fn, names) || expr_mentions_any(arg, names)
            }
            lean_types::lean::expr::ExprView::Lam {
                binder_type, body, ..
            }
            | lean_types::lean::expr::ExprView::ForallE {
                binder_type, body, ..
            } => expr_mentions_any(binder_type, names) || expr_mentions_any(body, names),
            lean_types::lean::expr::ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                expr_mentions_any(r#type, names)
                    || expr_mentions_any(value, names)
                    || expr_mentions_any(body, names)
            }
            lean_types::lean::expr::ExprView::Mdata { expr, .. }
            | lean_types::lean::expr::ExprView::Proj { r#struct: expr, .. } => {
                expr_mentions_any(expr, names)
            }
            _ => false,
        }
    }
    let all: Vec<Name> = ind_val.all().iter().cloned().collect();
    let env = m.inner().with_state(|s| s.env().clone());
    for ind_name in &all {
        let Some(ci) = crate::env::environment::find_q(env.clone(), ind_name.clone(), false)
            .get()
            .cloned()
        else {
            continue;
        };
        let ConstantInfoView::InductInfo { val: iv } = ci.view() else {
            continue;
        };
        for ctor_name in iv.ctors().iter() {
            let Some(cci) = crate::env::environment::find_q(env.clone(), ctor_name.clone(), false)
                .get()
                .cloned()
            else {
                continue;
            };
            let ConstantInfoView::CtorInfo { val: cv } = cci.view() else {
                continue;
            };
            let ctor_ty = cv.to_constant_val().r#type().clone();
            let (ctx, xs, _) =
                crate::elab_decl::term::forall_telescope_reducing_ctx(m, ctor_ty, false, false)?;
            let mut found = false;
            let all_c = all.clone();
            let res: R<()> = m.with_ctx(&ctx, |m| {
                for x in xs.iter() {
                    let ty = crate::meta::infer_type::exports::infer_type_imp(m, x.clone())?;
                    let ty = crate::meta::meta_basic::exports::whnf_d(m, ty)?;
                    if matches!(ty.view(), lean_types::lean::expr::ExprView::ForallE { .. })
                        && expr_mentions_any(&ty, &all_c)
                    {
                        found = true;
                        return Ok(());
                    }
                }
                Ok(())
            });
            res?;
            if found {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `useCtor ival ctorName`: a public, hygienic constructor directly in the type's namespace.
pub fn use_ctor(ival: &InductiveVal, ctor: &Name) -> bool {
    let NameView::Str { pre, .. } = ctor.view() else {
        return false;
    };
    !slean_init::core_data::init::prelude::name_has_macro_scopes(ctor)
        && !crate::core::private_name::is_private_name(ctor)
        && pre == ival.to_constant_val().name()
}

/// `extraDeps typeRef type`: the field types of the usable constructors other than `type`
/// itself (all fields explicit and non-dependent).
pub fn extra_deps(m: &mut TermM<'_>, type_ref: &Syntax, ty: &Expr) -> R<Vec<Expr>> {
    let ty = ty.clone();
    let tr = type_ref.clone();
    crate::elab::term::term_elab_m::with_ref(m, type_ref, |m| {
        let ival = get_ind_type(m, &tr, &ty)?;
        let mut deps = Vec::new();
        for ctor in ival.ctors().iter() {
            if !use_ctor(&ival, ctor) {
                continue;
            }
            let ct = crate::meta::infer_type::exports::infer_type_imp(
                m.inner_mut(),
                Expr::r#const(ctor.clone(), lean_types::List::nil()),
            )?;
            let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
                m.inner_mut(),
                ct,
                lean_types::Option::none(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            )?;
            let xs: Vec<Expr> = r.fst().iter().cloned().collect();
            let bis: Vec<BinderInfo> = r
                .snd()
                .fst()
                .iter()
                .map(|b| {
                    use lean_types::BoxedApi as _;
                    b.get()
                })
                .collect();
            if !bis.iter().all(|b| *b == BinderInfo::Default) {
                let msg = cat(vec![
                    md("Every field of `"),
                    crate::data::vocab::message_format::of_const_name_port(ctor.clone(), false),
                    md("` must be explicit"),
                ]);
                return fail(m, msg);
            }
            for x in xs {
                let x_ty =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), x.clone())?;
                if crate::data::vocab::expr::has_mvar(&x_ty) {
                    let msg = cat(vec![
                        md("Field `"),
                        crate::data::vocab::message_format::of_expr_port(x.clone()),
                        md("` of `"),
                        crate::data::vocab::message_format::of_const_name_port(ctor.clone(), false),
                        md("` is dependent"),
                    ]);
                    return fail(m, msg);
                }
                if x_ty == ty {
                    continue;
                }
                deps.push(x_ty);
            }
        }
        Ok(deps)
    })
}

/// Port entries (the same helpers in both modules).
pub mod entries {
    use super::*;
    use lean_obj::LArray;

    /// `ensureEvalExpr.getIndType` / `ensureEvalTerm.getIndType` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.ensureEvalTerm.getIndType",
        boxed
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalExpr.0.Lean.Elab.ConfigEval.ensureEvalExpr.getIndType",
        boxed
    )]
    pub fn get_ind_type(m: &mut TermM<'_>, type_ref: &Syntax, ty: Expr) -> R<InductiveVal> {
        super::get_ind_type(m, type_ref, &ty)
    }
    /// `ensureEvalExpr.useCtor` / `ensureEvalTerm.useCtor` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.ensureEvalTerm.useCtor",
        boxed
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalExpr.0.Lean.Elab.ConfigEval.ensureEvalExpr.useCtor",
        boxed
    )]
    pub fn use_ctor(ival: &InductiveVal, ctor: &Name) -> bool {
        super::use_ctor(ival, ctor)
    }
    /// `ensureEvalExpr.extraDeps` / `ensureEvalTerm.extraDeps` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.ensureEvalTerm.extraDeps",
        boxed
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalExpr.0.Lean.Elab.ConfigEval.ensureEvalExpr.extraDeps",
        boxed
    )]
    pub fn extra_deps(m: &mut TermM<'_>, type_ref: &Syntax, ty: Expr) -> R<LArray<Expr>> {
        super::extra_deps(m, type_ref, &ty).map(LArray::from_vec)
    }
}
