//! Port of the `where` helpers shared by Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalTerm.lean`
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

lean_obj::import! {
    /// `getConstInfo n` at `TermElabM`, as compiled `ensureEvalExpr.getIndType` specializes it.
    fn get_const_info(m: &mut TermM<'_>, n: Name) -> Result<ConstantInfo, Exception> =
        "l_Lean_getConstInfo___at___00__private_Lean_Elab_ConfigEval_DeriveEvalExpr_0__Lean_Elab_ConfigEval_ensureEvalExpr_getIndType_spec__0"(n, m..6);
    /// `throwError msg` at `TermElabM`, as compiled `ensureEvalExpr.getIndType` specializes it.
    fn throw_error(m: &mut TermM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_DeriveEvalExpr_0__Lean_Elab_ConfigEval_ensureEvalExpr_getIndType_spec__1___redArg"(msg, m..6);
}

fn md(t: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(t))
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
        lean_calls::lean::message::of_const_name(n.clone(), false),
        md(rest),
    ])
}

/// `getIndType typeRef type`: the inductive type `type` reduces to, without universe parameters,
/// parameters, indices, nesting or reflexivity.
pub fn get_ind_type(m: &mut TermM<'_>, type_ref: &Syntax, ty: &Expr) -> R<InductiveVal> {
    let ty = ty.clone();
    crate::term::term_elab_m::with_ref(m, type_ref, |m| {
        let w = lean_calls::lean::meta::basic::whnf_r(m.inner_mut(), ty.clone())?;
        let Some(n) = lean_calls::lean::expr::const_name_q(&w).get().cloned() else {
            return fail(
                m,
                cat(vec![
                    md("`"),
                    lean_calls::lean::message::of_expr(ty.clone()),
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
        if ival.num_nested().to_small() != Some(0) || ival.is_reflexive() {
            return fail(m, const_msg(&n, "` has unsupported recursion"));
        }
        Ok(ival)
    })
}

/// `useCtor ival ctorName`: a public, hygienic constructor directly in the type's namespace.
pub fn use_ctor(ival: &InductiveVal, ctor: &Name) -> bool {
    let NameView::Str { pre, .. } = ctor.view() else {
        return false;
    };
    !lean_calls::init::prelude::has_macro_scopes(ctor)
        && !lean_calls::lean::private_name::is_private_name(ctor)
        && pre == ival.to_constant_val().name()
}

/// `extraDeps typeRef type`: the field types of the usable constructors other than `type`
/// itself (all fields explicit and non-dependent).
pub fn extra_deps(m: &mut TermM<'_>, type_ref: &Syntax, ty: &Expr) -> R<Vec<Expr>> {
    let ty = ty.clone();
    let tr = type_ref.clone();
    crate::term::term_elab_m::with_ref(m, type_ref, |m| {
        let ival = get_ind_type(m, &tr, &ty)?;
        let mut deps = Vec::new();
        for ctor in ival.ctors().iter() {
            if !use_ctor(&ival, ctor) {
                continue;
            }
            let ct = lean_calls::lean::meta::basic::infer_type(
                m.inner_mut(),
                Expr::r#const(ctor.clone(), lean_types::List::nil()),
            )?;
            let r = lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
                m.inner_mut(),
                ct,
                lean_types::Option::none(),
                0,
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
                    lean_calls::lean::message::of_const_name(ctor.clone(), false),
                    md("` must be explicit"),
                ]);
                return fail(m, msg);
            }
            for x in xs {
                let x_ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), x.clone())?;
                if lean_calls::lean::expr::has_m_var(&x_ty) {
                    let msg = cat(vec![
                        md("Field `"),
                        lean_calls::lean::message::of_expr(x.clone()),
                        md("` of `"),
                        lean_calls::lean::message::of_const_name(ctor.clone(), false),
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
    pub fn get_ind_type(m: &mut TermM<'_>, type_ref: &Syntax, ty: Expr) -> R<InductiveVal> {
        super::get_ind_type(m, type_ref, &ty)
    }
    /// `ensureEvalExpr.useCtor` / `ensureEvalTerm.useCtor` (private).
    pub fn use_ctor(ival: &InductiveVal, ctor: &Name) -> bool {
        super::use_ctor(ival, ctor)
    }
    /// `ensureEvalExpr.extraDeps` / `ensureEvalTerm.extraDeps` (private).
    pub fn extra_deps(m: &mut TermM<'_>, type_ref: &Syntax, ty: Expr) -> R<LArray<Expr>> {
        super::extra_deps(m, type_ref, &ty).map(LArray::from_vec)
    }
}
