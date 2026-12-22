//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/MkInhabitant.lean` (Copyright (c) 2022
//! Microsoft Corporation, Apache 2.0): an inhabitant of a `partial` function's type, found with
//! the parameters as local `Inhabited` instances and delta unfolding.

use crate::core::rt::message::{indent_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{mk_forall_fvars, mk_lambda_fvars};
use crate::sym::elab::pre_definition::util::{Res, c, caught, throw};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    INHABITED = "Inhabited",
    INHABITED_MK = "Inhabited.mk",
    NONEMPTY = "Nonempty",
    INST = "inst",
}

fn cst(n: &Name, ls: Vec<Level>) -> Expr {
    let l = ls
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
    Expr::r#const(n.clone(), l)
}

/// `withInhabitedInstances xs k`: `k` with `inst : Inhabited (type of x) := ⟨x⟩` for each `x`.
fn with_inhabited_instances<R>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>,
) -> Res<R> {
    fn go<R, K: FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>>(
        m: &mut MetaM<'_>,
        xs: &[Expr],
        i: usize,
        mut insts: Vec<Expr>,
        k: K,
    ) -> Res<R> {
        if i >= xs.len() {
            return k(m, insts);
        }
        let x = xs[i].clone();
        let x_ty = m.infer_type(x.clone())?;
        let u = crate::meta::infer_type::exports::get_level(m, x_ty.clone())?;
        let inst_ty = Expr::app(cst(INHABITED.get(), vec![u.clone()]), x_ty.clone());
        let inst_val = Expr::app(Expr::app(cst(INHABITED_MK.get(), vec![u]), x_ty), x);
        m.with_let_decl(
            INST.get().clone(),
            inst_ty,
            inst_val,
            false,
            0,
            move |m, inst| {
                insts.push(inst);
                go(m, xs, i + 1, insts, k)
            },
        )
    }
    go(m, xs, 0, Vec::new(), k)
}

/// `mkInhabitant? type useOfNonempty`: `mkOfNonempty`/`mkDefault`, `none` on failure.
fn mk_inhabitant_q(m: &mut MetaM<'_>, ty: &Expr, use_of_nonempty: bool) -> Res<Option<Expr>> {
    let r = if use_of_nonempty {
        crate::meta::app_builder::exports::mk_of_nonempty(m, ty.clone())
    } else {
        crate::meta::app_builder::exports::mk_default(m, ty.clone())
    };
    match r {
        Ok(v) => Ok(Some(v)),
        Err(ex) if !caught(&ex) => Err(ex),
        Err(_) => Ok(None),
    }
}

/// `mkInhabitantForAux? xs insts type useOfNonempty`.
fn mk_inhabitant_for_aux_q(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    insts: &[Expr],
    ty: &Expr,
    use_of_nonempty: bool,
) -> Res<Option<Expr>> {
    m.with_inc_rec_depth(|m| {
        if let Some(val) = mk_inhabitant_q(m, ty, use_of_nonempty)? {
            let body = crate::meta::binding::exports::mk_let_fvars(
                m,
                &LArray::from_vec(insts.to_vec()),
                val,
                true,
                true,
                BinderInfo::Implicit,
            )?;
            return Ok(Some(mk_lambda_fvars(m, xs, body)?));
        }
        let ty = crate::meta::whnf::exports::whnf_core(m, ty.clone())?;
        if matches!(ty.view(), ExprView::ForallE { .. }) {
            let (xs, insts) = (xs.to_vec(), insts.to_vec());
            return m.forall_telescope(ty, false, move |m, xs2, ty2| {
                let xs2 = xs2.to_vec();
                with_inhabited_instances(m, &xs2.clone(), move |m, insts2| {
                    let all_xs: Vec<Expr> = xs.iter().chain(xs2.iter()).cloned().collect();
                    let all_insts: Vec<Expr> = insts.iter().chain(insts2.iter()).cloned().collect();
                    mk_inhabitant_for_aux_q(m, &all_xs, &all_insts, &ty2, use_of_nonempty)
                })
            });
        }
        match crate::meta::whnf::exports::unfold_definition_q(m, ty.clone(), false)?
            .get()
            .cloned()
        {
            Some(ty2) => mk_inhabitant_for_aux_q(m, xs, insts, &ty2, use_of_nonempty),
            None => Ok(None),
        }
    })
}

/// `mkInhabitantFor failedToMessage xs type`.
pub fn mk_inhabitant_for(
    m: &mut MetaM<'_>,
    failed_to_message: &MessageData,
    xs: &[Expr],
    ty: &Expr,
) -> Res<Expr> {
    with_inhabited_instances(m, xs, |m, insts| {
        // `mkInhabitantForAux? … false <||> mkInhabitantForAux? … true` (`orM`: no backtracking).
        let r = match mk_inhabitant_for_aux_q(m, xs, &insts, ty, false)? {
            Some(v) => Some(v),
            None => mk_inhabitant_for_aux_q(m, xs, &insts, ty, true)?,
        };
        if let Some(v) = r {
            return Ok(v);
        }
        let t = mk_forall_fvars(m, xs, ty.clone())?;
        let ocn =
            |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
        let msg = c(
            c(
                c(
                    c(
                        c(
                            c(
                                c(
                                    c(
                                        failed_to_message.clone(),
                                        of_str(", could not prove that the type"),
                                    ),
                                    indent_expr(&t),
                                ),
                                of_str(
                                    "\nis nonempty.\n\nThis process uses multiple strategies:\n- It looks for a parameter that matches the return type.\n- It tries synthesizing '",
                                ),
                            ),
                            ocn(INHABITED.get()),
                        ),
                        of_str("' and '"),
                    ),
                    ocn(NONEMPTY.get()),
                ),
                of_str(
                    "' instances for the return type, while making every parameter into a local '",
                ),
            ),
            c(
                ocn(INHABITED.get()),
                of_str(
                    "' instance.\n- It tries unfolding the return type.\n\nIf the return type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it.",
                ),
            ),
        );
        throw(m, msg)
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkInhabitantFor failedToMessage xs type`.
#[lean_obj::lean_export("Lean.Elab.mkInhabitantFor", boxed)]
pub fn entry_mk_inhabitant_for(
    m: &mut MetaM<'_>,
    failed_to_message: MessageData,
    xs: LArray<Expr>,
    ty: Expr,
) -> Res<Expr> {
    let v: Vec<Expr> = xs.iter().cloned().collect();
    mk_inhabitant_for(m, &failed_to_message, &v, &ty)
}

/// `mkInhabitant? type useOfNonempty`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.MkInhabitant.0.Lean.Elab.mkInhabitant?",
    boxed
)]
pub fn entry_mk_inhabitant_q(
    m: &mut MetaM<'_>,
    ty: Expr,
    use_of_nonempty: bool,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(mk_inhabitant_q(
        m,
        &ty,
        use_of_nonempty,
    )?))
}

/// `mkInhabitantForAux? xs insts type useOfNonempty`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.MkInhabitant.0.Lean.Elab.mkInhabitantForAux?", owned_slots = [2], boxed)]
pub fn entry_mk_inhabitant_for_aux_q(
    m: &mut MetaM<'_>,
    xs: LArray<Expr>,
    insts: LArray<Expr>,
    ty: Expr,
    use_of_nonempty: bool,
) -> Res<lean_types::Option<Expr>> {
    let x: Vec<Expr> = xs.iter().cloned().collect();
    let i: Vec<Expr> = insts.iter().cloned().collect();
    Ok(lean_types::Option::from_option(mk_inhabitant_for_aux_q(
        m,
        &x,
        &i,
        &ty,
        use_of_nonempty,
    )?))
}
