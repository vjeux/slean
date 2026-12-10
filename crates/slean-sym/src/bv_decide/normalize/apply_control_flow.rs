//! Port of `applyIteSimproc` and `applyCondSimproc` from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/ApplyControlFlow.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): `f … (ite c t e)` ⟶ `ite c (f … t) (f … e)` for the given head symbols.

use crate::expr_match::safe::{app_of, spine};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{SimprocM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    ITE = "ite",
    COND = "cond",
    APPLY_ITE = "apply_ite",
    BOOL_APPLY_COND = "Bool.apply_cond",
}

fn sym<'b, 'a>(d: &'b mut SimprocM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut().inner_mut()
}

fn app_opt(d: &mut SimprocM<'_>, n: &Name, args: Vec<Option<Expr>>) -> Res<Expr> {
    let args: Vec<lean_types::Option<Expr>> = args
        .into_iter()
        .map(lean_types::Option::from_option)
        .collect();
    let m = sym(d).inner_mut();
    lean_calls::lean::meta::app_builder::mk_app_opt_m(m, n.clone(), LArray::from_vec(args))
}

/// The raw application spine (`Expr.withApp`).
fn with_app(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut f = e.clone();
    let mut args = Vec::new();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let g = r#fn.clone();
        f = g;
    }
    args.reverse();
    (f, args)
}

fn head_in(head_syms: &HashSet<Name>, f: &Expr) -> bool {
    use lean_containers::HashSetExt;
    match f.view() {
        ExprView::Const { decl_name, .. } => head_syms.contains(decl_name),
        _ => false,
    }
}

/// The shared work of both simprocs: `(c, extra…, t, e)` of the last argument's `ite`/`cond`.
fn push_into(
    d: &mut SimprocM<'_>,
    head_syms: &HashSet<Name>,
    e: &Expr,
    ctor: &Name,
    arity: usize,
    rebuild: impl FnOnce(&mut SimprocM<'_>, &[Expr], Expr, Expr, Expr) -> Res<(Expr, Expr)>,
) -> Res<R> {
    let (f, args) = with_app(e);
    let Some(last) = args.last() else {
        return Ok(R::rfl(false, false));
    };
    let (h, xs) = spine(last);
    let Some(a) = app_of(&h, &xs, ctor, arity).map(|a| a.to_vec()) else {
        return Ok(R::rfl(false, false));
    };
    if !matches!(f.view(), ExprView::Const { .. }) || !head_in(head_syms, &f) {
        return Ok(R::rfl(false, false));
    }
    let params = &args[..args.len() - 1];
    let fn_app = params
        .iter()
        .fold(f.clone(), |g, p| Expr::app(g, p.clone()));
    let (t, el) = (a[arity - 2].clone(), a[arity - 1].clone());
    let new_t = Expr::app(fn_app.clone(), t);
    let new_e = Expr::app(fn_app.clone(), el);
    let (r, proof) = rebuild(d, &a, fn_app, new_t, new_e)?;
    Ok(R::step(r, proof, false, false))
}

/// `applyIteSimproc headSyms e`.
pub fn apply_ite_simproc(d: &mut SimprocM<'_>, head_syms: &HashSet<Name>, e: &Expr) -> Res<R> {
    push_into(
        d,
        head_syms,
        e,
        ITE.get(),
        5,
        |d, a, fn_app, new_t, new_e| {
            let (alpha, c, inst_dec, t, el) = (
                a[0].clone(),
                a[1].clone(),
                a[2].clone(),
                a[3].clone(),
                a[4].clone(),
            );
            let ite = app_opt(
                d,
                ITE.get(),
                vec![
                    None,
                    Some(c.clone()),
                    Some(inst_dec.clone()),
                    Some(new_t),
                    Some(new_e),
                ],
            )?;
            let new_if = crate::sym_m::share(sym(d), ite)?;
            let proof = app_opt(
                d,
                APPLY_ITE.get(),
                vec![
                    Some(alpha),
                    None,
                    Some(fn_app),
                    Some(c),
                    Some(inst_dec),
                    Some(t),
                    Some(el),
                ],
            )?;
            Ok((new_if, proof))
        },
    )
}

/// `applyCondSimproc headSyms e`.
pub fn apply_cond_simproc(d: &mut SimprocM<'_>, head_syms: &HashSet<Name>, e: &Expr) -> Res<R> {
    push_into(
        d,
        head_syms,
        e,
        COND.get(),
        4,
        |d, a, fn_app, new_t, new_e| {
            let (alpha, c, t, el) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
            let cond = app_opt(
                d,
                COND.get(),
                vec![None, Some(c.clone()), Some(new_t), Some(new_e)],
            )?;
            let new_cond = crate::sym_m::share(sym(d), cond)?;
            let proof = app_opt(
                d,
                BOOL_APPLY_COND.get(),
                vec![Some(alpha), None, Some(fn_app), Some(c), Some(t), Some(el)],
            )?;
            Ok((new_cond, proof))
        },
    )
}

/// `applyIteSimproc headSyms e`.
pub fn entry_apply_ite_simproc(d: &mut SimprocM<'_>, head_syms: HashSet<Name>, e: Expr) -> Res<R> {
    apply_ite_simproc(d, &head_syms, &e)
}

/// `applyCondSimproc headSyms e`.
pub fn entry_apply_cond_simproc(d: &mut SimprocM<'_>, head_syms: HashSet<Name>, e: Expr) -> Res<R> {
    apply_cond_simproc(d, &head_syms, &e)
}
