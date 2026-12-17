//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Discharger.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the dischargers of conditional rewrite rules
//! (`dischargeSimpSelf`, `dischargeNone`, `dischargeAssumption`).
//!
//! `mkDischargerFromSimproc` runs the compiled simproc it is given. Safe code over lean-types
//! handles, calling compiled Lean through lean-calls; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::simp::simp_m::{Res, get_config, meta, simp, without_modifying_cache};
use lean_containers::PersistentArrayExt;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::local_context::{LocalDecl, LocalDeclKind, LocalDeclView};
use lean_types::lean::meta::sym::simp::discharger::DischargeResult;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

name! {
    TRUE = "True",
}

/// `e.isTrue` (after `cleanupAnnotations`).
fn is_true(e: &Expr) -> bool {
    let e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == TRUE.get())
}

/// `resultToDischargeResult e result` (private): solved when `e` simplified to `True`.
pub fn result_to_discharge_result(e: &Expr, r: &SResult) -> DischargeResult {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => DischargeResult::failed(context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => {
            if is_true(e_prime) {
                DischargeResult::solved(
                    crate::meta::app_builder::exports::mk_of_eq_true_core_e(
                        e.clone(),
                        proof.clone(),
                    ),
                    context_dependent,
                )
            } else {
                DischargeResult::failed(context_dependent)
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `dischargeSimpSelf e`: `e` simplified (one discharge level deeper, the caches restored) to
/// `True`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.dischargeSimpSelf", boxed)]
pub fn discharge_simp_self(d: &mut SimpM<'_>, e: Expr) -> Res<DischargeResult> {
    let depth = d.inner().ctx().discharge_depth().clone();
    let max = get_config(d)?.max_discharge_depth().clone();
    if depth > max {
        return Ok(DischargeResult::failed(false));
    }
    without_modifying_cache(d, |d| {
        let ctx2 = d
            .inner()
            .ctx()
            .clone()
            .with_discharge_depth(depth.add(&Nat::small(1)));
        let mut d2 = d.map_inner(|l| l.rebind(&ctx2));
        let r = simp(&mut d2, e.clone())?;
        Ok(result_to_discharge_result(&e, &r))
    })
}

/// `dischargeNone e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.dischargeNone",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn discharge_none(_d: &mut SimpM<'_>, _e: &Expr) -> Res<DischargeResult> {
    Ok(DischargeResult::failed(false))
}

/// `decl.isAuxDecl`.
fn is_aux_decl(decl: &LocalDecl) -> bool {
    let kind = match decl.view() {
        LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => kind,
        LocalDeclView::_Phantom(..) => unreachable!(),
    };
    kind == LocalDeclKind::AuxDecl
}

/// `dischargeAssumption e`: a hypothesis of the local context whose type is `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.dischargeAssumption", boxed)]
pub fn discharge_assumption(d: &mut SimpM<'_>, e: Expr) -> Res<DischargeResult> {
    let decls: Vec<LocalDecl> =
        meta(d)
            .lctx()
            .decls()
            .foldl(Vec::new(), |mut v, o: &LOption<LocalDecl>| {
                if let Some(decl) = o.get() {
                    v.push(decl.clone());
                }
                v
            });
    for decl in decls {
        if is_aux_decl(&decl) {
            continue;
        }
        let ty = crate::meta::basic::LocalDeclExt::type_(&decl).clone();
        if crate::meta::imports::is_expr_def_eq(meta(d), ty, e.clone())? {
            let fvar = Expr::fvar(crate::meta::basic::LocalDeclExt::fvar_id(&decl).clone());
            return Ok(DischargeResult::solved(fvar, true));
        }
    }
    Ok(DischargeResult::failed(true))
}

/// `resultToDischargeResult e result` (the compiled signature's argument forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Discharger.0.Lean.Meta.Sym.Simp.resultToDischargeResult"
)]
pub fn entry_result_to_discharge_result(e: Expr, r: SResult) -> DischargeResult {
    result_to_discharge_result(&e, &r)
}

/// `mkDischargerFromSimproc p e`: `p e` as a discharge result.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkDischargerFromSimproc", boxed)]
pub fn entry_mk_discharger_from_simproc(
    d: &mut SimpM<'_>,
    p: lean_obj::Obj,
    e: Expr,
) -> Res<DischargeResult> {
    let c = p;
    let r = crate::sym::simp::simp_m::call_simproc(d, &c, e.clone())?;
    Ok(result_to_discharge_result(&e, &r))
}
