//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, the coverage check
//! of E-matching patterns (`checkTypeFVars`, `canBeSynthesized`, `checkCoverage`: every theorem
//! parameter is found by a pattern, determined by one through types, synthesizable as an
//! instance, or a proposition over found ones) and `mkEMatchTheoremCore`. `ppParamsAt` and
//! `logPatternWhen` stay Lean's.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_d;
use crate::grind::handles::Res;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::{LArray, Nat, Value};
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, FVarIdApi};
use lean_types::lean::meta::tactic::grind::e_match_theorem::{
    CheckCoverageResult, CheckCoverageResultApi,
};
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremConstraint, EMatchTheoremKind,
};
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean_std::data::hash_set::basic::HashSet as LHashSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use std::collections::HashSet;

name! {
    SEMI_OUT_PARAM = "semiOutParam",
    OUT_PARAM = "outParam",
    CLS_EMATCH_PATTERN = "grind.ematch.pattern",
}

/// `(collectFVars {} e).fvarIds`, as names.
fn fvars_of(e: &Expr, out: &mut Vec<Name>) {
    fn go(e: &Expr, out: &mut Vec<Name>, seen: &mut HashSet<usize>) {
        if !e.has_fvar() {
            return;
        }
        if !seen.insert(e.obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                let n = fvar_id.name().clone();
                if !out.contains(&n) {
                    out.push(n);
                }
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, out, seen);
                go(arg, out, seen);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                go(binder_type, out, seen);
                go(body, out, seen);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, out, seen);
                go(value, out, seen);
                go(body, out, seen);
            }
            ExprView::Mdata { expr, .. } => go(expr, out, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, out, seen),
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    go(e, out, &mut seen);
}

/// `checkTypeFVars thmVars fvarsFound type` (private).
fn check_type_fvars(thm_vars: &HashSet<Name>, fvars_found: &HashSet<Name>, ty: &Expr) -> bool {
    let mut vs = Vec::new();
    fvars_of(ty, &mut vs);
    vs.iter()
        .all(|v| !thm_vars.contains(v) || fvars_found.contains(v))
}

fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    let (f, _) = app_fn_args(e);
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `canBeSynthesized thmVars fvarsFound instType` (private): the instance's class arguments
/// (other than out-parameters) and binder types mention only found parameters.
fn can_be_synthesized(
    m: &mut MetaM<'_>,
    thm_vars: &HashSet<Name>,
    fvars_found: &HashSet<Name>,
    inst_type: Expr,
) -> Res<bool> {
    m.forall_telescope_reducing(inst_type, false, false, |m, xs, ty| {
        let (class_fn, class_args) = app_fn_args(&ty);
        for x in xs.iter() {
            let t = crate::grind::meta_calls::infer_type(m, x.clone())?;
            if !check_type_fvars(thm_vars, fvars_found, &t) {
                return Ok(false);
            }
        }
        let fty = crate::grind::meta_calls::infer_type(m, class_fn.clone())?;
        m.forall_telescope_reducing_aux(
            fty,
            Some(class_args.len()),
            false,
            false,
            |m, params, _| {
                for (param, class_arg) in params.iter().zip(class_args.iter()) {
                    let pt = crate::grind::meta_calls::infer_type(m, param.clone())?;
                    if !is_app_of(&pt, SEMI_OUT_PARAM.get()) && !is_app_of(&pt, OUT_PARAM.get()) {
                        if !check_type_fvars(thm_vars, fvars_found, class_arg) {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            },
        )
    })
}

fn fvar_name(e: &Expr) -> Name {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.name().clone(),
        _ => Name::anonymous(),
    }
}

/// `checkCoverage thmProof numParams bvarsFound` (private): `missing pos` lists the
/// parameters no pattern determines.
pub(crate) fn check_coverage(
    m: &mut MetaM<'_>,
    thm_proof: &Expr,
    num_params: &Nat,
    bvars_found: &LHashSet<Nat>,
) -> Res<CheckCoverageResult> {
    use slean_rt::containers::hash_set::HashSetExt;
    let n = num_params.to_u64().unwrap_or(0) as usize;
    if bvars_found.size() == n {
        return Ok(CheckCoverageResult::ok());
    }
    let found: Vec<Nat> =
        slean_rt::containers::hash_map::raw::fold(bvars_found.obj(), Vec::new(), |mut v, k, _| {
            v.push(Nat::cast_ref(k).clone());
            v
        });
    let ty = crate::grind::meta_calls::infer_type(m, thm_proof.clone())?;
    m.forall_telescope_reducing_aux(ty, Some(n), false, false, |m, xs, _| {
        if n != xs.len() {
            let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
            let _ = slean_init::core_data::init::prelude::panic(
                &none,
                lean_obj::LString::new(
                    "PANIC at _private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.checkCoverage Lean.Meta.Tactic.Grind.EMatchTheorem:790:4: assertion violation: numParams == xs.size\n    ",
                ),
            );
        }
        let pattern_vars: Vec<Name> = found
            .iter()
            .map(|b| {
                let bidx = b.to_u64().unwrap_or(0) as usize;
                match n.checked_sub(bidx + 1).and_then(|i| xs.get(i)) {
                    Some(x) => fvar_name(x),
                    None => Name::anonymous(),
                }
            })
            .collect();
        let thm_vars: HashSet<Name> = xs.iter().map(fvar_name).collect();
        let update = |found: &mut HashSet<Name>, e: &Expr| {
            let mut vs = Vec::new();
            fvars_of(e, &mut vs);
            for v in vs {
                if thm_vars.contains(&v) {
                    found.insert(v);
                }
            }
        };
        let mut fvars_found: HashSet<Name> = pattern_vars.iter().cloned().collect();
        for pv in pattern_vars.iter() {
            let t = crate::meta::meta_basic::exports::fvar_id_get_type(m, FVarId::mk(pv.clone()))?;
            update(&mut fvars_found, &t);
        }
        if fvars_found.len() == n {
            return Ok(CheckCoverageResult::ok());
        }
        let mut processed: HashSet<Name> = pattern_vars.iter().cloned().collect();
        loop {
            let mut modified = false;
            for x in xs.iter() {
                let fid = fvar_name(x);
                if processed.contains(&fid) {
                    continue;
                }
                let decl = crate::meta::imports::fvar_id_get_decl(m, FVarId::mk(fid.clone()))?;
                let x_type = crate::data::vocab::local_context::ty(&decl);
                if fvars_found.contains(&fid) {
                    update(&mut fvars_found, &x_type);
                    processed.insert(fid);
                    modified = true;
                } else {
                    let inst_implicit = if (crate::data::vocab::local_context::binder_info(&decl) as u8) == BinderInfo::InstImplicit as u8 {
                        true
                    } else {
                        crate::meta::basic_misc::exports::is_class_q(m, x_type.clone())?.get().is_some()
                    };
                    if inst_implicit {
                        if can_be_synthesized(m, &thm_vars, &fvars_found, x_type.clone())? {
                            fvars_found.insert(fid.clone());
                            update(&mut fvars_found, &x_type);
                            processed.insert(fid);
                            modified = true;
                        }
                    } else if crate::grind::meta_calls::is_prop(m, x_type.clone())? {
                        if check_type_fvars(&thm_vars, &fvars_found, &x_type) {
                            fvars_found.insert(fid.clone());
                            processed.insert(fid);
                            modified = true;
                        }
                    }
                }
            }
            if fvars_found.len() == n {
                return Ok(CheckCoverageResult::ok());
            }
            if !modified {
                break;
            }
        }
        let mut pos = Vec::new();
        for (i, x) in xs.iter().enumerate() {
            if !fvars_found.contains(&fvar_name(x)) {
                pos.push(Nat::from_u64(i as u64));
            }
        }
        Ok(CheckCoverageResult::missing(List::from_vec(pos)))
    })
}

fn pp_patterns(patterns: &List<Expr>) -> lean_types::lean::message::MessageData {
    let pps: Vec<_> = patterns
        .iter()
        .map(crate::grind::emt_misc::pp_pattern)
        .collect();
    crate::core::rt::message::of_list(List::from_vec(pps))
}

/// `mkEMatchTheoremCore origin levelParams numParams proof patterns kind cnstrs showInfo
/// minIndexable`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchTheoremCore", boxed)]
pub fn mk_ematch_theorem_core(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    num_params: Nat,
    proof: Expr,
    patterns: List<Expr>,
    kind: EMatchTheoremKind,
    cnstrs: List<EMatchTheoremConstraint>,
    show_info: bool,
    min_indexable: bool,
) -> Res<EMatchTheorem> {
    let prios = crate::grind::e_match_theorem::get_global_symbol_priorities(m.inner_mut())?;
    let r = crate::grind::normalize_pattern::main(m, patterns, &prios, &Nat::small(1))?;
    let (patterns, symbols, bvars_found) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    if symbols.is_nil() {
        let o = crate::grind::theorems::pp(origin.clone());
        return crate::meta::synth_instance::throw_error(
            m,
            m!(
                "invalid pattern for `",
                o,
                "`",
                indent_d(pp_patterns(&patterns)),
                "\nthe pattern does not contain constant symbols for indexing"
            ),
        );
    }
    {
        let (o, pats) = (crate::grind::theorems::pp(origin.clone()), patterns.clone());
        crate::core::rt::trace::trace(m, CLS_EMATCH_PATTERN.get(), || {
            m!(o, ": ", pp_patterns(&pats))
        })?;
    }
    let cov = check_coverage(m, &proof, &num_params, &bvars_found)?;
    if let lean_types::lean::meta::tactic::grind::e_match_theorem::CheckCoverageResultView::Missing { pos } = cov.view() {
        let pos = pos.clone();
        let pats = pp_patterns(&patterns);
        let params = pp_params_at(m, &proof, &num_params, &pos)?;
        let o = crate::grind::theorems::pp(origin.clone());
        return crate::meta::synth_instance::throw_error(
            m,
            m!(
                "invalid pattern(s) for `",
                o,
                "`",
                indent_d(pats),
                "\nthe following theorem parameters cannot be instantiated:",
                indent_d(params)
            ),
        );
    }
    crate::grind::e_match_theorem::log_pattern_when(
        m,
        show_info,
        origin.clone(),
        patterns.clone(),
    )?;
    Ok(EMatchTheorem::mk(
        level_params,
        proof,
        num_params,
        patterns,
        symbols,
        origin,
        kind,
        min_indexable,
        cnstrs,
    ))
}

/// `ppParamsAt proof numParams paramPos` (private, `EMatchTheorem.lean`): the parameters at
/// `paramPos` (of the first `numParams`), one `x : type` per line, with the full message context.
pub fn pp_params_at(
    m: &mut MetaM<'_>,
    proof: &Expr,
    num_params: &Nat,
    param_pos: &List<Nat>,
) -> Res<lean_types::lean::message::MessageData> {
    use crate::core::rt::trace::TraceM;
    use crate::meta::basic::MetaOps;
    let ty = crate::grind::meta_calls::infer_type(m, proof.clone())?;
    let max = num_params.to_small();
    let pos: Vec<Nat> = param_pos.iter().cloned().collect();
    m.forall_telescope_reducing_aux(ty, max, false, false, move |m, xs, _| {
        let mut msg = m!("");
        let mut first = true;
        for (i, x) in xs.iter().enumerate() {
            if pos.iter().any(|p| *p == Nat::small(i)) {
                if first {
                    first = false;
                } else {
                    msg = m!(msg, "\n");
                }
                let t = crate::grind::meta_calls::infer_type(m, x.clone())?;
                msg = m!(msg, x.clone(), " : ", t);
            }
        }
        m.add_message_context(msg)
    })
}

/// `ppParamsAt`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.ppParamsAt",
    boxed
)]
pub fn entry_pp_params_at(
    m: &mut MetaM<'_>,
    proof: Expr,
    num_params: Nat,
    param_pos: List<Nat>,
) -> Res<lean_types::lean::message::MessageData> {
    let param_pos = &param_pos;
    let num_params = &num_params;
    let proof = &proof;
    pp_params_at(m, proof, num_params, param_pos)
}
