//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/Simp/Have.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): simplifying `have` telescopes through a parallel
//! beta-application form (`toBetaApp`, `simpBetaApp`, `toHave`), keeping proofs linear, and
//! `simpLet`.
//!
//! `simpHave`, `simpHaveAndZetaUnused` and `simpLet'` take Rust closures; their compiled entries
//! wrap the compiled ones they are given. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::views::ExprExt;
use crate::name;
use crate::sym::abstract_s::mk_lambda_fvars_s;
use crate::sym::alpha_share_builder::{mk_app_s, mk_bvar_s, mk_forall_s};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::infer_type::{get_level, infer_type};
use crate::sym::instantiate_s::instantiate_rev_s;
use crate::sym::replace_s::replace_s;
use crate::sym::simp::lambda::{mk_forall_fvars, mk_lambda_fvars, simp_lambda};
use crate::sym::simp::simp_m::{Res, meta, mk_app_n, mk_const, mk_rfl_result_cd, simp, sym};
use crate::sym::sym_m::{lean_panic, share, with_let_decl_sym, with_local_decl_sym};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{SimpM, SymM};
use lean_types::prelude::*;
use std::collections::HashMap;

name! {
    EQ = "Eq",
    EQ_REFL = "Eq.refl",
    EQ_TRANS = "Eq.trans",
    CONGR_FUN_PRIME = "congrFun'",
    CONGR_ARG = "congrArg",
    CONGR = "congr",
    N_A = "a",
}

/// The module and private prefix of this file's panics.
const PRIVATE: &str = "_private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.";
const MODULE: &str = "Lean.Meta.Sym.Simp.Have";

/// `unreachable!` in `decl` at `line:col`, at a `SymM` type.
fn unreachable_sym<T>(s: &mut SymM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    crate::sym::sym_m::panic_default(
        s,
        &format!(
            "PANIC at {PRIVATE}{decl} {MODULE}:{line}:{col}: unreachable code has been reached"
        ),
    )
}

/// `ToBetaAppResult`.
pub struct ToBetaAppResult {
    /// The type of the `have` expression.
    pub alpha: Expr,
    /// Its universe.
    pub u: Level,
    /// The beta-application form.
    pub e: Expr,
    /// `haveExpr = e`, by reflexivity with a type hint.
    pub h: Expr,
    /// For each `have`, the positions of the earlier ones its value depends on.
    pub var_deps: Vec<Vec<usize>>,
    /// The function type `T₁ → (deps₁ → T₂) → … → β`.
    pub f_type: Expr,
}

/// `collectFVarIdsAt e fvarIdToPos` (private): the free variables of `e` that are telescope
/// variables, by position.
fn collect_fvar_ids_at(e: &Expr, fvar_id_to_pos: &HashMap<FVarId, usize>) -> Vec<FVarId> {
    fn visit(
        e: &Expr,
        map: &HashMap<FVarId, usize>,
        seen: &mut std::collections::HashSet<usize>,
        out: &mut Vec<FVarId>,
    ) {
        if !e.has_fvar() {
            return;
        }
        if !seen.insert(e.obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if map.contains_key(fvar_id) && !out.contains(fvar_id) {
                    out.push(fvar_id.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                visit(r#fn, map, seen, out);
                visit(arg, map, seen, out);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                visit(binder_type, map, seen, out);
                visit(body, map, seen, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit(r#type, map, seen, out);
                visit(value, map, seen, out);
                visit(body, map, seen, out);
            }
            ExprView::Mdata { expr, .. } => visit(expr, map, seen, out),
            ExprView::Proj { r#struct, .. } => visit(r#struct, map, seen, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    visit(
        e,
        fvar_id_to_pos,
        &mut std::collections::HashSet::new(),
        &mut out,
    );
    out.sort_by_key(|id| fvar_id_to_pos[id]);
    out
}

/// `mkArrows αs β` (private): `α₁ → … → αₙ → β`, shared.
fn mk_arrows(s: &mut SymM<'_>, alphas: &[Expr], beta: Expr) -> Res<Expr> {
    let mut b = beta;
    for a in alphas.iter().rev() {
        b = mk_forall_s(s, N_A.get().clone(), BinderInfo::Default, a.clone(), b)?;
    }
    Ok(b)
}

/// `toBetaApp haveExpr`: the `have` telescope as `(fun x₁' … xₙ' => b') v₁ … (fun deps => vₙ)`.
pub fn to_beta_app(s: &mut SymM<'_>, have_expr: &Expr) -> Res<ToBetaAppResult> {
    to_beta_app_go(
        s,
        have_expr,
        have_expr.clone(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        HashMap::new(),
    )
}

/// `toBetaApp.go e xs xs' args subst types varDeps fvarIdToPos`.
#[allow(clippy::too_many_arguments)]
fn to_beta_app_go(
    s: &mut SymM<'_>,
    have_expr: &Expr,
    e: Expr,
    xs: Vec<Expr>,
    xs2: Vec<Expr>,
    args: Vec<Expr>,
    subst: Vec<Expr>,
    types: Vec<Expr>,
    var_deps: Vec<Vec<usize>>,
    fvar_id_to_pos: HashMap<FVarId, usize>,
) -> Res<ToBetaAppResult> {
    if let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep: true,
    } = e.view()
    {
        let (n, b) = (decl_name.clone(), body.clone());
        let xs_l = LArray::from_vec(xs.clone());
        let t = slean_leanobj::instantiate::instantiate_rev(r#type, &xs_l);
        let v = slean_leanobj::instantiate::instantiate_rev(value, &xs_l);
        return with_local_decl_sym(s, n.clone(), BinderInfo::Default, t.clone(), |s, x| {
            let fvar_ids = collect_fvar_ids_at(&v, &fvar_id_to_pos);
            let var_pos: Vec<usize> = fvar_ids
                .iter()
                .map(|id| fvar_id_to_pos.get(id).copied().unwrap_or(0))
                .collect();
            let ys = LArray::from_vec(fvar_ids.iter().map(|id| Expr::fvar(id.clone())).collect());
            let arg = mk_lambda_fvars(s.inner_mut(), &ys, v.clone())?;
            let t_all = mk_forall_fvars(s.inner_mut(), &ys, t.clone())?;
            let t2 = share(s, t_all)?;
            with_local_decl_sym(s, n, BinderInfo::Default, t2.clone(), |s, x2| {
                let args2: Vec<Expr> = fvar_ids
                    .iter()
                    .map(|id| {
                        let pos = fvar_id_to_pos[id];
                        match subst.get(pos) {
                            Some(e) => e.clone(),
                            None => {
                                lean_panic("Error: index out of bounds");
                                Expr::bvar(Nat::small(0))
                            }
                        }
                    })
                    .collect();
                let v2 = share(s, mk_app_n(x2.clone(), args2))?;
                let mut fvar_id_to_pos = fvar_id_to_pos.clone();
                fvar_id_to_pos.insert(crate::sym::sym_m::fvar_id_bang(&x), xs.len());
                let mut xs = xs.clone();
                xs.push(x.clone());
                let mut xs2 = xs2.clone();
                xs2.push(x2);
                let mut args = args.clone();
                args.push(arg);
                let mut subst = subst.clone();
                subst.push(v2);
                let mut types = types.clone();
                types.push(t2);
                let mut var_deps = var_deps.clone();
                var_deps.push(var_pos);
                to_beta_app_go(
                    s,
                    have_expr,
                    b.clone(),
                    xs,
                    xs2,
                    args,
                    subst,
                    types,
                    var_deps,
                    fvar_id_to_pos,
                )
            })
        });
    }
    let e = instantiate_rev_s(s, &e, &LArray::from_vec(subst))?;
    let alpha = infer_type(s, e.clone())?;
    let u = get_level(s, alpha.clone())?;
    let f_type = mk_arrows(s, &types, alpha.clone())?;
    let lam = mk_lambda_fvars_s(s, &LArray::from_vec(xs2), &e)?;
    let e = share(s, mk_app_n(lam, args))?;
    let eq = mk_app_n(
        mk_const(EQ.get(), vec![u.clone()]),
        vec![alpha.clone(), have_expr.clone(), e.clone()],
    );
    let h = mk_app_n(
        mk_const(EQ_REFL.get(), vec![u.clone()]),
        vec![alpha.clone(), have_expr.clone()],
    );
    let h = crate::meta::app_builder::exports::mk_expected_prop_hint_e(h, eq);
    Ok(ToBetaAppResult {
        alpha,
        u,
        e,
        h,
        var_deps,
        f_type,
    })
}

/// `consumeForallN type n` (private).
fn consume_forall_n(ty: &Expr, n: usize) -> Expr {
    let mut t = ty.clone();
    for _ in 0..n {
        t = match t.view() {
            ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
            _ => {
                lean_panic("PANIC at Lean.Expr.bindingBody! Lean.Expr:1037:23: binding expected");
                Expr::bvar(Nat::small(0))
            }
        };
    }
    t
}

/// `elimAuxApps e xs varDeps` (private): the applications `xᵢ' deps` of the telescope's
/// auxiliary variables replaced by the `have` variables `xs`.
fn elim_aux_apps(s: &mut SymM<'_>, e: &Expr, xs: &[Expr], var_deps: &[Vec<usize>]) -> Res<Expr> {
    let n = xs.len();
    replace_s(s, e, |b, e: &Expr, offset: usize| {
        if offset >= e.loose_bvar_range() as usize {
            return Ok(Some(e.clone()));
        }
        match e.get_app_fn().view() {
            ExprView::Bvar { de_bruijn_index } => {
                let idx = de_bruijn_index.to_u64().map_or(usize::MAX, |v| v as usize);
                if idx >= offset {
                    if idx < offset + n {
                        let i = n - (idx - offset) - 1;
                        let expected = match var_deps.get(i) {
                            Some(d) => d.len(),
                            None => {
                                lean_panic("Error: index out of bounds");
                                0
                            }
                        };
                        let num_args = e.get_app_num_args();
                        if num_args > expected {
                            Ok(None)
                        } else {
                            if num_args != expected {
                                return crate::sym::alpha_share_builder::ShareCommon::panic_default(
                                    b,
                                    "PANIC at _private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.elimAuxApps Lean.Meta.Sym.Simp.Have:234:12: assertion violation: numArgs == expectedNumArgs\n            ",
                                );
                            }
                            Ok(Some(xs[i].clone()))
                        }
                    } else {
                        Ok(Some(mk_bvar_s(b, Nat::from_u64((idx - n) as u64))?))
                    }
                } else {
                    Ok(Some(e.clone()))
                }
            }
            _ => Ok(None),
        }
    })
}

/// `toHave e varDeps` (private): the beta-application form back to a `have` telescope.
fn to_have(s: &mut SymM<'_>, e: &Expr, var_deps: &[Vec<usize>]) -> Res<Expr> {
    let f = e.get_app_fn().clone();
    let args: Vec<Expr> = e.get_app_args().to_vec();
    if args.len() != var_deps.len() {
        return unreachable_sym(s, "toHave", 251, 40);
    }
    to_have_go(s, f, &args, var_deps, Vec::new(), 0)
}

/// `toHave.go f xs i`.
fn to_have_go(
    s: &mut SymM<'_>,
    f: Expr,
    args: &[Expr],
    var_deps: &[Vec<usize>],
    xs: Vec<Expr>,
    i: usize,
) -> Res<Expr> {
    if i < args.len() {
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } = f.view()
        else {
            return unreachable_sym(s, "toHave.go", 254, 30);
        };
        let (n, t, b) = (binder_name.clone(), binder_type.clone(), body.clone());
        let var_pos = &var_deps[i];
        let ys: Vec<Expr> = var_pos
            .iter()
            .map(|&j| match xs.get(j) {
                Some(x) => x.clone(),
                None => {
                    lean_panic("Error: index out of bounds");
                    Expr::bvar(Nat::small(0))
                }
            })
            .collect();
        let ty = consume_forall_n(&t, var_pos.len());
        // v4.35.0 applies `ys` as reversed arguments (`args[i].betaRev ys`).
        let val = share(
            s,
            crate::data::vocab::expr2::beta_rev(
                args[i].clone(),
                &LArray::from_vec(ys),
                false,
                false,
            ),
        )?;
        return with_let_decl_sym(s, n, ty, val, true, |s, x| {
            let x = share(s, x)?;
            let mut xs = xs.clone();
            xs.push(x);
            to_have_go(s, b.clone(), args, var_deps, xs, i + 1)
        });
    }
    let f = elim_aux_apps(s, &f, &xs, var_deps)?;
    let r = crate::meta::binding::exports::mk_let_fvars(
        s.inner_mut(),
        &LArray::from_vec(xs),
        f,
        false,
        false,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )?;
    share(s, r)
}

/// `GetUnivsResult`.
pub struct GetUnivsResult {
    pub arg_univs: Vec<Level>,
    pub fn_univs: Vec<Level>,
}

/// `getUnivs fType` (private): the universes of the argument types and of the partial
/// applications' result types.
fn get_univs(s: &mut SymM<'_>, f_type: &Expr) -> Res<GetUnivsResult> {
    let mut arg_univs = Vec::new();
    let mut ty = f_type.clone();
    loop {
        let next = match ty.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                arg_univs.push(get_level(s, binder_type.clone())?);
                body.clone()
            }
            _ => break,
        };
        ty = next;
    }
    let mut v = get_level(s, ty)?;
    let mut fn_univs = Vec::new();
    for u in arg_univs.iter().rev() {
        v = crate::data::vocab::level::normalize(&crate::data::vocab::level::mk_level_imax_prime(
            u.clone(),
            v,
        ));
        fn_univs.push(v.clone());
    }
    fn_univs.reverse();
    Ok(GetUnivsResult {
        arg_univs,
        fn_univs,
    })
}

/// `simpBetaApp e fType fnUnivs argUnivs simpBody` (private).
fn simp_beta_app(
    d: &mut SimpM<'_>,
    e: &Expr,
    f_type: &Expr,
    fn_univs: &[Level],
    arg_univs: &[Level],
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<SResult> {
    let num_args = arg_univs.len();
    Ok(beta_app_go(
        d,
        e,
        f_type,
        num_args.saturating_sub(1),
        fn_univs,
        arg_univs,
        simp_body,
    )?
    .0)
}

/// `simpBetaApp.go e i`.
fn beta_app_go(
    d: &mut SimpM<'_>,
    e: &Expr,
    f_type: &Expr,
    i: usize,
    fn_univs: &[Level],
    arg_univs: &[Level],
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<(SResult, Expr)> {
    match e.view() {
        ExprView::App { r#fn: f, arg: a } => {
            let (rf, f_ty) = beta_app_go(
                d,
                f,
                f_type,
                i.saturating_sub(1),
                fn_univs,
                arg_univs,
                simp_body,
            )?;
            let ar = simp(d, a.clone())?;
            // `mkCongrPrefix declName fType i`.
            let prefix = |decl: &Name| {
                let (alpha, beta) = binding_parts(&f_ty);
                let u = univ(arg_univs, i);
                let v = univ(fn_univs, i);
                mk_app_n(mk_const(decl, vec![u, v]), vec![alpha, beta])
            };
            let r = match (rf.view(), ar.view()) {
                (
                    ResultView::Rfl {
                        context_dependent: cd1,
                        ..
                    },
                    ResultView::Rfl {
                        context_dependent: cd2,
                        ..
                    },
                ) => mk_rfl_result_cd(cd1 || cd2),
                (
                    ResultView::Step {
                        e_prime: f2,
                        proof: hf,
                        context_dependent: cd1,
                        ..
                    },
                    ResultView::Rfl {
                        context_dependent: cd2,
                        ..
                    },
                ) => {
                    let e2 = mk_app_s(sym(d), f2.clone(), a.clone())?;
                    let h = mk_app_n(
                        prefix(CONGR_FUN_PRIME.get()),
                        vec![f.clone(), f2.clone(), hf.clone(), a.clone()],
                    );
                    SResult::step(e2, h, false, cd1 || cd2)
                }
                (
                    ResultView::Rfl {
                        context_dependent: cd1,
                        ..
                    },
                    ResultView::Step {
                        e_prime: a2,
                        proof: ha,
                        context_dependent: cd2,
                        ..
                    },
                ) => {
                    let e2 = mk_app_s(sym(d), f.clone(), a2.clone())?;
                    let h = mk_app_n(
                        prefix(CONGR_ARG.get()),
                        vec![a.clone(), a2.clone(), f.clone(), ha.clone()],
                    );
                    SResult::step(e2, h, false, cd1 || cd2)
                }
                (
                    ResultView::Step {
                        e_prime: f2,
                        proof: hf,
                        context_dependent: cd1,
                        ..
                    },
                    ResultView::Step {
                        e_prime: a2,
                        proof: ha,
                        context_dependent: cd2,
                        ..
                    },
                ) => {
                    let e2 = mk_app_s(sym(d), f2.clone(), a2.clone())?;
                    let h = mk_app_n(
                        prefix(CONGR.get()),
                        vec![
                            f.clone(),
                            f2.clone(),
                            a.clone(),
                            a2.clone(),
                            hf.clone(),
                            ha.clone(),
                        ],
                    );
                    SResult::step(e2, h, false, cd1 || cd2)
                }
                _ => unreachable!(),
            };
            let (_, body) = binding_parts(&f_ty);
            Ok((r, body))
        }
        ExprView::Lam { .. } => Ok((simp_body(d, e.clone())?, f_type.clone())),
        _ => crate::sym::simp::simp_m::panic_default(
            d,
            "PANIC at _private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.simpBetaApp.go Lean.Meta.Sym.Simp.Have:346:11: unreachable code has been reached",
        ),
    }
}

/// `argUnivs[i]!` / `fnUnivs[i]!`.
fn univ(us: &[Level], i: usize) -> Level {
    match us.get(i) {
        Some(u) => u.clone(),
        None => {
            lean_panic("Error: index out of bounds");
            Level::zero()
        }
    }
}

/// `t.bindingDomain!` and `t.bindingBody!`.
fn binding_parts(t: &Expr) -> (Expr, Expr) {
    match t.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => (binder_type.clone(), body.clone()),
        _ => {
            lean_panic("PANIC at Lean.Expr.bindingDomain! Lean.Expr:1032:23: binding expected");
            lean_panic("PANIC at Lean.Expr.bindingBody! Lean.Expr:1037:23: binding expected");
            (Expr::bvar(Nat::small(0)), Expr::bvar(Nat::small(0)))
        }
    }
}

/// `SimpHaveResult` (private).
pub struct SimpHaveResult {
    pub result: SResult,
    pub alpha: Expr,
    pub u: Level,
}

/// `simpHaveCore e simpBody` (private).
pub fn simp_have_core(
    d: &mut SimpM<'_>,
    e: &Expr,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<SimpHaveResult> {
    let e1 = e.clone();
    let r = to_beta_app(sym(d), &e1)?;
    let e2 = r.e.clone();
    let GetUnivsResult {
        fn_univs,
        arg_univs,
    } = get_univs(sym(d), &r.f_type)?;
    let res = simp_beta_app(d, &e2, &r.f_type, &fn_univs, &arg_univs, simp_body)?;
    match res.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(SimpHaveResult {
            result: mk_rfl_result_cd(context_dependent),
            alpha: r.alpha,
            u: r.u,
        }),
        ResultView::Step {
            e_prime: e3,
            proof: h,
            context_dependent,
            ..
        } => {
            let u = r.u.clone();
            let alpha = r.alpha.clone();
            let h1 = mk_app_n(
                mk_const(EQ_TRANS.get(), vec![u.clone()]),
                vec![
                    alpha.clone(),
                    e1.clone(),
                    e2,
                    e3.clone(),
                    r.h.clone(),
                    h.clone(),
                ],
            );
            let e4 = to_have(sym(d), e3, &r.var_deps)?;
            let eq = mk_app_n(
                mk_const(EQ.get(), vec![u.clone()]),
                vec![alpha.clone(), e3.clone(), e4.clone()],
            );
            let h2 = mk_app_n(
                mk_const(EQ_REFL.get(), vec![u.clone()]),
                vec![alpha.clone(), e3.clone()],
            );
            let h2 = crate::meta::app_builder::exports::mk_expected_prop_hint_e(h2, eq);
            let h = mk_app_n(
                mk_const(EQ_TRANS.get(), vec![u.clone()]),
                vec![alpha.clone(), e1, e3.clone(), e4.clone(), h1, h2],
            );
            Ok(SimpHaveResult {
                result: SResult::step(e4, h, false, context_dependent),
                alpha,
                u,
            })
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpHave e simpBody`.
pub fn simp_have(
    d: &mut SimpM<'_>,
    e: &Expr,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<SResult> {
    Ok(simp_have_core(d, e, simp_body)?.result)
}

/// `simpHaveAndZetaUnused e₁ simpBody`: `simpHave`, then the unused bindings removed.
pub fn simp_have_and_zeta_unused(
    d: &mut SimpM<'_>,
    e1: &Expr,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<SResult> {
    let r = simp_have_core(d, e1, simp_body)?;
    match r.result.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => {
            let e2 = crate::meta::have_telescope::exports::zeta_unused(meta(d), e1.clone())?;
            if is_same_expr(e1, &e2) {
                Ok(mk_rfl_result_cd(context_dependent))
            } else {
                let h = mk_app_n(
                    mk_const(EQ_REFL.get(), vec![r.u.clone()]),
                    vec![r.alpha.clone(), e2.clone()],
                );
                Ok(SResult::step(e2, h, false, context_dependent))
            }
        }
        ResultView::Step {
            e_prime: e2,
            proof: h,
            context_dependent,
            ..
        } => {
            let e3 = crate::meta::have_telescope::exports::zeta_unused(meta(d), e2.clone())?;
            if is_same_expr(e2, &e3) {
                Ok(r.result.clone())
            } else {
                let refl = mk_app_n(
                    mk_const(EQ_REFL.get(), vec![r.u.clone()]),
                    vec![r.alpha.clone(), e3.clone()],
                );
                let h = mk_app_n(
                    mk_const(EQ_TRANS.get(), vec![r.u.clone()]),
                    vec![
                        r.alpha.clone(),
                        e1.clone(),
                        e2.clone(),
                        e3.clone(),
                        h.clone(),
                        refl,
                    ],
                );
                Ok(SResult::step(e3, h, false, context_dependent))
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpLet' simpBody e`: a `have` simplified; a dependent `let` is left alone.
pub fn simp_let_prime(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    if !crate::data::vocab::expr::let_nondep_bang(e) {
        Ok(SResult::rfl(false, false))
    } else {
        simp_have_and_zeta_unused(d, e, simp_body)
    }
}

/// `simpLet e` (`simpLet' simpLambda`).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpLet", boxed)]
pub fn simp_let(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    simp_let_prime(d, &mut simp_lambda, &e)
}

/// `simpHave e simpBody` for a compiled `simpBody`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpHave", boxed)]
pub fn entry_simp_have(d: &mut SimpM<'_>, e: Expr, simp_body: lean_obj::Obj) -> Res<SResult> {
    let c = simp_body;
    simp_have(d, &e, &mut |d, b| {
        crate::sym::simp::simp_m::call_simproc(d, &c, b)
    })
}

/// `simpHaveAndZetaUnused e simpBody` for a compiled `simpBody`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpHaveAndZetaUnused", boxed)]
pub fn entry_simp_have_and_zeta_unused(
    d: &mut SimpM<'_>,
    e: Expr,
    simp_body: lean_obj::Obj,
) -> Res<SResult> {
    let c = simp_body;
    simp_have_and_zeta_unused(d, &e, &mut |d, b| {
        crate::sym::simp::simp_m::call_simproc(d, &c, b)
    })
}

/// `simpLet' simpBody e` for a compiled `simpBody`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpLet'", boxed)]
pub fn entry_simp_let_prime(d: &mut SimpM<'_>, simp_body: lean_obj::Obj, e: Expr) -> Res<SResult> {
    let c = simp_body;
    simp_let_prime(
        d,
        &mut |d, b| crate::sym::simp::simp_m::call_simproc(d, &c, b),
        &e,
    )
}

/// `toBetaApp haveExpr` (compiled `Cbv` calls it).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.toBetaApp", boxed)]
pub fn entry_to_beta_app(
    s: &mut SymM<'_>,
    have_expr: Expr,
) -> Res<lean_types::lean::meta::sym::simp::have::ToBetaAppResult> {
    use lean_types::lean::meta::sym::simp::have::ToBetaAppResultApi;
    let r = to_beta_app(s, &have_expr)?;
    let var_deps = lean_obj::LArray::from_vec(
        r.var_deps
            .into_iter()
            .map(|d| lean_obj::LArray::from_vec(d.into_iter().map(lean_obj::Nat::small).collect()))
            .collect(),
    );
    Ok(
        lean_types::lean::meta::sym::simp::have::ToBetaAppResult::mk(
            r.alpha, r.u, r.e, r.h, var_deps, r.f_type,
        ),
    )
}
