//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/DSimp/Rewrite.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): rewriting with `rfl` theorems in `dsimp` (`rewrite thms`),
//! each candidate matched by its pattern.
//!
//! The theorem set a call is given (`Decls`) is built and run here too. Safe code over
//! lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::sym::d_simp::d_simp_m::{Res, meta, sym};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_mvars_s::instantiate_mvars_s;
use crate::sym::instantiate_s::instantiate_rev_beta_s;
use crate::sym::pattern::pattern_match_q;
use crate::sym::sym_m::share;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

/// `withNewMCtxDepth x` in `DSimpM`: `x` one metavariable depth deeper, the metavariable
/// context and the postponed constraints restored afterwards.
fn with_new_mctx_depth<R>(d: &mut DSimpM<'_>, x: impl FnOnce(&mut DSimpM<'_>) -> Res<R>) -> Res<R> {
    let m = meta(d);
    let (saved_mctx, saved_postponed) = m.with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    m.state().update(|s| {
        let mc = s.mctx().clone();
        s.with_mctx(crate::meta::imports::metavar_context_inc_depth(mc, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = x(d);
    meta(d)
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `rewriteWith thm e`: `e` rewritten by the `rfl` theorem `thm` when its pattern matches.
pub fn rewrite_with(d: &mut DSimpM<'_>, thm: &Theorem, e: &Expr) -> Res<DResult> {
    with_new_mctx_depth(d, |d| {
        let mvar_counter_saved = meta(d).mctx().mvar_counter().clone();
        let Some(result) = pattern_match_q(sym(d), thm.pattern(), e, true)? else {
            return Ok(DResult::rfl(false));
        };
        let mut args: Vec<Expr> = result.args().iter().cloned().collect();
        let mut us = Vec::new();
        for u in result.us().iter() {
            us.push(crate::meta::imports::instantiate_level_mvars(
                meta(d),
                u.clone(),
            ));
        }
        for i in 0..args.len() {
            let arg = args[i].clone();
            if let ExprView::Mvar { mvar_id } = arg.view() {
                if meta(d).mctx().e_assignment().contains(mvar_id) {
                    args[i] = instantiate_mvars_s(sym(d), arg.clone())?;
                } else {
                    let decl = crate::meta::imports::mvar_id_get_decl(meta(d), mvar_id.clone())?;
                    if *decl.index() >= mvar_counter_saved {
                        return Ok(DResult::rfl(false));
                    }
                }
            } else if arg.has_mvar() {
                args[i] = instantiate_mvars_s(sym(d), arg)?;
            }
        }
        let mut us_l = lean_types::List::nil();
        for u in us.into_iter().rev() {
            us_l = lean_types::List::cons(u, us_l);
        }
        let rhs = crate::meta::imports::expr_instantiate_level_params(
            thm.rhs(),
            thm.pattern().level_params(),
            &us_l,
        );
        let rhs = share(sym(d), rhs)?;
        let e2 = instantiate_rev_beta_s(sym(d), &rhs, &LArray::from_vec(args))?;
        if is_same_expr(e, &e2) {
            return Ok(DResult::rfl(false));
        }
        if thm.perm()
            && !crate::meta::ac_lt::exports::ac_lt(
                meta(d),
                e2.clone(),
                e.clone(),
                lean_types::lean::meta::ac_lt::ReduceMode::from_repr(2),
            )?
        {
            return Ok(DResult::rfl(false));
        }
        Ok(DResult::step(e2, false))
    })
}

/// `rewriteOverApplied thm e numExtra` (private): `thm` applied to `e` without its
/// `numExtra` trailing arguments.
fn rewrite_over_applied(
    d: &mut DSimpM<'_>,
    thm: &Theorem,
    e: &Expr,
    num_extra: usize,
) -> Res<DResult> {
    let f = crate::data::vocab::expr::get_bounded_app_fn(Nat::from_u64(num_extra as u64), e);
    let r = rewrite_with(d, thm, &f)?;
    let ResultView::Step { e_prime: f2, .. } = r.view() else {
        return Ok(DResult::rfl(false));
    };
    let f2 = f2.clone();
    // `e.getBoundedAppArgs numExtra`.
    let args = e.get_app_args().to_vec();
    let n = num_extra.min(args.len());
    let extra = LArray::from_vec(args[args.len() - n..].to_vec());
    let app = crate::meta::imports::mk_app_n(f2, &extra);
    Ok(DResult::step(share(sym(d), app)?, false))
}

/// `rewriteUsing candidates e` (private): the first candidate that rewrites `e`.
fn rewrite_using(
    d: &mut DSimpM<'_>,
    candidates: &LArray<lean_types::Prod<lean_obj::Obj, Nat>>,
    e: &Expr,
) -> Res<DResult> {
    for c in candidates.iter() {
        let thm = Theorem::from_obj(c.fst().clone());
        let num_extra = c.snd().to_u64().map_or(usize::MAX, |v| v as usize);
        let r = if num_extra == 0 {
            rewrite_with(d, &thm, e)?
        } else {
            rewrite_over_applied(d, &thm, e, num_extra)?
        };
        if matches!(r.view(), ResultView::Step { .. }) {
            return Ok(r);
        }
    }
    Ok(DResult::rfl(false))
}

/// `rewrite thms e`: `e` rewritten by the first matching theorem, the fallback theorems last.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.rewrite", boxed)]
pub fn rewrite(d: &mut DSimpM<'_>, thms: &Theorems, e: Expr) -> Res<DResult> {
    let mctx = meta(d).mctx();
    let cands = crate::sym::simp::discr_tree::get_match_with_extra(&mctx, &erase(thms.thms()), &e);
    let r = rewrite_using(d, &cands, &e)?;
    if matches!(r.view(), ResultView::Rfl { .. }) && !thms.fallback().root().is_empty() {
        let mctx = meta(d).mctx();
        let cands =
            crate::sym::simp::discr_tree::get_match_with_extra(&mctx, &erase(thms.fallback()), &e);
        return rewrite_using(d, &cands, &e);
    }
    Ok(r)
}

/// A `DiscrTree Theorem` as the `DiscrTree` of objects the matcher reads.
fn erase(
    t: &lean_types::lean::meta::discr_tree::types::DiscrTree<Theorem>,
) -> lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Obj> {
    lean_types::lean::meta::discr_tree::types::DiscrTree::from_obj(t.clone().into_obj())
}

/// `rewriteWith thm e` (the compiled signature's argument forms).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.rewriteWith", boxed)]
pub fn entry_rewrite_with(d: &mut DSimpM<'_>, thm: Theorem, e: Expr) -> Res<DResult> {
    rewrite_with(d, &thm, &e)
}

// ----- `Decls`: the `rfl`-theorems and definitions a `Sym.dsimp` call is given.

/// `Decls.addEntry decls entry`: a theorem added to the theorems, a declaration to those to
/// unfold.
pub fn decls_add_entry(
    decls: lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    entry: &lean_types::lean::meta::sym::d_simp::rewrite::Entry,
) -> lean_types::lean::meta::sym::d_simp::rewrite::Decls {
    use lean_types::lean::meta::sym::d_simp::rewrite::{DeclsApi, EntryView};
    use slean_rt::containers::TreeSetExt;
    match entry.view() {
        EntryView::Thm { thm } => {
            let thms =
                crate::sym::simp::theorems::theorems_insert(decls.thms().clone(), thm.clone());
            decls.with_thms(thms)
        }
        EntryView::Unfold { decl_name } => {
            let to_unfold = decls
                .to_unfold()
                .clone()
                .insert(slean_rt::containers::name::quick_cmp, decl_name.clone());
            decls.with_to_unfold(to_unfold)
        }
    }
}

/// `Decls.mkEntries declName`: the entries `declName` contributes. A theorem must be proved by
/// `rfl`; a definition contributes its equational theorems proved by `rfl`, and itself to unfold
/// when `Meta.simp` unfolds it (`Simp.unfoldEvenWithEqns`).
pub fn decls_mk_entries(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &lean_types::init::prelude::Name,
) -> Res<Vec<lean_types::lean::meta::sym::d_simp::rewrite::Entry>> {
    use crate::sym::simp::theorems::{get_simp_theorem_names, mk_theorem_from_decl};
    use lean_types::lean::environment::AsyncConstantInfoApi;
    use lean_types::lean::meta::sym::d_simp::rewrite::{Entry, EntryApi};
    use lean_types::lean::meta::sym::simp::theorems::DeclTheoremNamesApi;
    let info = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    let ty = info.sig().get().r#type().clone();
    if crate::meta::infer_type::exports::is_prop(m, ty)? {
        if !crate::simp::simp_theorems::exports::is_rfl_theorem(m.inner_mut(), decl_name.clone())? {
            let msg = crate::m!(
                "cannot use `",
                crate::core::rt::message::MessageData::from_obj(
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    )
                    .into_obj()
                ),
                "` as a dsimp theorem, it is not proved by `rfl`"
            );
            return crate::meta::imports::throw_error_meta(m, msg);
        }
        return Ok(vec![Entry::thm(mk_theorem_from_decl(m, decl_name)?)]);
    }
    let names = get_simp_theorem_names(m, decl_name)?;
    // A reducible definition contributes nothing: the `Sym` preprocessing unfolds it.
    if names.thms().is_empty() {
        return Ok(Vec::new());
    }
    let mut entries = Vec::new();
    for name in names.thms().iter() {
        if crate::simp::simp_theorems::exports::is_rfl_theorem(m.inner_mut(), name.clone())? {
            entries.push(Entry::thm(mk_theorem_from_decl(m, name)?));
        }
    }
    if crate::simp::simp_theorems::exports::unfold_even_with_eqns(m.inner_mut(), decl_name.clone())?
    {
        entries.push(Entry::unfold(decl_name.clone()));
    }
    Ok(entries)
}

/// `decls.add declName`: `Decls.mkEntries declName` added in order (`Decls.addEntry`).
pub fn decls_add(
    m: &mut lean_types::monad::MetaM<'_>,
    decls: lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    decl_name: &lean_types::init::prelude::Name,
) -> Res<lean_types::lean::meta::sym::d_simp::rewrite::Decls> {
    let entries = decls_mk_entries(m, decl_name)?;
    Ok(entries.iter().fold(decls, decls_add_entry))
}

/// `Decls.ofNames declNames`: the declarations added in order to the empty `Decls`.
pub fn decls_of_names(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_names: &LArray<lean_types::init::prelude::Name>,
) -> Res<lean_types::lean::meta::sym::d_simp::rewrite::Decls> {
    use lean_types::lean::meta::sym::d_simp::rewrite::{Decls, DeclsApi};
    use slean_rt::containers::TreeSetExt;
    let thms =
        crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
            .get()
            .clone();
    let mut decls = Decls::mk(
        thms,
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
    );
    for decl_name in decl_names.iter() {
        decls = decls_add(m, decls, decl_name)?;
    }
    Ok(decls)
}

/// `decls.toDSimproc e`: the definitions of `decls` unfolded, then its theorems rewriting.
pub fn decls_to_dsimproc(
    d: &mut DSimpM<'_>,
    decls: &lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    e: Expr,
) -> Res<DResult> {
    use lean_types::lean::meta::sym::d_simp::rewrite::DeclsApi;
    use slean_rt::containers::TreeSetExt;
    let p = |d: &mut DSimpM<'_>, e: Expr| -> Res<DResult> {
        if decls.to_unfold().is_empty() {
            Ok(DResult::rfl(false))
        } else {
            crate::sym::d_simp::reduce::unfold(d, decls.to_unfold(), e)
        }
    };
    if crate::sym::simp::theorems::theorems_is_empty(decls.thms()) {
        return p(d, e);
    }
    crate::sym::d_simp::dsimproc::and_then_with(d, p, |d, e| rewrite(d, decls.thms(), e), e)
}

/// `Decls.addEntry decls entry`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.addEntry", boxed)]
pub fn entry_decls_add_entry(
    decls: lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    entry: &lean_types::lean::meta::sym::d_simp::rewrite::Entry,
) -> lean_types::lean::meta::sym::d_simp::rewrite::Decls {
    decls_add_entry(decls, entry)
}

/// `Decls.mkEntries declName`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.mkEntries", boxed)]
pub fn entry_decls_mk_entries(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
) -> Res<LArray<lean_types::lean::meta::sym::d_simp::rewrite::Entry>> {
    decls_mk_entries(m, &decl_name).map(LArray::from_vec)
}

/// `decls.add declName`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.add", boxed)]
pub fn entry_decls_add(
    m: &mut lean_types::monad::MetaM<'_>,
    decls: lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    decl_name: lean_types::init::prelude::Name,
) -> Res<lean_types::lean::meta::sym::d_simp::rewrite::Decls> {
    decls_add(m, decls, &decl_name)
}

/// `Decls.ofNames declNames`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.ofNames", boxed)]
pub fn entry_decls_of_names(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_names: &LArray<lean_types::init::prelude::Name>,
) -> Res<lean_types::lean::meta::sym::d_simp::rewrite::Decls> {
    decls_of_names(m, decl_names)
}

/// `decls.toDSimproc e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.toDSimproc", boxed)]
pub fn entry_decls_to_dsimproc(
    d: &mut DSimpM<'_>,
    decls: &lean_types::lean::meta::sym::d_simp::rewrite::Decls,
    e: Expr,
) -> Res<DResult> {
    decls_to_dsimproc(d, decls, e)
}

/// `Decls.Entry`'s derived `Inhabited` (`.thm default`), whose functions lean-types leaves out:
/// constants, built on first use and kept persistent.
pub mod entry_inhabited {
    use lean_types::lean::meta::sym::d_simp::rewrite::Entry;

    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.instInhabitedEntry.default", module = "Lean.Meta.Sym.DSimp.Rewrite")] pub c_l_lean_meta_sym_dsimp_decls_instinhabitedentry_default "Lean.Meta.Sym.DSimp.Decls.instInhabitedEntry.default" = {
        lean_obj::Value::into_obj(<Entry as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Decls.instInhabitedEntry", module = "Lean.Meta.Sym.DSimp.Rewrite")] pub c_l_lean_meta_sym_dsimp_decls_instinhabitedentry "Lean.Meta.Sym.DSimp.Decls.instInhabitedEntry" = { c_l_lean_meta_sym_dsimp_decls_instinhabitedentry_default() } }
}
