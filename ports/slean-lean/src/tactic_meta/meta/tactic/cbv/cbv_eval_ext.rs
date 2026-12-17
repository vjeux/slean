//! `Lean.Meta.Tactic.Cbv.CbvEvalExt` (`Lean/Meta/Tactic/Cbv/CbvEvalExt.lean`): the `@[cbv_eval]`
//! rewrite rules, each a `Sym.Simp.Theorem` indexed by the head constant of its left-hand side
//! (`@[cbv_eval ←]` rules through an auxiliary lemma with the sides swapped).
//!
//! The extension and the attribute's registration (their closures) stay the compiled module's
//! initializers; the derived `BEq`/`Inhabited` instances stay compiled.

use crate::core::rt::core_m::{CoreOps, CoreResult};
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use lean_obj::{LArray, Obj, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantValApi;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::theorems::{Theorem, TheoremApi, Theorems};
use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{
    CbvEvalEntry, CbvEvalEntryApi, CbvEvalState, CbvEvalStateApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::TreeMapExt;
use slean_rt::containers::name::quick_cmp;

crate::name! {
    CBV_EVAL_KIND = "_cbv_eval",
}

type NameMap<V> = TreeMap<Name, V>;

/// `{}` for `Theorems`.
fn empty_theorems() -> Theorems {
    crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS_DEFAULT
        .get()
        .clone()
}

/// `thms.insert thm`.
fn theorems_insert(thms: Theorems, thm: &Theorem) -> Theorems {
    crate::sym::simp::theorems::theorems_insert(thms, thm.clone())
}

/// `Theorem.declName thm`: the head constant of the theorem's expression.
pub fn theorem_decl_name(thm: &Theorem) -> Option<Name> {
    thm.expr().get_app_fn().const_name().cloned()
}

/// `mkCbvTheoremFromConst declName inv`: the entry of a `@[cbv_eval]` theorem; with `inv`, through
/// an auxiliary lemma with the equation's sides swapped.
pub fn mk_cbv_theorem_from_const(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    inv: bool,
) -> MetaResult<CbvEvalEntry> {
    let cinfo = crate::meta::imports::get_const_val(m, decl_name.clone())?;
    let lps: Vec<Name> = cinfo.level_params().iter().cloned().collect();
    let us = List::from_vec(
        lps.iter()
            .map(|n| lean_types::lean::level::Level::param(n.clone()))
            .collect(),
    );
    let val = Expr::r#const(decl_name.clone(), us);
    let ty = m.infer_type(val.clone())?;
    if !calls::is_prop(m, ty.clone())? {
        return throw_error(
            m,
            m!(
                val,
                " is not a theorem and thus cannot be marked with `cbv_eval` attribute"
            ),
        );
    }
    let level_params = cinfo.level_params().clone();
    let (fn_name, thm_decl_name) = m.forall_telescope(ty.clone(), false, |m, xs, body| {
        let Some((_, lhs, rhs)) = calls::eq_q(&body) else {
            return throw_error(
                m,
                m!(
                    "The conclusion ",
                    ty,
                    " of theorem ",
                    val,
                    " is not an equality"
                ),
            );
        };
        let match_side = if inv { &rhs } else { &lhs };
        let Some(const_name) = match_side.get_app_fn().const_name().cloned() else {
            return throw_error(
                m,
                m!(
                    "The rewrite side of theorem ",
                    val,
                    " is not an application of a constant"
                ),
            );
        };
        let mut thm_decl_name = decl_name.clone();
        if inv {
            let eq = calls::mk_eq(m, rhs.clone(), lhs.clone())?;
            let inv_type = calls::mk_forall_fvars(m, xs, eq)?;
            let app = crate::meta::imports::mk_app_n(val.clone(), &LArray::from_vec(xs.to_vec()));
            let symm = calls::mk_eq_symm(m, app)?;
            let inv_val = calls::mk_lambda_fvars(m, xs, symm)?;
            thm_decl_name = crate::tactic_meta::meta::tactic::aux_lemma::exports::mk_aux_lemma(
                m,
                level_params.clone(),
                inv_type,
                inv_val,
                LOption::some(CBV_EVAL_KIND.get().clone()),
                true,
                false,
                false,
                false,
            )?;
        }
        Ok((const_name, thm_decl_name))
    })?;
    let thm = crate::sym::simp::theorems::mk_theorem_from_decl(m, &thm_decl_name)?;
    Ok(CbvEvalEntry::mk(decl_name.clone(), fn_name, thm))
}

/// `s.addEntry e`.
pub fn cbv_eval_state_add_entry(s: CbvEvalState, e: &CbvEvalEntry) -> CbvEvalState {
    let lemmas = NameMap::<Theorems>::from_obj(s.lemmas().clone());
    let entries = NameMap::<LArray<CbvEvalEntry>>::from_obj(s.entries().clone());
    let fn_lemmas = lemmas
        .get(|a, b| quick_cmp(a, b), e.app_fn())
        .cloned()
        .unwrap_or_else(empty_theorems);
    let fn_entries = entries
        .get(|a, b| quick_cmp(a, b), e.app_fn())
        .cloned()
        .unwrap_or_default();
    let lemmas = lemmas.insert(
        |a, b| quick_cmp(a, b),
        e.app_fn().clone(),
        theorems_insert(fn_lemmas, e.thm()),
    );
    let entries = entries.insert(
        |a, b| quick_cmp(a, b),
        e.app_fn().clone(),
        fn_entries.push(e.clone()),
    );
    s.with_lemmas(lemmas.into_obj())
        .with_entries(entries.into_obj())
}

/// `CbvEvalState.rebuildLemmas entries appFn lemmas`: the `Theorems` of `appFn` rebuilt from the
/// entries that target it.
pub fn cbv_eval_state_rebuild_lemmas(
    entries: &NameMap<LArray<CbvEvalEntry>>,
    app_fn: &Name,
    lemmas: NameMap<Theorems>,
) -> NameMap<Theorems> {
    let app_fn_entries = entries
        .get(|a, b| quick_cmp(a, b), app_fn)
        .cloned()
        .unwrap_or_default();
    if app_fn_entries.is_empty() {
        lemmas.erase(|a, b| quick_cmp(a, b), app_fn)
    } else {
        let thms = app_fn_entries
            .iter()
            .fold(empty_theorems(), |thms, e| theorems_insert(thms, e.thm()));
        lemmas.insert(|a, b| quick_cmp(a, b), app_fn.clone(), thms)
    }
}

/// `s.erase declName`: the state without the theorem, `none` when it is not there.
pub fn cbv_eval_state_erase(s: &CbvEvalState, decl_name: &Name) -> Option<CbvEvalState> {
    let entries = NameMap::<LArray<CbvEvalEntry>>::from_obj(s.entries().clone());
    let found: Option<(Name, LArray<CbvEvalEntry>)> =
        entries.foldl(None, |acc, app_fn, es: &LArray<CbvEvalEntry>| {
            if acc.is_some() {
                acc
            } else if es.iter().any(|e| calls::name_beq(e.origin(), decl_name)) {
                Some((app_fn.clone(), es.clone()))
            } else {
                None
            }
        });
    let (app_fn, old_entries) = found?;
    let new_entries = LArray::from_vec(
        old_entries
            .iter()
            .filter(|e| !calls::name_beq(e.origin(), decl_name))
            .cloned()
            .collect(),
    );
    let entries = if new_entries.is_empty() {
        entries.erase(|a, b| quick_cmp(a, b), &app_fn)
    } else {
        entries.insert(|a, b| quick_cmp(a, b), app_fn.clone(), new_entries)
    };
    let lemmas = cbv_eval_state_rebuild_lemmas(
        &entries,
        &app_fn,
        NameMap::<Theorems>::from_obj(s.lemmas().clone()),
    );
    Some(CbvEvalState::mk(lemmas.into_obj(), entries.into_obj()))
}

/// `getCbvEvalLemmas target`: the `@[cbv_eval]` rules of `target`.
pub fn get_cbv_eval_lemmas(c: &mut CoreM<'_>, target: &Name) -> CoreResult<Option<Theorems>> {
    let ext = crate::tactic_meta::ext::scoped_ext::<CbvEvalEntry, CbvEvalEntry, CbvEvalState>(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_eval_ext::CBV_EVAL_EXT.get(),
    );
    let s = crate::tactic_meta::ext::scoped_get_state(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_eval_ext::INST_INHABITED_CBV_EVAL_STATE
            .get(),
        &ext,
        c.env(),
    );
    let lemmas = NameMap::<Theorems>::from_obj(s.lemmas().clone());
    Ok(lemmas.get(|a, b| quick_cmp(a, b), target).cloned())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Sym.Simp.Theorem.declName", boxed)]
    pub fn theorem_decl_name(thm: &Theorem) -> LOption<Name> {
        LOption::from_option(super::theorem_decl_name(thm))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.mkCbvTheoremFromConst", boxed)]
    pub fn mk_cbv_theorem_from_const(
        m: &mut MetaM<'_>,
        decl_name: Name,
        inv: bool,
    ) -> MetaResult<CbvEvalEntry> {
        crate::tactic_meta::init_ports();
        super::mk_cbv_theorem_from_const(m, &decl_name, inv)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.CbvEvalState.addEntry")]
    pub fn cbv_eval_state_add_entry(s: CbvEvalState, e: CbvEvalEntry) -> CbvEvalState {
        crate::tactic_meta::init_ports();
        super::cbv_eval_state_add_entry(s, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.CbvEvalExt.0.Lean.Meta.Tactic.Cbv.CbvEvalState.rebuildLemmas",
        boxed
    )]
    pub fn cbv_eval_state_rebuild_lemmas(entries: &Obj, app_fn: Name, lemmas: Obj) -> Obj {
        crate::tactic_meta::init_ports();
        super::cbv_eval_state_rebuild_lemmas(
            NameMap::<LArray<CbvEvalEntry>>::cast_ref(entries),
            &app_fn,
            NameMap::<Theorems>::from_obj(lemmas),
        )
        .into_obj()
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.CbvEvalState.erase", boxed)]
    pub fn cbv_eval_state_erase(s: CbvEvalState, decl_name: &Name) -> LOption<CbvEvalState> {
        crate::tactic_meta::init_ports();
        LOption::from_option(super::cbv_eval_state_erase(&s, decl_name))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getCbvEvalLemmas", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_cbv_eval_lemmas(c: &mut CoreM<'_>, target: &Name) -> CoreResult<LOption<Theorems>> {
        crate::tactic_meta::init_ports();
        super::get_cbv_eval_lemmas(c, target).map(LOption::from_option)
    }

    #[allow(dead_code)]
    fn _unused(e: &Expr) -> bool {
        matches!(e.view(), ExprView::Bvar { .. }) || e.has_expr_mvar()
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "cbv_eval_ext/derived.rs"]
pub mod derived;
