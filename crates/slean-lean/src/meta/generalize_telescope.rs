//! Port of Lean v4.36.0's `src/Lean/Meta/GeneralizeTelescope.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `generalizeTelescope`, which abstracts
//! expressions into a telescope of local variables, rewriting the later types that mention the
//! earlier expressions.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::meta_types::{Occurrences, OccurrencesApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::generalize_telescope::{Entry as LEntry, EntryApi as _};

type R<T> = MetaResult<T>;

crate::static_name! {
    N_X = "x";
}

#[derive(Clone)]
struct Entry {
    expr: Expr,
    ty: Expr,
    modified: bool,
}

/// `updateTypes e eNew entries i`.
fn update_types(
    m: &mut MetaM<'_>,
    e: &Expr,
    e_new: &Expr,
    entries: &mut [Entry],
    i: usize,
) -> R<()> {
    for entry in entries.iter_mut().skip(i) {
        let abst = crate::meta::kabstract::kabstract(m, &entry.ty, e, &Occurrences::all())?;
        if crate::data::vocab::expr::has_loose_bvars(&abst) {
            entry.ty = slean_leanobj::instantiate::instantiate1(&abst, e_new);
            entry.modified = true;
        }
    }
    Ok(())
}

/// `generalizeTelescopeAux k entries i fvars`.
fn aux<T>(
    m: &mut MetaM<'_>,
    k: &dyn Fn(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
    entries: Vec<Entry>,
    i: usize,
    mut fvars: Vec<Expr>,
) -> R<T> {
    if i >= entries.len() {
        return k(m, fvars);
    }
    let replace = |m: &mut MetaM<'_>,
                   base: Name,
                   e: Expr,
                   ty: Expr,
                   entries: Vec<Entry>,
                   fvars: Vec<Expr>|
     -> R<T> {
        let user_name = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), base)?;
        m.with_local_decl(user_name, BinderInfo::Default, ty, |m, x| {
            let mut entries = entries;
            update_types(m, &e, &x, &mut entries, i + 1)?;
            let mut fvars = fvars;
            fvars.push(x);
            aux(m, k, entries, i + 1, fvars)
        })
    };
    let Entry {
        expr: e,
        ty,
        modified,
    } = entries[i].clone();
    if let (ExprView::Fvar { fvar_id }, false) = (e.view(), modified) {
        let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
        if matches!(
            decl.view(),
            lean_types::lean::local_context::LocalDeclView::Cdecl { .. }
        ) {
            fvars.push(e.clone());
            return aux(m, k, entries, i + 1, fvars);
        }
        let user_name = crate::data::vocab::local_context::user_name(&decl);
        return replace(m, user_name, e, ty, entries, fvars);
    }
    if modified && !crate::meta::check::is_type_correct(m, &ty)? {
        let es: Vec<Expr> = entries.iter().map(|x| x.expr.clone()).collect();
        let msg = m!(
            "failed to create telescope generalizing ",
            crate::meta::app_builder::msg_exprs(&es)
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    }
    replace(m, N_X.get().clone(), e, ty, entries, fvars)
}

/// `generalizeTelescope es k`.
pub fn generalize_telescope<T>(
    m: &mut MetaM<'_>,
    es: &[Expr],
    k: &dyn Fn(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let mut entries = Vec::with_capacity(es.len());
    for e in es {
        let ty = m.infer_type(e.clone())?;
        let ty = m.instantiate_mvars(ty);
        entries.push(Entry {
            expr: e.clone(),
            ty,
            modified: false,
        });
    }
    aux(m, k, entries, 0, Vec::new())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    fn call_k(m: &mut MetaM<'_>, k: &Obj, fvars: Vec<Expr>) -> R<Obj> {
        Closure::from_obj(k.clone())
            .call(m, vec![LArray::from_vec(fvars).into_obj()])
            .map_err(Exception::from_obj)
    }

    #[lean_obj::lean_export("Lean.Meta.GeneralizeTelescope.updateTypes", boxed)]
    pub fn update_types(
        m: &mut MetaM<'_>,
        e: Expr,
        e_new: &Expr,
        entries: LArray<LEntry>,
        i: Nat,
    ) -> R<LArray<LEntry>> {
        let mut es: Vec<Entry> = entries
            .iter()
            .map(|x| Entry {
                expr: x.expr().clone(),
                ty: x.r#type().clone(),
                modified: x.modified(),
            })
            .collect();
        let i = i
            .to_u64()
            .map(|i| i as usize)
            .unwrap_or(usize::MAX)
            .min(es.len());
        super::update_types(m, &e, e_new, &mut es, i)?;
        Ok(LArray::from_vec(
            es.into_iter()
                .map(|x| LEntry::mk(x.expr, x.ty, x.modified))
                .collect(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.GeneralizeTelescope.generalizeTelescopeAux", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn generalize_telescope_aux(
        m: &mut MetaM<'_>,
        k: Obj,
        entries: LArray<LEntry>,
        i: Nat,
        fvars: LArray<Expr>,
    ) -> R<Obj> {
        let es: Vec<Entry> = entries
            .iter()
            .map(|x| Entry {
                expr: x.expr().clone(),
                ty: x.r#type().clone(),
                modified: x.modified(),
            })
            .collect();
        let i = i.to_u64().map(|i| i as usize).unwrap_or(usize::MAX);
        super::aux(
            m,
            &|m, fv| call_k(m, &k, fv),
            es,
            i,
            fvars.iter().cloned().collect(),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.generalizeTelescope", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn generalize_telescope(m: &mut MetaM<'_>, es: LArray<Expr>, k: Obj) -> R<Obj> {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::generalize_telescope(m, &es, &|m, fv| call_k(m, &k, fv))
    }
}
