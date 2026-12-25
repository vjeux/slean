//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/InstantiateS.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): instantiating loose bound variables of maximally shared terms
//! (`instantiateS`, `instantiateRevS`, `instantiateRevRangeS`), beta-reducing as it goes
//! (`instantiateRevBetaS`, `betaRevS`, `betaS`), keeping the results maximally shared.
//!
//! The `instantiateRevBetaS'` cache, keyed by the term's address and the binder offset, is
//! plain Rust (it never escapes). Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).

use crate::core::rt::views::ExprExt;
use crate::sym::alpha_share_builder::{
    Builder, ShareCommon, lift_builder, mk_app_rev_range_s, mk_bvar_s, update_app_s,
    update_forall_s, update_lambda_s, update_let_s, update_mdata_s, update_proj_s,
};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::loose_bvars_s::{lift_loose_bvars_s_prime, small};
use crate::sym::replace_s::{ReplaceCache, replace_s, replace_s_prime};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Result as EResult;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::alpha_share_common::{AlphaShareCommonState, Context as ShareCtx};
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Cache = HashMap<ExprPtr, Expr>;
type Res<T> = Result<T, Exception>;

/// `.bvar idx`'s index.
fn bvar_idx(e: &Expr) -> Option<usize> {
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => Some(small(de_bruijn_index)),
        _ => None,
    }
}

/// A term without loose bound variables or subterms (`.lit`, `.mvar`, `.fvar`, `.const`,
/// `.sort`).
fn is_closed_atom(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
            | ExprView::Const { .. }
            | ExprView::Sort { .. }
    )
}

/// `instantiateRevRangeS e beginIdx endIdx subst`: like `Expr.instantiateRevRange`, on
/// maximally shared terms.
pub fn instantiate_rev_range_s(
    s: &mut SymM<'_>,
    e: &Expr,
    begin_idx: usize,
    end_idx: usize,
    subst: &LArray<Expr>,
) -> Res<Expr> {
    // v4.37 returns a term without loose bound variables as is (spec 036 FR4).

    if e.loose_bvar_range() == 0 {
        return Ok(e.clone());
    }

    if begin_idx > end_idx {
        return crate::sym::sym_m::panic_default(
            s,
            "PANIC at Lean.Meta.Sym.instantiateRevRangeS Lean.Meta.Sym.InstantiateS:20:32: unreachable code has been reached",
        );
    }
    if end_idx > subst.len() {
        return crate::sym::sym_m::panic_default(
            s,
            "PANIC at Lean.Meta.Sym.instantiateRevRangeS Lean.Meta.Sym.InstantiateS:21:34: unreachable code has been reached",
        );
    }
    let start = begin_idx;
    let n = end_idx - begin_idx;
    replace_s(s, e, |b, e, offset| {
        let s1 = start + offset;
        match bvar_idx(e) {
            Some(idx) => {
                if idx >= s1 {
                    if idx < offset + n {
                        let v = &subst
                            .get(n - (idx - offset) - 1)
                            .expect("in bounds")
                            .clone();
                        Ok(Some(lift_loose_bvars_s_prime(b, v, 0, offset)?))
                    } else {
                        Ok(Some(mk_bvar_s(b, Nat::small(idx - n))?))
                    }
                } else {
                    Ok(Some(e.clone()))
                }
            }
            None if is_closed_atom(e) => Ok(Some(e.clone())),
            None => {
                if s1 >= e.loose_bvar_range() as usize {
                    Ok(Some(e.clone()))
                } else {
                    Ok(None)
                }
            }
        }
    })
}

/// `instantiateRevS e subst`.
pub fn instantiate_rev_s(s: &mut SymM<'_>, e: &Expr, subst: &LArray<Expr>) -> Res<Expr> {
    instantiate_rev_range_s(s, e, 0, subst.len(), subst)
}

/// `instantiateRangeS' e beginIdx endIdx subst` (private): like `Expr.instantiateRange`.
pub fn instantiate_range_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    begin_idx: usize,
    end_idx: usize,
    subst: &LArray<Expr>,
) -> Result<Expr, B::Error> {
    if begin_idx > end_idx {
        return b.panic_default(
            "PANIC at _private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRangeS' Lean.Meta.Sym.InstantiateS:57:32: unreachable code has been reached",
        );
    }
    if end_idx > subst.len() {
        return b.panic_default(
            "PANIC at _private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRangeS' Lean.Meta.Sym.InstantiateS:58:34: unreachable code has been reached",
        );
    }
    let n = end_idx - begin_idx;
    replace_s_prime(b, e, |b, e, offset| match bvar_idx(e) {
        Some(idx) => {
            if idx >= offset {
                if idx < offset + n {
                    let v = &subst
                        .get(begin_idx + idx - offset)
                        .expect("in bounds")
                        .clone();
                    Ok(Some(lift_loose_bvars_s_prime(b, v, 0, offset)?))
                } else {
                    Ok(Some(mk_bvar_s(b, Nat::small(idx - n))?))
                }
            } else {
                Ok(Some(e.clone()))
            }
        }
        None if is_closed_atom(e) => Ok(Some(e.clone())),
        None => {
            if offset >= e.loose_bvar_range() as usize {
                Ok(Some(e.clone()))
            } else {
                Ok(None)
            }
        }
    })
}

/// `instantiateS' e subst` (private).
pub fn instantiate_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    subst: &LArray<Expr>,
) -> Result<Expr, B::Error> {
    instantiate_range_s_prime(b, e, 0, subst.len(), subst)
}

/// `instantiateS e subst`: like `Expr.instantiate`, on maximally shared terms.
pub fn instantiate_s(s: &mut SymM<'_>, e: &Expr, subst: &LArray<Expr>) -> Res<Expr> {
    lift_builder(s, |b| instantiate_s_prime(b, e, subst))
}

/// `betaRevS' f revArgs` (private): `f` applied to the reversed `revArgs`, beta-reduced.
pub fn beta_rev_s_prime<B: ShareCommon>(
    b: &mut B,
    f: &Expr,
    rev_args: &LArray<Expr>,
) -> Result<Expr, B::Error> {
    if rev_args.is_empty() {
        return Ok(f.clone());
    }
    let sz = rev_args.len();
    // `go e i`.
    let mut e = f;
    let mut i = 0;
    loop {
        match e.view() {
            ExprView::Lam { body, .. } => {
                if i + 1 < sz {
                    e = body;
                    i += 1;
                } else {
                    return instantiate_s_prime(b, body, rev_args);
                }
            }
            ExprView::Mdata { expr, .. } => e = expr,
            _ => {
                let n = sz - i;
                let g = instantiate_range_s_prime(b, e, n, sz, rev_args)?;
                return mk_app_rev_range_s(b, g, 0, n, rev_args);
            }
        }
    }
}

/// `instantiateRevBetaS'`'s traversal (private), with its cache.
struct RevBeta<'s> {
    subst: &'s LArray<Expr>,
    cache: ReplaceCache,
}

impl RevBeta<'_> {
    /// `visitBVar e bidx offset`.
    fn visit_bvar<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        bidx: usize,
        offset: usize,
    ) -> Result<Expr, B::Error> {
        let n = self.subst.len();
        if bidx >= offset {
            if bidx < offset + n {
                let v = &self
                    .subst
                    .get(n - (bidx - offset) - 1)
                    .expect("in bounds")
                    .clone();
                lift_loose_bvars_s_prime(b, v, 0, offset)
            } else {
                mk_bvar_s(b, Nat::small(bidx - n))
            }
        } else {
            Ok(e.clone())
        }
    }

    /// `visitChild e offset`.
    fn visit_child<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        offset: usize,
    ) -> Result<Expr, B::Error> {
        if offset >= e.loose_bvar_range() as usize {
            return Ok(e.clone());
        }
        if let Some(r) = self.cache.get(e, offset) {
            return Ok(r);
        }
        let r = match bvar_idx(e) {
            Some(bidx) => self.visit_bvar(b, e, bidx, offset)?,
            None if is_closed_atom(e) => e.clone(),
            None => self.visit(b, e, offset)?,
        };
        Ok(self.cache.save(e, offset, r))
    }

    /// `visitAppDefault e offset`.
    fn visit_app_default<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        offset: usize,
    ) -> Result<Expr, B::Error> {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                if let Some(r) = self.cache.get(e, offset) {
                    return Ok(r);
                }
                let f2 = self.visit_app_default(b, r#fn, offset)?;
                let a2 = self.visit_child(b, arg, offset)?;
                let r = update_app_s(b, e, f2, a2)?;
                Ok(self.cache.save(e, offset, r))
            }
            _ => self.visit_child(b, e, offset),
        }
    }

    /// `visitAppBeta e f argsRev offset modified`.
    fn visit_app_beta<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        f: &Expr,
        mut args_rev: Vec<Expr>,
        offset: usize,
        mut modified: bool,
    ) -> Result<Expr, B::Error> {
        let mut f = f;
        loop {
            match f.view() {
                ExprView::App { r#fn, arg } => {
                    let a2 = self.visit_child(b, arg, offset)?;
                    modified = modified || !is_same_expr(arg, &a2);
                    args_rev.push(a2);
                    f = r#fn;
                }
                ExprView::Bvar { de_bruijn_index } => {
                    let f2 = self.visit_bvar(b, f, small(de_bruijn_index), offset)?;
                    if modified || !is_same_expr(f, &f2) {
                        return beta_rev_s_prime(b, &f2, &LArray::from_vec(args_rev));
                    }
                    return Ok(e.clone());
                }
                _ => {
                    return crate::sym::alpha_share_builder::panic_expr(
                        "PANIC at _private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRevBetaS'.visitAppBeta Lean.Meta.Sym.InstantiateS:166:11: unreachable code has been reached",
                    );
                }
            }
        }
    }

    /// `visitApp e f arg offset`.
    fn visit_app<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        f: &Expr,
        arg: &Expr,
        offset: usize,
    ) -> Result<Expr, B::Error> {
        let arg2 = self.visit_child(b, arg, offset)?;
        if matches!(f.get_app_fn().view(), ExprView::Bvar { .. }) {
            let modified = !is_same_expr(arg, &arg2);
            self.visit_app_beta(b, e, f, vec![arg2], offset, modified)
        } else {
            let f2 = self.visit_app_default(b, f, offset)?;
            update_app_s(b, e, f2, arg2)
        }
    }

    /// `visit e offset`.
    fn visit<B: ShareCommon>(
        &mut self,
        b: &mut B,
        e: &Expr,
        offset: usize,
    ) -> Result<Expr, B::Error> {
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                self.visit_bvar(b, e, small(de_bruijn_index), offset)
            }
            ExprView::App { r#fn, arg } => self.visit_app(b, e, r#fn, arg, offset),
            ExprView::Mdata { expr, .. } => {
                let a = self.visit_child(b, expr, offset)?;
                update_mdata_s(b, e, a)
            }
            ExprView::Proj { r#struct, .. } => {
                let a = self.visit_child(b, r#struct, offset)?;
                update_proj_s(b, e, a)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit_child(b, binder_type, offset)?;
                let bd = self.visit_child(b, body, offset + 1)?;
                update_forall_s(b, e, d, bd)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit_child(b, binder_type, offset)?;
                let bd = self.visit_child(b, body, offset + 1)?;
                update_lambda_s(b, e, d, bd)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit_child(b, r#type, offset)?;
                let v = self.visit_child(b, value, offset)?;
                let bd = self.visit_child(b, body, offset + 1)?;
                update_let_s(b, e, t, v, bd)
            }
            _ => crate::sym::alpha_share_builder::panic_expr(
                "PANIC at _private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRevBetaS'.visit Lean.Meta.Sym.InstantiateS:177:59: unreachable code has been reached",
            ),
        }
    }
}

/// `instantiateRevBetaS' e subst` (private).
pub fn instantiate_rev_beta_s_prime<B: ShareCommon>(
    b: &mut B,
    e: &Expr,
    subst: &LArray<Expr>,
) -> Result<Expr, B::Error> {
    if subst.is_empty() || e.loose_bvar_range() == 0 {
        return Ok(e.clone());
    }
    let mut t = RevBeta {
        subst,
        cache: ReplaceCache::default(),
    };
    t.visit(b, e, 0)
}

/// `instantiateRevBetaS e subst`: `instantiateRevS`, beta-reducing the applications whose
/// function becomes a lambda.
pub fn instantiate_rev_beta_s(s: &mut SymM<'_>, e: &Expr, subst: &LArray<Expr>) -> Res<Expr> {
    if e.loose_bvar_range() == 0 || subst.is_empty() {
        return Ok(e.clone());
    }
    lift_builder(s, |b| instantiate_rev_beta_s_prime(b, e, subst))
}

/// `betaRevS f revArgs`: the beta-normal form of `f` applied to the reversed `revArgs`.
pub fn beta_rev_s(s: &mut SymM<'_>, f: &Expr, rev_args: &LArray<Expr>) -> Res<Expr> {
    lift_builder(s, |b| beta_rev_s_prime(b, f, rev_args))
}

/// `betaS f args`.
pub fn beta_s(s: &mut SymM<'_>, f: &Expr, args: &LArray<Expr>) -> Res<Expr> {
    let mut rev: Vec<Expr> = args.iter().cloned().collect();
    rev.reverse();
    beta_rev_s(s, f, &LArray::from_vec(rev))
}

// ----- C entries (the compiled signatures' argument forms)

/// `instantiateRevRangeS e beginIdx endIdx subst` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateRevRangeS", boxed)]
pub fn entry_instantiate_rev_range_s(
    s: &mut SymM<'_>,
    e: Expr,
    begin_idx: Nat,
    end_idx: &Nat,
    subst: LArray<Expr>,
) -> Res<Expr> {
    instantiate_rev_range_s(s, &e, small(&begin_idx), small(end_idx), &subst)
}

/// `instantiateRevS e subst` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateRevS", boxed)]
pub fn entry_instantiate_rev_s(s: &mut SymM<'_>, e: Expr, subst: LArray<Expr>) -> Res<Expr> {
    instantiate_rev_s(s, &e, &subst)
}

/// `instantiateS e subst` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateS", boxed)]
pub fn entry_instantiate_s(s: &mut SymM<'_>, e: Expr, subst: LArray<Expr>) -> Res<Expr> {
    instantiate_s(s, &e, &subst)
}

/// `instantiateRevBetaS e subst` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateRevBetaS", boxed)]
pub fn entry_instantiate_rev_beta_s(s: &mut SymM<'_>, e: Expr, subst: LArray<Expr>) -> Res<Expr> {
    instantiate_rev_beta_s(s, &e, &subst)
}

/// `betaRevS f revArgs` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.betaRevS", boxed)]
pub fn entry_beta_rev_s(s: &mut SymM<'_>, f: Expr, rev_args: LArray<Expr>) -> Res<Expr> {
    beta_rev_s(s, &f, &rev_args)
}

/// `betaS f args` (`SymM`).
#[lean_obj::lean_export("Lean.Meta.Sym.betaS", boxed)]
pub fn entry_beta_s(s: &mut SymM<'_>, f: Expr, args: LArray<Expr>) -> Res<Expr> {
    beta_s(s, &f, &args)
}

/// `instantiateRangeS' e beginIdx endIdx subst` (`AlphaShareBuilderM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRangeS'",
    boxed
)]
pub fn entry_instantiate_range_s_prime(
    e: Expr,
    begin_idx: &Nat,
    end_idx: &Nat,
    subst: &LArray<Expr>,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| {
        instantiate_range_s_prime(b, &e, small(begin_idx), small(end_idx), subst)
    })
}

/// `instantiateS' e subst` (`AlphaShareBuilderM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateS'",
    boxed
)]
pub fn entry_instantiate_s_prime(
    e: Expr,
    subst: &LArray<Expr>,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| instantiate_s_prime(b, &e, subst))
}

/// `betaRevS' f revArgs` (`AlphaShareBuilderM`).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.betaRevS'", boxed)]
pub fn entry_beta_rev_s_prime(
    f: Expr,
    rev_args: &LArray<Expr>,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| beta_rev_s_prime(b, &f, rev_args))
}

/// `instantiateRevBetaS' e subst` (`AlphaShareBuilderM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.InstantiateS.0.Lean.Meta.Sym.instantiateRevBetaS'",
    boxed
)]
pub fn entry_instantiate_rev_beta_s_prime(
    e: Expr,
    subst: &LArray<Expr>,
    debug: bool,
    _ctx: &ShareCtx,
    st: AlphaShareCommonState,
) -> EResult<Cache, AlphaShareCommonState, Expr> {
    Builder::run(debug, st, |b| instantiate_rev_beta_s_prime(b, &e, subst))
}
