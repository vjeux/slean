//! Port of Lean v4.37.0's `src/Lean/Meta/HaveTelescope.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API, its MetaM part: `getHaveTelescopeInfo`,
//! `HaveTelescopeInfo.computeFixedUsed` and `zetaUnused`. The telescope information never reaches
//! Lean code here, so it is plain Rust; `simpHaveTelescope` (over `MonadSimp`) is in slean-simp.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::local_context::LocalDecl;
use slean_leanobj::fx::FxHashSet;

crate::static_name! {
    N_EQ = "Eq";
    N_EQ_REFL = "Eq.refl";
    N_EQ_TRANS = "Eq.trans";
}

/// `HaveInfo`.
pub struct HaveInfo {
    pub type_back_deps: FxHashSet<usize>,
    pub value_back_deps: FxHashSet<usize>,
    pub decl: LocalDecl,
    pub level: Level,
}

/// `HaveTelescopeInfo`.
pub struct HaveTelescopeInfo {
    pub have_info: Vec<HaveInfo>,
    pub body_deps: FxHashSet<usize>,
    pub body_type_deps: FxHashSet<usize>,
    pub body: Expr,
    pub body_type: Expr,
    pub level: Level,
}

/// The loose bound variables of `e` (`collectLooseBVars`).
fn collect_loose_bvars(e: &Expr, out: &mut FxHashSet<usize>) {
    fn go(
        e: &Expr,
        offset: usize,
        out: &mut FxHashSet<usize>,
        seen: &mut FxHashSet<(usize, usize)>,
    ) {
        if lean_types::expr_data::ExprDataApi::loose_bvar_range(e) == 0 {
            return;
        }
        if !seen.insert((e.as_obj().addr(), offset)) {
            return;
        }
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                let i = de_bruijn_index.to_u64().unwrap_or(u64::MAX) as usize;
                if i >= offset {
                    out.insert(i - offset);
                }
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, offset, out, seen);
                go(arg, offset, out, seen);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                go(binder_type, offset, out, seen);
                go(body, offset + 1, out, seen);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, offset, out, seen);
                go(value, offset, out, seen);
                go(body, offset + 1, out, seen);
            }
            ExprView::Mdata { expr, .. } => go(expr, offset, out, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, offset, out, seen),
            _ => {}
        }
    }
    let mut seen = FxHashSet::default();
    go(e, 0, out, &mut seen);
}

/// `collectFVars`: the free variables of `e`, added to `out`.
pub fn collect_fvars(e: &Expr, out: &mut FxHashSet<FVarId>) {
    fn go(e: &Expr, out: &mut FxHashSet<FVarId>, seen: &mut FxHashSet<usize>) {
        if !e.has_fvar() || !seen.insert(e.as_obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                out.insert(fvar_id.clone());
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
    let mut seen = FxHashSet::default();
    go(e, out, &mut seen);
}

/// `getBackDeps a`: `numHaves - vidx - 1` for each loose bound variable (saturating, as `Nat`).
fn back_deps(a: &Expr, num_haves: usize) -> FxHashSet<usize> {
    let mut vs = FxHashSet::default();
    collect_loose_bvars(a, &mut vs);
    vs.into_iter()
        .map(|v| num_haves.saturating_sub(v).saturating_sub(1))
        .collect()
}

/// `getHaveTelescopeInfo e`.
pub fn get_have_telescope_info(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<HaveTelescopeInfo> {
    let mut lctx = m.lctx().clone();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut have_info = Vec::new();
    let mut e = e.clone();
    let mut num_haves = 0usize;
    loop {
        if let ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep: true,
        } = e.view()
        {
            let type_back_deps = back_deps(r#type, num_haves);
            let value_back_deps = back_deps(value, num_haves);
            let xs = LArray::from_vec(fvars.clone());
            let t = slean_leanobj::instantiate::instantiate_rev(r#type, &xs);
            let v = slean_leanobj::instantiate::instantiate_rev(value, &xs);
            let level = m.with_lctx(lctx.clone(), |m| crate::meta::infer_type::get_level(m, &t))?;
            let fvar_id = m.mk_fresh_fvar_id();
            let decl = LocalDecl::ldecl(
                Nat::small(0),
                fvar_id.clone(),
                decl_name.clone(),
                t,
                v,
                true,
                lean_types::lean::local_context::LocalDeclKind::Default,
            );
            have_info.push(HaveInfo {
                type_back_deps,
                value_back_deps,
                decl: decl.clone(),
                level,
            });
            lctx = crate::data::vocab::local_context::add_decl(lctx, decl);
            fvars.push(Expr::fvar(fvar_id));
            let b = body.clone();
            e = b;
            num_haves += 1;
            continue;
        }
        let body_deps = back_deps(&e, num_haves);
        return m.with_lctx(lctx, |m| {
            let xs = LArray::from_vec(fvars.clone());
            let body = slean_leanobj::instantiate::instantiate_rev(&e, &xs);
            let body_type = m.infer_type(body.clone())?;
            let level = crate::meta::infer_type::get_level(m, &body_type)?;
            let mut fvar_set = FxHashSet::default();
            collect_fvars(&body_type, &mut fvar_set);
            let mut body_type_deps = FxHashSet::default();
            for (idx, f) in fvars.iter().enumerate() {
                if fvar_set.contains(f.fvar_id()) {
                    body_type_deps.insert(idx);
                }
            }
            Ok(HaveTelescopeInfo {
                have_info,
                body_deps,
                body_type_deps,
                body,
                body_type,
                level,
            })
        });
    }
}

impl HaveTelescopeInfo {
    /// `info.computeFixedUsed keepUnused`.
    pub fn compute_fixed_used(&self, keep_unused: bool) -> (Vec<bool>, Vec<bool>) {
        let fixed = self.go(&self.body_type_deps);
        if keep_unused {
            (fixed, Vec::new())
        } else {
            let used = self.go(&self.body_deps);
            (fixed, used)
        }
    }

    fn go(&self, init: &FxHashSet<usize>) -> Vec<bool> {
        let n = self.have_info.len();
        let mut used = vec![false; n];
        let set = |used: &mut Vec<bool>, s: &FxHashSet<usize>| {
            for &i in s {
                if i < used.len() {
                    used[i] = true;
                }
            }
        };
        set(&mut used, init);
        for i in 0..n {
            let idx = n - i - 1;
            if used[idx] {
                let h = &self.have_info[idx];
                set(&mut used, &h.type_back_deps);
                set(&mut used, &h.value_back_deps);
            }
        }
        used
    }
}

/// `zetaUnused e`.
pub fn zeta_unused(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    // `letTelescope e fun xs body => …` (`lambdaTelescopeImp e false true true false none`).
    let mut lctx = m.lctx().clone();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut cur = e.clone();
    while let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = cur.view()
    {
        let t = crate::meta::imports::instantiate_rev_range_slice(r#type, 0, fvars.len(), &fvars);
        let v = crate::meta::imports::instantiate_rev_range_slice(value, 0, fvars.len(), &fvars);
        let fvar_id = m.mk_fresh_fvar_id();
        lctx = crate::data::vocab::local_context::mk_let_decl(
            lctx,
            fvar_id.clone(),
            decl_name.clone(),
            t,
            v,
            nondep,
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        );
        fvars.push(Expr::fvar(fvar_id));
        let b = body.clone();
        cur = b;
    }
    let body = crate::meta::imports::instantiate_rev_range_slice(&cur, 0, fvars.len(), &fvars);
    let e = e.clone();
    m.with_lctx(lctx, |m| {
        m.with_new_local_instances(&fvars, 0, |m| {
            let mut s = FxHashSet::default();
            collect_fvars(&body, &mut s);
            let mut ys: Vec<Expr> = Vec::new();
            let mut i = fvars.len();
            while i > 0 {
                i -= 1;
                let x = fvars[i].clone();
                let id = x.fvar_id().clone();
                if s.contains(&id) {
                    let decl = crate::meta::meta_basic::fvar_id_get_decl(m, &id)?;
                    use crate::meta::basic::LocalDeclExt as _;
                    collect_fvars(decl.type_(), &mut s);
                    let val = crate::data::vocab::local_context::value(&decl, true);
                    collect_fvars(&val, &mut s);
                    ys.push(x);
                }
            }
            if ys.len() == fvars.len() {
                return Ok(e);
            }
            ys.reverse();
            crate::meta::imports::mk_lambda_fvars(
                m,
                &LArray::from_vec(ys),
                body,
                false,
                true,
                false,
                false,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })
    })
}

/// The compiled entries.
pub mod exports {

    use super::*;

    /// `Lean.Meta.zetaUnused`.
    pub fn zeta_unused(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::zeta_unused(m, &e)
    }
}
