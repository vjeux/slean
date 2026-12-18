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

    use lean_types::lean::meta::have_telescope::{
        HaveInfo as LeanHaveInfo, HaveTelescopeInfo as LeanInfo, SimpHaveResult,
    };
    use lean_types::lean_std::data::hash_set::basic::HashSet as LeanHashSet;

    lean_obj::import! {
        /// `Lean.Expr.collectLooseBVars e offset` (Lean.Util.CollectLooseBVars, compiled).
        fn collect_loose_bvars_lean(e: Expr, offset: Nat) -> LeanHashSet<Nat> =
            "l_Lean_Expr_collectLooseBVars";
        pap fn dec_eq_nat() -> lean_obj::closure::Closure = "l_instDecidableEqNat___boxed" / 2;
    }

    /// `BEq Nat` (from `instDecidableEqNat`) and `Hashable Nat`, for Lean's `Std.HashSet Nat`.
    fn nat_instances() -> (
        lean_types::init::prelude::BEq<Nat>,
        lean_types::init::prelude::Hashable<Nat>,
    ) {
        (
            ::lean_obj::retype(
                slean_init::core_data::init::prelude::inst_beq_of_decidable_eq(
                    lean_obj::Value::into_obj(dec_eq_nat()),
                ),
            ),
            slean_init::lean_globals::init::data::hashable::INST_HASHABLE_NAT
                .get()
                .clone(),
        )
    }

    fn nat_set_empty() -> LeanHashSet<Nat> {
        let (beq, h) = nat_instances();
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
                ::lean_obj::retype_ref(&beq),
                ::lean_obj::retype_ref(&h),
                &Nat::small(8),
            ),
        )
    }

    fn nat_set_insert(s: LeanHashSet<Nat>, n: usize) -> LeanHashSet<Nat> {
        let (beq, h) = nat_instances();
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_set::basic::hash_set_insert(
                ::lean_obj::retype(beq),
                ::lean_obj::retype(h),
                ::lean_obj::retype(s),
                ::lean_obj::retype(Nat::small(n)),
            ),
        )
    }

    /// `getBackDeps a`: `a.collectLooseBVars.fold (init := {}) fun deps vidx => deps.insert
    /// (numHaves - vidx - 1)`, in the order Lean's own set yields them.
    fn back_deps_lean(a: &Expr, num_haves: usize) -> LeanHashSet<Nat> {
        let (beq, h) = nat_instances();
        let bvars = collect_loose_bvars_lean(a.clone(), Nat::small(0));
        let f = lean_obj::closure::Closure::from_fn_with(
            vec![lean_obj::Obj::boxed(num_haves)],
            2,
            |caps, args| {
                let mut args = args.into_iter();
                let deps = LeanHashSet::<Nat>::from_obj(args.next().expect("the set"));
                let vidx = Nat::from_obj(args.next().expect("the index"));
                let n = caps[0].unbox().unwrap_or(0);
                let v = vidx.to_small().unwrap_or(usize::MAX);
                nat_set_insert(deps, n.saturating_sub(v).saturating_sub(1)).into_obj()
            },
        );
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_set::basic::hash_set_fold(
                ::lean_obj::retype_ref(&beq),
                ::lean_obj::retype_ref(&h),
                f.into_obj(),
                ::lean_obj::retype(nat_set_empty()),
                ::lean_obj::retype(bvars),
            ),
        )
    }

    /// `getHaveTelescopeInfo e` as Lean's structure (its sets built in Lean's insertion order).
    #[lean_obj::lean_export("Lean.Meta.getHaveTelescopeInfo", boxed)]
    pub fn get_have_telescope_info_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LeanInfo> {
        let mut lctx = m.lctx().clone();
        let mut fvars: Vec<Expr> = Vec::new();
        let mut have_info: Vec<LeanHaveInfo> = Vec::new();
        let mut e = e;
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
                let type_back_deps = back_deps_lean(r#type, num_haves);
                let value_back_deps = back_deps_lean(value, num_haves);
                let xs = LArray::from_vec(fvars.clone());
                let t = slean_leanobj::instantiate::instantiate_rev(r#type, &xs);
                let v = slean_leanobj::instantiate::instantiate_rev(value, &xs);
                let level =
                    m.with_lctx(lctx.clone(), |m| crate::meta::infer_type::get_level(m, &t))?;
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
                have_info.push(LeanHaveInfo::mk(
                    type_back_deps,
                    value_back_deps,
                    decl.clone(),
                    level,
                ));
                lctx = crate::data::vocab::local_context::add_decl(lctx, decl);
                fvars.push(Expr::fvar(fvar_id));
                let b = body.clone();
                e = b;
                num_haves += 1;
                continue;
            }
            let body_deps = back_deps_lean(&e, num_haves);
            return m.with_lctx(lctx, |m| {
                let xs = LArray::from_vec(fvars.clone());
                let body = slean_leanobj::instantiate::instantiate_rev(&e, &xs);
                let body_type = m.infer_type(body.clone())?;
                let level = crate::meta::infer_type::get_level(m, &body_type)?;
                let mut fvar_set = FxHashSet::default();
                super::collect_fvars(&body_type, &mut fvar_set);
                let mut body_type_deps = nat_set_empty();
                for (idx, f) in fvars.iter().enumerate() {
                    if fvar_set.contains(f.fvar_id()) {
                        body_type_deps = nat_set_insert(body_type_deps, idx);
                    }
                }
                Ok(LeanInfo::mk(
                    LArray::from_vec(have_info),
                    body_deps,
                    body_type_deps,
                    body,
                    body_type,
                    level,
                ))
            });
        }
    }

    /// The members of a Lean `Std.HashSet Nat`, in no particular order.
    fn nat_set_members(s: &LeanHashSet<Nat>) -> Vec<usize> {
        let (beq, h) = nat_instances();
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_to_list(
            ::lean_obj::retype_ref(&beq),
            ::lean_obj::retype_ref(&h),
            ::lean_obj::retype(s.clone()),
        )
        .iter()
        .map(|n| Nat::cast_ref(n).to_small().unwrap_or(usize::MAX))
        .collect()
    }

    /// `info.computeFixedUsed keepUnused` on Lean's structure (setting array entries from the
    /// sets does not depend on their order).
    #[lean_obj::lean_export("Lean.Meta.HaveTelescopeInfo.computeFixedUsed", boxed)]
    pub fn compute_fixed_used_e(
        _m: &mut MetaM<'_>,
        info: &LeanInfo,
        keep_unused: bool,
    ) -> MetaResult<
        lean_types::Prod<LArray<lean_types::Boxed<bool>>, LArray<lean_types::Boxed<bool>>>,
    > {
        let n = info.have_info().len();
        let infos: Vec<(Vec<usize>, Vec<usize>)> = info
            .have_info()
            .iter()
            .map(|h| {
                (
                    nat_set_members(h.type_back_deps()),
                    nat_set_members(h.value_back_deps()),
                )
            })
            .collect();
        let go = |init: &LeanHashSet<Nat>| -> LArray<lean_types::Boxed<bool>> {
            let mut used = vec![false; n];
            let set = |used: &mut Vec<bool>, s: &[usize]| {
                for &i in s {
                    // `arr.set! idx true` (out of range: Lean's set! panics; no have index is).
                    if i < used.len() {
                        used[i] = true;
                    }
                }
            };
            set(&mut used, &nat_set_members(init));
            for i in 0..n {
                let idx = n - i - 1;
                if used[idx] {
                    set(&mut used, &infos[idx].0);
                    set(&mut used, &infos[idx].1);
                }
            }
            LArray::from_vec(used.into_iter().map(lean_types::Boxed::new).collect())
        };
        let fixed = go(info.body_type_deps());
        if keep_unused {
            Ok(lean_types::Prod::new(fixed, LArray::new()))
        } else {
            let used = go(info.body_deps());
            Ok(lean_types::Prod::new(fixed, used))
        }
    }

    /// `SimpHaveResult.toResult u source result keepUnused` (private): a modified telescope's
    /// proof wrapped in the two `Eq` type hints, then (unless `keepUnused`) its unused `have`s
    /// zeta-reduced with `Eq.trans` to an `Eq.refl`; an unmodified one is `.rfl` unless zeta
    /// reduction removes something.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.HaveTelescope.0.Lean.Meta.SimpHaveResult.toResult",
        boxed
    )]
    pub fn simp_have_result_to_result(
        m: &mut MetaM<'_>,
        u: Level,
        source: Expr,
        result: SimpHaveResult,
        keep_unused: bool,
    ) -> MetaResult<lean_types::lean::meta::monad_simp::Result> {
        use lean_types::lean::meta::monad_simp::{Result as SResult, ResultApi as _};
        let eq = |a: Expr, b: Expr, c: Expr| {
            crate::data::vocab::expr::mk_app3(
                Expr::r#const(
                    N_EQ.get().clone(),
                    lean_types::List::from_vec(vec![u.clone()]),
                ),
                a,
                b,
                c,
            )
        };
        let expr_type = result.expr_type().clone();
        if result.modified() {
            let inner = crate::meta::app_builder::mk_expected_prop_hint(
                result.proof().clone(),
                eq(
                    expr_type.clone(),
                    result.expr_init().clone(),
                    result.expr().clone(),
                ),
            );
            let proof = crate::meta::app_builder::mk_expected_prop_hint(
                inner,
                eq(
                    expr_type.clone(),
                    source.clone(),
                    result.expr_result().clone(),
                ),
            );
            let expr_result = result.expr_result().clone();
            if keep_unused {
                return Ok(SResult::step(expr_result, proof));
            }
            let expr_result2 = super::zeta_unused(m, &expr_result)?;
            if expr_result2 == expr_result {
                return Ok(SResult::step(expr_result, proof));
            }
            let us = lean_types::List::from_vec(vec![u.clone()]);
            let refl = crate::data::vocab::expr::mk_app2(
                Expr::r#const(N_EQ_REFL.get().clone(), us.clone()),
                expr_type.clone(),
                expr_result2.clone(),
            );
            let proof = [
                expr_type,
                source,
                expr_result,
                expr_result2.clone(),
                proof,
                refl,
            ]
            .into_iter()
            .fold(Expr::r#const(N_EQ_TRANS.get().clone(), us), Expr::app);
            return Ok(SResult::step(expr_result2, proof));
        }
        if keep_unused {
            return Ok(SResult::rfl());
        }
        let expr_result = super::zeta_unused(m, &source)?;
        if expr_result == source {
            return Ok(SResult::rfl());
        }
        let proof = crate::data::vocab::expr::mk_app2(
            Expr::r#const(N_EQ_REFL.get().clone(), lean_types::List::from_vec(vec![u])),
            expr_type,
            expr_result.clone(),
        );
        Ok(SResult::step(expr_result, proof))
    }
    use super::*;

    /// `Lean.Meta.zetaUnused`.
    #[lean_obj::lean_export("Lean.Meta.zetaUnused", boxed)]
    pub fn zeta_unused(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::zeta_unused(m, &e)
    }
}
