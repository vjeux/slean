//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Subst.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): memoized lifting, substitution, beta-reduction,
//! and `mdata` stripping on shared `Expr` DAGs.

#![forbid(unsafe_code)]

use crate::data::vocab::expr as ev;
use crate::data::vocab::expr2 as ev2;
use crate::data::vocab::expr3 as ev3;
use lean_obj::{LArray, Nat, Value as _};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use std::collections::HashMap;

#[derive(Default)]
pub struct LiftCache {
    map: HashMap<(usize, usize, usize), Expr>,
    keep: Vec<Expr>,
}

pub fn loose_bvar_range(e: &Expr) -> usize {
    ev::loose_bvar_range(e).to_u64().unwrap_or(0) as usize
}

pub fn update_app_bang(e: Expr, f: Expr, a: Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn: fn_, arg }
            if fn_.as_obj().addr() == f.as_obj().addr()
                && arg.as_obj().addr() == a.as_obj().addr() =>
        {
            e
        }
        _ => Expr::app(f, a),
    }
}

pub fn update_mdata_bang(e: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { data_0: data, expr } => {
            if expr.as_obj().addr() == b.as_obj().addr() {
                e
            } else {
                Expr::mdata(data.clone(), b)
            }
        }
        _ => b,
    }
}

pub fn update_proj_bang(e: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if r#struct.as_obj().addr() == b.as_obj().addr() {
                e
            } else {
                Expr::proj(type_name.clone(), idx.clone(), b)
            }
        }
        _ => b,
    }
}

/// `e.lowerLooseBVars s d`.
pub fn lower_loose_bvars(e: &Expr, s: usize, d: usize) -> Expr {
    if d == 0 || loose_bvar_range(e) <= s {
        return e.clone();
    }
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let idx = de_bruijn_index.to_u64().unwrap_or(0) as usize;
            if idx >= s {
                Expr::bvar(Nat::from_u64(idx.saturating_sub(d) as u64))
            } else {
                e.clone()
            }
        }
        ExprView::App { r#fn: fn_, arg } => {
            let f = lower_loose_bvars(fn_, s, d);
            let a = lower_loose_bvars(arg, s, d);
            update_app_bang(e.clone(), f, a)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let t = lower_loose_bvars(binder_type, s, d);
            let b = lower_loose_bvars(body, s + 1, d);
            ev3::update_lambda_e_bang(e.clone(), t, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let t = lower_loose_bvars(binder_type, s, d);
            let b = lower_loose_bvars(body, s + 1, d);
            ev3::update_forall_e_bang(e.clone(), t, b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let t = lower_loose_bvars(r#type, s, d);
            let v = lower_loose_bvars(value, s, d);
            let b = lower_loose_bvars(body, s + 1, d);
            ev3::update_let_e_bang(e.clone(), t, v, b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = lower_loose_bvars(expr, s, d);
            update_mdata_bang(e.clone(), b)
        }
        ExprView::Proj { r#struct, .. } => {
            let b = lower_loose_bvars(r#struct, s, d);
            update_proj_bang(e.clone(), b)
        }
        _ => e.clone(),
    }
}

/// `e.instantiate subst`: `#i` becomes `subst[i]` for `i < subst.len()` (lifted under binders),
/// and `#(i - subst.len())` otherwise.
pub fn instantiate_slice(cache: &mut LiftCache, e: &Expr, subst: &[Expr]) -> Expr {
    let rev: Vec<Expr> = subst.iter().rev().cloned().collect();
    instantiate_rev_memo(cache, e, &rev, false)
}

/// `e.liftLooseBVars s d`, memoized in `cache`.
pub fn lift_memo(cache: &mut LiftCache, e: &Expr, d: usize, s: usize) -> Expr {
    if d == 0 || loose_bvar_range(e) <= s {
        return e.clone();
    }
    let key = (e.as_obj().addr(), s, d);
    if let Some(r) = cache.map.get(&key) {
        return r.clone();
    }
    let r = match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let idx = de_bruijn_index.to_u64().unwrap_or(0) as usize;
            Expr::bvar(Nat::from_u64((idx + d) as u64))
        }
        ExprView::App { r#fn: fn_, arg } => {
            let f = lift_memo(cache, fn_, d, s);
            let a = lift_memo(cache, arg, d, s);
            update_app_bang(e.clone(), f, a)
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let t = lift_memo(cache, binder_type, d, s);
            let b = lift_memo(cache, body, d, s + 1);
            ev3::update_lambda_e_bang(e.clone(), t, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let t = lift_memo(cache, binder_type, d, s);
            let b = lift_memo(cache, body, d, s + 1);
            ev3::update_forall_e_bang(e.clone(), t, b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let t = lift_memo(cache, r#type, d, s);
            let v = lift_memo(cache, value, d, s);
            let b = lift_memo(cache, body, d, s + 1);
            ev3::update_let_e_bang(e.clone(), t, v, b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = lift_memo(cache, expr, d, s);
            update_mdata_bang(e.clone(), b)
        }
        ExprView::Proj { r#struct, .. } => {
            let b = lift_memo(cache, r#struct, d, s);
            update_proj_bang(e.clone(), b)
        }
        _ => e.clone(),
    };
    cache.keep.push(e.clone());
    cache.map.insert(key, r.clone());
    r
}

/// Like `b.instantiateRev subst`, memoized per `(ptr, offset)`.
pub fn instantiate_rev_memo(
    cache: &mut LiftCache,
    b: &Expr,
    subst: &[Expr],
    beta_head: bool,
) -> Expr {
    if subst.is_empty() {
        return b.clone();
    }
    let mut memo: HashMap<(usize, usize), Expr> = HashMap::new();
    inst_go(cache, &mut memo, b, subst, beta_head, 0)
}

fn inst_go(
    cache: &mut LiftCache,
    memo: &mut HashMap<(usize, usize), Expr>,
    e: &Expr,
    subst: &[Expr],
    beta_head: bool,
    off: usize,
) -> Expr {
    if loose_bvar_range(e) <= off {
        return e.clone();
    }
    let key = (e.as_obj().addr(), off);
    if let Some(r) = memo.get(&key) {
        return r.clone();
    }
    let n = subst.len();
    let r = match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let i = de_bruijn_index.to_u64().unwrap_or(0) as usize;
            if i - off < n {
                lift_memo(cache, &subst[n - 1 - (i - off)], off, 0)
            } else {
                Expr::bvar(Nat::from_u64((i - n) as u64))
            }
        }
        ExprView::App { r#fn: fn_, arg } => {
            let mut beta_res = None;
            if beta_head {
                let head = ev::get_app_fn(e);
                if let ExprView::Bvar { de_bruijn_index } = head.view() {
                    let i = de_bruijn_index.to_u64().unwrap_or(0) as usize;
                    if i >= off && i - off < n {
                        let h = inst_go(cache, memo, &head, subst, beta_head, off);
                        if matches!(h.view(), ExprView::Lam { .. }) {
                            let args = ev::get_app_args(e.clone());
                            let inst_args: Vec<Expr> = args
                                .iter()
                                .map(|a| inst_go(cache, memo, a, subst, beta_head, off))
                                .collect();
                            beta_res = Some(beta_memo(cache, &h, &inst_args));
                        }
                    }
                }
            }
            if let Some(r) = beta_res {
                r
            } else {
                let f = inst_go(cache, memo, fn_, subst, beta_head, off);
                let a = inst_go(cache, memo, arg, subst, beta_head, off);
                update_app_bang(e.clone(), f, a)
            }
        }
        ExprView::Lam {
            binder_type, body, ..
        } => {
            let t = inst_go(cache, memo, binder_type, subst, beta_head, off);
            let b = inst_go(cache, memo, body, subst, beta_head, off + 1);
            ev3::update_lambda_e_bang(e.clone(), t, b)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let t = inst_go(cache, memo, binder_type, subst, beta_head, off);
            let b = inst_go(cache, memo, body, subst, beta_head, off + 1);
            ev3::update_forall_e_bang(e.clone(), t, b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let t = inst_go(cache, memo, r#type, subst, beta_head, off);
            let v = inst_go(cache, memo, value, subst, beta_head, off);
            let b = inst_go(cache, memo, body, subst, beta_head, off + 1);
            ev3::update_let_e_bang(e.clone(), t, v, b)
        }
        ExprView::Mdata { expr, .. } => {
            let b = inst_go(cache, memo, expr, subst, beta_head, off);
            update_mdata_bang(e.clone(), b)
        }
        ExprView::Proj { r#struct, .. } => {
            let b = inst_go(cache, memo, r#struct, subst, beta_head, off);
            update_proj_bang(e.clone(), b)
        }
        _ => e.clone(),
    };
    cache.keep.push(e.clone());
    memo.insert(key, r.clone());
    r
}

/// Like `f.beta args`, with `instantiate_rev_memo`.
pub fn beta_memo(cache: &mut LiftCache, f: &Expr, args: &[Expr]) -> Expr {
    if args.iter().all(|a| !ev::has_loose_bvars(a)) {
        return ev2::beta(f.clone(), LArray::from_vec(args.to_vec()));
    }
    let mut b = f.clone();
    let mut k = 0usize;
    while k < args.len() {
        match b.view() {
            ExprView::Lam { body, .. } => {
                b = body.clone();
                k += 1;
            }
            ExprView::Mdata { expr, .. } => {
                b = expr.clone();
            }
            _ => break,
        }
    }
    if k == 0 {
        return ev::mk_app_n(f.clone(), &LArray::from_vec(args.to_vec()));
    }
    let r = instantiate_rev_memo(cache, &b, &args[..k], false);
    ev::mk_app_n(r, &LArray::from_vec(args[k..].to_vec()))
}

/// Strip all `mdata` nodes, visiting each shared subterm once.
pub fn strip_mdata(e: &Expr) -> Expr {
    fn go(e: &Expr, memo: &mut HashMap<usize, Expr>, keep: &mut Vec<Expr>) -> Expr {
        let addr = e.as_obj().addr();
        if let Some(r) = memo.get(&addr) {
            return r.clone();
        }
        let r = match e.view() {
            ExprView::Mdata { expr, .. } => go(expr, memo, keep),
            ExprView::App { r#fn: fn_, arg } => {
                let f = go(fn_, memo, keep);
                let a = go(arg, memo, keep);
                update_app_bang(e.clone(), f, a)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let t = go(binder_type, memo, keep);
                let b = go(body, memo, keep);
                ev3::update_lambda_e_bang(e.clone(), t, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let t = go(binder_type, memo, keep);
                let b = go(body, memo, keep);
                ev3::update_forall_e_bang(e.clone(), t, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = go(r#type, memo, keep);
                let v = go(value, memo, keep);
                let b = go(body, memo, keep);
                ev3::update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = go(r#struct, memo, keep);
                update_proj_bang(e.clone(), b)
            }
            _ => e.clone(),
        };
        keep.push(e.clone());
        memo.insert(addr, r.clone());
        r
    }
    let mut memo = HashMap::new();
    let mut keep = Vec::new();
    go(e, &mut memo, &mut keep)
}
