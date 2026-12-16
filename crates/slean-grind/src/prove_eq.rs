//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/ProveEq.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `proveEq?`/`proveHEq?`, equalities proved from the goal's congruence
//! closure without changing the goal, and `abstractGroundMismatches?`, which abstracts equal
//! ground subterms under binders so that congruence closure sees them.
//!
//! The private `AbstractM` (`ReaderT offset (StateT … (OptionT GoalM))`) is local state here.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::core::process_to_do;
use crate::handles::{Res, get_goal, meta, sym, trace};
use crate::meta_calls::get_level;
use crate::meta_calls::infer_type;
use lean_calls::init::meta::defs::append_index_after;
use crate::goal_types::already_internalized;
use lean_containers::HashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_sym::name;

name! {
    ABSTRACT_FN = "Lean.Grind.abstractFn",
    X = "_x",
    CLS = "grind.debug.proveEq",
}

/// `ensureInternalized e` (private): `e`, or its light preprocessing internalized.
fn ensure_internalized(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    if crate::goal_types::already_internalized(g, &e)? {
        return Ok(e);
    }
    let e = meta(g).instantiate_mvars(e);
    let e = crate::simp::preprocess_light(g, e)?;
    crate::internalize::internalize_impl(g, e.clone(), Nat::small(0), LOption::none())?;
    Ok(e)
}

/// `AbstractM.State`.
struct Abs {
    /// Keyed by `(offset, lhs, rhs)` from v4.37 (results carry loose bound variables whose indices
    /// depend on the enclosing binders): one map per offset. Before, by `(lhs, rhs)`: the one map.
    cache: Vec<HashMap<Prod<Expr, Expr>, Expr>>,
    var_types: Vec<Expr>,
    lhss: Vec<Expr>,
    rhss: Vec<Expr>,
}

/// `inBinder` (private): under at least one binder.
fn in_binder(offset: usize) -> bool {
    offset > 0
}

/// `abstractGroundMismatches?.go lhs rhs` at binder depth `offset`; `None` is `failure`.
fn go(g: &mut GoalM<'_>, s: &mut Abs, offset: usize, lhs: &Expr, rhs: &Expr) -> Res<Option<Expr>> {
    if lhs.ptr_eq(rhs) {
        return Ok(Some(lhs.clone()));
    }
    let depth = slean_version::if_else_ge_4_37!({ offset } else { 0 });
    let key = Prod::new(lhs.clone(), rhs.clone());
    if let Some(e) = s.cache.get(depth).and_then(|c| c.get(&key)) {
        return Ok(Some(e.clone()));
    }
    let Some(r) = go_core(g, s, offset, lhs, rhs)? else {
        return Ok(None);
    };
    if s.cache.len() <= depth {
        s.cache.resize_with(depth + 1, HashMap::empty);
    }
    s.cache[depth] = std::mem::replace(&mut s.cache[depth], HashMap::empty()).insert(key, r.clone());
    Ok(Some(r))
}

/// `abstractGroundMismatches?.goCore lhs rhs`.
fn go_core(
    g: &mut GoalM<'_>,
    s: &mut Abs,
    offset: usize,
    lhs: &Expr,
    rhs: &Expr,
) -> Res<Option<Expr>> {
    if in_binder(offset) && lhs.loose_bvar_range() == 0 && rhs.loose_bvar_range() == 0 {
        let l = ensure_internalized(g, lhs.clone())?;
        let r = ensure_internalized(g, rhs.clone())?;
        process_to_do(g)?;
        if crate::goal_types::is_eqv(g, &l, &r)?
            && crate::goal_types::has_same_type(meta(g), l.clone(), r.clone())?
        {
            let var_type = infer_type(meta(g), l.clone())?;
            let var_idx = s.var_types.len() + offset;
            s.var_types.push(var_type);
            s.lhss.push(l);
            s.rhss.push(r);
            return Ok(Some(Expr::bvar(Nat::small(var_idx))));
        }
    }
    Ok(match (lhs.view(), rhs.view()) {
        (ExprView::Mdata { data_0, expr: b1 }, ExprView::Mdata { expr: b2, .. }) => {
            let Some(b) = go(g, s, offset, b1, b2)? else {
                return Ok(None);
            };
            Some(Expr::mdata(data_0.clone(), b))
        }
        (ExprView::Mdata { .. }, _) => None,
        (
            ExprView::Proj {
                type_name: n1,
                idx: i1,
                r#struct: b1,
            },
            ExprView::Proj {
                type_name: n2,
                idx: i2,
                r#struct: b2,
            },
        ) => {
            if !(n1 == n2 && i1 == i2) {
                return Ok(None);
            }
            let Some(b) = go(g, s, offset, b1, b2)? else {
                return Ok(None);
            };
            Some(Expr::proj(n1.clone(), i1.clone(), b))
        }
        (ExprView::App { r#fn: f1, arg: a1 }, ExprView::App { r#fn: f2, arg: a2 }) => {
            let Some(f) = go(g, s, offset, f1, f2)? else {
                return Ok(None);
            };
            let Some(a) = go(g, s, offset, a1, a2)? else {
                return Ok(None);
            };
            Some(Expr::app(f, a))
        }
        (
            ExprView::ForallE {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                binder_info: i1,
            },
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => {
            let Some(d) = go(g, s, offset, d1, d2)? else {
                return Ok(None);
            };
            let Some(b) = go(g, s, offset + 1, b1, b2)? else {
                return Ok(None);
            };
            Some(Expr::forall_e(n1.clone(), d, b, i1))
        }
        (
            ExprView::Lam {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                binder_info: i1,
            },
            ExprView::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => {
            let Some(d) = go(g, s, offset, d1, d2)? else {
                return Ok(None);
            };
            let Some(b) = go(g, s, offset + 1, b1, b2)? else {
                return Ok(None);
            };
            Some(Expr::lam(n1.clone(), d, b, i1))
        }
        (
            ExprView::LetE {
                decl_name: n1,
                r#type: t1,
                value: v1,
                body: b1,
                nondep: nd1,
            },
            ExprView::LetE {
                r#type: t2,
                value: v2,
                body: b2,
                ..
            },
        ) => {
            let Some(t) = go(g, s, offset, t1, t2)? else {
                return Ok(None);
            };
            let Some(v) = go(g, s, offset, v1, v2)? else {
                return Ok(None);
            };
            let Some(b) = go(g, s, offset + 1, b1, b2)? else {
                return Ok(None);
            };
            Some(Expr::let_e(n1.clone(), t, v, b, nd1))
        }
        _ => None,
    })
}

/// `mkLambdaWithBodyAndVarType varTypes b` (private): `fun x_n … x_0 => b`, `#i` referring to
/// `x_i`. Before v4.37 Lean never increments its counter, so every binder is named `_x_0`.
fn mk_lambda_with_body_and_var_type(var_types: &[Expr], b: Expr) -> Expr {
    var_types.iter().enumerate().fold(b, |f, (i, t)| {
        let i = slean_version::if_else_ge_4_37!({ i } else {{
            let _ = i;
            0
        }});
        let name = append_index_after(X.get().clone(), Nat::from_u64(i as u64));
        Expr::lam(name, t.clone(), f, BinderInfo::Default)
    })
}

/// `abstractGroundMismatches? lhs rhs` (private).
fn abstract_ground_mismatches_q(
    g: &mut GoalM<'_>,
    lhs: Expr,
    rhs: Expr,
) -> Res<Option<(Expr, Expr)>> {
    let lhs = slean_sym::sym_m::share_common(sym(g), lhs)?;
    let rhs = slean_sym::sym_m::share_common(sym(g), rhs)?;
    let mut s = Abs {
        cache: Vec::new(),
        var_types: Vec::new(),
        lhss: Vec::new(),
        rhss: Vec::new(),
    };
    let Some(f) = go(g, &mut s, 0, &lhs, &rhs)? else {
        return Ok(None);
    };
    if s.lhss.is_empty() {
        return Ok(None);
    }
    let f = mk_lambda_with_body_and_var_type(&s.var_types, f);
    let f_type = infer_type(meta(g), f.clone())?;
    let u = get_level(meta(g), f_type.clone())?;
    let f = Expr::app(
        Expr::app(
            Expr::r#const(ABSTRACT_FN.get().clone(), List::from_vec(vec![u])),
            f_type,
        ),
        f,
    );
    // From v4.37 `s.lhss[0]` is bound by the innermost binder of `f`, so it is the last argument.
    let (mut lhss, mut rhss) = (s.lhss, s.rhss);
    slean_version::if_ge_4_37! {
        lhss.reverse();
        rhss.reverse();
    }
    let l = lhss.into_iter().fold(f.clone(), Expr::app);
    let r = rhss.into_iter().fold(f, Expr::app);
    Ok(Some((l, r)))
}

/// `withoutModifyingState x`: `x` with an empty `toProcess`, the goal restored afterwards
/// (`try … finally`).
fn without_modifying_state<R>(
    g: &mut GoalM<'_>,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<R> {
    let saved = get_goal(g);
    crate::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| {
            slean_version::if_else_ge_4_36!({
                gs.with_to_process(LArray::from_vec(Vec::new()))
            } else {
                gs.with_new_facts(LArray::from_vec(Vec::new()))
            })
        })
    });
    let r = x(g);
    g.state().update(move |_| saved);
    r
}

/// `proveEq?.tryAbstract lhs₀ rhs₀`.
fn try_abstract(g: &mut GoalM<'_>, lhs0: Expr, rhs0: Expr) -> Res<Option<Expr>> {
    let Some((lhs, rhs)) = abstract_ground_mismatches_q(g, lhs0, rhs0)? else {
        return Ok(None);
    };
    let (l2, r2) = (lhs.clone(), rhs.clone());
    trace(g, CLS.get(), |_| {
        Ok(m!("abstract: (", l2.clone(), ") = (", r2.clone(), ")"))
    })?;
    let lhs = ensure_internalized(g, lhs)?;
    let rhs = ensure_internalized(g, rhs)?;
    process_to_do(g)?;
    if crate::goal_types::is_eqv(g, &lhs, &rhs)? {
        return Ok(Some(crate::proof::mk_eq_proof(g, lhs, rhs)?));
    }
    Ok(None)
}

/// `proveEq? lhs rhs abstract`: a proof of `lhs = rhs` from congruence closure and propagation,
/// leaving the goal unchanged.
pub fn prove_eq_q(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, abstract_: bool) -> Res<LOption<Expr>> {
    slean_version::if_4_35! { if true { return held_4_35_prove_eq_q(g, lhs, rhs, abstract_); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    let (l2, r2) = (lhs.clone(), rhs.clone());
    trace(g, CLS.get(), |_| {
        Ok(m!("(", l2.clone(), ") = (", r2.clone(), ")"))
    })?;
    if !crate::goal_types::has_same_type(meta(g), lhs.clone(), rhs.clone())? {
        return Ok(LOption::none());
    }
    let r = if crate::goal_types::already_internalized(g, &lhs)? && already_internalized(g, &rhs)? {
        if crate::goal_types::is_eqv(g, &lhs, &rhs)? {
            Some(crate::proof::mk_eq_proof(g, lhs, rhs)?)
        } else if abstract_ {
            without_modifying_state(g, |g| try_abstract(g, lhs, rhs))?
        } else {
            None
        }
    } else {
        without_modifying_state(g, |g| {
            let lhs = ensure_internalized(g, lhs)?;
            let rhs = ensure_internalized(g, rhs)?;
            process_to_do(g)?;
            if crate::goal_types::is_eqv(g, &lhs, &rhs)? {
                Ok(Some(crate::proof::mk_eq_proof(g, lhs, rhs)?))
            } else if abstract_ {
                try_abstract(g, lhs, rhs)
            } else {
                Ok(None)
            }
        })?
    };
    Ok(LOption::from_option(r))
}

/// `proveHEq? lhs rhs`: as `proveEq?`, for `lhs ≍ rhs`.
pub fn prove_heq_q(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<LOption<Expr>> {
    slean_version::if_4_35! { if true { return held_4_35_prove_heq_q(g, lhs, rhs); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    if crate::goal_types::already_internalized(g, &lhs)? && already_internalized(g, &rhs)? {
        if crate::goal_types::is_eqv(g, &lhs, &rhs)? {
            return Ok(LOption::some(crate::proof::mk_heq_proof(g, lhs, rhs)?));
        }
        return Ok(LOption::none());
    }
    without_modifying_state(g, |g| {
        let lhs = ensure_internalized(g, lhs)?;
        let rhs = ensure_internalized(g, rhs)?;
        process_to_do(g)?;
        if !crate::goal_types::is_eqv(g, &lhs, &rhs)? {
            return Ok(LOption::none());
        }
        Ok(LOption::some(crate::proof::mk_heq_proof(g, lhs, rhs)?))
    })
}

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.proveEq?` on v4.35: its compiled original.
        fn held_4_35_prove_eq_q(g: & mut GoalM < '_ >, lhs: Expr, rhs: Expr, abstract_: bool) -> Res < LOption < Expr > > = "l_Lean_Meta_Grind_proveEq_x3f"(lhs, rhs, abstract_, g..10);
        /// `Lean.Meta.Grind.proveHEq?` on v4.35: its compiled original.
        fn held_4_35_prove_heq_q(g: & mut GoalM < '_ >, lhs: Expr, rhs: Expr) -> Res < LOption < Expr > > = "l_Lean_Meta_Grind_proveHEq_x3f"(lhs, rhs, g..10);
    }
}
// ---- end of port-drift --route v4.35 ----
