//! `Lean.Meta.Tactic.Congr` (`Lean/Meta/Tactic/Congr.lean`): congruence on `f as = f bs`,
//! `(p → q) = (p' → q')` and `f as ≍ f bs` goals (`MVarId.congrPre`, `congr?`, `hcongr?`,
//! `congrImplies?`, `congrCore`, `congrN`).

use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::apply::{apply, default_config};
use crate::tactic::meta::tactic::assert::assert;
use crate::tactic::meta::tactic::assumption::assumption_core;
use crate::tactic::meta::tactic::clear::try_clear;
use crate::tactic::meta::tactic::intro::intro1p;
use crate::tactic::meta::tactic::refl::{eq_of_heq, heq_of_eq, hrefl, refl};
use crate::tactic::meta::tactic::util::{check_not_assigned, get_type_prime, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::{LeanStatic, Nat};
use lean_types::List;
use lean_types::init::meta::defs::ApplyConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::congr_theorems::{CongrTheorem, CongrTheoremApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_CONGR: LeanStatic<Name> = LeanStatic::new();
static NAME_H_CONGR_THM: LeanStatic<Name> = LeanStatic::new();
static NAME_IMPLIES_CONGR: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CONGR.set(names::simple("congr"));
    NAME_H_CONGR_THM.set(names::simple("h_congr_thm"));
    NAME_IMPLIES_CONGR.set(names::simple("implies_congr"));
}

/// `try x catch _ => pure ()` in MetaM (no backtracking).
fn try_unit(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<()>,
) -> MetaResult<bool> {
    lean_obj::except::try_catch(m, |m| x(m).map(|()| true), |_, _| Ok(false))
}

/// `mvarId.congrPre`: `heq_of_eq`, then the goal closed by `Eq.refl`, `HEq.refl` or an
/// assumption if possible.
pub fn congr_pre(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<MVarId>> {
    let g = heq_of_eq(m, mvar_id)?;
    if try_unit(m, |m| refl(m, &g, true))? {
        return Ok(None);
    }
    if try_unit(m, |m| hrefl(m, &g))? {
        return Ok(None);
    }
    if assumption_core(m, &g)? {
        return Ok(None);
    }
    Ok(Some(g))
}

/// `applyCongrThm? mvarId congrThm`: the theorem asserted, applied, and cleared from the new goals.
fn apply_congr_thm(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    thm: &CongrTheorem,
) -> MetaResult<List<MVarId>> {
    let h = calls::mk_fresh_user_name(m, NAME_H_CONGR_THM.get().clone())?;
    let g = assert(m, mvar_id, h, thm.r#type().clone(), thm.proof().clone())?;
    let (fvar_id, g) = intro1p(m, &g)?;
    let cfg = default_config().with_synth_assigned_instances(false);
    let gs: Vec<MVarId> = apply(m, &g, Expr::fvar(fvar_id.clone()), &cfg, None)?
        .iter()
        .cloned()
        .collect();
    let mut out = Vec::new();
    for g in gs {
        out.push(try_clear(m, &g, &fvar_id)?);
    }
    Ok(List::from_vec(out))
}

/// `commitWhenSomeNoEx? x`: the state kept only when `x` returns `some`; an exception is `none`.
fn commit_when_some_no_ex<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Option<R>>,
) -> MetaResult<Option<R>> {
    let s = m.save_state()?;
    // `try commitWhenSome? x? catch _ => return none` (`Core.tryCatch`).
    let r = lean_obj::except::try_catch(m, x, |_, _| Ok(None))?;
    if r.is_none() {
        m.restore(&s)?;
    }
    Ok(r)
}

fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}

/// `mvarId.congr?`: a `simp` congruence theorem for the left-hand side's function.
pub fn congr_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    m.with_mvar_context(mvar_id, |m| {
        commit_when_some_no_ex(m, |m| {
            check_not_assigned(m, mvar_id, NAME_CONGR.get())?;
            let target = get_type_prime(m, mvar_id)?;
            let Some((_, lhs, _)) = calls::eq_q(&target) else {
                return Ok(None);
            };
            let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
            if !is_app(&lhs) {
                return Ok(None);
            }
            let (f, args) = app_fn_args(&lhs);
            let thm = crate::meta::congr_theorems::exports::mk_congr_simp_q(
                m,
                f,
                false,
                lean_types::Option::some(Nat::small(args.len())),
            )?;
            let Some(thm) = thm.get().cloned() else {
                return Ok(None);
            };
            Ok(Some(apply_congr_thm(m, mvar_id, &thm)?))
        })
    })
}

/// `mvarId.hcongr?`: an `hcongr` theorem, on the goal as an `HEq`.
pub fn hcongr_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    commit_when_some_no_ex(m, |m| {
        check_not_assigned(m, mvar_id, NAME_CONGR.get())?;
        let g = eq_of_heq(m, mvar_id)?;
        m.with_mvar_context(&g, |m| {
            let target = get_type_prime(m, &g)?;
            let r = crate::data::util::recognizers::heq_q(&target);
            let Some(p) = r.get() else {
                return Ok(None);
            };
            let lhs = p.snd().fst().clone();
            let lhs = crate::data::vocab::expr2::cleanup_annotations(lhs);
            if !is_app(&lhs) {
                return Ok(None);
            }
            let (f, args) = app_fn_args(&lhs);
            let thm = crate::meta::congr_theorems::exports::mk_hcongr_with_arity(
                m,
                f,
                Nat::small(args.len()),
            )?;
            Ok(Some(apply_congr_thm(m, &g, &thm)?))
        })
    })
}

/// `mvarId.congrImplies?`: `implies_congr`, its first two goals.
pub fn congr_implies_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    // `observing?`: the state restored on an exception.
    let s = m.save_state()?;
    let r = (|| -> MetaResult<List<MVarId>> {
        let c = calls::mk_const_with_fresh_mvar_levels(m, NAME_IMPLIES_CONGR.get().clone())?;
        let gs: Vec<MVarId> = apply(m, mvar_id, c, &default_config(), None)?
            .iter()
            .cloned()
            .collect();
        if gs.len() < 2 {
            let msg = m!(
                "Internal error: Expected at least two goals after applying `",
                calls::message_data_of_const_name(NAME_IMPLIES_CONGR.get()),
                "`, but unexpectedly found fewer"
            );
            return crate::tactic::meta::tactic::util::throw_error(m, msg);
        }
        Ok(List::from_vec(vec![gs[0].clone(), gs[1].clone()]))
    })();
    lean_obj::except::try_catch(
        m,
        |_| r.map(Some),
        |m, _| {
            m.restore(&s)?;
            Ok(None)
        },
    )
}

/// `mvarId.congrCore`.
pub fn congr_core(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<List<MVarId>> {
    if let Some(gs) = congr_q(m, mvar_id)? {
        return Ok(gs);
    }
    if let Some(gs) = hcongr_q(m, mvar_id)? {
        return Ok(gs);
    }
    if let Some(gs) = congr_implies_q(m, mvar_id)? {
        return Ok(gs);
    }
    let msg = calls::string_to_message_data("Failed to apply congruence");
    throw_tactic_ex(m, NAME_CONGR.get(), mvar_id, Some(&msg))
}

/// `mvarId.congrN depth closePre closePost`.
pub fn congr_n(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    depth: usize,
    close_pre: bool,
    close_post: bool,
) -> MetaResult<List<MVarId>> {
    let mut acc: Vec<MVarId> = Vec::new();
    congr_n_go(m, depth, mvar_id, close_pre, close_post, &mut acc)?;
    Ok(List::from_vec(acc))
}

fn congr_n_post(
    m: &mut MetaM<'_>,
    g: &MVarId,
    close_post: bool,
    acc: &mut Vec<MVarId>,
) -> MetaResult<()> {
    let mode = m.transparency();
    if close_post && mode != TransparencyMode::Reducible && mode != TransparencyMode::None {
        if let Some(g) = congr_pre(m, g)? {
            acc.push(g);
        }
    } else {
        acc.push(g.clone());
    }
    Ok(())
}

fn congr_n_go(
    m: &mut MetaM<'_>,
    n: usize,
    g: &MVarId,
    close_pre: bool,
    close_post: bool,
    acc: &mut Vec<MVarId>,
) -> MetaResult<()> {
    let g = if close_pre {
        m.with_transparency(TransparencyMode::Reducible, |m| congr_pre(m, g))?
    } else {
        Some(g.clone())
    };
    let Some(g) = g else {
        return Ok(());
    };
    if n == 0 {
        return congr_n_post(m, &g, close_post, acc);
    }
    // `observing? mvarId.congrCore`.
    let s = m.save_state()?;
    let gs = lean_obj::except::try_catch(
        m,
        |m| congr_core(m, &g).map(Some),
        |m, _| {
            m.restore(&s)?;
            Ok(None)
        },
    )?;
    match gs {
        Some(gs) => {
            for g2 in gs.iter() {
                congr_n_go(m, n - 1, g2, close_pre, close_post, acc)?;
            }
            Ok(())
        }
        None => congr_n_post(m, &g, close_post, acc),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    fn opt(r: Option<List<MVarId>>) -> lean_types::Option<List<MVarId>> {
        match r {
            Some(gs) => lean_types::Option::some(gs),
            None => lean_types::Option::none(),
        }
    }

    #[lean_obj::lean_export("Lean.MVarId.congrPre", boxed)]
    pub fn congr_pre(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<lean_types::Option<MVarId>> {
        crate::tactic::init_ports();
        Ok(match super::congr_pre(m, &g)? {
            Some(g) => lean_types::Option::some(g),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.MVarId.congr?", boxed)]
    pub fn congr_q(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        Ok(opt(super::congr_q(m, &g)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.hcongr?", boxed)]
    pub fn hcongr_q(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        Ok(opt(super::hcongr_q(m, &g)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.congrImplies?", boxed)]
    pub fn congr_implies_q(
        m: &mut MetaM<'_>,
        g: MVarId,
    ) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        Ok(opt(super::congr_implies_q(m, &g)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.congrCore", boxed)]
    pub fn congr_core(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::congr_core(m, &g)
    }

    #[lean_obj::lean_export("Lean.MVarId.congrN", boxed)]
    pub fn congr_n(
        m: &mut MetaM<'_>,
        g: MVarId,
        depth: &Nat,
        close_pre: bool,
        close_post: bool,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::congr_n(
            m,
            &g,
            depth.to_small().unwrap_or(usize::MAX),
            close_pre,
            close_post,
        )
    }
}
