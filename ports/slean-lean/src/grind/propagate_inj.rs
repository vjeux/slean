//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/PropagateInj.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): injective functions' left inverses (`Function.Injective f` true makes
//! `leftInv f (f a) = a` for each `f a`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::handles::{Res, get_goal, trace};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::types::InjectiveInfo;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::key::KeyOps;

name! {
    NONEMPTY_INTRO = "Nonempty.intro",
    LEFT_INV = "Lean.Grind.leftInv",
    LEFT_INV_EQ = "Lean.Grind.leftInv_eq",
    INJECTIVE = "Function.Injective",
    CLS_INJ = "grind.inj.assert",
}

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn konst(n: &lean_types::init::prelude::Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

fn inj_fns(g: &mut GoalM<'_>) -> PersistentHashMap<ExprPtr, InjectiveInfo> {
    let goal = get_goal(g);
    PersistentHashMap::<ExprPtr, InjectiveInfo>::cast_ref(goal.to_goal_state().inj().fns()).clone()
}

/// `modify fun s => { s with inj.fns := s.inj.fns.insert key info }`, the map taken out of the
/// injectivity state, itself taken out of the goal state, so the insertion is in place.
fn insert_inj_fn(g: &mut GoalM<'_>, key: ExprPtr, info: InjectiveInfo) {
    crate::grind::goal_types::modify_goal_state(g, move |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::INJ,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.inj(),
            |inj| {
                let fns = PersistentHashMap::<ExprPtr, InjectiveInfo>::cast_ref(inj.fns()).clone();
                let inj = inj.with_fns(lean_obj::Obj::boxed(0));
                inj.with_fns(fns.insert(key, info).into_obj())
            },
        )
    });
}

/// `getInvFor? f a` (private): `f`'s left inverse and its equation, made (and cached) on first
/// use with `a` witnessing `Nonempty α`.
fn get_inv_for_q(g: &mut GoalM<'_>, f: &Expr, a: &Expr) -> Res<Option<(Expr, Expr)>> {
    let key = ExprPtr::mk(f.clone());
    let Some(info) = inj_fns(g).find(&key).cloned() else {
        return Ok(None);
    };
    if let Some(inv) = info.inv_q().get() {
        return Ok(Some((inv.fst().clone(), inv.snd().clone())));
    }
    let us: Vec<Level> = info.us().iter().cloned().collect();
    let [u, _] = us.as_slice() else {
        return crate::grind::handles::panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.getInvFor? Lean.Meta.Tactic.Grind.PropagateInj:19:26: unreachable code has been reached",
        );
    };
    let alpha = info.u3b1().clone();
    let non_empty = app_n(
        konst(NONEMPTY_INTRO.get(), vec![u.clone()]),
        [alpha.clone(), a.clone()],
    );
    let inv = app_n(
        Expr::r#const(LEFT_INV.get().clone(), info.us().clone()),
        [
            alpha,
            info.u3b2().clone(),
            f.clone(),
            info.h().clone(),
            non_empty,
        ],
    );
    let inv = crate::grind::simp::preprocess_light(g, inv)?;
    let mut args = Vec::new();
    let mut h = &inv;
    while let ExprView::App { r#fn, arg } = h.view() {
        args.push(arg.clone());
        h = r#fn;
    }
    args.reverse();
    let heq = app_n(
        Expr::r#const(LEFT_INV_EQ.get().clone(), info.us().clone()),
        args,
    );
    let inv_q = Prod::new(inv.clone(), heq.clone());
    let info = info.with_inv_q(LOption::some(inv_q));
    insert_inj_fn(g, key, info);
    Ok(Some((inv, heq)))
}

/// `mkInjEq e`: for `e = f a` with `f` injective, `leftInv f (f a) = a`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkInjEq", boxed)]
pub fn mk_inj_eq(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let ExprView::App { r#fn: f, arg: a } = e.view() else {
        return Ok(());
    };
    let (f, a) = (f.clone(), a.clone());
    let Some((inv, heq)) = get_inv_for_q(g, &f, &a)? else {
        return Ok(());
    };
    let inv_app = Expr::app(inv, e.clone());
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    crate::grind::internalize::internalize_impl(g, inv_app.clone(), generation, LOption::none())?;
    let (i2, a2) = (inv_app.clone(), a.clone());
    trace(g, CLS_INJ.get(), |_| Ok(m!(i2.clone(), ", ", a2.clone())))?;
    crate::grind::goal_types::push_eq(g, inv_app, a.clone(), Expr::app(heq, a))?;
    Ok(())
}

/// `HeadIndex` keys of `appMap`, hashed and compared by Lean's compiled instances.
struct HeadIndexOps;

impl KeyOps for HeadIndexOps {
    fn hash(&self, k: &Obj) -> u64 {
        crate::core::head_index::hash(HeadIndex::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        ::lean_types::lean::head_index::lean_inst_beq_head_index_beq::<crate::data::derive_rt::Rt>(
            HeadIndex::cast_ref(a),
            HeadIndex::cast_ref(b),
        )
    }
}

/// `initInjFn us α β f h` (private): records `f` as injective and adds the left-inverse
/// equation of each `f a` already in the E-graph.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.initInjFn",
    boxed
)]
pub fn init_inj_fn(
    g: &mut GoalM<'_>,
    us: List<Level>,
    alpha: Expr,
    beta: Expr,
    f: Expr,
    h: Expr,
) -> Res<()> {
    let info = InjectiveInfo::mk(us, alpha, beta, h, LOption::none());
    insert_inj_fn(g, ExprPtr::mk(f.clone()), info);
    let hidx = crate::core::head_index::to_head_index(f.clone());
    let goal = get_goal(g);
    let app_map = goal.to_goal_state().app_map().clone();
    let es: Vec<Expr> = slean_rt::containers::phash_map::raw::find_entry_aux(
        &HeadIndexOps,
        &app_map,
        HeadIndexOps.hash(hidx.obj()),
        hidx.obj(),
    )
    .map(|(_, v)| List::<Expr>::cast_ref(v).iter().cloned().collect())
    .unwrap_or_default();
    for e in es {
        if let ExprView::App { r#fn, .. } = e.view()
            && r#fn.ptr_eq(&f)
        {
            mk_inj_eq(g, e.clone())?;
        }
    }
    Ok(())
}

/// `propagateInj` (`↓Function.Injective`).
#[lean_obj::builtin_grind_propagator(
    "Function.Injective",
    decl = "_private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.propagateInj",
    lean_src = "Lean/Meta/Tactic/Grind/PropagateInj.lean:49",
    down
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.propagateInj",
    boxed
)]
pub fn propagate_inj(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (head, args) = spine(&e);
    let Some([alpha, beta, f]) = app_of(&head, &args, INJECTIVE.get(), 3) else {
        return Ok(());
    };
    let (alpha, beta, f) = (alpha.clone(), beta.clone(), f.clone());
    let ExprView::Const { us, .. } = head.view() else {
        return Ok(());
    };
    let us = us.clone();
    if !crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        return Ok(());
    }
    let f2 = crate::data::vocab::expr3::eta(f.clone());
    let f = if f.ptr_eq(&f2) {
        f
    } else {
        let f2 = crate::grind::simp::preprocess_light(g, f2)?;
        let generation = crate::grind::goal_types::get_generation(g, &e)?;
        crate::grind::internalize::internalize_impl(g, f2.clone(), generation, LOption::none())?;
        f2
    };
    let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
    init_inj_fn(
        g,
        us,
        alpha,
        beta,
        f,
        crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, h),
    )
}

/// `getInvFor?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.getInvFor?",
    boxed
)]
pub fn entry_get_inv_for_q(g: &mut GoalM<'_>, f: Expr, a: Expr) -> Res<LOption<Prod<Expr, Expr>>> {
    Ok(LOption::from_option(
        get_inv_for_q(g, &f, &a)?.map(|(i, h)| Prod::new(i, h)),
    ))
}
