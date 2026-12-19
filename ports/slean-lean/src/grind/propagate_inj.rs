//! Ports of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/PropagateInj.lean` and
//! `src/Lean/Meta/Tactic/Grind/PropagateChar.lean` (Copyright Microsoft Corporation, Apache 2.0): injective functions'
//! left inverses (`Function.Injective f` true makes `leftInv f (f a) = a` for each `f a`), and
//! the evaluation of `Char.toNat`, `Char.val` and `Char.ofNat` on literal classes.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::handles::{Res, get_goal, meta, sym, trace};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::types::InjectiveInfo;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List, Option as LOption, Prod};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::key::KeyOps;

name! {
    NONEMPTY_INTRO = "Nonempty.intro",
    LEFT_INV = "Lean.Grind.leftInv",
    LEFT_INV_EQ = "Lean.Grind.leftInv_eq",
    INJECTIVE = "Function.Injective",
    CLS_INJ = "grind.inj.assert",
    CHAR = "Char",
    CHAR_TO_NAT = "Char.toNat",
    CHAR_VAL = "Char.val",
    CHAR_OF_NAT = "Char.ofNat",
    UINT32 = "UInt32",
    NAT = "Nat",
    EQ_TRANS = "Eq.trans",
    EQ_REFL = "Eq.refl",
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
    // v4.37: `Sym.Internal.mkAppS inv e` (maximally shared).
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
    let es: Vec<Expr> = match crate::grind::egraph_store::app_map_exprs(g, &hidx) {
        Some(v) => v,
        None => {
            let goal = get_goal(g);
            let app_map = goal.to_goal_state().app_map().clone();
            slean_rt::containers::phash_map::raw::find_entry_aux(
                &HeadIndexOps,
                &app_map,
                HeadIndexOps.hash(hidx.obj()),
                hidx.obj(),
            )
            .map(|(_, v)| List::<Expr>::cast_ref(v).iter().cloned().collect())
            .unwrap_or_default()
        }
    };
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

/// The class root of `x` (`(← getRootENode x).self`).
fn root_self(g: &mut GoalM<'_>, x: &Expr) -> Res<Expr> {
    Ok(
        crate::grind::goal_types::entry_get_root_enode(g, x.clone())?
            .self_()
            .clone(),
    )
}

/// `h : e = n` from `h₁ : e = f c` (`Eq.trans h₁ rfl` at type `ty`), then internalizes `n` and
/// pushes the equation.
fn push_char_eq(g: &mut GoalM<'_>, e: Expr, ty: Expr, fc: Expr, n: Expr, h1: Expr) -> Res<()> {
    let one = Level::succ(Level::zero());
    let refl = app_n(
        konst(EQ_REFL.get(), vec![one.clone()]),
        [ty.clone(), n.clone()],
    );
    let h = app_n(
        konst(EQ_TRANS.get(), vec![one]),
        [ty, e.clone(), fc, n.clone(), h1, refl],
    );
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    crate::grind::internalize::internalize_impl(
        g,
        n.clone(),
        generation,
        LOption::some(e.clone()),
    )?;
    crate::grind::goal_types::push_eq(g, e, n, h)?;
    Ok(())
}

/// `propagateCharToNatUp` (`↑Char.toNat`).
#[lean_obj::builtin_grind_propagator(
    "Char.toNat",
    decl = "Lean.Meta.Grind.propagateCharToNatUp",
    lean_src = "Lean/Meta/Tactic/Grind/PropagateChar.lean:22",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateCharToNatUp", boxed)]
pub fn propagate_char_to_nat_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (head, args) = spine(&e);
    let Some([x]) = app_of(&head, &args, CHAR_TO_NAT.get(), 1) else {
        return Ok(());
    };
    let x = x.clone();
    let c = root_self(g, &x)?;
    let Some(v) = crate::meta::lit_values::exports::get_char_value_q(meta(g), c.clone())?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let n = crate::sym::sym_m::share_common(
        sym(g),
        crate::data::vocab::expr::mk_nat_lit(Nat::small(v.get() as usize)),
    )?;
    let fun = konst(CHAR_TO_NAT.get(), vec![]);
    let pxc = crate::grind::proof::mk_eq_proof(g, x, c.clone())?;
    let h1 = crate::meta::app_builder::exports::mk_congr_arg(meta(g), fun.clone(), pxc)?;
    push_char_eq(g, e, konst(NAT.get(), vec![]), Expr::app(fun, c), n, h1)
}

/// `propagateCharValUp` (`↑Char.val`).
#[lean_obj::builtin_grind_propagator(
    "Char.val",
    decl = "Lean.Meta.Grind.propagateCharValUp",
    lean_src = "Lean/Meta/Tactic/Grind/PropagateChar.lean:33",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateCharValUp", boxed)]
pub fn propagate_char_val_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (head, args) = spine(&e);
    let Some([x]) = app_of(&head, &args, CHAR_VAL.get(), 1) else {
        return Ok(());
    };
    let x = x.clone();
    let c = root_self(g, &x)?;
    let Some(v) = crate::meta::lit_values::exports::get_char_value_q(meta(g), c.clone())?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let u32_ty = konst(UINT32.get(), vec![]);
    let num = crate::meta::app_builder::exports::mk_numeral(
        meta(g),
        u32_ty.clone(),
        Nat::small(v.get() as usize),
    )?;
    let n = crate::sym::sym_m::share_common(sym(g), num)?;
    let fun = konst(CHAR_VAL.get(), vec![]);
    let pxc = crate::grind::proof::mk_eq_proof(g, x, c.clone())?;
    let h1 = crate::meta::app_builder::exports::mk_congr_arg(meta(g), fun.clone(), pxc)?;
    push_char_eq(g, e, u32_ty, Expr::app(fun, c), n, h1)
}

/// `Char.ofNat n`: the character, or `'\0'` when `n` is not a Unicode scalar value.
fn char_of_nat(n: &Nat) -> u32 {
    match n.to_small() {
        Some(v) if v < 0xd800 || (0xdfff < v && v < 0x110000) => v as u32,
        _ => 0,
    }
}

/// `propagateCharOfNatUp` (`↑Char.ofNat`).
#[lean_obj::builtin_grind_propagator(
    "Char.ofNat",
    decl = "Lean.Meta.Grind.propagateCharOfNatUp",
    lean_src = "Lean/Meta/Tactic/Grind/PropagateChar.lean:45",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateCharOfNatUp", boxed)]
pub fn propagate_char_of_nat_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (head, args) = spine(&e);
    let Some([n]) = app_of(&head, &args, CHAR_OF_NAT.get(), 1) else {
        return Ok(());
    };
    let n = n.clone();
    if crate::data::vocab::expr::is_char_lit(&e) {
        return Ok(());
    }
    let k = root_self(g, &n)?;
    let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(meta(g), &k)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    // `toExpr (Char.ofNat v)`: `Char.ofNat (rawNatLit c.toNat)`.
    let fun = konst(CHAR_OF_NAT.get(), vec![]);
    let lit = Expr::app(
        fun.clone(),
        crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(char_of_nat(&v) as usize)),
    );
    let c = crate::sym::sym_m::share_common(sym(g), lit)?;
    let pnk = crate::grind::proof::mk_eq_proof(g, n, k.clone())?;
    let h1 = crate::meta::app_builder::exports::mk_congr_arg(meta(g), fun.clone(), pnk)?;
    push_char_eq(g, e, konst(CHAR.get(), vec![]), Expr::app(fun, k), c, h1)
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
