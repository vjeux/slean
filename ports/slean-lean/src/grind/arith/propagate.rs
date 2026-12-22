//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Propagate.lean`: the propagators of
//! `Nat`'s bitwise operations on numerals (`propagateNatBinOpM` for `&&&`, `|||`, `^^^`, `<<<`,
//! `>>>`) and of multiplication by `0` and `1` in semirings no solver handles (`propagateMul`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::arith::comm_ring::ring_id::{
    get_comm_ring_id, get_comm_semiring_id, get_non_comm_ring_id, get_non_comm_semiring_id,
};
use crate::grind::goal_types::{get_root, push_eq};
use crate::grind::handles::{Res, core, meta, sym};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    NAT = "Nat",
    INT = "Int",
    RAT = "Rat",
    BIT_VEC = "BitVec",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    INT64 = "Int64",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    H_AND = "HAnd.hAnd",
    H_OR = "HOr.hOr",
    H_XOR = "HXor.hXor",
    H_SHIFT_LEFT = "HShiftLeft.hShiftLeft",
    H_SHIFT_RIGHT = "HShiftRight.hShiftRight",
    H_MUL = "HMul.hMul",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    NAT_AND_CONGR = "Lean.Grind.Nat.and_congr",
    NAT_OR_CONGR = "Lean.Grind.Nat.or_congr",
    NAT_XOR_CONGR = "Lean.Grind.Nat.xor_congr",
    NAT_SHIFT_LEFT_CONGR = "Lean.Grind.Nat.shiftLeft_congr",
    NAT_SHIFT_RIGHT_CONGR = "Lean.Grind.Nat.shiftRight_congr",
    ZERO_MUL_CONGR = "Lean.Grind.Semiring.zero_mul_congr",
    ONE_MUL_CONGR = "Lean.Grind.Semiring.one_mul_congr",
    MUL_ZERO_CONGR = "Lean.Grind.Semiring.mul_zero_congr",
    MUL_ONE_CONGR = "Lean.Grind.Semiring.mul_one_congr",
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn app(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

/// `propagateNatBinOpM declName congrThmName op e`: a `Nat` operation on two numerals (up to the
/// E-graph) equated with its value, unless `op` declines to evaluate it at them (`none`).
pub fn propagate_nat_bin_op_m(
    g: &mut GoalM<'_>,
    decl_name: &Name,
    congr_thm_name: &Name,
    op: impl FnOnce(&mut GoalM<'_>, &Nat, &Nat) -> Res<Option<Nat>>,
    e: Expr,
) -> Res<()> {
    let args = app_args(&e);
    if args.len() != 6 || !is_const_of(app_fn(&e), decl_name) {
        return Ok(());
    }
    if !is_const_of(&args[0], NAT.get()) || !is_const_of(&args[1], NAT.get()) {
        return Ok(());
    }
    let a = args[4].clone();
    let a_root = get_root(g, &a)?;
    let Some(k1) = crate::meta::lit_values::get_nat_value_q(meta(g), &a_root)? else {
        return Ok(());
    };
    let b = args[5].clone();
    let b_root = get_root(g, &b)?;
    let Some(k2) = crate::meta::lit_values::get_nat_value_q(meta(g), &b_root)? else {
        return Ok(());
    };
    let Some(k) = op(g, &k1, &k2)? else {
        return Ok(());
    };
    let r = crate::sym::sym_m::share_common(sym(g), crate::data::vocab::expr::mk_nat_lit(k))?;
    crate::grind::internalize::internalize_impl(g, r.clone(), Nat::small(0), LOption::none())?;
    let ha = crate::grind::proof::mk_eq_proof(g, a.clone(), a_root.clone())?;
    let hb = crate::grind::proof::mk_eq_proof(g, b.clone(), b_root.clone())?;
    let rfl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone();
    let h = app(
        Expr::r#const(congr_thm_name.clone(), List::nil()),
        &[a, b, a_root, b_root, r.clone(), ha, hb, rfl],
    );
    push_eq(g, e, r, h)
}

/// `propagateNatBinOp declName congrThmName op e`: [`propagate_nat_bin_op_m`] with `op` always
/// evaluated.
pub fn propagate_nat_bin_op(
    g: &mut GoalM<'_>,
    decl_name: &Name,
    congr_thm_name: &Name,
    op: impl FnOnce(&Nat, &Nat) -> Nat,
    e: Expr,
) -> Res<()> {
    propagate_nat_bin_op_m(
        g,
        decl_name,
        congr_thm_name,
        |_, k1, k2| Ok(Some(op(k1, k2))),
        e,
    )
}

/// `propagateNatAnd e` (`↑HAnd.hAnd`).
#[lean_obj::builtin_grind_propagator(
    "HAnd.hAnd",
    decl = "Lean.Meta.Grind.Arith.propagateNatAnd",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:66",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatAnd", boxed)]
pub fn propagate_nat_and(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_bin_op(g, H_AND.get(), NAT_AND_CONGR.get(), |a, b| a.land(b), e)
}

/// `propagateNatOr e` (`↑HOr.hOr`).
#[lean_obj::builtin_grind_propagator(
    "HOr.hOr",
    decl = "Lean.Meta.Grind.Arith.propagateNatOr",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:67",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatOr", boxed)]
pub fn propagate_nat_or(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_bin_op(g, H_OR.get(), NAT_OR_CONGR.get(), |a, b| a.lor(b), e)
}

/// `propagateNatXOr e` (`↑HXor.hXor`).
#[lean_obj::builtin_grind_propagator(
    "HXor.hXor",
    decl = "Lean.Meta.Grind.Arith.propagateNatXOr",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:68",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatXOr", boxed)]
pub fn propagate_nat_xor(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_bin_op(g, H_XOR.get(), NAT_XOR_CONGR.get(), |a, b| a.lxor(b), e)
}

/// `propagateNatShiftLeft e` (`↑HShiftLeft.hShiftLeft`): evaluated only when `checkShiftLeft`
/// allows it (a big shift is not evaluated, and warned about once).
#[lean_obj::builtin_grind_propagator(
    "HShiftLeft.hShiftLeft",
    decl = "Lean.Meta.Grind.Arith.propagateNatShiftLeft",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:69",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatShiftLeft", boxed)]
pub fn propagate_nat_shift_left(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_bin_op_m(
        g,
        H_SHIFT_LEFT.get(),
        NAT_SHIFT_LEFT_CONGR.get(),
        |g, a, b| {
            if !crate::env::safe_exponentiation::check_shift_left(core(g), a, b.clone(), true)? {
                return Ok(None);
            }
            Ok(Some(a.shiftl(b)))
        },
        e,
    )
}

/// `propagateNatShiftRight e` (`↑HShiftRight.hShiftRight`).
#[lean_obj::builtin_grind_propagator(
    "HShiftRight.hShiftRight",
    decl = "Lean.Meta.Grind.Arith.propagateNatShiftRight",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:73",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatShiftRight", boxed)]
pub fn propagate_nat_shift_right(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_nat_bin_op(
        g,
        H_SHIFT_RIGHT.get(),
        NAT_SHIFT_RIGHT_CONGR.get(),
        |a, b| a.shiftr(b),
        e,
    )
}

/// `isSupportedSemiringQuick type` (private): a type with a solver of its own (`supportedSemiring`,
/// whose list names `Int64` twice and not `UInt64`).
pub fn is_supported_semiring_quick(ty: &Expr) -> bool {
    let ExprView::Const { decl_name, .. } = app_fn(ty).view() else {
        return false;
    };
    [
        NAT.get(),
        INT.get(),
        RAT.get(),
        BIT_VEC.get(),
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        INT64.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
    ]
    .contains(&decl_name)
}

/// `isUnsupportedSemiring? type` (private): the semiring instance of a type only the generic
/// ring machinery knows.
pub fn is_unsupported_semiring_q(g: &mut GoalM<'_>, ty: &Expr) -> Res<LOption<Expr>> {
    use lean_types::lean::meta::sym::arith::types::{RingApi, SemiringApi};
    if is_supported_semiring_quick(ty) {
        return Ok(LOption::none());
    }
    if get_comm_ring_id(g, ty.clone())?.get().is_some() {
        return Ok(LOption::none());
    }
    use lean_obj::monad::MonadHandle;
    use lean_types::lean::meta::sym::arith::types::CommSemiringApi;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring as cr;
    if let Some(id) = get_comm_semiring_id(g, ty.clone())?.get().cloned() {
        // `SemiringM.run id (return (← Sym.Arith.getSemiring).semiringInst)`
        let ctx = <cr::semiring_m::Context as cr::semiring_m::ContextApi>::mk(id);
        let mut m = lean_types::monad::SemiringM::new(&ctx, g.reborrow());
        let s = crate::grind::arith::comm_ring::semiring_m::get_comm_semiring(&mut m)?;
        return Ok(LOption::some(s.to_semiring().semiring_inst().clone()));
    }
    if let Some(id) = get_non_comm_ring_id(g, ty.clone())?.get().cloned() {
        let ctx = <cr::non_comm_ring_m::Context as cr::non_comm_ring_m::ContextApi>::mk(id);
        let mut m = lean_types::monad::NonCommRingM::new(&ctx, g.reborrow());
        let r = crate::grind::arith::comm_ring::non_comm::nc_get_ring(&mut m)?;
        return Ok(LOption::some(r.semiring_inst().clone()));
    }
    if let Some(id) = get_non_comm_semiring_id(g, ty.clone())?.get().cloned() {
        let ctx = <cr::non_comm_semiring_m::Context as cr::non_comm_semiring_m::ContextApi>::mk(id);
        let mut m = lean_types::monad::NonCommSemiringM::new(&ctx, g.reborrow());
        let s = crate::grind::arith::comm_ring::non_comm::nc_get_semiring(&mut m)?;
        return Ok(LOption::some(s.semiring_inst().clone()));
    }
    Ok(LOption::none())
}

/// `isOfNat? a` (private).
pub fn is_of_nat_q(m: &mut MetaM<'_>, a: &Expr) -> Res<LOption<Nat>> {
    let (h, args) = spine(a);
    let Some([_, n, _]) = app_of(&h, &args, OF_NAT_OF_NAT.get(), 3) else {
        return Ok(LOption::none());
    };
    let n = n.clone();
    crate::meta::lit_values::exports::get_nat_value_q(m, &n)
}

/// `propagateMul e` (`↑HMul.hMul`): `0 * b`, `1 * b`, `a * 0` and `a * 1` in such a semiring.
#[lean_obj::builtin_grind_propagator(
    "HMul.hMul",
    decl = "Lean.Meta.Grind.Arith.propagateMul",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/Propagate.lean:122",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateMul", boxed)]
pub fn propagate_mul(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (f, a6) = spine(&e);
    let Some([a1, a2, a3, _, a, b]) = app_of(&f, &a6, H_MUL.get(), 6) else {
        return Ok(());
    };
    let (a1, a2, a3, a, b) = (a1.clone(), a2.clone(), a3.clone(), a.clone(), b.clone());
    let us: Vec<Level> = match f.view() {
        ExprView::Const { us, .. } => us.iter().cloned().collect(),
        _ => Vec::new(),
    };
    let Some(semiring_inst) = is_unsupported_semiring_q(g, &a1)?.get().cloned() else {
        return Ok(());
    };
    if !(a1.ptr_eq(&a2) && a1.ptr_eq(&a3)) {
        return Ok(());
    }
    let Some(u) = us.first().cloned() else {
        return Ok(());
    };
    let lv = || List::from_vec(vec![u.clone()]);
    let a_root = get_root(g, &a)?;
    let b_root = get_root(g, &b)?;
    if let Some(n) = is_of_nat_q(meta(g), &a_root)?.get().cloned() {
        if n == Nat::small(0) {
            let h = crate::grind::proof::mk_eq_proof(g, a.clone(), a_root.clone())?;
            let pf = app(
                Expr::r#const(ZERO_MUL_CONGR.get().clone(), lv()),
                &[a1, semiring_inst, a, b, h],
            );
            return push_eq(g, e, a_root, pf);
        }
        if n == Nat::small(1) {
            let h = crate::grind::proof::mk_eq_proof(g, a.clone(), a_root.clone())?;
            let pf = app(
                Expr::r#const(ONE_MUL_CONGR.get().clone(), lv()),
                &[a1, semiring_inst, a, b.clone(), h],
            );
            return push_eq(g, e, b, pf);
        }
        return Ok(());
    }
    if let Some(n) = is_of_nat_q(meta(g), &b_root)?.get().cloned() {
        if n == Nat::small(0) {
            let h = crate::grind::proof::mk_eq_proof(g, b.clone(), b_root.clone())?;
            let pf = app(
                Expr::r#const(MUL_ZERO_CONGR.get().clone(), lv()),
                &[a1, semiring_inst, a, b, h],
            );
            return push_eq(g, e, b_root, pf);
        }
        if n == Nat::small(1) {
            let h = crate::grind::proof::mk_eq_proof(g, b.clone(), b_root.clone())?;
            let pf = app(
                Expr::r#const(MUL_ONE_CONGR.get().clone(), lv()),
                &[a1, semiring_inst, a.clone(), b, h],
            );
            return push_eq(g, e, a, pf);
        }
    }
    Ok(())
}

<<<<<<< branch
/// `isUnsupportedSemiring?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Propagate.0.Lean.Meta.Grind.Arith.isUnsupportedSemiring?",
    boxed
)]
pub fn entry_is_unsupported_semiring_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Expr>> {
    is_unsupported_semiring_q(g, &ty)
}

/// `isOfNat?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Propagate.0.Lean.Meta.Grind.Arith.isOfNat?",
    boxed
)]
pub fn entry_is_of_nat_q(m: &mut MetaM<'_>, a: &Expr) -> Res<LOption<Nat>> {
    is_of_nat_q(m, a)
}

/// `propagateNatBinOp`'s C entry signature (`op` a Lean function on naturals).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatBinOp", boxed)]
pub fn entry_propagate_nat_bin_op(
    g: &mut GoalM<'_>,
    decl_name: &Name,
    congr_thm_name: Name,
    op: lean_obj::Obj,
    e: Expr,
) -> Res<()> {
    let congr_thm_name = &congr_thm_name;
    use lean_obj::Value;
    propagate_nat_bin_op(
        g,
        decl_name,
        congr_thm_name,
        move |a, b| {
            let r = lean_obj::closure::Closure::cast_ref(&op)
                .apply2(a.clone().into_obj(), b.clone().into_obj());
            Nat::from_obj(r)
        },
        e,
    )
}

/// `propagateNatBinOpM`'s C entry signature (`op` a Lean function `Nat → Nat → GoalM (Option
/// Nat)`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatBinOpM", boxed)]
pub fn entry_propagate_nat_bin_op_m(
    g: &mut GoalM<'_>,
    decl_name: &Name,
    congr_thm_name: Name,
    op: lean_obj::Obj,
    e: Expr,
) -> Res<()> {
    use lean_obj::Value;
    propagate_nat_bin_op_m(
        g,
        decl_name,
        &congr_thm_name,
        move |g, a, b| {
            let r = lean_obj::closure::Closure::cast_ref(&op)
                .call(g, vec![a.clone().into_obj(), b.clone().into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(LOption::<Nat>::from_obj(r).get().cloned())
        },
        e,
    )
}

||||||| base
/// `isUnsupportedSemiring?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Propagate.0.Lean.Meta.Grind.Arith.isUnsupportedSemiring?",
    boxed
)]
pub fn entry_is_unsupported_semiring_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Expr>> {
    is_unsupported_semiring_q(g, &ty)
}

/// `isOfNat?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Propagate.0.Lean.Meta.Grind.Arith.isOfNat?",
    boxed
)]
pub fn entry_is_of_nat_q(m: &mut MetaM<'_>, a: Expr) -> Res<LOption<Nat>> {
    is_of_nat_q(m, &a)
}

/// `propagateNatBinOp`'s C entry signature (`op` a Lean function on naturals).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.propagateNatBinOp", boxed)]
pub fn entry_propagate_nat_bin_op(
    g: &mut GoalM<'_>,
    decl_name: &Name,
    congr_thm_name: Name,
    op: lean_obj::Obj,
    e: Expr,
) -> Res<()> {
    let congr_thm_name = &congr_thm_name;
    use lean_obj::Value;
    propagate_nat_bin_op(
        g,
        decl_name,
        congr_thm_name,
        move |a, b| {
            let r = lean_obj::closure::Closure::cast_ref(&op)
                .apply2(a.clone().into_obj(), b.clone().into_obj());
            Nat::from_obj(r)
        },
        e,
    )
}

=======
>>>>>>> main
type NameHashSet =
    lean_types::lean_std::data::hash_set::basic::HashSet<lean_types::init::prelude::Name>;

fn name_hash_set(names: &[&str]) -> NameHashSet {
    use slean_rt::containers::HashSetExt;
    names.iter().fold(
        <NameHashSet as HashSetExt<lean_types::init::prelude::Name>>::empty(),
        |s, x| {
            s.insert(lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new(x),
            ))
        },
    )
}

static SUPPORTED_SEMIRING: lean_obj::LeanLazy<NameHashSet> = lean_obj::LeanLazy::new(|| {
    name_hash_set(&[
        "Nat", "Int", "Rat", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16",
        "Int32", "Int64",
    ])
});

/// `supportedSemiring` (private): the `foldl` insert of its names into `{}`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Propagate.0.Lean.Meta.Grind.Arith.supportedSemiring",
    module = "Lean.Meta.Tactic.Grind.Arith.Propagate"
)]
pub fn supported_semiring() -> NameHashSet {
    SUPPORTED_SEMIRING.get().clone()
}
