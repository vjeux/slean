//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/StructId.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's structures, one per type with an
//! `IntModule` (or a `NatModule`, through the int-module envelope `OfNatModule.Q`), recording the
//! instances, the canonical operations and the facts `0 < 1`/`0 ≠ 1` when they hold.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::linear_m::{get_prime, modify_struct_with, modify_with, run};
use super::var::mk_var;
use crate::core::rt::message::indent_expr;
use crate::grind::arith::insts::entry_get_is_char_inst_q as get_is_char_inst_q;
use crate::grind::handles::{Res, config, meta, report_issue, sym, throw_error};
use crate::grind::meta_calls::is_def_eq_d;
use crate::grind::order_insts::{
    entry_mk_is_linear_order_inst_q as mk_is_linear_order_inst_q,
    entry_mk_is_partial_order_inst_q as mk_is_partial_order_inst_q,
    entry_mk_is_preorder_inst_q as mk_is_preorder_inst_q,
    entry_mk_lawful_order_lt_inst_q as mk_lawful_order_lt_inst_q,
};
use crate::m;
use crate::name;
use lean_obj::monad::MonadHandle;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::grind::ordered::linarith::Poly;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::CommRingApi as _;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, DiseqCnstrProof, EqCnstr, IneqCnstr, IneqCnstrProof, NatStruct, State, Struct,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM, MetaM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::{
    PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt, TreeSetExt,
};

name! {
    COMM_RING_TO_RING = "Lean.Grind.CommRing.toRing",
    RING = "Lean.Grind.Ring",
    RING_TO_INT_MODULE = "Lean.Grind.Ring.toIntModule",
    INT_MODULE = "Lean.Grind.IntModule",
    RING_TO_SEMIRING = "Lean.Grind.Ring.toSemiring",
    SEMIRING = "Lean.Grind.Semiring",
    ONE = "One",
    ONE_ONE = "One.one",
    ORDERED_RING = "Lean.Grind.OrderedRing",
    NAT_MODULE = "Lean.Grind.NatModule",
    NO_NAT_ZERO_DIVISORS = "Lean.Grind.NoNatZeroDivisors",
    HSMUL = "HSMul",
    HSMUL_HSMUL = "HSMul.hSMul",
    INT = "Int",
    NAT = "Nat",
    Q = "Lean.Grind.IntModule.OfNatModule.Q",
    LE = "LE",
    LT = "LT",
    HADD = "HAdd",
    HSUB = "HSub",
    HMUL = "HMul",
    ORDERED_ADD = "Lean.Grind.OrderedAdd",
    INST_LE_Q = "Lean.Grind.IntModule.OfNatModule.instLEQOfOrderedAdd",
    INST_LT_Q = "Lean.Grind.IntModule.OfNatModule.instLTQOfOrderedAdd",
    INST_IS_PREORDER_Q = "Lean.Grind.IntModule.OfNatModule.instIsPreorderQ",
    INST_ORDERED_ADD_Q = "Lean.Grind.IntModule.OfNatModule.instOrderedAddQ",
    LAWFUL_ORDER_LT = "Classical.Order.instLawfulOrderLT",
    INST_IS_LINEAR_ORDER_Q = "Lean.Grind.IntModule.OfNatModule.instIsLinearOrderQ",
    ADD = "Add",
    ADD_RIGHT_CANCEL = "Lean.Grind.AddRightCancel",
    INST_NO_NAT_DIV_Q = "Lean.Grind.IntModule.OfNatModule.instNoNatZeroDivisorsQOfAddRightCancel",
    OF_NAT_MODULE = "Lean.Grind.IntModule.OfNatModule.ofNatModule",
    TO_ADD_COMM_GROUP = "Lean.Grind.IntModule.toAddCommGroup",
    TO_ADD_COMM_MONOID = "Lean.Grind.AddCommGroup.toAddCommMonoid",
    TO_ZERO = "Lean.Grind.AddCommMonoid.toZero",
    ZERO_TO_OF_NAT0 = "Zero.toOfNat0",
    INST_HADD = "instHAdd",
    TO_ADD = "Lean.Grind.AddCommMonoid.toAdd",
    INST_HSUB = "instHSub",
    TO_SUB = "Lean.Grind.AddCommGroup.toSub",
    TO_NEG = "Lean.Grind.AddCommGroup.toNeg",
    INST_HSMUL = "instHSMul",
    ZSMUL = "Lean.Grind.IntModule.zsmul",
    NSMUL = "Lean.Grind.IntModule.nsmul",
    ZERO = "Zero",
    OF_NAT = "OfNat",
    NEG = "Neg",
    ZERO_ZERO = "Zero.zero",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    HADD_HADD = "HAdd.hAdd",
    HSUB_HSUB = "HSub.hSub",
    HMUL_HMUL = "HMul.hMul",
    NEG_NEG = "Neg.neg",
    LE_LE = "LE.le",
    LT_LT = "LT.lt",
    PARTIAL_TO_PREORDER = "Std.IsPartialOrder.toIsPreorder",
    LINEAR_TO_PARTIAL = "Std.IsLinearOrder.toIsPartialOrder",
    FIELD = "Lean.Grind.Field",
    EQ_REFL = "Eq.refl",
    TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
}

fn c(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn zero_lvl() -> Level {
    Level::zero()
}

fn int_type() -> Expr {
    c(INT.get(), vec![])
}

fn nat_type() -> Expr {
    c(NAT.get(), vec![])
}

fn raw_nat_lit(n: usize) -> Expr {
    crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(n))
}

/// `preprocess e` (private): `shareCommon (← canon e)`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.preprocess", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn preprocess(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    crate::sym::sym_m::share_common(sym(g), e)
}

/// `internalizeFn fn` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.internalizeFn", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn internalize_fn(g: &mut GoalM<'_>, f: Expr) -> Res<Expr> {
    preprocess(g, f)
}

/// `preprocessConst c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.preprocessConst",
    boxed
)]
pub fn preprocess_const(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = preprocess(g, e)?;
    crate::grind::internalize::internalize_impl(g, e.clone(), Nat::small(0), LOption::none())?;
    Ok(e)
}

/// `internalizeConst c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.internalizeConst",
    boxed
)]
pub fn internalize_const(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    let e = crate::sym::sym_m::share_common(sym(g), e)?;
    crate::grind::internalize::internalize_impl(g, e.clone(), Nat::small(0), LOption::none())?;
    Ok(e)
}

/// `mkExpectedDefEqMsg a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkExpectedDefEqMsg",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn mk_expected_def_eq_msg(_m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<MessageData> {
    Ok(expected_msg(&a, &b))
}

fn expected_msg(a: &Expr, b: &Expr) -> MessageData {
    m!(
        "`grind linarith` expected",
        indent_expr(a),
        "\nto be definitionally equal to",
        indent_expr(b)
    )
}

/// `ensureDefEq a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.ensureDefEq",
    boxed
)]
pub fn ensure_def_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<()> {
    if !is_def_eq_d(m, a.clone(), b.clone())? {
        return crate::meta::synth_instance::throw_error(m, expected_msg(&a, &b));
    }
    Ok(())
}

/// `addZeroLtOne one` (private): `0 < 1` as the bound `-one < 0`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.addZeroLtOne", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn add_zero_lt_one(m: &mut LinearM<'_>, one: Nat) -> Res<()> {
    let p = Poly::add(lean_obj::Int::from_i64(-1), one.clone(), Poly::nil());
    modify_struct_with(m, move |s: Struct| {
        let arr = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(s.lowers()).clone();
        let arr = match one.to_small().and_then(|i| arr.get(i).cloned()) {
            Some(cs) => crate::data::data::persistent_array::set(
                arr,
                &one,
                cs.push(IneqCnstr::mk(p, true, IneqCnstrProof::one_gt_zero())),
            ),
            None => arr,
        };
        s.with_lowers(arr.into_obj())
    });
    Ok(())
}

/// `addZeroNeOne one` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.addZeroNeOne", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn add_zero_ne_one(m: &mut LinearM<'_>, one: Nat) -> Res<()> {
    let p = Poly::add(lean_obj::Int::from_i64(1), one.clone(), Poly::nil());
    modify_struct_with(m, move |s: Struct| {
        let arr = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()).clone();
        let arr = match one.to_small().and_then(|i| arr.get(i).cloned()) {
            Some(cs) => crate::data::data::persistent_array::set(
                arr,
                &one,
                cs.push(DiseqCnstr::mk(p, DiseqCnstrProof::one_ne_zero())),
            ),
            None => arr,
        };
        s.with_diseqs(arr.into_obj())
    });
    Ok(())
}

/// `isNonTrivialIsCharInst isCharInst?` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.isNonTrivialIsCharInst",
    boxed
)]
pub fn is_non_trivial_is_char_inst(c: &LOption<Prod<Expr, Nat>>) -> bool {
    c.get().is_some_and(|p| *p.snd() != Nat::small(1))
}

/// `isCutsatType type` (private): cutsat is on (`lia`) and supports `type`, so it handles it.
fn is_cutsat_type(g: &mut GoalM<'_>, ty: &Expr) -> Res<bool> {
    if config(g).lia() && crate::grind::arith::cutsat::util::is_supported_type(g, ty.clone())? {
        return Ok(true);
    }
    Ok(false)
}

/// `isCutsatType`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.isCutsatType",
    boxed,
    red_arg(x0, x3 borrowed, x8 borrowed, void),
    red_arg_boxed
)]
pub fn entry_is_cutsat_type(g: &mut GoalM<'_>, ty: Expr) -> Res<bool> {
    is_cutsat_type(g, &ty)
}

/// `getCommRingInst? ringId?` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getCommRingInst?",
    boxed
)]
pub fn get_comm_ring_inst_q(g: &mut GoalM<'_>, ring_id: LOption<Nat>) -> Res<LOption<Expr>> {
    let Some(ring_id) = ring_id.get().cloned() else {
        return Ok(LOption::none());
    };
    let ctx = RingContext::mk(ring_id, false);
    let mut r = RingM::new(&ctx, g.reborrow());
    Ok(LOption::some(
        crate::grind::arith::comm_ring::ring_m::get_comm_ring(&mut r)?
            .comm_ring_inst()
            .clone(),
    ))
}

fn synth_q(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(sym(g), ty)?
        .get()
        .cloned())
}

/// `mkRingInst? u type commRingInst?` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkRingInst?", boxed, red_arg(x0, x1, x2, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn mk_ring_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    comm: LOption<Expr>,
) -> Res<LOption<Expr>> {
    if let Some(ci) = comm.get() {
        return Ok(LOption::some(apps(
            c(COMM_RING_TO_RING.get(), vec![u]),
            [ty, ci.clone()],
        )));
    }
    Ok(LOption::from_option(synth_q(
        g,
        Expr::app(c(RING.get(), vec![u]), ty),
    )?))
}

/// `mkIntModuleInst? u type ringInst?` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkIntModuleInst?", boxed, red_arg(x0, x1, x2, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn mk_int_module_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    ring: LOption<Expr>,
) -> Res<LOption<Expr>> {
    if let Some(ri) = ring.get() {
        return Ok(LOption::some(apps(
            c(RING_TO_INT_MODULE.get(), vec![u]),
            [ty, ri.clone()],
        )));
    }
    Ok(LOption::from_option(synth_q(
        g,
        Expr::app(c(INT_MODULE.get(), vec![u]), ty),
    )?))
}

/// `mkSemiringInst? u type ringInst?` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkSemiringInst?", boxed, red_arg(x0, x1, x2, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn mk_semiring_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    ring: LOption<Expr>,
) -> Res<LOption<Expr>> {
    if let Some(ri) = ring.get() {
        return Ok(LOption::some(apps(
            c(RING_TO_SEMIRING.get(), vec![u]),
            [ty, ri.clone()],
        )));
    }
    Ok(LOption::from_option(synth_q(
        g,
        Expr::app(c(SEMIRING.get(), vec![u]), ty),
    )?))
}

/// `mkOne? u type` (private): `One.one`, created eagerly and checked against the numeral `1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkOne?",
    boxed
)]
pub fn mk_one_q(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    let Some(one_inst) = synth_q(g, Expr::app(c(ONE.get(), vec![u.clone()]), ty.clone()))? else {
        return Ok(LOption::none());
    };
    let one = internalize_const(g, apps(c(ONE_ONE.get(), vec![u]), [ty.clone(), one_inst]))?;
    let one2 = crate::meta::app_builder::exports::mk_numeral(meta(g), ty, Nat::small(1))?;
    if !is_def_eq_d(meta(g), one.clone(), one2.clone())? {
        report_issue(g, expected_msg(&one, &one2))?;
    }
    Ok(LOption::some(one))
}

/// `mkOrderedRingInst? u type semiringInst? leInst? ltInst? preorderInst?` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkOrderedRingInst?", boxed, red_arg(x0, x1, x2, x3, x4, x5, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
pub fn mk_ordered_ring_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    semiring: LOption<Expr>,
    le: LOption<Expr>,
    lt: LOption<Expr>,
    preorder: LOption<Expr>,
) -> Res<LOption<Expr>> {
    let (Some(s), Some(le), Some(lt), Some(pre)) =
        (semiring.get(), le.get(), lt.get(), preorder.get())
    else {
        return Ok(LOption::none());
    };
    let is_ord_type = apps(
        c(ORDERED_RING.get(), vec![u]),
        [ty, s.clone(), le.clone(), lt.clone(), pre.clone()],
    );
    match synth_q(g, is_ord_type.clone())? {
        Some(inst) => Ok(LOption::some(inst)),
        None => {
            report_issue(
                g,
                m!(
                    "type has a `Preorder` and is a `Semiring`, but is not an ordered ring, failed to synthesize",
                    indent_expr(&is_ord_type)
                ),
            )?;
            Ok(LOption::none())
        }
    }
}

/// `mkNoNatZeroDivInst? u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkNoNatZeroDivInst?", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn mk_no_nat_zero_div_inst_q(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    let Some(nm) = synth_q(
        g,
        Expr::app(c(NAT_MODULE.get(), vec![u.clone()]), ty.clone()),
    )?
    else {
        return Ok(LOption::none());
    };
    Ok(LOption::from_option(synth_q(
        g,
        apps(c(NO_NAT_ZERO_DIVISORS.get(), vec![u]), [ty, nm]),
    )?))
}

/// `getInst? declName u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getInst?", boxed, red_arg(x0, x1, x2, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn get_inst_q(g: &mut GoalM<'_>, decl: Name, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(synth_q(
        g,
        Expr::app(c(&decl, vec![u]), ty),
    )?))
}

/// `getInst declName u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getInst", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn get_inst(g: &mut GoalM<'_>, decl: Name, u: Level, ty: Expr) -> Res<Expr> {
    crate::sym::synth_instance::synth_instance(sym(g), Expr::app(c(&decl, vec![u]), ty))
}

/// `getBinHomoInst declName u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getBinHomoInst", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn get_bin_homo_inst(g: &mut GoalM<'_>, decl: Name, u: Level, ty: Expr) -> Res<Expr> {
    crate::sym::synth_instance::synth_instance(
        sym(g),
        apps(
            c(&decl, vec![u.clone(), u.clone(), u]),
            [ty.clone(), ty.clone(), ty],
        ),
    )
}

/// `getHSMulIntInst u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getHSMulIntInst", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_hs_mul_int_inst(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<Expr> {
    crate::sym::synth_instance::synth_instance(
        sym(g),
        apps(
            c(HSMUL.get(), vec![zero_lvl(), u.clone(), u]),
            [int_type(), ty.clone(), ty],
        ),
    )
}

/// `getHSMulNatInst u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getHSMulNatInst", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_hs_mul_nat_inst(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<Expr> {
    crate::sym::synth_instance::synth_instance(
        sym(g),
        apps(
            c(HSMUL.get(), vec![zero_lvl(), u.clone(), u]),
            [nat_type(), ty.clone(), ty],
        ),
    )
}

/// `checkToFieldDefEq? leInst? parentInst? childInst? toFieldName u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.checkToFieldDefEq?", boxed, red_arg(x0, x1, x2, x3, x4, x5, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
pub fn check_to_field_def_eq_q(
    g: &mut GoalM<'_>,
    le: LOption<Expr>,
    parent: LOption<Expr>,
    child: LOption<Expr>,
    to_field: Name,
    u: Level,
    ty: Expr,
) -> Res<LOption<Expr>> {
    let (Some(le), Some(parent), Some(child)) = (le.get(), parent.get(), child.get()) else {
        return Ok(LOption::none());
    };
    let tf = apps(c(&to_field, vec![u]), [ty, le.clone(), child.clone()]);
    if !is_def_eq_d(meta(g), parent.clone(), tf.clone())? {
        report_issue(g, expected_msg(parent, &tf))?;
        return Ok(LOption::none());
    }
    Ok(LOption::some(child.clone()))
}

/// `ensureToFieldDefEq parentInst inst toFieldName u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.ensureToFieldDefEq", boxed, red_arg(x0, x1, x2, x3, x4, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn ensure_to_field_def_eq(
    g: &mut GoalM<'_>,
    parent: Expr,
    inst: Expr,
    to_field: Name,
    u: Level,
    ty: Expr,
) -> Res<()> {
    let tf = apps(c(&to_field, vec![u]), [ty, inst]);
    ensure_def_eq(meta(g), parent, tf)
}

/// `ensureToHomoFieldDefEq parentInst inst toFieldName toHeteroName u type extraType?` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.ensureToHomoFieldDefEq", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, void), red_arg_boxed)]
pub fn ensure_to_homo_field_def_eq(
    g: &mut GoalM<'_>,
    parent: Expr,
    inst: Expr,
    to_field: Name,
    to_hetero: Name,
    u: Level,
    ty: Expr,
    extra: LOption<Expr>,
) -> Res<()> {
    let tf = apps(c(&to_field, vec![u.clone()]), [ty.clone(), inst]);
    let hetero = match extra.get() {
        None => apps(c(&to_hetero, vec![u]), [ty, tf]),
        Some(x) => apps(c(&to_hetero, vec![zero_lvl(), u]), [x.clone(), ty, tf]),
    };
    ensure_def_eq(meta(g), parent, hetero)
}

fn smul_fn_q(g: &mut GoalM<'_>, u: Level, ty: Expr, scalar: Expr) -> Res<LOption<Expr>> {
    let st = apps(
        c(HSMUL.get(), vec![zero_lvl(), u.clone(), u.clone()]),
        [scalar.clone(), ty.clone(), ty.clone()],
    );
    let Some(inst) = synth_q(g, st)? else {
        return Ok(LOption::none());
    };
    let f = apps(
        c(HSMUL_HSMUL.get(), vec![zero_lvl(), u.clone(), u]),
        [scalar, ty.clone(), ty, inst],
    );
    Ok(LOption::some(internalize_fn(g, f)?))
}

/// `getHSMulIntFn? u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getHSMulIntFn?", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_hs_mul_int_fn_q(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    smul_fn_q(g, u, ty, int_type())
}

/// `getHSMulNatFn? u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getHSMulNatFn?", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn get_hs_mul_nat_fn_q(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    smul_fn_q(g, u, ty, nat_type())
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let mut f = e;
    let mut k = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        k += 1;
    }
    k == arity && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn app_fn_arg(e: &Expr) -> (Expr, Expr) {
    match e.view() {
        ExprView::App { r#fn, arg } => match r#fn.view() {
            ExprView::App { arg: a, .. } => (a.clone(), arg.clone()),
            _ => (r#fn.clone(), arg.clone()),
        },
        _ => (e.clone(), e.clone()),
    }
}

fn empty_struct_state() -> (
    lean_obj::Obj,
    lean_obj::Obj,
    lean_obj::Obj,
    lean_obj::Obj,
    lean_obj::Obj,
    lean_obj::Obj,
) {
    let pa = || PersistentArray::<Expr>::empty().into_obj();
    (
        pa(),
        PersistentHashMap::<ExprPtr, Nat>::empty().into_obj(),
        pa(),
        pa(),
        pa(),
        pa(),
    )
}

#[allow(clippy::too_many_arguments)]
fn mk_struct(
    id: Nat,
    ring_id: LOption<Nat>,
    ty: Expr,
    u: Level,
    int_module_inst: Expr,
    insts: [LOption<Expr>; 10],
    char_inst: LOption<Prod<Expr, Nat>>,
    zero: Expr,
    of_nat_zero: Expr,
    one: LOption<Expr>,
    le_fn: LOption<Expr>,
    lt_fn: LOption<Expr>,
    add_fn: Expr,
    zsmul_fn: Expr,
    nsmul_fn: Expr,
    zsmul_fn_q: LOption<Expr>,
    nsmul_fn_q: LOption<Expr>,
    homomul_fn: LOption<Expr>,
    sub_fn: Expr,
    neg_fn: Expr,
) -> Struct {
    let [
        le,
        lt,
        lawful,
        preorder,
        ordered_add,
        linear,
        no_nat_div,
        ring,
        comm_ring,
        ordered_ring,
    ] = insts;
    let (vars, var_map, lowers, uppers, diseqs, assignment) = empty_struct_state();
    Struct::mk(
        id,
        ring_id,
        ty,
        u,
        int_module_inst,
        le,
        lt,
        lawful,
        preorder,
        ordered_add,
        linear,
        no_nat_div,
        ring,
        comm_ring,
        ordered_ring,
        LOption::none(),
        char_inst,
        zero,
        of_nat_zero,
        one,
        le_fn,
        lt_fn,
        add_fn,
        zsmul_fn,
        nsmul_fn,
        zsmul_fn_q,
        nsmul_fn_q,
        homomul_fn,
        sub_fn,
        neg_fn,
        vars,
        var_map,
        lowers,
        uppers,
        diseqs,
        assignment,
        false,
        LOption::none(),
        PersistentHashMap::<ExprPtr, Nat>::empty().into_obj(),
        PersistentArray::<LOption<EqCnstr>>::empty().into_obj(),
        List::nil(),
        PersistentArray::<TreeSet<Nat>>::empty().into_obj(),
        PersistentArray::<Expr>::empty().into_obj(),
    )
}

fn push_struct(g: &mut GoalM<'_>, s: Struct) {
    modify_with(g, move |st: State| {
        let mut v: Vec<Struct> = st.structs().iter().cloned().collect();
        let st = st.with_structs(LArray::new());
        v.push(s);
        st.with_structs(LArray::from_vec(v))
    });
}

fn structs_size(g: &mut GoalM<'_>) -> Res<Nat> {
    Ok(Nat::small(get_prime(g)?.structs().len()))
}

/// `getStructId?.goQ? type base natModuleInst`: the structure of a `Nat` module's envelope.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getStructId?.goQ?",
    boxed
)]
pub fn go_q_q(g: &mut GoalM<'_>, ty: Expr, base: Expr, nat_module_inst: Expr) -> Res<LOption<Nat>> {
    let Some(u) = crate::meta::dec_level::exports::get_dec_level_q(meta(g), base.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let le_inst = get_inst_q(g, LE.get().clone(), u.clone(), base.clone())?;
    let is_preorder = mk_is_preorder_inst_q(g, u.clone(), base.clone(), le_inst.clone())?;
    let ordered_add: LOption<Expr> = match (le_inst.get(), is_preorder.get()) {
        (Some(le), Some(pre)) => {
            let add_inst = get_bin_homo_inst(g, HADD.get().clone(), u.clone(), base.clone())?;
            LOption::from_option(synth_q(
                g,
                apps(
                    c(ORDERED_ADD.get(), vec![u.clone()]),
                    [base.clone(), add_inst, le.clone(), pre.clone()],
                ),
            )?)
        }
        _ => LOption::none(),
    };
    let premises = match (le_inst.get(), is_preorder.get(), ordered_add.get()) {
        (Some(le), Some(pre), Some(ord)) => Some((le.clone(), pre.clone(), ord.clone())),
        _ => None,
    };
    let q_inst = |n: &Name, le: &Expr, mid: &Expr, ord: &Expr| {
        apps(
            c(n, vec![u.clone()]),
            [
                base.clone(),
                nat_module_inst.clone(),
                le.clone(),
                mid.clone(),
                ord.clone(),
            ],
        )
    };
    let le_q = premises
        .as_ref()
        .map(|(le, pre, ord)| q_inst(INST_LE_Q.get(), le, pre, ord));
    let lt_q = premises
        .as_ref()
        .map(|(le, pre, ord)| q_inst(INST_LT_Q.get(), le, pre, ord));
    let pre_q = premises
        .as_ref()
        .map(|(le, pre, ord)| q_inst(INST_IS_PREORDER_Q.get(), le, pre, ord));
    let ord_q = premises
        .as_ref()
        .map(|(le, pre, ord)| q_inst(INST_ORDERED_ADD_Q.get(), le, pre, ord));
    let lawful_q = le_q.as_ref().map(|l| {
        apps(
            c(LAWFUL_ORDER_LT.get(), vec![u.clone()]),
            [ty.clone(), l.clone()],
        )
    });
    let linear_q = match &premises {
        Some((le, _, ord)) => {
            let lin = mk_is_linear_order_inst_q(g, u.clone(), base.clone(), le_inst.clone())?;
            lin.get()
                .map(|lin| q_inst(INST_IS_LINEAR_ORDER_Q.get(), le, lin, ord))
        }
        None => None,
    };
    let no_nat_div_q = 'nd: {
        let Some(add_inst) = synth_q(g, Expr::app(c(ADD.get(), vec![u.clone()]), base.clone()))?
        else {
            break 'nd None;
        };
        let Some(arc) = synth_q(
            g,
            apps(
                c(ADD_RIGHT_CANCEL.get(), vec![u.clone()]),
                [base.clone(), add_inst],
            ),
        )?
        else {
            break 'nd None;
        };
        let Some(nnd) = synth_q(
            g,
            apps(
                c(NO_NAT_ZERO_DIVISORS.get(), vec![u.clone()]),
                [base.clone(), nat_module_inst.clone()],
            ),
        )?
        else {
            break 'nd None;
        };
        Some(apps(
            c(INST_NO_NAT_DIV_Q.get(), vec![u.clone()]),
            [base.clone(), nat_module_inst.clone(), arc, nnd],
        ))
    };
    let ul = || vec![u.clone()];
    let int_module_inst = apps(
        c(OF_NAT_MODULE.get(), ul()),
        [base.clone(), nat_module_inst.clone()],
    );
    let acg = apps(
        c(TO_ADD_COMM_GROUP.get(), ul()),
        [ty.clone(), int_module_inst.clone()],
    );
    let acm = apps(c(TO_ADD_COMM_MONOID.get(), ul()), [ty.clone(), acg.clone()]);
    let zero_inst = apps(c(TO_ZERO.get(), ul()), [ty.clone(), acm.clone()]);
    let of_nat_zero_inst = apps(
        c(ZERO_TO_OF_NAT0.get(), ul()),
        [ty.clone(), zero_inst.clone()],
    );
    let add_inst = apps(
        c(INST_HADD.get(), ul()),
        [ty.clone(), apps(c(TO_ADD.get(), ul()), [ty.clone(), acm])],
    );
    let sub_inst = apps(
        c(INST_HSUB.get(), ul()),
        [
            ty.clone(),
            apps(c(TO_SUB.get(), ul()), [ty.clone(), acg.clone()]),
        ],
    );
    let neg_inst = apps(c(TO_NEG.get(), ul()), [ty.clone(), acg]);
    let zl = || vec![zero_lvl(), u.clone()];
    let zsmul_inst = apps(
        c(INST_HSMUL.get(), zl()),
        [
            int_type(),
            ty.clone(),
            apps(c(ZSMUL.get(), ul()), [ty.clone(), int_module_inst.clone()]),
        ],
    );
    let nsmul_inst = apps(
        c(INST_HSMUL.get(), zl()),
        [
            nat_type(),
            ty.clone(),
            apps(c(NSMUL.get(), ul()), [ty.clone(), int_module_inst.clone()]),
        ],
    );
    let uuu = || vec![u.clone(), u.clone(), u.clone()];
    let zuu = || vec![zero_lvl(), u.clone(), u.clone()];
    let reg = |g: &mut GoalM<'_>, t: Expr, i: Expr| {
        crate::sym::synth_instance::register_instance(sym(g), t, i).map(|_| ())
    };
    reg(
        g,
        Expr::app(c(INT_MODULE.get(), ul()), ty.clone()),
        int_module_inst.clone(),
    )?;
    reg(
        g,
        Expr::app(c(ZERO.get(), ul()), ty.clone()),
        zero_inst.clone(),
    )?;
    reg(
        g,
        apps(c(OF_NAT.get(), ul()), [ty.clone(), raw_nat_lit(0)]),
        of_nat_zero_inst.clone(),
    )?;
    reg(
        g,
        apps(c(HADD.get(), uuu()), [ty.clone(), ty.clone(), ty.clone()]),
        add_inst.clone(),
    )?;
    reg(
        g,
        apps(c(HSUB.get(), uuu()), [ty.clone(), ty.clone(), ty.clone()]),
        sub_inst.clone(),
    )?;
    reg(
        g,
        Expr::app(c(NEG.get(), ul()), ty.clone()),
        neg_inst.clone(),
    )?;
    reg(
        g,
        apps(c(HSMUL.get(), zuu()), [int_type(), ty.clone(), ty.clone()]),
        zsmul_inst.clone(),
    )?;
    reg(
        g,
        apps(c(HSMUL.get(), zuu()), [nat_type(), ty.clone(), ty.clone()]),
        nsmul_inst.clone(),
    )?;
    if let Some(l) = &le_q {
        reg(g, Expr::app(c(LE.get(), ul()), ty.clone()), l.clone())?;
    }
    if let Some(l) = &lt_q {
        reg(g, Expr::app(c(LT.get(), ul()), ty.clone()), l.clone())?;
    }
    let zero = internalize_const(g, apps(c(ZERO_ZERO.get(), ul()), [ty.clone(), zero_inst]))?;
    let of_nat_zero = preprocess(
        g,
        apps(
            c(OF_NAT_OF_NAT.get(), ul()),
            [ty.clone(), raw_nat_lit(0), of_nat_zero_inst],
        ),
    )?;
    let add_fn = internalize_fn(
        g,
        apps(
            c(HADD_HADD.get(), uuu()),
            [ty.clone(), ty.clone(), ty.clone(), add_inst],
        ),
    )?;
    let sub_fn = internalize_fn(
        g,
        apps(
            c(HSUB_HSUB.get(), uuu()),
            [ty.clone(), ty.clone(), ty.clone(), sub_inst],
        ),
    )?;
    let neg_fn = internalize_fn(g, apps(c(NEG_NEG.get(), ul()), [ty.clone(), neg_inst]))?;
    let zsmul_fn = internalize_fn(
        g,
        apps(
            c(HSMUL_HSMUL.get(), zuu()),
            [int_type(), ty.clone(), ty.clone(), zsmul_inst],
        ),
    )?;
    let nsmul_fn = internalize_fn(
        g,
        apps(
            c(HSMUL_HSMUL.get(), zuu()),
            [nat_type(), ty.clone(), ty.clone(), nsmul_inst],
        ),
    )?;
    let le_fn = match &le_q {
        Some(l) => Some(internalize_fn(
            g,
            apps(c(LE_LE.get(), ul()), [ty.clone(), l.clone()]),
        )?),
        None => None,
    };
    let lt_fn = match &lt_q {
        Some(l) => Some(internalize_fn(
            g,
            apps(c(LT_LT.get(), ul()), [ty.clone(), l.clone()]),
        )?),
        None => None,
    };
    let id = structs_size(g)?;
    let o = LOption::from_option;
    let s = mk_struct(
        id.clone(),
        LOption::none(),
        ty,
        u.clone(),
        int_module_inst,
        [
            o(le_q),
            o(lt_q),
            o(lawful_q),
            o(pre_q),
            o(ord_q),
            o(linear_q),
            o(no_nat_div_q),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        ],
        LOption::none(),
        zero,
        of_nat_zero,
        LOption::none(),
        o(le_fn),
        o(lt_fn),
        add_fn,
        zsmul_fn.clone(),
        nsmul_fn.clone(),
        LOption::some(zsmul_fn),
        LOption::some(nsmul_fn),
        LOption::none(),
        sub_fn,
        neg_fn,
    );
    push_struct(g, s);
    Ok(LOption::some(id))
}

fn forbid(g: &mut GoalM<'_>, ty: &Expr) {
    let ty = ty.clone();
    modify_with(g, move |s: State| {
        let set = PersistentHashSet::<ExprPtr>::cast_ref(s.forbidden_nat_modules())
            .clone()
            .insert(ExprPtr::mk(ty));
        s.with_forbidden_nat_modules(set.into_obj())
    });
}

/// `getStructId?.goCore? type`: the structure of a type with an `IntModule`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getStructId?.goCore?",
    boxed
)]
pub fn go_core_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    let Some(u) = crate::meta::dec_level::exports::get_dec_level_q(meta(g), ty.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let ring_id = crate::grind::arith::comm_ring::ring_id::get_comm_ring_id(g, ty.clone())?;
    let le_inst = get_inst_q(g, LE.get().clone(), u.clone(), ty.clone())?;
    let lt_inst = get_inst_q(g, LT.get().clone(), u.clone(), ty.clone())?;
    let lawful =
        mk_lawful_order_lt_inst_q(g, u.clone(), ty.clone(), lt_inst.clone(), le_inst.clone())?;
    let is_preorder = mk_is_preorder_inst_q(g, u.clone(), ty.clone(), le_inst.clone())?;
    let is_partial = mk_is_partial_order_inst_q(g, u.clone(), ty.clone(), le_inst.clone())?;
    let is_linear = mk_is_linear_order_inst_q(g, u.clone(), ty.clone(), le_inst.clone())?;
    if config(g).ring() && ring_id.get().is_some() && is_preorder.get().is_none() {
        forbid(g, &ty);
        return Ok(LOption::none());
    }
    let comm_ring_inst = get_comm_ring_inst_q(g, ring_id.clone())?;
    let ring_inst = mk_ring_inst_q(g, u.clone(), ty.clone(), comm_ring_inst.clone())?;
    let Some(int_module_inst) = mk_int_module_inst_q(g, u.clone(), ty.clone(), ring_inst.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let ul = || vec![u.clone()];
    let uuu = || vec![u.clone(), u.clone(), u.clone()];
    let zuu = || vec![zero_lvl(), u.clone(), u.clone()];
    let add_inst = get_bin_homo_inst(g, HADD.get().clone(), u.clone(), ty.clone())?;
    let add_fn = internalize_fn(
        g,
        apps(
            c(HADD_HADD.get(), uuu()),
            [ty.clone(), ty.clone(), ty.clone(), add_inst.clone()],
        ),
    )?;
    let ordered_add: LOption<Expr> = match (le_inst.get(), is_preorder.get()) {
        (Some(le), Some(pre)) => LOption::from_option(synth_q(
            g,
            apps(
                c(ORDERED_ADD.get(), ul()),
                [ty.clone(), add_inst.clone(), le.clone(), pre.clone()],
            ),
        )?),
        _ => LOption::none(),
    };
    let is_preorder = if ordered_add.get().is_none() {
        LOption::none()
    } else {
        is_preorder
    };
    if config(g).ring() && ring_id.get().is_some() && is_preorder.get().is_none() {
        forbid(g, &ty);
        return Ok(LOption::none());
    }
    let is_partial = check_to_field_def_eq_q(
        g,
        le_inst.clone(),
        is_preorder.clone(),
        is_partial,
        PARTIAL_TO_PREORDER.get().clone(),
        u.clone(),
        ty.clone(),
    )?;
    let is_linear = check_to_field_def_eq_q(
        g,
        le_inst.clone(),
        is_partial,
        is_linear,
        LINEAR_TO_PARTIAL.get().clone(),
        u.clone(),
        ty.clone(),
    )?;
    let acg = apps(
        c(TO_ADD_COMM_GROUP.get(), ul()),
        [ty.clone(), int_module_inst.clone()],
    );
    let acm = apps(c(TO_ADD_COMM_MONOID.get(), ul()), [ty.clone(), acg.clone()]);
    let semiring_inst = mk_semiring_inst_q(g, u.clone(), ty.clone(), ring_inst.clone())?;
    let field_inst = get_inst_q(g, FIELD.get().clone(), u.clone(), ty.clone())?;
    let one = mk_one_q(g, u.clone(), ty.clone())?;
    let ordered_ring = mk_ordered_ring_inst_q(
        g,
        u.clone(),
        ty.clone(),
        semiring_inst.clone(),
        le_inst.clone(),
        lt_inst.clone(),
        is_preorder.clone(),
    )?;
    let char_inst = match semiring_inst.get() {
        Some(si) => get_is_char_inst_q(g, u.clone(), ty.clone(), si.clone())?,
        None => LOption::none(),
    };
    let no_nat_div = mk_no_nat_zero_div_inst_q(g, u.clone(), ty.clone())?;
    let zero_inst = get_inst(g, ZERO.get().clone(), u.clone(), ty.clone())?;
    let zero = internalize_const(
        g,
        apps(c(ZERO_ZERO.get(), ul()), [ty.clone(), zero_inst.clone()]),
    )?;
    let of_nat_zero_type = apps(c(OF_NAT.get(), ul()), [ty.clone(), raw_nat_lit(0)]);
    let Some(of_nat_zero_inst) = synth_q(g, of_nat_zero_type)? else {
        return Ok(LOption::none());
    };
    let of_nat_zero = preprocess(
        g,
        apps(
            c(OF_NAT_OF_NAT.get(), ul()),
            [ty.clone(), raw_nat_lit(0), of_nat_zero_inst],
        ),
    )?;
    ensure_def_eq(meta(g), zero.clone(), of_nat_zero.clone())?;
    let sub_inst = get_bin_homo_inst(g, HSUB.get().clone(), u.clone(), ty.clone())?;
    let sub_fn = internalize_fn(
        g,
        apps(
            c(HSUB_HSUB.get(), uuu()),
            [ty.clone(), ty.clone(), ty.clone(), sub_inst.clone()],
        ),
    )?;
    let neg_inst = get_inst(g, NEG.get().clone(), u.clone(), ty.clone())?;
    let neg_fn = internalize_fn(
        g,
        apps(c(NEG_NEG.get(), ul()), [ty.clone(), neg_inst.clone()]),
    )?;
    let zsmul_inst = get_hs_mul_int_inst(g, u.clone(), ty.clone())?;
    let zsmul_fn = internalize_fn(
        g,
        apps(
            c(HSMUL_HSMUL.get(), zuu()),
            [int_type(), ty.clone(), ty.clone(), zsmul_inst.clone()],
        ),
    )?;
    let nsmul_inst = get_hs_mul_nat_inst(g, u.clone(), ty.clone())?;
    let nsmul_fn = internalize_fn(
        g,
        apps(
            c(HSMUL_HSMUL.get(), zuu()),
            [nat_type(), ty.clone(), ty.clone(), nsmul_inst.clone()],
        ),
    )?;
    ensure_to_field_def_eq(
        g,
        zero_inst,
        acm.clone(),
        TO_ZERO.get().clone(),
        u.clone(),
        ty.clone(),
    )?;
    ensure_to_homo_field_def_eq(
        g,
        add_inst,
        acm,
        TO_ADD.get().clone(),
        INST_HADD.get().clone(),
        u.clone(),
        ty.clone(),
        LOption::none(),
    )?;
    ensure_to_homo_field_def_eq(
        g,
        sub_inst,
        acg.clone(),
        TO_SUB.get().clone(),
        INST_HSUB.get().clone(),
        u.clone(),
        ty.clone(),
        LOption::none(),
    )?;
    ensure_to_field_def_eq(
        g,
        neg_inst,
        acg,
        TO_NEG.get().clone(),
        u.clone(),
        ty.clone(),
    )?;
    ensure_to_homo_field_def_eq(
        g,
        zsmul_inst,
        int_module_inst.clone(),
        ZSMUL.get().clone(),
        INST_HSMUL.get().clone(),
        u.clone(),
        ty.clone(),
        LOption::some(int_type()),
    )?;
    ensure_to_homo_field_def_eq(
        g,
        nsmul_inst,
        int_module_inst.clone(),
        NSMUL.get().clone(),
        INST_HSMUL.get().clone(),
        u.clone(),
        ty.clone(),
        LOption::some(nat_type()),
    )?;
    let le_fn = match le_inst.get() {
        Some(l) => LOption::some(internalize_fn(
            g,
            apps(c(LE_LE.get(), ul()), [ty.clone(), l.clone()]),
        )?),
        None => LOption::none(),
    };
    let lt_fn = match lt_inst.get() {
        Some(l) => LOption::some(internalize_fn(
            g,
            apps(c(LT_LT.get(), ul()), [ty.clone(), l.clone()]),
        )?),
        None => LOption::none(),
    };
    let zsmul_fn_q = get_hs_mul_int_fn_q(g, u.clone(), ty.clone())?;
    let nsmul_fn_q = get_hs_mul_nat_fn_q(g, u.clone(), ty.clone())?;
    let homomul_fn = if comm_ring_inst.get().is_some() {
        let mul_inst = get_bin_homo_inst(g, HMUL.get().clone(), u.clone(), ty.clone())?;
        LOption::some(internalize_fn(
            g,
            apps(
                c(HMUL_HMUL.get(), uuu()),
                [ty.clone(), ty.clone(), ty.clone(), mul_inst],
            ),
        )?)
    } else {
        LOption::none()
    };
    let id = structs_size(g)?;
    let has_ring = ring_inst.get().is_some();
    let has_ordered_ring = ordered_ring.get().is_some();
    let has_field = field_inst.get().is_some();
    let nontrivial_char = is_non_trivial_is_char_inst(&char_inst);
    let mut s = mk_struct(
        id.clone(),
        ring_id,
        ty,
        u,
        int_module_inst,
        [
            le_inst,
            lt_inst,
            lawful,
            is_preorder,
            ordered_add,
            is_linear,
            no_nat_div,
            ring_inst,
            comm_ring_inst,
            ordered_ring,
        ],
        char_inst,
        zero,
        of_nat_zero,
        one.clone(),
        le_fn,
        lt_fn,
        add_fn,
        zsmul_fn,
        nsmul_fn,
        zsmul_fn_q,
        nsmul_fn_q,
        homomul_fn,
        sub_fn,
        neg_fn,
    );
    s = s.with_field_inst_q(field_inst);
    push_struct(g, s);
    if let Some(one) = one.get().cloned()
        && has_ring
    {
        run(g, id.clone(), |m| {
            if has_ordered_ring {
                let x = mk_var(m, one.clone(), false)?;
                add_zero_lt_one(m, x.clone())?;
                add_zero_ne_one(m, x)
            } else if has_field || nontrivial_char {
                let x = mk_var(m, one.clone(), false)?;
                add_zero_ne_one(m, x)
            } else {
                Ok(())
            }
        })?;
    }
    Ok(LOption::some(id))
}

/// `getStructId?.go? type`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getStructId?.go?",
    boxed
)]
pub fn get_struct_id_q_go_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    if is_app_of_arity(&ty, Q.get(), 2) {
        let (base, inst) = app_fn_arg(&ty);
        return go_q_q(g, ty, base, inst);
    }
    go_core_q(g, ty)
}

/// `getStructId? type`: `type`'s structure, created (or found absent) once and cached.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getStructId?", boxed)]
pub fn get_struct_id_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    if !config(g).linarith() {
        return Ok(LOption::none());
    }
    if is_cutsat_type(g, &ty)? {
        return Ok(LOption::none());
    }
    let st = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(st.type_id_of());
    if let Some(id) = map.find(&ExprPtr::mk(ty.clone())) {
        return Ok(id.clone());
    }
    let id = get_struct_id_q_go_q(g, ty.clone())?;
    let id2 = id.clone();
    modify_with(g, move |s: State| {
        let map = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(s.type_id_of())
            .clone()
            .insert(ExprPtr::mk(ty), id2);
        s.with_type_id_of(map.into_obj())
    });
    Ok(id)
}

/// `mkNatModuleInst? u type` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.mkNatModuleInst?", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn mk_nat_module_inst_q(g: &mut GoalM<'_>, u: Level, ty: Expr) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(synth_q(
        g,
        Expr::app(c(NAT_MODULE.get(), vec![u]), ty),
    )?))
}

/// `getNatStructId?.go? type`: a `Nat` module's record, over its envelope's structure.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.StructId.0.Lean.Meta.Grind.Arith.Linear.getNatStructId?.go?",
    boxed
)]
pub fn get_nat_struct_id_q_go_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    let u = crate::meta::dec_level::exports::get_dec_level(meta(g), ty.clone())?;
    let Some(nat_module_inst) = mk_nat_module_inst_q(g, u.clone(), ty.clone())?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let ul = || vec![u.clone()];
    let uuu = || vec![u.clone(), u.clone(), u.clone()];
    let q0 = apps(c(Q.get(), ul()), [ty.clone(), nat_module_inst.clone()]);
    let q0 = crate::sym::canon::sym_canon(sym(g), q0)?;
    let q = crate::sym::sym_m::share_common(sym(g), q0)?;
    let Some(struct_id) = get_struct_id_q(g, q.clone())?.get().cloned() else {
        return throw_error(
            g,
            m!(
                "`grind` unexpected failure, failure to initialize auxiliary `IntModule`",
                indent_expr(&q)
            ),
        );
    };
    let le_inst = get_inst_q(g, LE.get().clone(), u.clone(), ty.clone())?;
    let lt_inst = get_inst_q(g, LT.get().clone(), u.clone(), ty.clone())?;
    let is_preorder = mk_is_preorder_inst_q(g, u.clone(), ty.clone(), le_inst.clone())?;
    let lawful =
        mk_lawful_order_lt_inst_q(g, u.clone(), ty.clone(), lt_inst.clone(), le_inst.clone())?;
    let is_linear = mk_is_linear_order_inst_q(g, u.clone(), ty.clone(), le_inst.clone())?;
    let add_inst = get_bin_homo_inst(g, HADD.get().clone(), u.clone(), ty.clone())?;
    let add_fn = internalize_fn(
        g,
        apps(
            c(HADD_HADD.get(), uuu()),
            [ty.clone(), ty.clone(), ty.clone(), add_inst.clone()],
        ),
    )?;
    let ordered_add: LOption<Expr> = match (le_inst.get(), is_preorder.get()) {
        (Some(le), Some(pre)) => LOption::from_option(synth_q(
            g,
            apps(
                c(ORDERED_ADD.get(), ul()),
                [ty.clone(), add_inst, le.clone(), pre.clone()],
            ),
        )?),
        _ => LOption::none(),
    };
    let add_inst2 = crate::sym::synth_instance::synth_instance(
        sym(g),
        Expr::app(c(ADD.get(), ul()), ty.clone()),
    )?;
    let arc = LOption::from_option(synth_q(
        g,
        apps(c(ADD_RIGHT_CANCEL.get(), ul()), [ty.clone(), add_inst2]),
    )?);
    let to_q_fn = internalize_fn(
        g,
        apps(c(TO_Q.get(), ul()), [ty.clone(), nat_module_inst.clone()]),
    )?;
    let zero_inst = get_inst(g, ZERO.get().clone(), u.clone(), ty.clone())?;
    let zero = internalize_const(g, apps(c(ZERO_ZERO.get(), ul()), [ty.clone(), zero_inst]))?;
    let smul_inst = get_hs_mul_nat_inst(g, u.clone(), ty.clone())?;
    let smul_fn = internalize_fn(
        g,
        apps(
            c(HSMUL_HSMUL.get(), vec![zero_lvl(), u.clone(), u.clone()]),
            [nat_type(), ty.clone(), ty.clone(), smul_inst],
        ),
    )?;
    let rfl_q = Expr::app(c(EQ_REFL.get(), vec![Level::succ(u.clone())]), q);
    let id = Nat::small(get_prime(g)?.nat_structs().len());
    let ns = NatStruct::mk(
        id.clone(),
        struct_id,
        ty,
        u,
        nat_module_inst,
        le_inst,
        lt_inst,
        lawful,
        is_preorder,
        ordered_add,
        is_linear,
        arc,
        rfl_q,
        zero,
        to_q_fn,
        add_fn,
        smul_fn,
        PersistentHashMap::<ExprPtr, Nat>::empty().into_obj(),
    );
    modify_with(g, move |s: State| {
        let mut v: Vec<NatStruct> = s.nat_structs().iter().cloned().collect();
        let s = s.with_nat_structs(LArray::new());
        v.push(ns);
        s.with_nat_structs(LArray::from_vec(v))
    });
    Ok(LOption::some(id))
}

/// `getNatStructId? type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getNatStructId?", boxed)]
pub fn get_nat_struct_id_q(g: &mut GoalM<'_>, ty: Expr) -> Res<LOption<Nat>> {
    if !config(g).linarith() {
        return Ok(LOption::none());
    }
    let st = get_prime(g)?;
    if PersistentHashSet::<ExprPtr>::cast_ref(st.forbidden_nat_modules())
        .contains(&ExprPtr::mk(ty.clone()))
    {
        return Ok(LOption::none());
    }
    if is_cutsat_type(g, &ty)? {
        return Ok(LOption::none());
    }
    let st = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(st.nat_type_id_of());
    if let Some(id) = map.find(&ExprPtr::mk(ty.clone())) {
        return Ok(id.clone());
    }
    let id = get_nat_struct_id_q_go_q(g, ty.clone())?;
    let id2 = id.clone();
    modify_with(g, move |s: State| {
        let map = PersistentHashMap::<ExprPtr, LOption<Nat>>::cast_ref(s.nat_type_id_of())
            .clone()
            .insert(ExprPtr::mk(ty), id2);
        s.with_nat_type_id_of(map.into_obj())
    });
    Ok(id)
}

#[allow(dead_code)]
fn _unused(_: TreeSet<Nat>) -> bool {
    TreeSetExt::is_empty(&TreeSet::<Nat>::empty())
}
