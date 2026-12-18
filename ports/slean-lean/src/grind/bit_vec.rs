//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/BitVec.lean`: the bit-vector constant
//! folding propagators. When the arguments of a bit-vector operation are literals in their
//! equivalence classes, the operation's value (computed with the compiled `BitVec` functions) is
//! internalized and asserted equal to the application, through `Grind.eval_congr₁`/`eval_congr₂`.
//!
//! Safe code over the `GoalM` handle and lean-types views; entries from export!.

use crate::grind::handles::{Res, meta};
use crate::name;
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::core::{Sigma, SigmaApi};
use lean_types::init::prelude::{BitVec, BitVecApi, FinApi, Name};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_init::arith::init::data::bit_vec::basic as bv;

name! {
    BIT_VEC = "BitVec",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    EVAL_CONGR1 = "Lean.Grind.eval_congr₁",
    EVAL_CONGR2 = "Lean.Grind.eval_congr₂",
    EQ_REFL = "Eq.refl",
    COMPLEMENT = "Complement.complement",
    CLZ = "BitVec.clz",
    CPOP = "BitVec.cpop",
    MSB = "BitVec.msb",
    TO_NAT = "BitVec.toNat",
    TO_INT = "BitVec.toInt",
    OF_NAT = "BitVec.ofNat",
    OF_INT = "BitVec.ofInt",
    SET_WIDTH = "BitVec.setWidth",
    SIGN_EXTEND = "BitVec.signExtend",
    EXTRACT_LSB_PRIME = "BitVec.extractLsb'",
    EXTRACT_LSB = "BitVec.extractLsb",
    REPLICATE = "BitVec.replicate",
    HAND = "HAnd.hAnd",
    HOR = "HOr.hOr",
    HXOR = "HXor.hXor",
    HAPPEND = "HAppend.hAppend",
    SHIFT_LEFT = "BitVec.shiftLeft",
    USHIFT_RIGHT = "BitVec.ushiftRight",
    SSHIFT_RIGHT = "BitVec.sshiftRight",
    ROTATE_LEFT = "BitVec.rotateLeft",
    ROTATE_RIGHT = "BitVec.rotateRight",
    HSHIFT_LEFT = "HShiftLeft.hShiftLeft",
    HSHIFT_RIGHT = "HShiftRight.hShiftRight",
    GET_LSB_D = "BitVec.getLsbD",
    GET_MSB_D = "BitVec.getMsbD",
    GET_ELEM = "GetElem.getElem",
    INST_GET_ELEM = "BitVec.instGetElemNatBoolLt",
    GET_ELEM_CONGR = "Lean.Grind.getElem_congr",
    W = "w",
}

fn one() -> Level {
    Level::succ(Level::zero())
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn app_fn(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_fn_bang(e)
}

fn app_arg(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_arg_bang(e)
}

/// `e.isAppOfArity n k`.
fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    let mut f = e;
    let mut args = 0;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        args += 1;
    }
    args == k && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.isAppOf n`.
fn is_app_of(e: &Expr, n: &Name) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.getArg! i`.
fn get_arg(e: &Expr, i: usize) -> Expr {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    let n = args.len();
    crate::data::vocab::expr_odb::more_entries::get_arg_bang(
        e,
        &Nat::from_u64(i as u64),
        &Nat::from_u64(n as u64),
    )
}

fn bv_nat(v: &BitVec) -> Nat {
    v.to_fin().val().clone()
}

fn get_bv_value_q(g: &mut GoalM<'_>, r: &Expr) -> Res<Option<(Nat, BitVec)>> {
    let o = crate::meta::lit_values::exports::get_bit_vec_value_q_e(meta(g), r.clone())?;
    Ok(o.get()
        .map(|s: &Sigma<Nat, Obj>| (s.fst().clone(), BitVec::cast_ref(s.snd()).clone())))
}

fn get_nat_value_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Nat>> {
    Ok(
        crate::meta::lit_values::exports::get_nat_value_q(meta(g), e)?
            .get()
            .cloned(),
    )
}

fn get_int_value_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Int>> {
    Ok(
        crate::meta::lit_values::exports::get_int_value_q(meta(g), e.clone())?
            .get()
            .cloned(),
    )
}

/// `mkBVLit n v` (private): the shared numeral `v : BitVec n`.
fn mk_bv_lit(g: &mut GoalM<'_>, n: &Nat, v: &BitVec) -> Res<Expr> {
    let ty = Expr::app(
        Expr::r#const(BIT_VEC.get().clone(), List::nil()),
        crate::data::vocab::expr::mk_nat_lit(n.clone()),
    );
    let lit = crate::meta::app_builder::exports::mk_numeral(meta(g), ty, bv_nat(v))?;
    crate::sym::sym_m::share_common(crate::grind::handles::sym(g), lit)
}

/// `mkBoolLit b` (private).
fn mk_bool_lit(g: &mut GoalM<'_>, b: bool) -> Res<Expr> {
    let n = if b { BOOL_TRUE.get() } else { BOOL_FALSE.get() };
    let e = Expr::r#const(n.clone(), List::nil());
    crate::sym::sym_m::share_common(crate::grind::handles::sym(g), e)
}

fn infer_type(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    crate::grind::meta_calls::infer_type(meta(g), e.clone())
}

fn eq_refl(ty: Expr, b: Expr) -> Expr {
    app_n(
        Expr::r#const(EQ_REFL.get().clone(), List::from_vec(vec![one()])),
        &[ty, b],
    )
}

/// `unaryOp e eval` (private): `e = f a` asserted equal to `eval aRoot`.
fn unary_op(
    g: &mut GoalM<'_>,
    e: &Expr,
    eval: impl FnOnce(&mut GoalM<'_>, &Expr) -> Res<Option<Expr>>,
) -> Res<()> {
    let a = app_arg(e);
    let a_root = crate::grind::goal_types::get_root(g, &a)?;
    let Some(b) = eval(g, &a_root)? else {
        return Ok(());
    };
    crate::grind::internalize::internalize_impl(
        g,
        b.clone(),
        Nat::small(0),
        lean_types::Option::none(),
    )?;
    let e_type = infer_type(g, e)?;
    let a_type = infer_type(g, &a)?;
    let c = Expr::r#const(
        EVAL_CONGR1.get().clone(),
        List::from_vec(vec![one(), one()]),
    );
    let proof = app_n(
        c,
        &[
            a_type,
            e_type.clone(),
            app_fn(e),
            a.clone(),
            a_root.clone(),
            b.clone(),
        ],
    );
    let h = crate::grind::proof::mk_eq_proof(g, a, a_root)?;
    let proof = app_n(proof, &[h, eq_refl(e_type, b.clone())]);
    crate::grind::goal_types::push_eq(g, e.clone(), b, proof)
}

/// `binOp e eval` (private): `e = f a₁ a₂` asserted equal to `eval r₁ r₂`.
fn bin_op(
    g: &mut GoalM<'_>,
    e: &Expr,
    eval: impl FnOnce(&mut GoalM<'_>, &Expr, &Expr) -> Res<Option<Expr>>,
) -> Res<()> {
    let a2 = app_arg(e);
    let a1 = app_arg(&app_fn(e));
    let r1 = crate::grind::goal_types::get_root(g, &a1)?;
    let r2 = crate::grind::goal_types::get_root(g, &a2)?;
    let Some(b) = eval(g, &r1, &r2)? else {
        return Ok(());
    };
    crate::grind::internalize::internalize_impl(
        g,
        b.clone(),
        Nat::small(0),
        lean_types::Option::none(),
    )?;
    let e_type = infer_type(g, e)?;
    let t1 = infer_type(g, &a1)?;
    let t2 = infer_type(g, &a2)?;
    let c = Expr::r#const(
        EVAL_CONGR2.get().clone(),
        List::from_vec(vec![one(), one(), one()]),
    );
    let proof = app_n(
        c,
        &[
            t1,
            t2,
            e_type.clone(),
            app_fn(&app_fn(e)),
            a1.clone(),
            r1.clone(),
            a2.clone(),
            r2.clone(),
            b.clone(),
        ],
    );
    let h1 = crate::grind::proof::mk_eq_proof(g, a1, r1)?;
    let h2 = crate::grind::proof::mk_eq_proof(g, a2, r2)?;
    let proof = app_n(proof, &[h1, h2, eq_refl(e_type, b.clone())]);
    crate::grind::goal_types::push_eq(g, e.clone(), b, proof)
}

/// `unaryBV declName arity op e` (private, inlined).
fn unary_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    arity: usize,
    op: impl FnOnce(&Nat, &BitVec) -> BitVec,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, arity) {
        return Ok(());
    }
    unary_op(g, e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        let w = op(&n, &v);
        Ok(Some(mk_bv_lit(g, &n, &w)?))
    })
}

/// v4.37's `isSafeBitVecWidth w` guard of the evaluating propagators (`true` before v4.37).
fn safe_width(w: &Nat) -> bool {
    crate::env::safe_exponentiation::is_safe_bit_vec_width(w)
}

/// v4.37's `checkShiftLeft v.toNat i` guard of left shifts (`true` before v4.37 and for the other
/// shifts).
fn safe_left_shift(g: &mut GoalM<'_>, is_left_shift: bool, v: &BitVec, i: &Nat) -> Res<bool> {
    {
        if !is_left_shift {
            return Ok(true);
        }
        crate::env::safe_exponentiation::check_shift_left(
            crate::grind::handles::core(g),
            &bv_nat(v),
            i.clone(),
            true,
        )
    }
}

/// `extendBV declName op e` (private, inlined): the width `m` is the application's first explicit
/// argument.
fn extend_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    op: impl FnOnce(&Nat, &Nat, &BitVec) -> BitVec,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, 3) {
        return Ok(());
    }
    let Some(m) = get_nat_value_q(g, &get_arg(e, 1))? else {
        return Ok(());
    };
    if !safe_width(&m) {
        return Ok(());
    }
    unary_op(g, e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        let w = op(&n, &m, &v);
        Ok(Some(mk_bv_lit(g, &m, &w)?))
    })
}

/// `extractBV declName op e` (private, inlined).
fn extract_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    width: impl Fn(&Nat, &Nat) -> Nat,
    op: impl FnOnce(&Nat, &Nat, &Nat, &BitVec) -> (Nat, BitVec),
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, 4) {
        return Ok(());
    }
    let Some(i) = get_nat_value_q(g, &get_arg(e, 1))? else {
        return Ok(());
    };
    let Some(j) = get_nat_value_q(g, &get_arg(e, 2))? else {
        return Ok(());
    };
    if !safe_width(&width(&i, &j)) {
        return Ok(());
    }
    unary_op(g, e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        let (m, w) = op(&n, &i, &j, &v);
        Ok(Some(mk_bv_lit(g, &m, &w)?))
    })
}

/// `binBV declName arity op e` (private, inlined): both arguments of the same width.
fn bin_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    arity: usize,
    op: impl FnOnce(&Nat, &BitVec, &BitVec) -> BitVec,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, arity) {
        return Ok(());
    }
    bin_op(g, e, |g, r1, r2| {
        let Some((n1, v1)) = get_bv_value_q(g, r1)? else {
            return Ok(None);
        };
        let Some((n2, v2)) = get_bv_value_q(g, r2)? else {
            return Ok(None);
        };
        if n1 != n2 {
            return Ok(None);
        }
        let w = op(&n1, &v1, &v2);
        Ok(Some(mk_bv_lit(g, &n1, &w)?))
    })
}

/// `shiftBV declName arity op e` (private, inlined): a bit vector and a natural number.
fn shift_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    arity: usize,
    is_left_shift: bool,
    op: impl FnOnce(&Nat, &BitVec, &Nat) -> BitVec,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, arity) {
        return Ok(());
    }
    bin_op(g, e, |g, r1, r2| {
        let Some((n, v)) = get_bv_value_q(g, r1)? else {
            return Ok(None);
        };
        let Some(i) = get_nat_value_q(g, r2)? else {
            return Ok(None);
        };
        if !safe_left_shift(g, is_left_shift, &v, &i)? {
            return Ok(None);
        }
        let w = op(&n, &v, &i);
        Ok(Some(mk_bv_lit(g, &n, &w)?))
    })
}

/// `getBitBV declName op e` (private, inlined): a bit of a bit vector.
fn get_bit_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    op: impl FnOnce(&Nat, &BitVec, &Nat) -> bool,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, 3) {
        return Ok(());
    }
    bin_op(g, e, |g, r1, r2| {
        let Some((n, v)) = get_bv_value_q(g, r1)? else {
            return Ok(None);
        };
        let Some(i) = get_nat_value_q(g, r2)? else {
            return Ok(None);
        };
        let b = op(&n, &v, &i);
        Ok(Some(mk_bool_lit(g, b)?))
    })
}

/// `hShiftBV declName op e` (private, inlined): a shift by a natural number or a bit vector.
fn h_shift_bv(
    g: &mut GoalM<'_>,
    e: &Expr,
    decl_name: &Name,
    is_left_shift: bool,
    op: impl FnOnce(&Nat, &BitVec, &Nat) -> BitVec,
) -> Res<()> {
    if !is_app_of_arity(e, decl_name, 6) {
        return Ok(());
    }
    bin_op(g, e, |g, r1, r2| {
        let Some((n, v)) = get_bv_value_q(g, r1)? else {
            return Ok(None);
        };
        let amount = if let Some(i) = get_nat_value_q(g, r2)? {
            i
        } else if let Some((_, w)) = get_bv_value_q(g, r2)? {
            bv_nat(&w)
        } else {
            return Ok(None);
        };
        if !safe_left_shift(g, is_left_shift, &v, &amount)? {
            return Ok(None);
        }
        let w = op(&n, &v, &amount);
        Ok(Some(mk_bv_lit(g, &n, &w)?))
    })
}

/// `propagateBVNot e`: `~~~` on a literal.
#[lean_obj::builtin_grind_propagator(
    "Complement.complement",
    decl = "Lean.Meta.Grind.propagateBVNot",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:136",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVNot", boxed)]
pub fn propagate_bv_not(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    unary_bv(g, &e, COMPLEMENT.get(), 3, |n, v| bv::not(n, v))
}

/// `propagateBVClz e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.clz",
    decl = "Lean.Meta.Grind.propagateBVClz",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:138",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVClz", boxed)]
pub fn propagate_bv_clz(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `BitVec.clz` is noncomputable; compiled code runs `BitVec.clzFast` (`@[csimp]`).
    unary_bv(g, &e, CLZ.get(), 2, |n, v| bv::clz_fast(n, v))
}

/// `propagateBVCpop e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.cpop",
    decl = "Lean.Meta.Grind.propagateBVCpop",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:139",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVCpop", boxed)]
pub fn propagate_bv_cpop(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    unary_bv(g, &e, CPOP.get(), 2, |n, v| bv::cpop(n.clone(), v))
}

/// `propagateBVMsb e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.msb",
    decl = "Lean.Meta.Grind.propagateBVMsb",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:141",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVMsb", boxed)]
pub fn propagate_bv_msb(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !is_app_of_arity(&e, MSB.get(), 2) {
        return Ok(());
    }
    unary_op(g, &e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        Ok(Some(mk_bool_lit(g, bv::msb(&n, &v))?))
    })
}

/// `propagateBVToNat e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.toNat",
    decl = "Lean.Meta.Grind.propagateBVToNat",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:147",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVToNat", boxed)]
pub fn propagate_bv_to_nat(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !is_app_of_arity(&e, TO_NAT.get(), 2) {
        return Ok(());
    }
    unary_op(g, &e, |g, r| {
        let Some((_, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        let lit = crate::data::vocab::expr::mk_nat_lit(bv_nat(&v));
        Ok(Some(crate::sym::sym_m::share_common(
            crate::grind::handles::sym(g),
            lit,
        )?))
    })
}

/// `propagateBVToInt e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.toInt",
    decl = "Lean.Meta.Grind.propagateBVToInt",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:153",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVToInt", boxed)]
pub fn propagate_bv_to_int(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !is_app_of_arity(&e, TO_INT.get(), 2) {
        return Ok(());
    }
    unary_op(g, &e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        let lit = crate::data::vocab::expr3::mk_int_lit(&bv::to_int(&n, v));
        Ok(Some(crate::sym::sym_m::share_common(
            crate::grind::handles::sym(g),
            lit,
        )?))
    })
}

/// `propagateBVOfNat e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.ofNat",
    decl = "Lean.Meta.Grind.propagateBVOfNat",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:159",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVOfNat", boxed)]
pub fn propagate_bv_of_nat(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    if !is_app_of_arity(&e, OF_NAT.get(), 2) {
        return Ok(());
    }
    let Some(w) = get_nat_value_q(g, &get_arg(&e, 0))? else {
        return Ok(());
    };
    if !safe_width(&w) {
        return Ok(());
    }
    unary_op(g, &e, |g, r| {
        let Some(n) = get_nat_value_q(g, r)? else {
            return Ok(None);
        };
        let v = slean_init::core_data::init::prelude::bit_vec_of_nat(&w, &n);
        Ok(Some(mk_bv_lit(g, &w, &v)?))
    })
}

/// `propagateBVOfInt e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.ofInt",
    decl = "Lean.Meta.Grind.propagateBVOfInt",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:166",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVOfInt", boxed)]
pub fn propagate_bv_of_int(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    if !is_app_of_arity(&e, OF_INT.get(), 2) {
        return Ok(());
    }
    let Some(w) = get_nat_value_q(g, &get_arg(&e, 0))? else {
        return Ok(());
    };
    if !safe_width(&w) {
        return Ok(());
    }
    unary_op(g, &e, |g, r| {
        let Some(i) = get_int_value_q(g, r)? else {
            return Ok(None);
        };
        let v = bv::of_int(&w, &i);
        Ok(Some(mk_bv_lit(g, &w, &v)?))
    })
}

/// `propagateBVSetWidth e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.setWidth",
    decl = "Lean.Meta.Grind.propagateBVSetWidth",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:173",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVSetWidth", boxed)]
pub fn propagate_bv_set_width(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    extend_bv(g, &e, SET_WIDTH.get(), |n, m, v| bv::set_width(n, m, v))
}

/// `propagateBVSignExtend e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.signExtend",
    decl = "Lean.Meta.Grind.propagateBVSignExtend",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:174",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVSignExtend", boxed)]
pub fn propagate_bv_sign_extend(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    extend_bv(g, &e, SIGN_EXTEND.get(), |n, m, v| {
        bv::sign_extend(n, m, v.clone())
    })
}

/// `propagateBVExtractLsb' e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.extractLsb'",
    decl = "Lean.Meta.Grind.propagateBVExtractLsb'",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:176",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVExtractLsb'", boxed)]
pub fn propagate_bv_extract_lsb_prime(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    extract_bv(
        g,
        &e,
        EXTRACT_LSB_PRIME.get(),
        |_, len| len.clone(),
        |n, start, len, v| (len.clone(), bv::extract_lsb_prime(n, start, len, v)),
    )
}

/// `propagateBVExtractLsb e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.extractLsb",
    decl = "Lean.Meta.Grind.propagateBVExtractLsb",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:178",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVExtractLsb", boxed)]
pub fn propagate_bv_extract_lsb(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    extract_bv(
        g,
        &e,
        EXTRACT_LSB.get(),
        |hi, lo| hi.sub(lo).add(&Nat::small(1)),
        |n, hi, lo, v| {
            (
                hi.sub(lo).add(&Nat::small(1)),
                bv::extract_lsb(n, hi, lo, v),
            )
        },
    )
}

/// `propagateBVReplicate e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.replicate",
    decl = "Lean.Meta.Grind.propagateBVReplicate",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:181",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVReplicate", boxed)]
pub fn propagate_bv_replicate(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    if !is_app_of_arity(&e, REPLICATE.get(), 3) {
        return Ok(());
    }
    let Some(i) = get_nat_value_q(g, &get_arg(&e, 1))? else {
        return Ok(());
    };
    unary_op(g, &e, |g, r| {
        let Some((n, v)) = get_bv_value_q(g, r)? else {
            return Ok(None);
        };
        if !safe_width(&n.mul(&i)) {
            return Ok(None);
        }
        let w = bv::replicate(&n, &i, &v);
        Ok(Some(mk_bv_lit(g, &n.mul(&i), &w)?))
    })
}

/// `propagateBVAnd e`.
#[lean_obj::builtin_grind_propagator(
    "HAnd.hAnd",
    decl = "Lean.Meta.Grind.propagateBVAnd",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:188",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVAnd", boxed)]
pub fn propagate_bv_and(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    bin_bv(g, &e, HAND.get(), 6, |n, a, b| bv::and(n, a, b))
}

/// `propagateBVOr e`.
#[lean_obj::builtin_grind_propagator(
    "HOr.hOr",
    decl = "Lean.Meta.Grind.propagateBVOr",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:189",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVOr", boxed)]
pub fn propagate_bv_or(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    bin_bv(g, &e, HOR.get(), 6, |n, a, b| bv::or(n, a, b))
}

/// `propagateBVXor e`.
#[lean_obj::builtin_grind_propagator(
    "HXor.hXor",
    decl = "Lean.Meta.Grind.propagateBVXor",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:190",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVXor", boxed)]
pub fn propagate_bv_xor(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    bin_bv(g, &e, HXOR.get(), 6, |n, a, b| bv::xor(n, a, b))
}

/// `propagateBVAppend e`.
#[lean_obj::builtin_grind_propagator(
    "HAppend.hAppend",
    decl = "Lean.Meta.Grind.propagateBVAppend",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:192",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVAppend", boxed)]
pub fn propagate_bv_append(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `isSafeBitVecWidth` guard is `safe_width` (`if_else_ge_4_37!`).
    if !is_app_of_arity(&e, HAPPEND.get(), 6) {
        return Ok(());
    }
    let ty = infer_type(g, &e)?;
    if !is_app_of(&ty, BIT_VEC.get()) {
        return Ok(());
    }
    bin_op(g, &e, |g, r1, r2| {
        let Some((n1, v1)) = get_bv_value_q(g, r1)? else {
            return Ok(None);
        };
        let Some((n2, v2)) = get_bv_value_q(g, r2)? else {
            return Ok(None);
        };
        if !safe_width(&n1.add(&n2)) {
            return Ok(None);
        }
        let w = bv::append(&n1, &n2, &v1, &v2);
        Ok(Some(mk_bv_lit(g, &n1.add(&n2), &w)?))
    })
}

/// `propagateBVShiftLeft e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.shiftLeft",
    decl = "Lean.Meta.Grind.propagateBVShiftLeft",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:200",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVShiftLeft", boxed)]
pub fn propagate_bv_shift_left(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `checkShiftLeft` guard is `safe_left_shift` (`if_else_ge_4_37!`).
    shift_bv(g, &e, SHIFT_LEFT.get(), 3, true, |n, v, i| {
        bv::shift_left(n, v, i)
    })
}

/// `propagateBVUShiftRight e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.ushiftRight",
    decl = "Lean.Meta.Grind.propagateBVUShiftRight",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:202",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVUShiftRight", boxed)]
pub fn propagate_bv_ushift_right(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    shift_bv(g, &e, USHIFT_RIGHT.get(), 3, false, |n, v, i| {
        bv::ushift_right(n, v, i)
    })
}

/// `propagateBVSShiftRight e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.sshiftRight",
    decl = "Lean.Meta.Grind.propagateBVSShiftRight",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:204",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVSShiftRight", boxed)]
pub fn propagate_bv_sshift_right(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    shift_bv(g, &e, SSHIFT_RIGHT.get(), 3, false, |n, v, i| {
        bv::sshift_right(n, v.clone(), i)
    })
}

/// `propagateBVRotateLeft e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.rotateLeft",
    decl = "Lean.Meta.Grind.propagateBVRotateLeft",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:206",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVRotateLeft", boxed)]
pub fn propagate_bv_rotate_left(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    shift_bv(g, &e, ROTATE_LEFT.get(), 3, false, |n, v, i| {
        bv::rotate_left(n, v, i)
    })
}

/// `propagateBVRotateRight e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.rotateRight",
    decl = "Lean.Meta.Grind.propagateBVRotateRight",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:208",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVRotateRight", boxed)]
pub fn propagate_bv_rotate_right(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    shift_bv(g, &e, ROTATE_RIGHT.get(), 3, false, |n, v, i| {
        bv::rotate_right(n, v, i)
    })
}

/// `propagateBVHShiftLeft e` (`<<<`: `BitVec.shiftLeft`).
#[lean_obj::builtin_grind_propagator(
    "HShiftLeft.hShiftLeft",
    decl = "Lean.Meta.Grind.propagateBVHShiftLeft",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:224",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVHShiftLeft", boxed)]
pub fn propagate_bv_h_shift_left(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    // v4.37's `checkShiftLeft` guard is `safe_left_shift` (`if_else_ge_4_37!`).
    h_shift_bv(g, &e, HSHIFT_LEFT.get(), true, |n, v, i| {
        bv::shift_left(n, v, i)
    })
}

/// `propagateBVHShiftRight e` (`>>>`: `BitVec.ushiftRight`).
#[lean_obj::builtin_grind_propagator(
    "HShiftRight.hShiftRight",
    decl = "Lean.Meta.Grind.propagateBVHShiftRight",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:226",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVHShiftRight", boxed)]
pub fn propagate_bv_h_shift_right(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    h_shift_bv(g, &e, HSHIFT_RIGHT.get(), false, |n, v, i| {
        bv::ushift_right(n, v, i)
    })
}

/// `propagateBVGetLsbD e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.getLsbD",
    decl = "Lean.Meta.Grind.propagateBVGetLsbD",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:229",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVGetLsbD", boxed)]
pub fn propagate_bv_get_lsb_d(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    get_bit_bv(g, &e, GET_LSB_D.get(), |n, v, i| bv::get_lsb_d(n, v, i))
}

/// `propagateBVGetMsbD e`.
#[lean_obj::builtin_grind_propagator(
    "BitVec.getMsbD",
    decl = "Lean.Meta.Grind.propagateBVGetMsbD",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:230",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVGetMsbD", boxed)]
pub fn propagate_bv_get_msb_d(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    get_bit_bv(g, &e, GET_MSB_D.get(), |n, v, i| bv::get_msb_d(n, v, i))
}

/// `propagateBVGetElem e`: `x[i]` for a literal bit vector `x` and index `i`.
#[lean_obj::builtin_grind_propagator(
    "GetElem.getElem",
    decl = "Lean.Meta.Grind.propagateBVGetElem",
    lean_src = "Lean/Meta/Tactic/Grind/BitVec.lean:232",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBVGetElem", boxed)]
pub fn propagate_bv_get_elem(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some(args) = crate::meta::expr_match::safe::app_args(&e, GET_ELEM.get(), 8) else {
        return Ok(());
    };
    let (f, _) = crate::meta::expr_match::safe::spine(&e);
    let (coll, idx, elem, valid, inst, x, i, w) = (
        &args[0], &args[1], &args[2], &args[3], &args[4], &args[5], &args[6], &args[7],
    );
    if !is_app_of(inst, INST_GET_ELEM.get()) {
        return Ok(());
    }
    let i_root = crate::grind::goal_types::get_root(g, i)?;
    let Some(iv) = get_nat_value_q(g, &i_root)? else {
        return Ok(());
    };
    let x_root = crate::grind::goal_types::get_root(g, x)?;
    let Some((n, v)) = get_bv_value_q(g, &x_root)? else {
        return Ok(());
    };
    if iv >= n {
        return Ok(());
    }
    let b = mk_bool_lit(g, bv::get_lsb_d(&n, &v, &iv))?;
    crate::grind::internalize::internalize_impl(
        g,
        b.clone(),
        Nat::small(0),
        lean_types::Option::none(),
    )?;
    let dom = crate::data::vocab::expr2::head_beta(app_n(
        valid.clone(),
        &[x_root.clone(), i_root.clone()],
    ));
    let h3 = Expr::lam(
        W.get().clone(),
        dom,
        eq_refl(elem.clone(), b.clone()),
        BinderInfo::Default,
    );
    let us = match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    };
    let proof = app_n(
        Expr::r#const(GET_ELEM_CONGR.get().clone(), us),
        &[
            coll.clone(),
            idx.clone(),
            elem.clone(),
            valid.clone(),
            inst.clone(),
            x.clone(),
        ],
    );
    let proof = app_n(
        proof,
        &[
            x_root.clone(),
            i.clone(),
            i_root.clone(),
            w.clone(),
            b.clone(),
        ],
    );
    let hx = crate::grind::proof::mk_eq_proof(g, x.clone(), x_root)?;
    let hi = crate::grind::proof::mk_eq_proof(g, i.clone(), i_root)?;
    let proof = app_n(proof, &[hx, hi, h3]);
    crate::grind::goal_types::push_eq(g, e, b, proof)
}

/// `getBV? x` (private, `BitVec.lean`): `getBitVecValue? (← getRoot x)`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.BitVec.0.Lean.Meta.Grind.getBV?", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_bv_q(g: &mut GoalM<'_>, x: Expr) -> Res<lean_types::Option<Sigma<Nat, Obj>>> {
    let r = crate::grind::goal_types::get_root(g, &x)?;
    crate::meta::lit_values::exports::get_bit_vec_value_q_e(meta(g), r)
}
