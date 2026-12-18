//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/Normalize/AC.lean` (Copyright (c) 2025
//! Lean FRO, LLC, Apache 2.0): `bv_ac_nf`'s canonicalization of the two sides of an equation
//! over an associative-commutative operator (bitvector multiplication), sharing their common
//! factors, proved by `ac_rfl`.
//!
//! `VarStateM := StateT VarState SymM` is plain Rust here (its state never leaves
//! `canonicalizeWithSharing`); the coefficient maps are sorted by variable before they become
//! terms, so their layout is not observable. The derived `BEq`/`Repr` instances of `Op` and
//! `bvAcNormalizePass` stay compiled.

use crate::core::rt::message::{MessageData, indent_expr, of_expr, of_str};
use crate::core::rt::trace::{MetaStack, default_trace_result, trace, with_trace_node};
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::monad::{MetaM, SimpM};
use lean_types::prelude::*;
use std::collections::BTreeMap;

type Res<T> = Result<T, Exception>;

crate::name! {
    BITVEC = "BitVec",
    BITVEC_INST_MUL = "BitVec.instMul",
    INST_HMUL = "instHMul",
    BITVEC_OF_NAT = "BitVec.ofNat",
    HMUL = "HMul.hMul",
    BEQ_BEQ = "BEq.beq",
    EQ = "Eq",
    META_TACTIC_BV = "Meta.Tactic.bv",
}

fn c(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

fn cl(n: &Name, ls: &[Level]) -> Expr {
    let l = ls.iter().rev().fold(lean_types::List::nil(), |l, u| {
        lean_types::List::cons(u.clone(), l)
    });
    Expr::r#const(n.clone(), l)
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

/// `BitVec.mkType w`.
pub fn mk_type(w: &Expr) -> Expr {
    Expr::app(c(BITVEC.get()), w.clone())
}

/// `BitVec.mkInstMul w`.
pub fn mk_inst_mul(w: &Expr) -> Expr {
    Expr::app(c(BITVEC_INST_MUL.get()), w.clone())
}

/// `BitVec.mkInstHMul w`.
pub fn mk_inst_hmul(w: &Expr) -> Expr {
    app(
        cl(INST_HMUL.get(), &[Level::zero()]),
        &[&mk_type(w), &mk_inst_mul(w)],
    )
}

/// `mkBitVecLit w n`.
pub fn mk_bit_vec_lit(w: &Expr, n: &Nat) -> Expr {
    app(
        c(BITVEC_OF_NAT.get()),
        &[w, &crate::data::vocab::expr::mk_nat_lit(n.clone())],
    )
}

/// `Op`: the operator canonicalized with respect to (`mul w`), as its width.
#[derive(Clone)]
struct Op {
    w: Expr,
}

impl Op {
    /// `Op.ofExpr? e` (a `match_expr` outside `do`: no instantiation).
    fn of_expr_q(e: &Expr) -> Option<Op> {
        let (h, args) = spine(e);
        let a = app_of(&h, &args, HMUL.get(), 4)?;
        let (h2, args2) = spine(&a[0]);
        let b = app_of(&h2, &args2, BITVEC.get(), 1)?;
        Some(Op { w: b[0].clone() })
    }

    /// `Op.ofApp2? e`: `op x y`'s operator.
    fn of_app2_q(e: &Expr) -> Option<Op> {
        let ExprView::App { r#fn, .. } = e.view() else {
            return None;
        };
        let ExprView::App { r#fn: op, .. } = r#fn.view() else {
            return None;
        };
        Op::of_expr_q(op)
    }

    /// `Op.toExpr op`.
    fn to_expr(&self) -> Expr {
        let bv = mk_type(&self.w);
        let inst = mk_inst_hmul(&self.w);
        app(
            cl(HMUL.get(), &[Level::zero(), Level::zero(), Level::zero()]),
            &[&bv, &bv, &bv, &inst],
        )
    }

    /// `Op.neutralElement op`.
    fn neutral_element(&self) -> Expr {
        mk_bit_vec_lit(&self.w, &Nat::small(1))
    }

    /// `Op.isSameKind op op'`.
    fn is_same_kind(&self, op: &Expr) -> bool {
        Op::of_expr_q(op).is_some()
    }

    /// The derived `BEq Op`: the widths, by `Expr` equality.
    fn beq(&self, o: &Op) -> bool {
        slean_leanobj::expr_eq::expr_eqv(&self.w, &o.w)
    }

    /// `toMessageData op` (`m!"{toExpr op}"`).
    fn msg(&self) -> MessageData {
        of_expr(&self.to_expr())
    }
}

/// `VarStateM`'s state: the atoms, by index.
struct VarState {
    exprs: Vec<Expr>,
}

impl VarState {
    /// `VarStateM.exprToVar e`.
    fn expr_to_var(&mut self, e: &Expr) -> usize {
        if let Some(i) = self
            .exprs
            .iter()
            .position(|x| slean_leanobj::expr_eq::expr_eqv(x, e))
        {
            return i;
        }
        self.exprs.push(e.clone());
        self.exprs.len() - 1
    }
}

type Coefficients = BTreeMap<usize, Nat>;

/// `VarStateM.computeCoefficients op e`.
fn compute_coefficients(
    d: &mut SimpM<'_>,
    s: &mut VarState,
    op: &Op,
    e: &Expr,
) -> Res<Coefficients> {
    let mut coeff = Coefficients::new();
    go(d, s, op, &mut coeff, e)?;
    Ok(coeff)
}

fn incr_var(s: &mut VarState, coeff: &mut Coefficients, e: &Expr) {
    let idx = s.expr_to_var(e);
    let n = coeff
        .get(&idx)
        .cloned()
        .unwrap_or_else(|| Nat::small(0))
        .add(&Nat::small(1));
    coeff.insert(idx, n);
}

/// `VarStateM.computeCoefficients.go coeff e`.
fn go(d: &mut SimpM<'_>, s: &mut VarState, op: &Op, coeff: &mut Coefficients, e: &Expr) -> Res<()> {
    // `AC.bin op' x y`: `.app (.app op' x) y`.
    if let ExprView::App { r#fn, arg: y } = e.view()
        && let ExprView::App { r#fn: op2, arg: x } = r#fn.view()
    {
        if op.is_same_kind(op2) {
            go(d, s, op, coeff, x)?;
            go(d, s, op, coeff, y)?;
            return Ok(());
        }
        let (op2, x, y) = (op2.clone(), x.clone(), y.clone());
        trace(d, META_TACTIC_BV.get(), || {
            let m = compose(of_str("Found binary operation '"), of_expr(&op2));
            let m = compose(compose(m, of_str(" ")), of_expr(&x));
            let m = compose(compose(m, of_str(" ")), of_expr(&y));
            let m = compose(compose(m, of_str("', expected '")), op.msg());
            compose(m, of_str("'.Treating as atom."))
        })?;
        incr_var(s, coeff, e);
        return Ok(());
    }
    incr_var(s, coeff, e);
    Ok(())
}

/// `SharedCoefficients.compute x y`: the common factors, and what is left of each side.
fn shared_coefficients(
    x: Coefficients,
    y: Coefficients,
) -> (Coefficients, Coefficients, Coefficients) {
    let swapped = x.len() > y.len();
    let (mut x, mut y) = if swapped { (y, x) } else { (x, y) };
    let mut common = Coefficients::new();
    for (idx, xc) in &x {
        if let Some(yc) = y.get(idx) {
            common.insert(*idx, if xc <= yc { xc.clone() } else { yc.clone() });
        }
    }
    for (idx, cc) in &common {
        if let Some(v) = x.get_mut(idx) {
            *v = v.sub(cc);
        }
        if let Some(v) = y.get_mut(idx) {
            *v = v.sub(cc);
        }
    }
    let (x, y) = if swapped { (y, x) } else { (x, y) };
    (common, x, y)
}

/// `CoefficientsMap.toExpr coeff op`: the product of the atoms, by variable.
fn coefficients_to_expr(s: &VarState, coeff: &Coefficients, op: &Op) -> Option<Expr> {
    let mut acc: Option<Expr> = None;
    for (var, cnt) in coeff {
        let expr = s.exprs[*var].clone();
        let n = cnt.to_u64().unwrap_or(u64::MAX);
        for _ in 0..n {
            acc = Some(match acc {
                None => expr.clone(),
                Some(a) => app(op.to_expr(), &[&a, &expr]),
            });
        }
    }
    acc
}

/// `Option.merge (mkApp2 op.toExpr) a b`.
fn merge(op: &Op, a: Option<Expr>, b: Option<Expr>) -> Option<Expr> {
    match (a, b) {
        (None, b) => b,
        (a, None) => a,
        (Some(a), Some(b)) => Some(app(op.to_expr(), &[&a, &b])),
    }
}

/// `proveEqualityByAC x y`: `x = y` by `ac_rfl`.
pub fn prove_equality_by_ac(m: &mut MetaM<'_>, x: &Expr, y: &Expr) -> Res<Expr> {
    use crate::meta::basic::MetaOps;
    let expected = crate::meta::app_builder::exports::mk_eq(m, x.clone(), y.clone())?;
    let proof = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(expected),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        lean_types::init::prelude::Name::anonymous(),
    )?;
    let id = crate::data::vocab::expr::mvar_id_bang(&proof);
    crate::tactic::meta::tactic::ac::exports::rewrite_unnormalized_refl(m, id)?;
    Ok(m.instantiate_mvars(proof))
}

/// `canonicalizeWithSharing P lhs rhs`.
pub fn canonicalize_with_sharing(d: &mut SimpM<'_>, p: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let (p, lhs, rhs) = (p.clone(), lhs.clone(), rhs.clone());
    with_trace_node(
        d,
        META_TACTIC_BV.get(),
        default_trace_result,
        |_, _| Ok(of_str("canonicalizeWithSharing")),
        move |d| canonicalize_body(d, &p, &lhs, &rhs),
        false,
        "",
    )
}

fn canonicalize_body(d: &mut SimpM<'_>, p: &Expr, lhs: &Expr, rhs: &Expr) -> Res<R> {
    let rfl = || R::rfl(false, false);
    trace(d, META_TACTIC_BV.get(), || {
        compose(
            of_str("Canonicalizing: "),
            indent_expr(&app(p.clone(), &[lhs, rhs])),
        )
    })?;
    let Some(op) = Op::of_app2_q(lhs) else {
        trace(d, META_TACTIC_BV.get(), || {
            compose(of_str("Failed to recognize operation: "), indent_expr(lhs))
        })?;
        return Ok(rfl());
    };
    let Some(op2) = Op::of_app2_q(rhs) else {
        trace(d, META_TACTIC_BV.get(), || {
            compose(of_str("Failed to recognize operation: "), indent_expr(rhs))
        })?;
        return Ok(rfl());
    };
    if !op.beq(&op2) {
        trace(d, META_TACTIC_BV.get(), || {
            let m = compose(
                of_str("Operations mismatch:\n      the left-hand-side has operation "),
                op.msg(),
            );
            let m = compose(compose(m, of_str("\n        ")), indent_expr(lhs));
            let m = compose(
                compose(m, of_str("\n      but the right-hand-side has operation ")),
                op2.msg(),
            );
            compose(compose(m, of_str("\n        ")), indent_expr(rhs))
        })?;
        return Ok(rfl());
    }
    trace(d, META_TACTIC_BV.get(), || {
        compose(
            compose(
                of_str("Canonicalizing with respect to operation: '"),
                op.msg(),
            ),
            of_str("'."),
        )
    })?;
    let mut s = VarState { exprs: Vec::new() };
    let l_coeff = compute_coefficients(d, &mut s, &op, lhs)?;
    let r_coeff = compute_coefficients(d, &mut s, &op, rhs)?;
    let (common, l_coeff, r_coeff) = shared_coefficients(l_coeff, r_coeff);
    let common_expr = coefficients_to_expr(&s, &common, &op);
    let l_new = coefficients_to_expr(&s, &l_coeff, &op);
    let r_new = coefficients_to_expr(&s, &r_coeff, &op);
    let l_new = merge(&op, common_expr.clone(), l_new).unwrap_or_else(|| op.neutral_element());
    let r_new = merge(&op, common_expr, r_new).unwrap_or_else(|| op.neutral_element());
    let old_expr = app(p.clone(), &[lhs, rhs]);
    let new_expr = app(p.clone(), &[&l_new, &r_new]);
    if slean_leanobj::expr_eq::expr_eqv(&old_expr, &new_expr) {
        return Ok(rfl());
    }
    let proof = prove_equality_by_ac(d.meta_m_mut(), &old_expr, &new_expr)?;
    let shared = crate::sym::sym_m::share(d.inner_mut().inner_mut(), new_expr)?;
    Ok(R::step(shared, proof, false, false))
}

/// `bvAcNfpost e`: canonicalize both sides of a `==` or `=`, every result done.
pub fn bv_ac_nfpost(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    Ok(super::basic::with_done_result(bv_ac_nfpost_core(d, e)?))
}

fn bv_ac_nfpost_core(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let t = if matches!(
        crate::data::vocab::expr::get_app_fn(e).view(),
        ExprView::Mvar { .. }
    ) {
        d.meta_m_mut().instantiate_mvars(e.clone())
    } else {
        e.clone()
    };
    let (h, args) = spine(&t);
    if let Some(a) = app_of(&h, &args, BEQ_BEQ.get(), 4) {
        let (ty, inst, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
        trace(d, META_TACTIC_BV.get(), || {
            of_str("bv_ac_nf ✅️ found `BEq.beq`.")
        })?;
        let u = crate::meta::dec_level::exports::get_dec_level(d.meta_m_mut(), ty.clone())?;
        let p = app(cl(BEQ_BEQ.get(), &[u]), &[&ty, &inst]);
        return canonicalize_with_sharing(d, &p, &lhs, &rhs);
    }
    if let Some(a) = app_of(&h, &args, EQ.get(), 3) {
        let (ty, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone());
        trace(d, META_TACTIC_BV.get(), || {
            of_str("bv_ac_nf ✅️ found `Eq`.")
        })?;
        let u = crate::meta::infer_type::exports::get_level(d.meta_m_mut(), ty.clone())?;
        let p = Expr::app(cl(EQ.get(), &[u]), ty);
        return canonicalize_with_sharing(d, &p, &lhs, &rhs);
    }
    Ok(R::rfl(false, false))
}

// ----- C entries (the compiled signatures' argument forms)

/// `BitVec.mkType w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkType")]
pub fn entry_mk_type(w: Expr) -> Expr {
    mk_type(&w)
}

/// `BitVec.mkInstMul w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkInstMul")]
pub fn entry_mk_inst_mul(w: Expr) -> Expr {
    mk_inst_mul(&w)
}

/// `BitVec.mkInstHMul w`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.BitVec.mkInstHMul")]
pub fn entry_mk_inst_hmul(w: Expr) -> Expr {
    mk_inst_hmul(&w)
}

/// `mkBitVecLit w n`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.mkBitVecLit")]
pub fn entry_mk_bit_vec_lit(w: Expr, n: Nat) -> Expr {
    mk_bit_vec_lit(&w, &n)
}

/// `proveEqualityByAC x y`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.proveEqualityByAC", boxed)]
pub fn entry_prove_equality_by_ac(m: &mut MetaM<'_>, x: Expr, y: Expr) -> Res<Expr> {
    prove_equality_by_ac(m, &x, &y)
}

/// `canonicalizeWithSharing P lhs rhs`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.canonicalizeWithSharing", boxed)]
pub fn entry_canonicalize_with_sharing(d: &mut SimpM<'_>, p: Expr, lhs: Expr, rhs: Expr) -> Res<R> {
    canonicalize_with_sharing(d, &p, &lhs, &rhs)
}

/// `bvAcNfpost e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvAcNfpost", boxed)]
pub fn entry_bv_ac_nfpost(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    bv_ac_nfpost(d, &e)
}

// ----- `Op`'s entries (its runtime form is the width: a one-field constructor)

type AcOp = lean_types::lean::meta::tactic::bv_decide::normalize::ac::Op;

/// The width an `Op` holds (`.mul w`: a one-field constructor, the width itself at run time).
fn op_of(op: AcOp) -> Op {
    Op {
        w: <Expr as lean_obj::Value>::from_obj(op.into_obj()),
    }
}

lean_obj::import! {
    /// `Op.instToMessageData._lam_0`, as the instance holds it.
    pap fn op_to_message_data_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_Normalize_Op_instToMessageData___lam__0" / 1;
}

/// `Op.toExpr op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.toExpr")]
pub fn entry_op_to_expr(op: AcOp) -> Expr {
    op_of(op).to_expr()
}

/// `Op.neutralElement op`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.neutralElement")]
pub fn entry_op_neutral_element(op: AcOp) -> Expr {
    op_of(op).neutral_element()
}

/// `Op.isSameKind op op'`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.isSameKind", boxed)]
pub fn entry_op_is_same_kind(op: &AcOp, e: Expr) -> bool {
    op_of(op.clone()).is_same_kind(&e)
}

/// `Op.isSameKind op op'` (the operator unused).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.isSameKind._redArg", boxed)]
pub fn entry_op_is_same_kind_red_arg(e: lean_obj::Obj) -> u8 {
    Op::of_expr_q(&<Expr as lean_obj::Value>::from_obj(e)).is_some() as u8
}

/// `Op.instToMessageData._lam_0 op`: `m!"{toExpr op}"`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.Op.instToMessageData._lam_0")]
pub fn entry_op_to_message_data(op: lean_obj::Obj) -> MessageData {
    Op {
        w: <Expr as lean_obj::Value>::from_obj(op),
    }
    .msg()
}

/// `instance : ToMessageData Op`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.Op.instToMessageData",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.AC"
)]
pub fn inst_to_message_data_op() -> lean_obj::Obj {
    use lean_obj::Value as _;
    op_to_message_data_pap().into_obj()
}

/// `bvAcNormalizePass.run'` (`_lam_1`; src/Lean/Meta/Tactic/BVDecide/Normalize/AC.lean): in the
/// goal's context, `PreProcessM.simpHyps .ac { post := bvAcNfpost } { maxSteps := cfg.maxSteps }`
/// (the methods' `pre` the default `.rfl`), whether some hypothesis changed.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_bv_ac_normalize_run(
    m: &mut lean_types::monad::PreProcessM<'_>,
) -> Result<lean_obj::Obj, Exception> {
    use crate::sym::bv_decide::normalize::basic::{map_hyps, target_mvar_id, with_mvar_context};
    use lean_obj::closure::Closure;
    use lean_types::lean::meta::sym::simp::simp_m::{
        Config, ConfigApi as _, Methods, MethodsApi as _,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessContextApi as _, PreProcessStateApi as _,
    };
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi as _;
    use lean_types::monad::SimpFamily;
    let cfg = m.ctx().config().clone();
    let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
    let pre = Closure::from_monadic_fn::<SimpFamily>(1, |_, _| {
        Ok(lean_obj::Value::into_obj(R::rfl(false, false)))
    });
    let post = Closure::from_monadic_fn::<SimpFamily>(1, |d, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        bv_ac_nfpost(d, &e)
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj)
    });
    let methods = Methods::mk(
        lean_obj::Value::into_obj(pre),
        lean_obj::Value::into_obj(post),
    );
    let g = m.with_state(|s| target_mvar_id(s.target()));
    let changed = with_mvar_context(m, &g, |m| {
        map_hyps(m, |m, hyp| {
            bv_ac_normalize_pass_simp(m, &methods, &config, hyp)
        })
    })?;
    Ok(lean_obj::Obj::boxed(changed as usize))
}

/// `bvAcNormalizePass.simp methods config hyp`: `hyp` simplified with the AC pass's cache
/// (`takeACCache`, `setACCache`).
pub fn bv_ac_normalize_pass_simp(
    m: &mut lean_types::monad::PreProcessM<'_>,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: &lean_types::lean::meta::sym::simp::simp_m::Config,
    hyp: &lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp,
) -> Result<lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp, Exception> {
    use crate::sym::bv_decide::normalize::basic::{PassCache, simp_hyp_cached};
    simp_hyp_cached(m, PassCache::Ac, methods, config, hyp)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_bvacnormalizepass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass___lam__1___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass", module = "Lean.Meta.Tactic.BVDecide.Normalize.AC")] pub c_l_lean_meta_tactic_bvdecide_normalize_bvacnormalizepass "Lean.Meta.Tactic.BVDecide.Normalize.bvAcNormalizePass" = {
        let v1150_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_bvacnormalizepass_lam_1_boxed_0());
        let v1149_x_1 = s("bv_ac_nf");
        let v1150_x_2 = f_l_lean_name_mkstr1(v1149_x_1.clone());
        ctor(0, [v1150_x_2.clone(), v1150_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ac/derived.rs"]
pub mod derived;
