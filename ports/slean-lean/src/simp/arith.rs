//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Arith/Util.lean`,
//! `src/Lean/Meta/Tactic/Simp/Arith/Nat/Basic.lean`, `src/Lean/Meta/Tactic/Simp/Arith/Nat/Simp.lean`,
//! `src/Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean` and `src/Lean/Meta/Tactic/Simp/Arith/Int/Simp.lean`
//! (Copyright Microsoft Corporation and Amazon.com, Inc. or its affiliates, Apache 2.0) on SAFETY.md's
//! safe API: `simp +arith`'s recognizers and its linear normalization of `Nat` and `Int` terms and
//! constraints, with proofs by reflection. The linear arithmetic itself (`toPoly`, `norm`,
//! `isUnsat`, …) is `Init`'s compiled code; the `ToLinear` translation, the proof terms and the
//! `Int` polynomial helpers defined in Lean are here.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::expr_match::safe::{app_args, app_args_m};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Value};
use lean_types::init::data::int::linear::{
    Expr as IExpr, ExprView as IExprView, Poly as IPoly, PolyView as IPolyView,
};
use lean_types::init::data::nat::internal::linear::{
    Expr as NExpr, ExprCnstr as NCnstr, ExprView as NExprView,
};
use lean_types::lean::meta::k_expr_map::KExprMap;
use slean_init::arith::init::data::nat::internal::linear as nlc;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_NAT = "Nat";
    N_INT = "Int";
    N_OF_NAT = "OfNat.ofNat";
    N_NEG = "Neg.neg";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_NAT_SUCC = "Nat.succ";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_LE = "LE.le";
    N_LT = "LT.lt";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_NOT = "Not";
    N_DVD = "Dvd.dvd";
    N_NAT_ZERO = "Nat.zero";
    N_NAT_ADD = "Nat.add";
    N_ADD = "Add.add";
    N_NAT_MUL = "Nat.mul";
    N_MUL = "Mul.mul";
    N_NAT_LE = "Nat.le";
    N_NAT_LT = "Nat.lt";
    N_INT_NEG = "Int.neg";
    N_INT_ADD = "Int.add";
    N_INT_SUB = "Int.sub";
    N_SUB = "Sub.sub";
    N_INT_MUL = "Int.mul";
    N_INT_LE = "Int.le";
    N_INT_LT = "Int.lt";
    N_FALSE = "False";
    N_TRUE = "True";
    N_EQ_TRANS = "Eq.trans";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    // Nat.Internal.Linear
    N_NL_NUM = "Nat.Internal.Linear.Expr.num";
    N_NL_VAR = "Nat.Internal.Linear.Expr.var";
    N_NL_ADD = "Nat.Internal.Linear.Expr.add";
    N_NL_MULL = "Nat.Internal.Linear.Expr.mulL";
    N_NL_MULR = "Nat.Internal.Linear.Expr.mulR";
    N_NL_CNSTR_MK = "Nat.Internal.Linear.ExprCnstr.mk";
    N_NAT_NOT_LE_EQ = "Nat.not_le_eq";
    N_NAT_NOT_GE_EQ = "Nat.not_ge_eq";
    N_NAT_NOT_LT_EQ = "Nat.not_lt_eq";
    N_NAT_NOT_GT_EQ = "Nat.not_gt_eq";
    // Int.Internal.Linear
    N_IL_NUM = "Int.Internal.Linear.Expr.num";
    N_IL_VAR = "Int.Internal.Linear.Expr.var";
    N_IL_NEG = "Int.Internal.Linear.Expr.neg";
    N_IL_ADD = "Int.Internal.Linear.Expr.add";
    N_IL_SUB = "Int.Internal.Linear.Expr.sub";
    N_IL_MULL = "Int.Internal.Linear.Expr.mulL";
    N_IL_MULR = "Int.Internal.Linear.Expr.mulR";
    N_IP_NUM = "Int.Internal.Linear.Poly.num";
    N_IP_ADD = "Int.Internal.Linear.Poly.add";
    N_INT_NOT_LE_EQ = "Int.not_le_eq";
    N_INT_NOT_GE_EQ = "Int.not_ge_eq";
    N_INT_NOT_LT_EQ = "Int.not_lt_eq";
    N_INT_NOT_GT_EQ = "Int.not_gt_eq";
}

// The certificate lemmas: the simprocs prove with their kernel-reduction variants (`_k`,
// Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Simp.lean), which keep the kernel from unfolding `Nat.ble`
// on large literals (tests/elab/grind_kernel_expensive_atoms).

crate::static_name! {
    N_NL_EQ_FALSE_OF_IS_UNSAT = "Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat_k";
    N_NL_EQ_TRUE_OF_IS_VALID = "Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid_k";
    N_NL_CNSTR_EQ_OF_TO_NORM_POLY_EQ = "Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq_k";
    N_NL_EXPR_EQ_OF_TO_NORM_POLY_EQ = "Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq_k";
    N_IL_EQ_EQ_FALSE = "Int.Internal.Linear.eq_eq_false_k";
    N_IL_EQ_EQ_TRUE = "Int.Internal.Linear.eq_eq_true_k";
    N_IL_NORM_EQ_VAR = "Int.Internal.Linear.norm_eq_var_k";
    N_IL_NORM_EQ_VAR_CONST = "Int.Internal.Linear.norm_eq_var_const_k";
    N_IL_NORM_EQ = "Int.Internal.Linear.norm_eq_k";
    N_IL_NORM_EQ_COEFF = "Int.Internal.Linear.norm_eq_coeff_k";
    N_IL_EQ_EQ_FALSE_OF_DIV_COEFF = "Int.Internal.Linear.eq_eq_false_of_divCoeff_k";
    N_IL_LE_EQ_FALSE = "Int.Internal.Linear.le_eq_false_k";
    N_IL_LE_EQ_TRUE = "Int.Internal.Linear.le_eq_true_k";
    N_IL_NORM_LE = "Int.Internal.Linear.norm_le_k";
    N_IL_NORM_LE_COEFF_TIGHT = "Int.Internal.Linear.norm_le_coeff_tight_k";
    N_IL_NORM_LE_COEFF = "Int.Internal.Linear.norm_le_coeff_k";
    N_IL_NORM_DVD = "Int.Internal.Linear.norm_dvd_k";
    N_IL_NORM_DVD_GCD = "Int.Internal.Linear.norm_dvd_gcd_k";
    N_IL_DVD_EQ_FALSE = "Int.Internal.Linear.dvd_eq_false_k";
    N_IL_EXPR_EQ_OF_NORM_EQ = "Int.Internal.Linear.Expr.eq_of_norm_eq_k";
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr (b : Bool)`.
fn bool_to_expr(b: bool) -> Expr {
    konst(if b {
        N_BOOL_TRUE.get()
    } else {
        N_BOOL_FALSE.get()
    })
}

/// `toExpr (i : Int)` (`instToExprInt`).
fn int_to_expr(i: &Int) -> Expr {
    use lean_types::lean::to_expr::ToExprApi as _;
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get();
    Expr::from_obj(Closure::from_obj(inst.to_expr().clone()).apply1(i.clone().into_obj()))
}

/// `sortExprs es lt`: the sorted atoms and, for each original position, its new one.
fn sort_exprs(es: &[Expr], lt: bool) -> (Vec<Expr>, Vec<usize>) {
    let r = crate::data::util::misc::sort_exprs(LArray::from_vec(es.to_vec()), lt);
    let sorted: Vec<Expr> = r.fst().iter().cloned().collect();
    // `sortExprs` returns the same objects, permuted: `perm[j]` is where `es[j]` went.
    let perm = es
        .iter()
        .map(|e| {
            sorted
                .iter()
                .position(|s| s.obj().ptr_eq(e.obj()))
                .expect("sortExprs permutes its input")
        })
        .collect();
    (sorted, perm)
}

/// `perm[(i : Nat)]?.getD i`.
fn perm_get(perm: &[usize], i: &Nat) -> Nat {
    match i.to_u64() {
        Some(j) if (j as usize) < perm.len() => Nat::small(perm[j as usize]),
        _ => i.clone(),
    }
}

/// The `ToLinear` state: atoms up to `isDefEq` (`KExprMap`) and their order.
struct Atoms {
    var_map: KExprMap<Nat>,
    vars: Vec<Expr>,
}

impl Atoms {
    fn new() -> Self {
        Atoms {
            var_map: ::lean_obj::retype(
                crate::meta::k_expr_map::derived::lean_meta_inst_inhabited_kexpr_map_default(),
            ),
            vars: Vec::new(),
        }
    }

    /// `addAsVar e`: the index of `e`'s atom, a new one if no atom is defeq to it.
    fn add_as_var(&mut self, m: &mut MetaM<'_>, e: &Expr) -> R<Nat> {
        if let Some(x) = crate::meta::k_expr_map::find_q(m, &self.var_map, e)? {
            return Ok(x);
        }
        let x = Nat::small(self.vars.len());
        let map = std::mem::replace(&mut self.var_map, Atoms::new().var_map);
        self.var_map = crate::meta::k_expr_map::insert(m, map, e, x.clone())?;
        self.vars.push(e.clone());
        Ok(x)
    }
}

/// `Lean.Meta.Simp.Arith`'s recognizers (`Arith/Util.lean`).
pub mod util {
    use super::*;

    fn is_type(e: &Expr, n: &Name) -> bool {
        app_args(e, n, 0).is_some()
    }

    /// `isSupportedType type`.
    fn is_supported_type(ty: &Expr) -> bool {
        is_type(ty, N_NAT.get()) || is_type(ty, N_INT.get())
    }

    /// `isSupportedCommRingType type`.
    fn is_supported_comm_ring_type(ty: &Expr) -> bool {
        is_type(ty, N_INT.get())
    }

    /// `isNumeral e`.
    fn is_numeral(e: &Expr) -> bool {
        if crate::data::vocab::expr::is_raw_nat_lit(e) {
            return true;
        }
        if let Some(a) = app_args(e, N_OF_NAT.get(), 3) {
            return crate::data::vocab::expr::is_raw_nat_lit(&a[1]);
        }
        if let Some(a) = app_args(e, N_NEG.get(), 3) {
            return match app_args(&a[2], N_OF_NAT.get(), 3) {
                Some(b) => crate::data::vocab::expr::is_raw_nat_lit(&b[1]),
                None => false,
            };
        }
        false
    }

    /// `isLinearTerm? e` (the spine walked once for every alternative, borrowed).
    pub fn is_linear_term_q(e: &Expr) -> Option<Expr> {
        let s = crate::meta::expr_match::safe::SpineRef::of(e);
        if let Some(a) = s.app_of(N_HADD.get(), 6) {
            return is_supported_type(a[0]).then(|| a[0].clone());
        }
        if let Some(a) = s.app_of(N_HMUL.get(), 6) {
            // A product is linear only with a numeral factor.
            let linear = is_numeral(a[4]) || is_numeral(a[5]);
            return if linear {
                is_supported_type(a[0]).then(|| a[0].clone())
            } else {
                None
            };
        }
        if let Some(a) = s.app_of(N_HSUB.get(), 6) {
            return is_supported_comm_ring_type(a[0]).then(|| a[0].clone());
        }
        if let Some(a) = s.app_of(N_NEG.get(), 3) {
            return is_supported_comm_ring_type(a[0]).then(|| a[0].clone());
        }
        if s.app_of(N_NAT_SUCC.get(), 1).is_some() {
            return Some(crate::lean_globals::lean::expr::NAT_MK_TYPE.get().clone());
        }
        None
    }

    /// `isLinearTerm e`.
    pub fn is_linear_term(e: &Expr) -> bool {
        is_linear_term_q(e).is_some()
    }

    /// `isLinearPosCnstr e` (the spine walked once for every alternative, borrowed).
    pub fn is_linear_pos_cnstr(e: &Expr) -> bool {
        let s = crate::meta::expr_match::safe::SpineRef::of(e);
        for (n, k) in [
            (N_EQ.get(), 3),
            (N_NE.get(), 3),
            (N_LE.get(), 4),
            (N_LT.get(), 4),
            (N_GT.get(), 4),
            (N_GE.get(), 4),
        ] {
            if let Some(a) = s.app_of(n, k) {
                return is_supported_type(a[0]);
            }
        }
        false
    }

    /// `isLinearCnstr e`.
    pub fn is_linear_cnstr(e: &Expr) -> bool {
        match app_args(e, N_NOT.get(), 1) {
            Some(a) => is_linear_pos_cnstr(&a[0]),
            None => is_linear_pos_cnstr(e),
        }
    }

    /// `isDvdCnstr e`.
    pub fn is_dvd_cnstr(e: &Expr) -> bool {
        match app_args(e, N_DVD.get(), 4) {
            Some(a) => is_supported_type(&a[0]),
            None => false,
        }
    }

    /// `parentIsTarget parent?` (Lean/Meta/Tactic/Simp/Arith.lean).
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.parentIsTarget", boxed)]
    pub fn parent_is_target(parent: &lean_types::Option<Expr>) -> bool {
        match parent.get() {
||||||| base
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.parentIsTarget",
        boxed,
        types(x0 = "lean_types::Option<lean_types::lean::expr::Expr>")
    )]
    pub fn parent_is_target(parent: impl std::borrow::Borrow<lean_types::Option<Expr>>) -> bool {
        // Borrowed by v4.37's compiled signature, owned before.
        match parent.borrow().get() {
=======
    pub fn parent_is_target(parent: impl std::borrow::Borrow<lean_types::Option<Expr>>) -> bool {
        // Borrowed by v4.37's compiled signature, owned before.
        match parent.borrow().get() {
>>>>>>> main
            None => false,
            Some(p) => is_linear_term(p) || is_linear_cnstr(p) || is_dvd_cnstr(p),
        }
    }
}

/// `Lean.Meta.Simp.Arith.Nat` (`Arith/Nat/Basic.lean`, `Arith/Nat/Simp.lean`).
pub mod nat {
    use super::*;

    /// `Nat.Internal.Linear.Expr.applyPerm perm e`.
    fn apply_perm(perm: &[usize], e: &NExpr) -> NExpr {
        match e.view() {
            NExprView::Num { v } => NExpr::num(v.clone()),
            NExprView::Var { i } => NExpr::var(perm_get(perm, i)),
            NExprView::Add { a, b } => NExpr::add(apply_perm(perm, a), apply_perm(perm, b)),
            NExprView::MulL { k, a } => NExpr::mul_l(k.clone(), apply_perm(perm, a)),
            NExprView::MulR { a, k } => NExpr::mul_r(apply_perm(perm, a), k.clone()),
            _ => unreachable!("Nat.Internal.Linear.Expr has five constructors"),
        }
    }

    /// `LinearExpr.toExpr e`.
    pub fn linear_expr_to_expr(e: &NExpr) -> Expr {
        match e.view() {
            NExprView::Num { v } => Expr::app(konst(N_NL_NUM.get()), nat_lit(v)),
            NExprView::Var { i } => Expr::app(konst(N_NL_VAR.get()), nat_lit(i)),
            NExprView::Add { a, b } => app_n(
                konst(N_NL_ADD.get()),
                &[linear_expr_to_expr(a), linear_expr_to_expr(b)],
            ),
            NExprView::MulL { k, a } => app_n(
                konst(N_NL_MULL.get()),
                &[nat_lit(k), linear_expr_to_expr(a)],
            ),
            NExprView::MulR { a, k } => app_n(
                konst(N_NL_MULR.get()),
                &[linear_expr_to_expr(a), nat_lit(k)],
            ),
            _ => unreachable!("Nat.Internal.Linear.Expr has five constructors"),
        }
    }

    /// `LinearCnstr.toExpr c`.
    pub fn linear_cnstr_to_expr(c: &NCnstr) -> Expr {
        app_n(
            konst(N_NL_CNSTR_MK.get()),
            &[
                bool_to_expr(c.eq()),
                linear_expr_to_expr(c.lhs()),
                linear_expr_to_expr(c.rhs()),
            ],
        )
    }

    /// `ToLinear.toLinearExpr e`.
    fn to_linear_expr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<NExpr> {
        match e.view() {
            ExprView::Lit { a0 } => {
                if let lean_types::lean::expr::LiteralView::NatVal { val: n } = a0.view() {
                    return Ok(NExpr::num(n.clone()));
                }
                Ok(NExpr::var(st.add_as_var(m, e)?))
            }
            ExprView::Mdata { expr, .. } => to_linear_expr_m(m, st, expr),
            ExprView::Const { decl_name, .. } if decl_name == N_NAT_ZERO.get() => {
                Ok(NExpr::num(Nat::small(0)))
            }
            ExprView::App { .. } | ExprView::Mvar { .. } => visit(m, st, e),
            _ => Ok(NExpr::var(st.add_as_var(m, e)?)),
        }
    }

    fn as_var(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<NExpr> {
        Ok(NExpr::var(st.add_as_var(m, e)?))
    }

    /// `toLinearExpr.visit e`.
    fn visit(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<NExpr> {
        let mul = |m: &mut MetaM<'_>, st: &mut Atoms, a: &Expr, b: &Expr| -> R<NExpr> {
            if let Some(k) = crate::meta::offset::eval_nat(m, a)? {
                return Ok(NExpr::mul_l(k, to_linear_expr_m(m, st, b)?));
            }
            if let Some(k) = crate::meta::offset::eval_nat(m, b)? {
                return Ok(NExpr::mul_r(to_linear_expr_m(m, st, a)?, k));
            }
            as_var(m, st, e)
        };
        if let Some(a) = app_args_m(m, e, N_OF_NAT.get(), 3) {
            let (n, i) = (&a[1], &a[2]);
            if crate::meta::inst_testers::exports::nat_s_is_inst_of_nat_nat(m, i.clone())? {
                return to_linear_expr_m(m, st, n);
            }
            if crate::meta::meta_basic::exports::is_def_eq_i(
                m,
                i.clone(),
                crate::data::vocab::expr::mk_inst_of_nat_nat(n.clone()),
            )? {
                return to_linear_expr_m(m, st, n);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_NAT_SUCC.get(), 1) {
            return Ok(nlc::inc(to_linear_expr_m(m, st, &a[0])?));
        }
        if let Some(a) = app_args_m(m, e, N_NAT_ADD.get(), 2) {
            let x = to_linear_expr_m(m, st, &a[0])?;
            let y = to_linear_expr_m(m, st, &a[1])?;
            return Ok(NExpr::add(x, y));
        }
        if let Some(a) = app_args_m(m, e, N_ADD.get(), 4) {
            if crate::meta::inst_testers::exports::nat_d_is_inst_add_nat(m, a[1].clone())? {
                let x = to_linear_expr_m(m, st, &a[2])?;
                let y = to_linear_expr_m(m, st, &a[3])?;
                return Ok(NExpr::add(x, y));
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_HADD.get(), 6) {
            if crate::meta::inst_testers::exports::nat_d_is_inst_h_add_nat(m, a[3].clone())? {
                let x = to_linear_expr_m(m, st, &a[4])?;
                let y = to_linear_expr_m(m, st, &a[5])?;
                return Ok(NExpr::add(x, y));
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_NAT_MUL.get(), 2) {
            return mul(m, st, &a[0], &a[1]);
        }
        if let Some(a) = app_args_m(m, e, N_MUL.get(), 4) {
            if crate::meta::inst_testers::exports::nat_d_is_inst_mul_nat(m, a[1].clone())? {
                return mul(m, st, &a[2], &a[3]);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_HMUL.get(), 6) {
            if crate::meta::inst_testers::exports::nat_d_is_inst_h_mul_nat(m, a[3].clone())? {
                return mul(m, st, &a[4], &a[5]);
            }
            return as_var(m, st, e);
        }
        as_var(m, st, e)
    }

<<<<<<< branch
    /// `ToLinear.toLinearCnstr? e`.
    fn to_linear_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<NCnstr>> {
        let mk = |eq: bool, l: NExpr, r: NExpr| Some(NCnstr::mk(eq, l, r));
        if let Some(a) = app_args_m(m, e, N_EQ.get(), 3) {
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[1])?;
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(true, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_NAT_LE.get(), 2) {
            let l = to_linear_expr_m(m, st, &a[0])?;
            let r = to_linear_expr_m(m, st, &a[1])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_NAT_LT.get(), 2) {
            let l = nlc::inc(to_linear_expr_m(m, st, &a[0])?);
            let r = to_linear_expr_m(m, st, &a[1])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_LE.get(), 4) {
            // `let_expr Nat ← α | failure` first.
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_e_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[2])?;
            let r = to_linear_expr_m(m, st, &a[3])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_LT.get(), 4) {
            // `let_expr Nat ← α | failure` first.
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_t_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = nlc::inc(to_linear_expr_m(m, st, &a[2])?);
            let r = to_linear_expr_m(m, st, &a[3])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_GE.get(), 4) {
            // `let_expr Nat ← α | failure` first.
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_e_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[3])?;
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_GT.get(), 4) {
            // `let_expr Nat ← α | failure` first.
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_t_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = nlc::inc(to_linear_expr_m(m, st, &a[3])?);
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(false, l, r));
        }
        Ok(None)
    }

||||||| base
    /// `ToLinear.toLinearCnstr? e`.
    fn to_linear_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<NCnstr>> {
        let mk = |eq: bool, l: NExpr, r: NExpr| Some(NCnstr::mk(eq, l, r));
        if let Some(a) = app_args_m(m, e, N_EQ.get(), 3) {
            if app_args_m(m, &a[0], N_NAT.get(), 0).is_none() {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[1])?;
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(true, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_NAT_LE.get(), 2) {
            let l = to_linear_expr_m(m, st, &a[0])?;
            let r = to_linear_expr_m(m, st, &a[1])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_NAT_LT.get(), 2) {
            let l = nlc::inc(to_linear_expr_m(m, st, &a[0])?);
            let r = to_linear_expr_m(m, st, &a[1])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_LE.get(), 4) {
            // v4.37: `let_expr Nat ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_e_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[2])?;
            let r = to_linear_expr_m(m, st, &a[3])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_LT.get(), 4) {
            // v4.37: `let_expr Nat ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_t_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = nlc::inc(to_linear_expr_m(m, st, &a[2])?);
            let r = to_linear_expr_m(m, st, &a[3])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_GE.get(), 4) {
            // v4.37: `let_expr Nat ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_e_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = to_linear_expr_m(m, st, &a[3])?;
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(false, l, r));
        }
        if let Some(a) = app_args_m(m, e, N_GT.get(), 4) {
            // v4.37: `let_expr Nat ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !crate::meta::inst_testers::exports::nat_d_is_inst_l_t_nat(m, a[1].clone())? {
                return Ok(None);
            }
            let l = nlc::inc(to_linear_expr_m(m, st, &a[3])?);
            let r = to_linear_expr_m(m, st, &a[2])?;
            return Ok(mk(false, l, r));
        }
        Ok(None)
    }

=======
>>>>>>> main
    /// `toLinearExpr e`.
    pub fn to_linear_expr(m: &mut MetaM<'_>, e: &Expr) -> R<(NExpr, Vec<Expr>)> {
        let mut st = Atoms::new();
        let le = to_linear_expr_m(m, &mut st, e)?;
        let atoms = st.vars;
        if atoms.len() == 1 {
            return Ok((le, atoms));
        }
        let (atoms, perm) = sort_exprs(&atoms, true);
        Ok((apply_perm(&perm, &le), atoms))
    }
}

/// `Lean.Meta.Simp.Arith.Int` (`Arith/Int/Basic.lean`, `Arith/Int/Simp.lean`).
pub mod int {
    use super::*;

    fn int(n: i64) -> Int {
        Int::from_i64(n)
    }

    /// `Int.Internal.Linear.Poly.toExpr p`.
    pub fn poly_to_expr(p: &IPoly) -> IExpr {
        poly_to_expr_go(None, p)
    }

    /// `Int.Internal.Linear.Poly.toExpr.go e? p`.
    pub fn poly_to_expr_go(e: Option<IExpr>, p: &IPoly) -> IExpr {
        let go = poly_to_expr_go;
        {
            match (e, p.view()) {
                (None, IPolyView::Num { k }) => IExpr::num(k.clone()),
                (Some(e), IPolyView::Num { k }) if *k == int(0) => e,
                (Some(e), IPolyView::Num { k }) => IExpr::add(e, IExpr::num(k.clone())),
                (None, IPolyView::Add { k, v, p }) if *k == int(1) => {
                    go(Some(IExpr::var(v.clone())), p)
                }
                (None, IPolyView::Add { k, v, p }) => {
                    go(Some(IExpr::mul_l(k.clone(), IExpr::var(v.clone()))), p)
                }
                (Some(e), IPolyView::Add { k, v, p }) if *k == int(1) => {
                    go(Some(IExpr::add(e, IExpr::var(v.clone()))), p)
                }
                (Some(e), IPolyView::Add { k, v, p }) => go(
                    Some(IExpr::add(
                        e,
                        IExpr::mul_l(k.clone(), IExpr::var(v.clone())),
                    )),
                    p,
                ),
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
    }

    /// `Int.Internal.Linear.Expr.applyPerm perm e`.
    fn apply_perm(perm: &[usize], e: &IExpr) -> IExpr {
        match e.view() {
            IExprView::Num { v } => IExpr::num(v.clone()),
            IExprView::Var { i } => IExpr::var(perm_get(perm, i)),
            IExprView::Neg { a } => IExpr::neg(apply_perm(perm, a)),
            IExprView::Add { a, b } => IExpr::add(apply_perm(perm, a), apply_perm(perm, b)),
            IExprView::Sub { a, b } => IExpr::sub(apply_perm(perm, a), apply_perm(perm, b)),
            IExprView::MulL { k, a } => IExpr::mul_l(k.clone(), apply_perm(perm, a)),
            IExprView::MulR { a, k } => IExpr::mul_r(apply_perm(perm, a), k.clone()),
            _ => unreachable!("Int.Internal.Linear.Expr has seven constructors"),
        }
    }

    /// `ofPoly p` (`toExpr` of a polynomial).
    pub fn of_poly(p: &IPoly) -> Expr {
        match p.view() {
            IPolyView::Num { k } => Expr::app(konst(N_IP_NUM.get()), int_to_expr(k)),
            IPolyView::Add { k, v, p } => app_n(
                konst(N_IP_ADD.get()),
                &[int_to_expr(k), nat_lit(v), of_poly(p)],
            ),
            _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
        }
    }

    /// `ofLinearExpr e` (`toExpr` of a linear expression).
    pub fn of_linear_expr(e: &IExpr) -> Expr {
        match e.view() {
            IExprView::Num { v } => Expr::app(konst(N_IL_NUM.get()), int_to_expr(v)),
            IExprView::Var { i } => Expr::app(konst(N_IL_VAR.get()), nat_lit(i)),
            IExprView::Neg { a } => Expr::app(konst(N_IL_NEG.get()), of_linear_expr(a)),
            IExprView::Add { a, b } => app_n(
                konst(N_IL_ADD.get()),
                &[of_linear_expr(a), of_linear_expr(b)],
            ),
            IExprView::Sub { a, b } => app_n(
                konst(N_IL_SUB.get()),
                &[of_linear_expr(a), of_linear_expr(b)],
            ),
            IExprView::MulL { k, a } => {
                app_n(konst(N_IL_MULL.get()), &[int_to_expr(k), of_linear_expr(a)])
            }
            IExprView::MulR { a, k } => {
                app_n(konst(N_IL_MULR.get()), &[of_linear_expr(a), int_to_expr(k)])
            }
            _ => unreachable!("Int.Internal.Linear.Expr has seven constructors"),
        }
    }

    fn as_var(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<IExpr> {
        Ok(IExpr::var(st.add_as_var(m, e)?))
    }

    /// `ToLinear.toLinearExpr e`.
    fn to_linear_expr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<IExpr> {
        match e.view() {
            ExprView::Mdata { expr, .. } => to_linear_expr_m(m, st, expr),
            ExprView::App { .. } | ExprView::Mvar { .. } => visit(m, st, e),
            _ => as_var(m, st, e),
        }
    }

    /// `toLinearExpr.visit e`.
    fn visit(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<IExpr> {
        use crate::meta::inst_testers::exports as t;
        let mul = |m: &mut MetaM<'_>, st: &mut Atoms, a: &Expr, b: &Expr| -> R<IExpr> {
            if let Some(k) = crate::meta::lit_values::get_int_value_q(m, a)? {
                return Ok(IExpr::mul_l(k, to_linear_expr_m(m, st, b)?));
            }
            if let Some(k) = crate::meta::lit_values::get_int_value_q(m, b)? {
                return Ok(IExpr::mul_r(to_linear_expr_m(m, st, a)?, k));
            }
            as_var(m, st, e)
        };
        let bin = |m: &mut MetaM<'_>,
                   st: &mut Atoms,
                   a: &Expr,
                   b: &Expr,
                   f: fn(IExpr, IExpr) -> IExpr|
         -> R<IExpr> {
            let x = to_linear_expr_m(m, st, a)?;
            let y = to_linear_expr_m(m, st, b)?;
            Ok(f(x, y))
        };
        if app_args_m(m, e, N_OF_NAT.get(), 3).is_some() {
            return match crate::meta::lit_values::get_int_value_q(m, e)? {
                Some(n) => Ok(IExpr::num(n)),
                None => as_var(m, st, e),
            };
        }
        if let Some(a) = app_args_m(m, e, N_INT_NEG.get(), 1) {
            return Ok(IExpr::neg(to_linear_expr_m(m, st, &a[0])?));
        }
        if let Some(a) = app_args_m(m, e, N_NEG.get(), 3) {
            if t::int_d_is_inst_neg_int(m, a[1].clone())? {
                // A negative numeral `-n` is reified as `.num (-n)`, as `Poly.toExpr` writes it,
                // so the normal-form comparisons see an unchanged term as unchanged.
                if let Some(n) = crate::meta::lit_values::get_int_value_q(m, e)? {
                    return Ok(IExpr::num(n));
                }
                return Ok(IExpr::neg(to_linear_expr_m(m, st, &a[2])?));
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_INT_ADD.get(), 2) {
            return bin(m, st, &a[0], &a[1], IExpr::add);
        }
        if let Some(a) = app_args_m(m, e, N_ADD.get(), 4) {
            if t::int_d_is_inst_add_int(m, a[1].clone())? {
                return bin(m, st, &a[2], &a[3], IExpr::add);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_HADD.get(), 6) {
            if t::int_d_is_inst_h_add_int(m, a[3].clone())? {
                return bin(m, st, &a[4], &a[5], IExpr::add);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_INT_SUB.get(), 2) {
            return bin(m, st, &a[0], &a[1], IExpr::sub);
        }
        if let Some(a) = app_args_m(m, e, N_SUB.get(), 4) {
            if t::int_d_is_inst_sub_int(m, a[1].clone())? {
                return bin(m, st, &a[2], &a[3], IExpr::sub);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_HSUB.get(), 6) {
            if t::int_d_is_inst_h_sub_int(m, a[3].clone())? {
                return bin(m, st, &a[4], &a[5], IExpr::sub);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_INT_MUL.get(), 2) {
            return mul(m, st, &a[0], &a[1]);
        }
        if let Some(a) = app_args_m(m, e, N_MUL.get(), 4) {
            if t::int_d_is_inst_mul_int(m, a[1].clone())? {
                return mul(m, st, &a[2], &a[3]);
            }
            return as_var(m, st, e);
        }
        if let Some(a) = app_args_m(m, e, N_HMUL.get(), 6) {
            if t::int_d_is_inst_h_mul_int(m, a[3].clone())? {
                return mul(m, st, &a[4], &a[5]);
            }
            return as_var(m, st, e);
        }
        as_var(m, st, e)
    }

<<<<<<< branch
    type Pair = (IExpr, IExpr);

    /// `ToLinear.eqCnstr? e`.
    fn eq_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<Pair>> {
        let Some(x) = app_args_m(m, e, N_EQ.get(), 3) else {
            return Ok(None);
        };
        if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
            return Ok(None);
        }
        let a = to_linear_expr_m(m, st, &x[1])?;
        let b = to_linear_expr_m(m, st, &x[2])?;
        let simple = |e: &IExpr| matches!(e.view(), IExprView::Var { .. });
        let num = |e: &IExpr| matches!(e.view(), IExprView::Num { .. });
        if (simple(&a) && simple(&b)) || (simple(&a) && num(&b)) || (num(&a) && simple(&b)) {
            return Ok(None);
        }
        Ok(Some((a, b)))
    }

    /// `ToLinear.leCnstr? e`.
    fn le_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<Pair>> {
        use crate::meta::inst_testers::exports as t;
        let one = || IExpr::num(int(1));
        if let Some(x) = app_args_m(m, e, N_INT_LE.get(), 2) {
            let a = to_linear_expr_m(m, st, &x[0])?;
            let b = to_linear_expr_m(m, st, &x[1])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_INT_LT.get(), 2) {
            let a = IExpr::add(to_linear_expr_m(m, st, &x[0])?, one());
            let b = to_linear_expr_m(m, st, &x[1])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_LE.get(), 4) {
            // `let_expr Int ← α | failure` first.
            if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_e_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = to_linear_expr_m(m, st, &x[2])?;
            let b = to_linear_expr_m(m, st, &x[3])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_LT.get(), 4) {
            // `let_expr Int ← α | failure` first.
            if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_t_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = IExpr::add(to_linear_expr_m(m, st, &x[2])?, one());
            let b = to_linear_expr_m(m, st, &x[3])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_GE.get(), 4) {
            // `let_expr Int ← α | failure` first.
            if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_e_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = to_linear_expr_m(m, st, &x[3])?;
            let b = to_linear_expr_m(m, st, &x[2])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_GT.get(), 4) {
            // `let_expr Int ← α | failure` first.
            if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_t_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = IExpr::add(to_linear_expr_m(m, st, &x[3])?, one());
            let b = to_linear_expr_m(m, st, &x[2])?;
            return Ok(Some((a, b)));
        }
        Ok(None)
    }

    /// `ToLinear.dvdCnstr? e`.
    fn dvd_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<(Int, IExpr)>> {
        let Some(x) = app_args_m(m, e, N_DVD.get(), 4) else {
            return Ok(None);
        };
        // `let_expr Int ← α | failure` first.
        if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
            return Ok(None);
        }
        if !crate::meta::inst_testers::exports::int_d_is_inst_dvd_int(m, x[1].clone())? {
            return Ok(None);
        }
        let Some(k) = crate::meta::lit_values::get_int_value_q(m, &x[2])? else {
            return Ok(None);
        };
        Ok(Some((k, to_linear_expr_m(m, st, &x[3])?)))
    }

||||||| base
    type Pair = (IExpr, IExpr);

    /// `ToLinear.eqCnstr? e`.
    fn eq_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<Pair>> {
        let Some(x) = app_args_m(m, e, N_EQ.get(), 3) else {
            return Ok(None);
        };
        if app_args_m(m, &x[0], N_INT.get(), 0).is_none() {
            return Ok(None);
        }
        let a = to_linear_expr_m(m, st, &x[1])?;
        let b = to_linear_expr_m(m, st, &x[2])?;
        let simple = |e: &IExpr| matches!(e.view(), IExprView::Var { .. });
        let num = |e: &IExpr| matches!(e.view(), IExprView::Num { .. });
        if (simple(&a) && simple(&b)) || (simple(&a) && num(&b)) || (num(&a) && simple(&b)) {
            return Ok(None);
        }
        Ok(Some((a, b)))
    }

    /// `ToLinear.leCnstr? e`.
    fn le_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<Pair>> {
        use crate::meta::inst_testers::exports as t;
        let one = || IExpr::num(int(1));
        if let Some(x) = app_args_m(m, e, N_INT_LE.get(), 2) {
            let a = to_linear_expr_m(m, st, &x[0])?;
            let b = to_linear_expr_m(m, st, &x[1])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_INT_LT.get(), 2) {
            let a = IExpr::add(to_linear_expr_m(m, st, &x[0])?, one());
            let b = to_linear_expr_m(m, st, &x[1])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_LE.get(), 4) {
            // v4.37: `let_expr Int ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_e_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = to_linear_expr_m(m, st, &x[2])?;
            let b = to_linear_expr_m(m, st, &x[3])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_LT.get(), 4) {
            // v4.37: `let_expr Int ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_t_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = IExpr::add(to_linear_expr_m(m, st, &x[2])?, one());
            let b = to_linear_expr_m(m, st, &x[3])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_GE.get(), 4) {
            // v4.37: `let_expr Int ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_e_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = to_linear_expr_m(m, st, &x[3])?;
            let b = to_linear_expr_m(m, st, &x[2])?;
            return Ok(Some((a, b)));
        }
        if let Some(x) = app_args_m(m, e, N_GT.get(), 4) {
            // v4.37: `let_expr Int ← α | failure` first.
            if false {
                return Ok(None);
            }
            if !t::int_d_is_inst_l_t_int(m, x[1].clone())? {
                return Ok(None);
            }
            let a = IExpr::add(to_linear_expr_m(m, st, &x[3])?, one());
            let b = to_linear_expr_m(m, st, &x[2])?;
            return Ok(Some((a, b)));
        }
        Ok(None)
    }

    /// `ToLinear.dvdCnstr? e`.
    fn dvd_cnstr_m(m: &mut MetaM<'_>, st: &mut Atoms, e: &Expr) -> R<Option<(Int, IExpr)>> {
        let Some(x) = app_args_m(m, e, N_DVD.get(), 4) else {
            return Ok(None);
        };
        // v4.37: `let_expr Int ← α | failure` first.
        if false {
            return Ok(None);
        }
        if !crate::meta::inst_testers::exports::int_d_is_inst_dvd_int(m, x[1].clone())? {
            return Ok(None);
        }
        let Some(k) = crate::meta::lit_values::get_int_value_q(m, &x[2])? else {
            return Ok(None);
        };
        Ok(Some((k, to_linear_expr_m(m, st, &x[3])?)))
    }

=======
>>>>>>> main
    /// `toLinearExpr e`.
    pub fn to_linear_expr(m: &mut MetaM<'_>, e: &Expr) -> R<(IExpr, Vec<Expr>)> {
        let mut st = Atoms::new();
        let le = to_linear_expr_m(m, &mut st, e)?;
        let atoms = st.vars;
        if atoms.len() == 1 {
            return Ok((le, atoms));
        }
        let (atoms, perm) = sort_exprs(&atoms, false);
        Ok((apply_perm(&perm, &le), atoms))
    }

    // ---- `ToLinear.M := StateRefT ToLinear.State MetaM`'s own declarations, for compiled callers
<<<<<<< branch

    /// Runs `f` on `m`'s `ToLinear` state as [`Atoms`], the state written back (also when `f`
    /// throws: a `StateRefT`'s updates persist).
    fn with_atoms<T>(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &mut Atoms) -> R<T>,
    ) -> R<T> {
        use lean_types::lean::meta::tactic::simp::arith::int::basic::{State, StateApi as _};
        let s = m.get_state();
        let mut st = Atoms {
            var_map: s.var_map().clone(),
            vars: s.vars().iter().cloned().collect(),
        };
        let r = f(m.inner_mut(), &mut st);
        m.state()
            .set(State::mk(st.var_map, LArray::from_vec(st.vars)));
        r
    }

    /// `ToLinear.addAsVar e`: `e`'s atom as a variable (a new one if no atom is defeq to it).
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.addAsVar", boxed)]
    pub fn entry_add_as_var(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| as_var(mm, st, &e))
    }

    /// `ToLinear.toLinearExpr e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.toLinearExpr", boxed)]
    pub fn entry_to_linear_expr(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| to_linear_expr_m(mm, st, &e))
    }

    /// `ToLinear.toLinearExpr.visit e` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Arith.Int.Basic.0.Lean.Meta.Simp.Arith.Int.ToLinear.toLinearExpr.visit",
        boxed
    )]
    pub fn entry_visit(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| visit(mm, st, &e))
    }

    /// A pair of linear expressions as Lean's `Option (Expr × Expr)`.
    fn pair_opt(p: Option<Pair>) -> lean_types::Option<lean_types::Prod<IExpr, IExpr>> {
        match p {
            Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
            None => lean_types::Option::none(),
        }
    }

    /// `ToLinear.eqCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.eqCnstr?", boxed)]
    pub fn entry_eq_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<IExpr, IExpr>>> {
        with_atoms(m, |mm, st| eq_cnstr_m(mm, st, &e)).map(pair_opt)
    }

    /// `ToLinear.leCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.leCnstr?", boxed)]
    pub fn entry_le_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<IExpr, IExpr>>> {
        with_atoms(m, |mm, st| le_cnstr_m(mm, st, &e)).map(pair_opt)
    }

    /// `ToLinear.dvdCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.dvdCnstr?", boxed)]
    pub fn entry_dvd_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<Int, IExpr>>> {
        let r = with_atoms(m, |mm, st| dvd_cnstr_m(mm, st, &e))?;
        Ok(match r {
            Some((d, le)) => lean_types::Option::some(lean_types::Prod::new(d, le)),
            None => lean_types::Option::none(),
        })
    }

    /// `ToLinear.run x`: `x` run from the empty state; its value and the atoms.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn entry_run(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
    ) -> R<lean_types::Prod<lean_obj::Obj, LArray<Expr>>> {
        use lean_obj::monad::MonadHandle as _;
        use lean_types::lean::meta::tactic::simp::arith::int::basic::{State, StateApi as _};
        let init = State::mk(
            ::lean_obj::retype(
                crate::meta::k_expr_map::derived::lean_meta_inst_inhabited_kexpr_map_default(),
            ),
            LArray::new(),
        );
        let (r, s) = lean_obj::monad::StateLayer::run(init, m.reborrow(), |tl| {
            let mut tl = tl.reborrow();
            Closure::cast_ref(&x)
                .call(&mut tl, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        });
        Ok(lean_types::Prod::new(r?, s.vars().clone()))
    }

    /// `toContextExpr ctx`.
    pub fn to_context_expr(m: &mut MetaM<'_>, ctx: &[Expr]) -> R<Expr> {
        let a = if ctx.is_empty() {
            RArray::leaf(crate::data::vocab::expr3::mk_int_lit(&int(0)))
        } else {
            lean_obj::retype(crate::data::data::rarray::of_array(lean_obj::retype(
                LArray::from_vec(ctx.to_vec()),
            )))
        };
        r_array_to_expr(m, konst(N_INT.get()), a)
    }

    /// `Poly.gcdCoeffs' p`.
    pub fn gcd_coeffs_prime(p: &IPoly) -> Nat {
        fn go(k: Nat, p: &IPoly) -> Nat {
            if k == Nat::small(1) {
                return k;
            }
            match p.view() {
                IPolyView::Num { .. } => k,
                IPolyView::Add { k: k2, p, .. } => go(nat_gcd(&k, &k2.nat_abs()), p),
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
        match p.view() {
            IPolyView::Num { .. } => Nat::small(1),
            IPolyView::Add { k, p, .. } => go(k.nat_abs(), p),
            _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
        }
    }

    /// `Poly.gcdAll p`.
    pub fn gcd_all(p: &IPoly) -> Nat {
        fn go(k: Nat, p: &IPoly) -> Nat {
            if k == Nat::small(1) {
                return k;
            }
            match p.view() {
                IPolyView::Num { k: k2 } => nat_gcd(&k, &k2.nat_abs()),
                IPolyView::Add { k: k2, p, .. } => go(nat_gcd(&k, &k2.nat_abs()), p),
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
        match p.view() {
            IPolyView::Num { k } => k.nat_abs(),
            IPolyView::Add { k, p, .. } => go(k.nat_abs(), p),
            _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
        }
    }

    fn nat_gcd(a: &Nat, b: &Nat) -> Nat {
        Int::of_nat(a).gcd(&Int::of_nat(b))
    }

    /// Structural equality of linear expressions (the derived `BEq`).
    fn expr_beq(a: &IExpr, b: &IExpr) -> bool {
        match (a.view(), b.view()) {
            (IExprView::Num { v: x }, IExprView::Num { v: y }) => x == y,
            (IExprView::Var { i: x }, IExprView::Var { i: y }) => x == y,
            (IExprView::Neg { a: x }, IExprView::Neg { a: y }) => expr_beq(x, y),
            (IExprView::Add { a: a1, b: b1 }, IExprView::Add { a: a2, b: b2 })
            | (IExprView::Sub { a: a1, b: b1 }, IExprView::Sub { a: a2, b: b2 }) => {
                expr_beq(a1, a2) && expr_beq(b1, b2)
            }
            (IExprView::MulL { k: k1, a: a1 }, IExprView::MulL { k: k2, a: a2 }) => {
                k1 == k2 && expr_beq(a1, a2)
            }
            (IExprView::MulR { a: a1, k: k1 }, IExprView::MulR { a: a2, k: k2 }) => {
                expr_beq(a1, a2) && k1 == k2
            }
            _ => false,
        }
    }

    fn is_num(e: &IExpr, n: i64) -> bool {
        matches!(e.view(), IExprView::Num { v } if *v == int(n))
    }

    /// `simpEq? e`.
    pub fn simp_eq_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some((a, b, atoms)) = eq_cnstr_q(m, e)? else {
            return Ok(None);
        };
        let e = crate::data::vocab::expr3::mk_int_eq(
            expr_denote_expr(&|x| atom(&atoms, x), &a),
            expr_denote_expr(&|x| atom(&atoms, x), &b),
        );
        let p = ilc::expr_norm(&IExpr::sub(a.clone(), b.clone()));
        let ctx = |m: &mut MetaM<'_>| to_context_expr(m, &atoms);
        let mk = |r: Expr, h: Expr, e: &Expr| {
            Some((
                r.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(e.clone(), r)),
            ))
        };
        if ilc::is_unsat_eq(&p) {
            let r = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_EQ_EQ_FALSE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if ilc::is_valid_eq(&p) {
            let r = konst(N_TRUE.get());
            let h = app_n(
                konst(N_IL_EQ_EQ_TRUE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        // The equation already of the form `p = 0`: checked after the `x = y` and `x = k` cases,
        // which also apply to it.
        let already_normal = |p: &IPoly| expr_beq(&poly_to_expr(p), &a) && is_num(&b, 0);
        // `.add 1 x (.add (-1) y (.num 0))` and `.add 1 x (.num k)`.
        if let IPolyView::Add { k, v: x, p: rest } = p.view() {
            if *k == int(1) {
                match rest.view() {
                    IPolyView::Add {
                        k: k2,
                        v: y,
                        p: rest2,
                    } if *k2 == int(-1)
                        && matches!(rest2.view(), IPolyView::Num { k } if *k == int(0)) =>
                    {
                        let r =
                            crate::data::vocab::expr3::mk_int_eq(atom(&atoms, x), atom(&atoms, y));
                        if slean_leanobj::expr_eq::expr_eqv(&r, &e) {
                            return Ok(None);
                        }
                        let h = app_n(
                            konst(N_IL_NORM_EQ_VAR.get()),
                            &[
                                ctx(m)?,
                                of_linear_expr(&a),
                                of_linear_expr(&b),
                                nat_lit(x),
                                nat_lit(y),
                                refl_true(),
                            ],
                        );
                        return Ok(mk(r, h, &e));
                    }
                    IPolyView::Num { k } => {
                        let nk = k.neg();
                        let r =
                            crate::data::vocab::expr3::mk_int_eq(atom(&atoms, x), int_to_expr(&nk));
                        if slean_leanobj::expr_eq::expr_eqv(&r, &e) {
                            return Ok(None);
                        }
                        let h = app_n(
                            konst(N_IL_NORM_EQ_VAR_CONST.get()),
                            &[
                                ctx(m)?,
                                of_linear_expr(&a),
                                of_linear_expr(&b),
                                nat_lit(x),
                                int_to_expr(&nk),
                                refl_true(),
                            ],
                        );
                        return Ok(mk(r, h, &e));
                    }
                    _ => {}
                }
            }
        }
        if already_normal(&p) {
            return Ok(None);
        }
        let k = gcd_coeffs_prime(&p);
        if k == Nat::small(1) {
            let r = crate::data::vocab::expr3::mk_int_eq(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_EQ.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let ki = Int::of_nat(&k);
        if ilc::get_const(&p).emod(&ki) == int(0) {
            let p = ilc::div(&ki, p);
            let r = crate::data::vocab::expr3::mk_int_eq(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_EQ_COEFF.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    int_to_expr(&ki),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let r = konst(N_FALSE.get());
        let h = app_n(
            konst(N_IL_EQ_EQ_FALSE_OF_DIV_COEFF.get()),
            &[
                ctx(m)?,
                of_linear_expr(&a),
                of_linear_expr(&b),
                int_to_expr(&ki),
                refl_true(),
            ],
        );
        Ok(mk(r, h, &e))
    }

    /// `simpLe? e checkIfModified`.
    pub fn simp_le_q(
        m: &mut MetaM<'_>,
        e: &Expr,
        check_if_modified: bool,
    ) -> R<Option<(Expr, Expr)>> {
        let check_if_modified =
            crate::data::vocab::expr::is_app_of(e, N_LE.get()) && check_if_modified;
        let Some((a, b, atoms)) = le_cnstr_q(m, e)? else {
            return Ok(None);
        };
        let e = crate::data::vocab::expr3::mk_int_le(
            expr_denote_expr(&|x| atom(&atoms, x), &a),
            expr_denote_expr(&|x| atom(&atoms, x), &b),
        );
        let p = ilc::expr_norm(&IExpr::sub(a.clone(), b.clone()));
        let ctx = |m: &mut MetaM<'_>| to_context_expr(m, &atoms);
        let mk = |r: Expr, h: Expr, e: &Expr| {
            Some((
                r.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(e.clone(), r)),
            ))
        };
        if ilc::is_unsat_le(&p) {
            let r = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_LE_EQ_FALSE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if ilc::is_valid_le(&p) {
            let r = konst(N_TRUE.get());
            let h = app_n(
                konst(N_IL_LE_EQ_TRUE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if check_if_modified && expr_beq(&poly_to_expr(&p), &a) && is_num(&b, 0) {
            return Ok(None);
        }
        let k = gcd_coeffs_prime(&p);
        if k == Nat::small(1) {
            let r = crate::data::vocab::expr3::mk_int_le(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_LE.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let ki = Int::of_nat(&k);
        let tight = ilc::get_const(&p).emod(&ki) != int(0);
        let p = ilc::div(&ki, p);
        let r = crate::data::vocab::expr3::mk_int_le(
            poly_denote_expr(&|x| atom(&atoms, x), &p),
            crate::data::vocab::expr3::mk_int_lit(&int(0)),
        );
        let thm = if tight {
            N_IL_NORM_LE_COEFF_TIGHT.get()
        } else {
            N_IL_NORM_LE_COEFF.get()
        };
        let h = app_n(
            konst(thm),
            &[
                ctx(m)?,
                of_linear_expr(&a),
                of_linear_expr(&b),
                of_poly(&p),
                int_to_expr(&ki),
                refl_true(),
            ],
        );
        Ok(mk(r, h, &e))
    }

    /// `simpRel? e`.
    pub fn simp_rel_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some(arg) = crate::data::util::recognizers::not_q(e).get().cloned() else {
            return simp_le_q(m, e, true);
        };
        let one = || crate::data::vocab::expr3::mk_int_lit(&int(1));
        let mut e_new: Option<(Expr, Expr)> = None;
        if let Some(x) = app_args_m(m, &arg, N_LE.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(
                        crate::data::vocab::expr3::mk_int_add(rhs.clone(), one()),
                        lhs.clone(),
                    ),
                    app_n(konst(N_INT_NOT_LE_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_GE.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(
                        crate::data::vocab::expr3::mk_int_add(lhs.clone(), one()),
                        rhs.clone(),
                    ),
                    app_n(konst(N_INT_NOT_GE_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_LT.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(rhs.clone(), lhs.clone()),
                    app_n(konst(N_INT_NOT_LT_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_GT.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(lhs.clone(), rhs.clone()),
                    app_n(konst(N_INT_NOT_GT_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        }
        let Some((e_new, h1)) = e_new else {
            return Ok(None);
        };
        let Some((e_new2, h2)) = simp_le_q(m, &e_new, false)? else {
            return Ok(Some((e_new, h1)));
        };
        let h = app_n(
            Expr::r#const(
                N_EQ_TRANS.get().clone(),
                List::cons(level_one(), List::nil()),
            ),
            &[prop(), e.clone(), e_new, e_new2.clone(), h1, h2],
        );
        Ok(Some((e_new2, h)))
    }

    /// `simpDvd? e`.
    pub fn simp_dvd_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some((d, le, atoms)) = dvd_cnstr_q(m, e)? else {
            return Ok(None);
        };
        if d == int(0) {
            return Ok(None);
        }
        let lhs = crate::data::vocab::expr3::mk_int_dvd(
            int_to_expr(&d),
            expr_denote_expr(&|x| atom(&atoms, x), &le),
        );
        let p = ilc::expr_norm(&le);
        let g = ilc::gcd_coeffs(&p, d.clone());
        if ilc::get_const(&p).emod(&g) == int(0) {
            let p = ilc::div(&g, p);
            let d2 = d.ediv(&g);
            if expr_beq(&le, &poly_to_expr(&p)) {
                return Ok(None);
            }
            let rhs = crate::data::vocab::expr3::mk_int_dvd(
                int_to_expr(&d2),
                poly_denote_expr(&|x| atom(&atoms, x), &p),
            );
            let h = if g == int(1) {
                app_n(
                    konst(N_IL_NORM_DVD.get()),
                    &[
                        to_context_expr(m, &atoms)?,
                        int_to_expr(&d),
                        of_linear_expr(&le),
                        of_poly(&p),
                        refl_true(),
                    ],
                )
            } else {
                app_n(
                    konst(N_IL_NORM_DVD_GCD.get()),
                    &[
                        to_context_expr(m, &atoms)?,
                        int_to_expr(&d),
                        of_linear_expr(&le),
                        int_to_expr(&d2),
                        of_poly(&p),
                        int_to_expr(&g),
                        refl_true(),
                    ],
                )
            };
            Ok(Some((
                rhs.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(lhs, rhs)),
            )))
        } else {
            let rhs = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_DVD_EQ_FALSE.get()),
                &[
                    to_context_expr(m, &atoms)?,
                    int_to_expr(&d),
                    of_linear_expr(&le),
                    refl_true(),
                ],
            );
            Ok(Some((
                rhs.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(lhs, rhs)),
            )))
        }
    }

    /// `simpExpr? lhs`.
    pub fn simp_expr_q(m: &mut MetaM<'_>, lhs: &Expr) -> R<Option<(Expr, Expr)>> {
        let (e, ctx) = to_linear_expr(m, lhs)?;
        let p = ilc::expr_norm(&e);
        let e2 = poly_to_expr(&p);
        if expr_beq(&e, &e2) {
            return Ok(None);
        }
        let h = app_n(
            konst(N_IL_EXPR_EQ_OF_NORM_EQ.get()),
            &[
                to_context_expr(m, &ctx)?,
                of_linear_expr(&e),
                of_poly(&p),
                refl_true(),
            ],
        );
        let l = expr_denote_expr(&|x| atom(&ctx, x), &e);
        let r = poly_denote_expr(&|x| atom(&ctx, x), &p);
        Ok(Some((
            r.clone(),
            hint(h, crate::data::vocab::expr3::mk_int_eq(l, r)),
        )))
    }
||||||| base

    /// Runs `f` on `m`'s `ToLinear` state as [`Atoms`], the state written back (also when `f`
    /// throws: a `StateRefT`'s updates persist).
    fn with_atoms<T>(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &mut Atoms) -> R<T>,
    ) -> R<T> {
        use lean_types::lean::meta::tactic::simp::arith::int::basic::{State, StateApi as _};
        let s = m.get_state();
        let mut st = Atoms {
            var_map: s.var_map().clone(),
            vars: s.vars().iter().cloned().collect(),
        };
        let r = f(m.inner_mut(), &mut st);
        m.state()
            .set(State::mk(st.var_map, LArray::from_vec(st.vars)));
        r
    }

    /// `ToLinear.addAsVar e`: `e`'s atom as a variable (a new one if no atom is defeq to it).
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.addAsVar", boxed)]
    pub fn entry_add_as_var(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| as_var(mm, st, &e))
    }

    /// `ToLinear.toLinearExpr e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.toLinearExpr", boxed)]
    pub fn entry_to_linear_expr(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| to_linear_expr_m(mm, st, &e))
    }

    /// `ToLinear.toLinearExpr.visit e` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Arith.Int.Basic.0.Lean.Meta.Simp.Arith.Int.ToLinear.toLinearExpr.visit",
        boxed
    )]
    pub fn entry_visit(m: &mut lean_types::monad::IntToLinearM<'_>, e: Expr) -> R<IExpr> {
        with_atoms(m, |mm, st| visit(mm, st, &e))
    }

    /// A pair of linear expressions as Lean's `Option (Expr × Expr)`.
    fn pair_opt(p: Option<Pair>) -> lean_types::Option<lean_types::Prod<IExpr, IExpr>> {
        match p {
            Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
            None => lean_types::Option::none(),
        }
    }

    /// `ToLinear.eqCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.eqCnstr?", boxed)]
    pub fn entry_eq_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<IExpr, IExpr>>> {
        with_atoms(m, |mm, st| eq_cnstr_m(mm, st, &e)).map(pair_opt)
    }

    /// `ToLinear.leCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.leCnstr?", boxed)]
    pub fn entry_le_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<IExpr, IExpr>>> {
        with_atoms(m, |mm, st| le_cnstr_m(mm, st, &e)).map(pair_opt)
    }

    /// `ToLinear.dvdCnstr? e`.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.dvdCnstr?", boxed)]
    pub fn entry_dvd_cnstr_q(
        m: &mut lean_types::monad::IntToLinearM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<Int, IExpr>>> {
        let r = with_atoms(m, |mm, st| dvd_cnstr_m(mm, st, &e))?;
        Ok(match r {
            Some((d, le)) => lean_types::Option::some(lean_types::Prod::new(d, le)),
            None => lean_types::Option::none(),
        })
    }

    /// `ToLinear.run x`: `x` run from the empty state; its value and the atoms.
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ToLinear.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn entry_run(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
    ) -> R<lean_types::Prod<lean_obj::Obj, LArray<Expr>>> {
        use lean_obj::monad::MonadHandle as _;
        use lean_types::lean::meta::tactic::simp::arith::int::basic::{State, StateApi as _};
        let init = State::mk(
            ::lean_obj::retype(
                crate::meta::k_expr_map::derived::lean_meta_inst_inhabited_kexpr_map_default(),
            ),
            LArray::new(),
        );
        let (r, s) = lean_obj::monad::StateLayer::run(init, m.reborrow(), |tl| {
            let mut tl = tl.reborrow();
            Closure::cast_ref(&x)
                .call(&mut tl, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        });
        Ok(lean_types::Prod::new(r?, s.vars().clone()))
    }

    /// `toContextExpr ctx`.
    pub fn to_context_expr(m: &mut MetaM<'_>, ctx: &[Expr]) -> R<Expr> {
        let a = if ctx.is_empty() {
            RArray::leaf(crate::data::vocab::expr3::mk_int_lit(&int(0)))
        } else {
            lean_obj::retype(crate::data::data::rarray::of_array(lean_obj::retype(
                LArray::from_vec(ctx.to_vec()),
            )))
        };
        r_array_to_expr(m, konst(N_INT.get()), a)
    }

    /// `Poly.gcdCoeffs' p`.
    pub fn gcd_coeffs_prime(p: &IPoly) -> Nat {
        fn go(k: Nat, p: &IPoly) -> Nat {
            if k == Nat::small(1) {
                return k;
            }
            match p.view() {
                IPolyView::Num { .. } => k,
                IPolyView::Add { k: k2, p, .. } => go(nat_gcd(&k, &k2.nat_abs()), p),
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
        match p.view() {
            IPolyView::Num { .. } => Nat::small(1),
            IPolyView::Add { k, p, .. } => go(k.nat_abs(), p),
            _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
        }
    }

    /// `Poly.gcdAll p`.
    pub fn gcd_all(p: &IPoly) -> Nat {
        fn go(k: Nat, p: &IPoly) -> Nat {
            if k == Nat::small(1) {
                return k;
            }
            match p.view() {
                IPolyView::Num { k: k2 } => nat_gcd(&k, &k2.nat_abs()),
                IPolyView::Add { k: k2, p, .. } => go(nat_gcd(&k, &k2.nat_abs()), p),
                _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
            }
        }
        match p.view() {
            IPolyView::Num { k } => k.nat_abs(),
            IPolyView::Add { k, p, .. } => go(k.nat_abs(), p),
            _ => unreachable!("Int.Internal.Linear.Poly has two constructors"),
        }
    }

    fn nat_gcd(a: &Nat, b: &Nat) -> Nat {
        Int::of_nat(a).gcd(&Int::of_nat(b))
    }

    /// Structural equality of linear expressions (the derived `BEq`).
    fn expr_beq(a: &IExpr, b: &IExpr) -> bool {
        match (a.view(), b.view()) {
            (IExprView::Num { v: x }, IExprView::Num { v: y }) => x == y,
            (IExprView::Var { i: x }, IExprView::Var { i: y }) => x == y,
            (IExprView::Neg { a: x }, IExprView::Neg { a: y }) => expr_beq(x, y),
            (IExprView::Add { a: a1, b: b1 }, IExprView::Add { a: a2, b: b2 })
            | (IExprView::Sub { a: a1, b: b1 }, IExprView::Sub { a: a2, b: b2 }) => {
                expr_beq(a1, a2) && expr_beq(b1, b2)
            }
            (IExprView::MulL { k: k1, a: a1 }, IExprView::MulL { k: k2, a: a2 }) => {
                k1 == k2 && expr_beq(a1, a2)
            }
            (IExprView::MulR { a: a1, k: k1 }, IExprView::MulR { a: a2, k: k2 }) => {
                expr_beq(a1, a2) && k1 == k2
            }
            _ => false,
        }
    }

    fn is_num(e: &IExpr, n: i64) -> bool {
        matches!(e.view(), IExprView::Num { v } if *v == int(n))
    }

    /// `simpEq? e`.
    pub fn simp_eq_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some((a, b, atoms)) = eq_cnstr_q(m, e)? else {
            return Ok(None);
        };
        let e = crate::data::vocab::expr3::mk_int_eq(
            expr_denote_expr(&|x| atom(&atoms, x), &a),
            expr_denote_expr(&|x| atom(&atoms, x), &b),
        );
        let p = ilc::expr_norm(&IExpr::sub(a.clone(), b.clone()));
        let ctx = |m: &mut MetaM<'_>| to_context_expr(m, &atoms);
        let mk = |r: Expr, h: Expr, e: &Expr| {
            Some((
                r.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(e.clone(), r)),
            ))
        };
        if ilc::is_unsat_eq(&p) {
            let r = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_EQ_EQ_FALSE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if ilc::is_valid_eq(&p) {
            let r = konst(N_TRUE.get());
            let h = app_n(
                konst(N_IL_EQ_EQ_TRUE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        // The equation already of the form `p = 0`: checked first up to v4.36, after the `x = y` and
        // `x = k` cases (which also apply to it) in v4.37.
        let already_normal = |p: &IPoly| expr_beq(&poly_to_expr(p), &a) && is_num(&b, 0);
        if already_normal(&p) {
            return Ok(None);
        }
        // `.add 1 x (.add (-1) y (.num 0))` and `.add 1 x (.num k)`.
        if let IPolyView::Add { k, v: x, p: rest } = p.view() {
            if *k == int(1) {
                match rest.view() {
                    IPolyView::Add {
                        k: k2,
                        v: y,
                        p: rest2,
                    } if *k2 == int(-1)
                        && matches!(rest2.view(), IPolyView::Num { k } if *k == int(0)) =>
                    {
                        let r =
                            crate::data::vocab::expr3::mk_int_eq(atom(&atoms, x), atom(&atoms, y));
                        if slean_leanobj::expr_eq::expr_eqv(&r, &e) {
                            return Ok(None);
                        }
                        let h = app_n(
                            konst(N_IL_NORM_EQ_VAR.get()),
                            &[
                                ctx(m)?,
                                of_linear_expr(&a),
                                of_linear_expr(&b),
                                nat_lit(x),
                                nat_lit(y),
                                refl_true(),
                            ],
                        );
                        return Ok(mk(r, h, &e));
                    }
                    IPolyView::Num { k } => {
                        let nk = k.neg();
                        let r =
                            crate::data::vocab::expr3::mk_int_eq(atom(&atoms, x), int_to_expr(&nk));
                        if slean_leanobj::expr_eq::expr_eqv(&r, &e) {
                            return Ok(None);
                        }
                        let h = app_n(
                            konst(N_IL_NORM_EQ_VAR_CONST.get()),
                            &[
                                ctx(m)?,
                                of_linear_expr(&a),
                                of_linear_expr(&b),
                                nat_lit(x),
                                int_to_expr(&nk),
                                refl_true(),
                            ],
                        );
                        return Ok(mk(r, h, &e));
                    }
                    _ => {}
                }
            }
        }
        if false {
            return Ok(None);
        }
        let k = gcd_coeffs_prime(&p);
        if k == Nat::small(1) {
            let r = crate::data::vocab::expr3::mk_int_eq(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_EQ.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let ki = Int::of_nat(&k);
        if ilc::get_const(&p).emod(&ki) == int(0) {
            let p = ilc::div(&ki, p);
            let r = crate::data::vocab::expr3::mk_int_eq(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_EQ_COEFF.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    int_to_expr(&ki),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let r = konst(N_FALSE.get());
        let h = app_n(
            konst(N_IL_EQ_EQ_FALSE_OF_DIV_COEFF.get()),
            &[
                ctx(m)?,
                of_linear_expr(&a),
                of_linear_expr(&b),
                int_to_expr(&ki),
                refl_true(),
            ],
        );
        Ok(mk(r, h, &e))
    }

    /// `simpLe? e checkIfModified`.
    pub fn simp_le_q(
        m: &mut MetaM<'_>,
        e: &Expr,
        check_if_modified: bool,
    ) -> R<Option<(Expr, Expr)>> {
        let check_if_modified =
            crate::data::vocab::expr::is_app_of(e, N_LE.get()) && check_if_modified;
        let Some((a, b, atoms)) = le_cnstr_q(m, e)? else {
            return Ok(None);
        };
        let e = crate::data::vocab::expr3::mk_int_le(
            expr_denote_expr(&|x| atom(&atoms, x), &a),
            expr_denote_expr(&|x| atom(&atoms, x), &b),
        );
        let p = ilc::expr_norm(&IExpr::sub(a.clone(), b.clone()));
        let ctx = |m: &mut MetaM<'_>| to_context_expr(m, &atoms);
        let mk = |r: Expr, h: Expr, e: &Expr| {
            Some((
                r.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(e.clone(), r)),
            ))
        };
        if ilc::is_unsat_le(&p) {
            let r = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_LE_EQ_FALSE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if ilc::is_valid_le(&p) {
            let r = konst(N_TRUE.get());
            let h = app_n(
                konst(N_IL_LE_EQ_TRUE.get()),
                &[ctx(m)?, of_linear_expr(&a), of_linear_expr(&b), refl_true()],
            );
            return Ok(mk(r, h, &e));
        }
        if check_if_modified && expr_beq(&poly_to_expr(&p), &a) && is_num(&b, 0) {
            return Ok(None);
        }
        let k = gcd_coeffs_prime(&p);
        if k == Nat::small(1) {
            let r = crate::data::vocab::expr3::mk_int_le(
                poly_denote_expr(&|x| atom(&atoms, x), &p),
                crate::data::vocab::expr3::mk_int_lit(&int(0)),
            );
            let h = app_n(
                konst(N_IL_NORM_LE.get()),
                &[
                    ctx(m)?,
                    of_linear_expr(&a),
                    of_linear_expr(&b),
                    of_poly(&p),
                    refl_true(),
                ],
            );
            return Ok(mk(r, h, &e));
        }
        let ki = Int::of_nat(&k);
        let tight = ilc::get_const(&p).emod(&ki) != int(0);
        let p = ilc::div(&ki, p);
        let r = crate::data::vocab::expr3::mk_int_le(
            poly_denote_expr(&|x| atom(&atoms, x), &p),
            crate::data::vocab::expr3::mk_int_lit(&int(0)),
        );
        let thm = if tight {
            N_IL_NORM_LE_COEFF_TIGHT.get()
        } else {
            N_IL_NORM_LE_COEFF.get()
        };
        let h = app_n(
            konst(thm),
            &[
                ctx(m)?,
                of_linear_expr(&a),
                of_linear_expr(&b),
                of_poly(&p),
                int_to_expr(&ki),
                refl_true(),
            ],
        );
        Ok(mk(r, h, &e))
    }

    /// `simpRel? e`.
    pub fn simp_rel_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some(arg) = crate::data::util::recognizers::not_q(e).get().cloned() else {
            return simp_le_q(m, e, true);
        };
        let one = || crate::data::vocab::expr3::mk_int_lit(&int(1));
        let mut e_new: Option<(Expr, Expr)> = None;
        if let Some(x) = app_args_m(m, &arg, N_LE.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(
                        crate::data::vocab::expr3::mk_int_add(rhs.clone(), one()),
                        lhs.clone(),
                    ),
                    app_n(konst(N_INT_NOT_LE_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_GE.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(
                        crate::data::vocab::expr3::mk_int_add(lhs.clone(), one()),
                        rhs.clone(),
                    ),
                    app_n(konst(N_INT_NOT_GE_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_LT.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(rhs.clone(), lhs.clone()),
                    app_n(konst(N_INT_NOT_LT_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        } else if let Some(x) = app_args_m(m, &arg, N_GT.get(), 4) {
            if app_args_m(m, &x[0], N_INT.get(), 0).is_some() {
                let (lhs, rhs) = (&x[2], &x[3]);
                e_new = Some((
                    crate::data::vocab::expr3::mk_int_le(lhs.clone(), rhs.clone()),
                    app_n(konst(N_INT_NOT_GT_EQ.get()), &[lhs.clone(), rhs.clone()]),
                ));
            }
        }
        let Some((e_new, h1)) = e_new else {
            return Ok(None);
        };
        let Some((e_new2, h2)) = simp_le_q(m, &e_new, false)? else {
            return Ok(Some((e_new, h1)));
        };
        let h = app_n(
            Expr::r#const(
                N_EQ_TRANS.get().clone(),
                List::cons(level_one(), List::nil()),
            ),
            &[prop(), e.clone(), e_new, e_new2.clone(), h1, h2],
        );
        Ok(Some((e_new2, h)))
    }

    /// `simpDvd? e`.
    pub fn simp_dvd_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
        let Some((d, le, atoms)) = dvd_cnstr_q(m, e)? else {
            return Ok(None);
        };
        if d == int(0) {
            return Ok(None);
        }
        let lhs = crate::data::vocab::expr3::mk_int_dvd(
            int_to_expr(&d),
            expr_denote_expr(&|x| atom(&atoms, x), &le),
        );
        let p = ilc::expr_norm(&le);
        let g = ilc::gcd_coeffs(&p, d.clone());
        if ilc::get_const(&p).emod(&g) == int(0) {
            let p = ilc::div(&g, p);
            let d2 = d.ediv(&g);
            if expr_beq(&le, &poly_to_expr(&p)) {
                return Ok(None);
            }
            let rhs = crate::data::vocab::expr3::mk_int_dvd(
                int_to_expr(&d2),
                poly_denote_expr(&|x| atom(&atoms, x), &p),
            );
            let h = if g == int(1) {
                app_n(
                    konst(N_IL_NORM_DVD.get()),
                    &[
                        to_context_expr(m, &atoms)?,
                        int_to_expr(&d),
                        of_linear_expr(&le),
                        of_poly(&p),
                        refl_true(),
                    ],
                )
            } else {
                app_n(
                    konst(N_IL_NORM_DVD_GCD.get()),
                    &[
                        to_context_expr(m, &atoms)?,
                        int_to_expr(&d),
                        of_linear_expr(&le),
                        int_to_expr(&d2),
                        of_poly(&p),
                        int_to_expr(&g),
                        refl_true(),
                    ],
                )
            };
            Ok(Some((
                rhs.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(lhs, rhs)),
            )))
        } else {
            let rhs = konst(N_FALSE.get());
            let h = app_n(
                konst(N_IL_DVD_EQ_FALSE.get()),
                &[
                    to_context_expr(m, &atoms)?,
                    int_to_expr(&d),
                    of_linear_expr(&le),
                    refl_true(),
                ],
            );
            Ok(Some((
                rhs.clone(),
                hint(h, crate::data::vocab::expr3::mk_prop_eq(lhs, rhs)),
            )))
        }
    }

    /// `simpExpr? lhs`.
    pub fn simp_expr_q(m: &mut MetaM<'_>, lhs: &Expr) -> R<Option<(Expr, Expr)>> {
        let (e, ctx) = to_linear_expr(m, lhs)?;
        let p = ilc::expr_norm(&e);
        let e2 = poly_to_expr(&p);
        if expr_beq(&e, &e2) {
            return Ok(None);
        }
        let h = app_n(
            konst(N_IL_EXPR_EQ_OF_NORM_EQ.get()),
            &[
                to_context_expr(m, &ctx)?,
                of_linear_expr(&e),
                of_poly(&p),
                refl_true(),
            ],
        );
        let l = expr_denote_expr(&|x| atom(&ctx, x), &e);
        let r = poly_denote_expr(&|x| atom(&ctx, x), &p);
        Ok(Some((
            r.clone(),
            hint(h, crate::data::vocab::expr3::mk_int_eq(l, r)),
        )))
    }
=======
>>>>>>> main
}

/// The compiled entries.
pub mod exports {
    use super::*;

<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.isLinearTerm?", boxed)]
    pub fn is_linear_term_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(util::is_linear_term_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.isLinearTerm", boxed)]
    pub fn is_linear_term(e: &Expr) -> bool {
        util::is_linear_term(e)
||||||| base
    // `e` is borrowed by v4.37's compiled signatures and owned before.
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.isLinearTerm?",
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_linear_term_q(e: impl std::borrow::Borrow<Expr>) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(util::is_linear_term_q(e.borrow()))
    }
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.isLinearTerm",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_linear_term(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_term(e.borrow())
=======
    // `e` is borrowed by v4.37's compiled signatures and owned before.
    pub fn is_linear_term(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_term(e.borrow())
>>>>>>> main
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.isLinearCnstr", boxed)]
    pub fn is_linear_cnstr(e: &Expr) -> bool {
        util::is_linear_cnstr(e)
||||||| base
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.isLinearCnstr",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_linear_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_cnstr(e.borrow())
=======
    pub fn is_linear_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_cnstr(e.borrow())
>>>>>>> main
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.isLinearPosCnstr", boxed)]
    pub fn is_linear_pos_cnstr(e: &Expr) -> bool {
        util::is_linear_pos_cnstr(e)
||||||| base
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.isLinearPosCnstr",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_linear_pos_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_pos_cnstr(e.borrow())
=======
    pub fn is_linear_pos_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_pos_cnstr(e.borrow())
>>>>>>> main
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.isDvdCnstr", boxed)]
    pub fn is_dvd_cnstr(e: &Expr) -> bool {
        util::is_dvd_cnstr(e)
||||||| base
    #[lean_obj::lean_export(
        "Lean.Meta.Simp.Arith.isDvdCnstr",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn is_dvd_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_dvd_cnstr(e.borrow())
=======
    pub fn is_dvd_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_dvd_cnstr(e.borrow())
>>>>>>> main
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Nat.LinearExpr.toExpr")]
    pub fn nat_linear_expr_to_expr(e: NExpr) -> Expr {
        nat::linear_expr_to_expr(&e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Nat.LinearCnstr.toExpr")]
    pub fn nat_linear_cnstr_to_expr(c: NCnstr) -> Expr {
        nat::linear_cnstr_to_expr(&c)
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ofPoly")]
    pub fn int_of_poly(p: IPoly) -> Expr {
        int::of_poly(&p)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Arith.Int.ofLinearExpr")]
    pub fn int_of_linear_expr(e: IExpr) -> Expr {
        int::of_linear_expr(&e)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "arith/derived.rs"]
pub mod derived;
