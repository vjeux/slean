//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Arith/Util.lean`,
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

// The certificate lemmas: v4.37's simprocs prove with their kernel-reduction variants (`_k`,
// Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Simp.lean), which keep the kernel from unfolding `Nat.ble`
// on large literals (tests/elab/grind_kernel_expensive_atoms).

crate::static_name! {
    N_NL_EQ_FALSE_OF_IS_UNSAT = "Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat";
    N_NL_EQ_TRUE_OF_IS_VALID = "Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid";
    N_NL_CNSTR_EQ_OF_TO_NORM_POLY_EQ = "Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq";
    N_NL_EXPR_EQ_OF_TO_NORM_POLY_EQ = "Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq";
    N_IL_EQ_EQ_FALSE = "Int.Internal.Linear.eq_eq_false";
    N_IL_EQ_EQ_TRUE = "Int.Internal.Linear.eq_eq_true";
    N_IL_NORM_EQ_VAR = "Int.Internal.Linear.norm_eq_var";
    N_IL_NORM_EQ_VAR_CONST = "Int.Internal.Linear.norm_eq_var_const";
    N_IL_NORM_EQ = "Int.Internal.Linear.norm_eq";
    N_IL_NORM_EQ_COEFF = "Int.Internal.Linear.norm_eq_coeff";
    N_IL_EQ_EQ_FALSE_OF_DIV_COEFF = "Int.Internal.Linear.eq_eq_false_of_divCoeff";
    N_IL_LE_EQ_FALSE = "Int.Internal.Linear.le_eq_false";
    N_IL_LE_EQ_TRUE = "Int.Internal.Linear.le_eq_true";
    N_IL_NORM_LE = "Int.Internal.Linear.norm_le";
    N_IL_NORM_LE_COEFF_TIGHT = "Int.Internal.Linear.norm_le_coeff_tight";
    N_IL_NORM_LE_COEFF = "Int.Internal.Linear.norm_le_coeff";
    N_IL_NORM_DVD = "Int.Internal.Linear.norm_dvd";
    N_IL_NORM_DVD_GCD = "Int.Internal.Linear.norm_dvd_gcd";
    N_IL_DVD_EQ_FALSE = "Int.Internal.Linear.dvd_eq_false";
    N_IL_EXPR_EQ_OF_NORM_EQ = "Int.Internal.Linear.Expr.eq_of_norm_eq";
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
    Expr::from_obj(Closure::from_obj(inst.to_expr().clone()).into_apply1(i.clone().into_obj()))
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
            // v4.34 added the numeral test (Lean/Meta/Tactic/Simp/Arith/Util.lean): up to v4.33
            // any product of a supported type passes the filter.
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
    pub fn parent_is_target(parent: impl std::borrow::Borrow<lean_types::Option<Expr>>) -> bool {
        // Borrowed by v4.37's compiled signature, owned before.
        match parent.borrow().get() {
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
                // v4.37 reifies a negative numeral `-n` as `.num (-n)`, as `Poly.toExpr` writes it,
                // so the normal-form comparisons see an unchanged term as unchanged.
                if false {
                    if let Some(n) = crate::meta::lit_values::get_int_value_q(m, e)? {
                        return Ok(IExpr::num(n));
                    }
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
}

/// The compiled entries.
pub mod exports {
    use super::*;

    // `e` is borrowed by v4.37's compiled signatures and owned before.
    pub fn is_linear_term(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_term(e.borrow())
    }
    pub fn is_linear_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_cnstr(e.borrow())
    }
    pub fn is_linear_pos_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_linear_pos_cnstr(e.borrow())
    }
    pub fn is_dvd_cnstr(e: impl std::borrow::Borrow<Expr>) -> bool {
        util::is_dvd_cnstr(e.borrow())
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
