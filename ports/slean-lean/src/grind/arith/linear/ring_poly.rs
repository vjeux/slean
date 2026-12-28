//! The polynomials of rings that `grind`'s linear solver has, where a fact is about a ring: Lean's own objects, with the few things that it
//! does with them.

use crate::grind::arith::comm_ring::safe_poly::poly_find_inv_numeral_var_q;
use crate::grind::handles::Res;
use crate::grind::var_rename::FoundVars;
use crate::sym::arith::to_expr::{poly_expr, ring_expr};
use crate::sym::arith::var_rename::{
    expr_collect_vars, expr_rename_vars, poly_collect_vars, poly_rename_vars,
};
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver as lean;
use lean_types::init::grind::ring::comm_solver::{Expr, Poly};
use lean_types::lean::meta::tactic::grind::var_rename::VarRename;
use lean_types::monad::RingM;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_init::tactics::init::grind::ring::comm_solver::{
    cancel_var_prime, max_degree_of, mul_const, to_poly,
};
use slean_meta_arena::lean_map::Key;

type Rt = crate::data::derive_rt::Rt;

/// A polynomial of a ring's.
#[derive(Clone)]
pub(crate) struct RingPoly(pub(crate) Poly);

impl RingPoly {
    /// `(lhs.sub rhs).toPoly`
    pub(super) fn difference(lhs: &Expr, rhs: &Expr) -> RingPoly {
        RingPoly(to_poly(Expr::sub(lhs.clone(), rhs.clone())))
    }

    /// `p.mulConst k`
    pub(super) fn times(&self, k: &Integer) -> RingPoly {
        RingPoly(mul_const(&Int::from(k), self.0.clone()))
    }

    /// `p.findInvNumeralVar?`: a numeral whose inverse a variable is, and that variable.
    pub(super) fn inverse(&self, m: &mut RingM<'_>) -> Res<Option<(Integer, Natural)>> {
        let found = poly_find_inv_numeral_var_q(m, &self.0)?;
        let numbers = found.get().map(|f| {
            let val = Integer::from(Natural::from(f.fst()));
            (val, Natural::from(f.snd()))
        });
        Ok(numbers)
    }

    /// `p.maxDegreeOf x`
    pub(super) fn degree_of(&self, x: &Natural) -> Natural {
        Natural::from(&max_degree_of(&self.0, &Nat::from(x)))
    }

    /// `p.cancelVar val x`
    pub(super) fn cancel(&self, val: &Integer, x: &Natural) -> RingPoly {
        let zero = Poly::num(Int::from_i64(0));
        let (val, x) = (Int::from(val), Nat::from(x));
        RingPoly(cancel_var_prime(&val, &x, self.0.clone(), zero))
    }

    /// Its variables, and `found`.
    pub(super) fn vars(&self, found: FoundVars) -> FoundVars {
        poly_collect_vars(&self.0, found)
    }

    /// `ofPoly`, with its variables renamed.
    pub(super) fn expr(&self, f: &VarRename) -> lean_types::lean::expr::Expr {
        poly_expr(&poly_rename_vars(&self.0, f))
    }
}

/// `val ^ n`
pub(super) fn power(val: &Integer, n: &Natural) -> Integer {
    Integer::from(&slean_init::arith::init::data::int::basic::pow(
        &Int::from(val),
        &Nat::from(n),
    ))
}

impl PartialEq for RingPoly {
    fn eq(&self, other: &RingPoly) -> bool {
        lean::lean_grind_comm_ring_inst_beq_poly_beq::<Rt>(&self.0, &other.0)
    }
}

impl Key for RingPoly {
    fn hash(&self) -> u64 {
        lean::lean_grind_comm_ring_inst_hashable_poly_hash::<Rt>(&self.0)
    }
}

/// An expression of a ring's, as a key of `ringExprDecls` (`instHashableExpr`, `instBEqExpr`).
pub(super) struct RingTerm(pub(super) Expr);

impl RingTerm {
    /// Its variables, and `found`.
    pub(super) fn vars(&self, found: FoundVars) -> FoundVars {
        expr_collect_vars(&self.0, found)
    }

    /// `ofRingExpr`, with its variables renamed.
    pub(super) fn expr(&self, f: &VarRename) -> lean_types::lean::expr::Expr {
        ring_expr(&expr_rename_vars(&self.0, f))
    }
}

impl PartialEq for RingTerm {
    fn eq(&self, other: &RingTerm) -> bool {
        lean::lean_grind_comm_ring_inst_beq_expr_beq::<Rt>(&self.0, &other.0)
    }
}

impl Key for RingTerm {
    fn hash(&self) -> u64 {
        lean::lean_grind_comm_ring_inst_hashable_expr_hash::<Rt>(&self.0)
    }
}
