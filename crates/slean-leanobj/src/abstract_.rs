//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use crate::obj::*;
use crate::replace::replace_keeping;
use lean_obj::{LArray, Nat, Value};

/// C++ `lean_expr_abstract_core`: the first `n` entries of `subst` (fvars or mvars, outermost
/// first) become loose bound variables.
pub fn abstract_core(e: &Expr, n: usize, subst: &[Expr]) -> Expr {
    if !e.has_fvar() && !e.has_mvar() {
        return e.clone();
    }
    // The subterms the callback returns unchanged: no free or meta variable.
    let keep = |m: &Expr, _: u32| !m.has_fvar() && !m.has_mvar();
    replace_keeping(e, keep, |m, offset| {
        let mn = ExprNode::of(m);
        if !mn.has_fvar() && !mn.has_mvar() {
            return Some(m.clone()); // m contains no free/meta variables
        }
        let fv = mn.kind == ExprKind::FVar;
        let mv = mn.kind == ExprKind::MVar;
        if fv || mv {
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = &subst[i];
                let same = name_eq;
                if (fv && v.kind() == ExprKind::FVar && same(v.fvar_name(), m.fvar_name()))
                    || (mv && v.kind() == ExprKind::MVar && same(v.mvar_name(), m.mvar_name()))
                {
                    let idx = Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly instead of through lean-calls).

/// `Expr.abstractRange e n subst`: the first `n` entries of `subst` (all of them for a big `n`).
pub fn abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    let n = n.as_obj().unbox().map_or(s.len(), |n| n.min(s.len()));
    abstract_core(e, n, s)
}

/// `Expr.abstract e subst`.
pub fn abstract_(e: &Expr, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    abstract_core(e, s.len(), s)
}
