//! Port of Lean v4.36.0's `src/kernel/abstract.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Expr.abstract` and `abstractRange`, which replace free variables or
//! metavariables by loose bound variables (the inverse of `instantiate`).

use crate::obj::*;
use crate::replace::replace_keeping;
use lean_obj::{LArray, Nat, Value};

#[inline]
fn name_hash(n: &ObjRef) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(n)
}

/// C++ `lean_expr_abstract_core`: the first `n` entries of `subst` (fvars or mvars, outermost
/// first) become loose bound variables.
pub fn abstract_core(e: &Expr, n: usize, subst: &[Expr]) -> Expr {
    if n == 0 || (!e.has_fvar() && !e.has_mvar()) {
        return e.clone();
    }
    let slice = &subst[..n];
    let mut has_f = false;
    let mut has_m = false;
    for v in slice {
        match v.kind() {
            ExprKind::FVar => has_f = true,
            ExprKind::MVar => has_m = true,
            _ => {}
        }
    }
    if (!has_f || !e.has_fvar()) && (!has_m || !e.has_mvar()) {
        return e.clone();
    }
    // Common case: `subst` has only FVars (no MVars) -> skip all MVar-only subtrees too!
    if !has_m {
        if n <= 8 {
            return replace_keeping(
                e,
                |m: &Expr, _: u32| !m.has_fvar(),
                |m, offset| {
                    if m.kind() != ExprKind::FVar {
                        return None;
                    }
                    let mn = m.fvar_name();
                    let mut i = n;
                    while i > 0 {
                        i -= 1;
                        let v = &slice[i];
                        if v.kind() == ExprKind::FVar && (v.ptr_eq(m) || name_eq(v.fvar_name(), mn))
                        {
                            let idx =
                                Nat::from_u64((offset as usize + n - i - 1) as u64).into_obj();
                            return Some(mk_bvar(&idx));
                        }
                    }
                    None
                },
            );
        }
        // Large `n` (> 8): flat open-addressed table mapping FVar name hash -> highest index in `slice`.
        let cap = (n * 2).next_power_of_two();
        let mask = cap - 1;
        let mut table = vec![(0u64, u32::MAX); cap];
        for (i, v) in slice.iter().enumerate().rev() {
            if v.kind() != ExprKind::FVar {
                continue;
            }
            let vn = v.fvar_name();
            let h = name_hash(vn);
            let mut slot = (h as usize) & mask;
            loop {
                let (sh, si) = table[slot];
                if si == u32::MAX {
                    table[slot] = (h, i as u32);
                    break;
                }
                if sh == h && name_eq(slice[si as usize].fvar_name(), vn) {
                    // Already recorded a higher index.
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
        return replace_keeping(
            e,
            |m: &Expr, _: u32| !m.has_fvar(),
            |m, offset| {
                if m.kind() != ExprKind::FVar {
                    return None;
                }
                let mn = m.fvar_name();
                let h = name_hash(mn);
                let mut slot = (h as usize) & mask;
                loop {
                    let (sh, si) = table[slot];
                    if si == u32::MAX {
                        return None;
                    }
                    if sh == h {
                        let v = &slice[si as usize];
                        if v.ptr_eq(m) || name_eq(v.fvar_name(), mn) {
                            let idx =
                                Nat::from_u64((offset as usize + n - (si as usize) - 1) as u64)
                                    .into_obj();
                            return Some(mk_bvar(&idx));
                        }
                    }
                    slot = (slot + 1) & mask;
                }
            },
        );
    }
    // General case (MVar or mixed FVar/MVar substitution).
    let keep = |m: &Expr, _: u32| (!has_f || !m.has_fvar()) && !m.has_mvar();
    replace_keeping(e, keep, |m, offset| {
        let kind = m.kind();
        let fv = has_f && kind == ExprKind::FVar;
        let mv = kind == ExprKind::MVar;
        if fv || mv {
            let mut i = n;
            while i > 0 {
                i -= 1;
                let v = &slice[i];
                if (fv
                    && v.kind() == ExprKind::FVar
                    && (v.ptr_eq(m) || name_eq(v.fvar_name(), m.fvar_name())))
                    || (mv
                        && v.kind() == ExprKind::MVar
                        && (v.ptr_eq(m) || name_eq(v.mvar_name(), m.mvar_name())))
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
// them directly).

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
