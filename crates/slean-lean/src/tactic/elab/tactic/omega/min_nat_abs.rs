//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Omega.MinNatAbs`
//! (Lean/Elab/Tactic/Omega/MinNatAbs.lean): the definitions (`List.nonzeroMinimum`,
//! `List.minNatAbs`, `List.maxNatAbs`); the file's theorems have no code.

use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::prelude::*;

/// `List.nonzeroMinimum xs`: the least non-zero entry, or zero if all entries are zero.
pub fn nonzero_minimum<'a>(xs: impl IntoIterator<Item = &'a Nat>) -> Nat {
    let mut best: Option<&Nat> = None;
    for x in xs {
        if x.is_zero() {
            continue;
        }
        // `List.min?` keeps the first of equal minima (`min a b = if a ≤ b then a else b`).
        best = match best {
            Some(b) if b <= x => Some(b),
            _ => Some(x),
        };
    }
    best.cloned().unwrap_or_else(|| Nat::small(0))
}

/// `List.minNatAbs xs`: the least non-zero absolute value, or zero if all entries are zero.
pub fn min_nat_abs<'a>(xs: impl IntoIterator<Item = &'a Int>) -> Nat {
    let abs: Vec<Nat> = xs.into_iter().map(Int::nat_abs).collect();
    nonzero_minimum(abs.iter())
}

/// `List.maxNatAbs xs`: the greatest absolute value, or zero for the empty list.
pub fn max_nat_abs<'a>(xs: impl IntoIterator<Item = &'a Int>) -> Nat {
    let mut best: Option<Nat> = None;
    for x in xs {
        let a = x.nat_abs();
        // `List.max?`: `max a b = if a ≤ b then b else a`.
        best = match best {
            Some(b) if !(b <= a) => Some(b),
            _ => Some(a),
        };
    }
    best.unwrap_or_else(|| Nat::small(0))
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.List.nonzeroMinimum")]
    pub fn nonzero_minimum(xs: List<Nat>) -> Nat {
        crate::tactic::init_ports();
        super::nonzero_minimum(xs.iter())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.List.minNatAbs")]
    pub fn min_nat_abs(xs: List<Int>) -> Nat {
        crate::tactic::init_ports();
        super::min_nat_abs(xs.iter())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.List.maxNatAbs")]
    pub fn max_nat_abs(xs: List<Int>) -> Nat {
        crate::tactic::init_ports();
        super::max_nat_abs(xs.iter())
    }
}
