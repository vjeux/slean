//! `src/Lean/Elab/Tactic/Omega/MinNatAbs.lean` (Lean v4.37.0; Copyright (c) 2023 Lean FRO, LLC, Apache 2.0), for code that calls it by
//! name.

use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_meta_arena::omega;

/// `List.nonzeroMinimum xs`
pub fn nonzero_minimum(xs: List<Nat>) -> Nat {
    let xs: Vec<Natural> = xs.iter().map(Natural::from).collect();
    (&omega::nonzero_minimum(xs.iter())).into()
}

/// `List.minNatAbs xs`
pub fn min_nat_abs(xs: List<Int>) -> Nat {
    (&omega::min_abs(&integers(&xs))).into()
}

/// These numbers as the engine has them.
pub(super) fn integers(xs: &List<Int>) -> Vec<Integer> {
    xs.iter().map(Integer::from).collect()
}
