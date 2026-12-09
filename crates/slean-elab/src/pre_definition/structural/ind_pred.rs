//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/IndPred.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): `andProj`. The recursive-application replacement stays
//! compiled for now.

use crate::options::name_of;
use lean_obj::{LeanLazy, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi};

static AND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["And"]));

/// `andProj i n e`: the `i`th projection of `e`, a conjunction of `n` propositions.
pub fn and_proj(i: Nat, n: Nat, e: Expr) -> Expr {
    let (Some(mut i), Some(mut n)) = (i.to_u64(), n.to_u64()) else {
        // Past `u64`, neither index reaches its base case before the expression runs out.
        return e;
    };
    let mut e = e;
    loop {
        match (i, n) {
            (0, 1) => return e,
            (0, k) if k >= 1 => return Expr::proj(AND.get().clone(), Nat::from_u64(0), e),
            (i2, k) if i2 >= 1 && k >= 1 => {
                e = Expr::proj(AND.get().clone(), Nat::from_u64(1), e);
                i = i2 - 1;
                n = k - 1;
            }
            _ => return e,
        }
    }
}
