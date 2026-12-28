//! `grind`'s solver for linear arithmetic over the integers, `cutsat` (Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/`), in the
//! engine's form (spec 027 FR81): its polynomials are blocks ([`slean_base::linear`]), and a constraint is a value that names those it's
//! made of ([`cnstr`]).

pub mod beats;
pub mod cnstr;

use crate::lean_map::{Key, hash_int, hash_of};
use slean_base::linear::Poly;

impl Key for Poly {
    /// `instHashablePoly_lean.hash`: of `num k` at the end, and of `add k x p`.
    fn hash(&self) -> u64 {
        let last = hash_of(0, [hash_int(self.constant())]);
        let terms = self.terms().iter().rev();
        terms.fold(last, |rest, (k, x)| {
            hash_of(1, [hash_int(k), x.low_u64(), rest])
        })
    }
}
