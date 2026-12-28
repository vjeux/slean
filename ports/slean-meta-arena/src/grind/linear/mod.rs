//! `grind`'s solver for linear arithmetic on the engine's form (spec 027 FR81): a polynomial is a block of numbers
//! ([`slean_base::linarith`]), a constraint a value that names the ones it's made of ([`cnstr`]), and a variable's value a number of the
//! engine's ([`values`]).

use crate::lean_map::{Key, hash_int, hash_of};
use slean_base::linarith::Poly;

pub mod beats;
pub mod cnstr;
pub mod values;

impl Key for Poly {
    /// `instHashablePoly.hash`: of `add k v p`, and of `nil` at the end.
    fn hash(&self) -> u64 {
        let terms = self.terms().iter().rev();
        terms.fold(hash_of(0, []), |rest, (k, v)| {
            hash_of(1, [hash_int(k), v.low_u64(), rest])
        })
    }
}
