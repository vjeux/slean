//! `grind`'s solver for commutative rings on the engine's form (spec 027 FR82): monomials and polynomials are blocks of numbers
//! ([`slean_base::ring`]), and a constraint is a value that names the ones it's made of ([`cnstr`]).

use crate::lean_map::{Key, hash_int, hash_of};
use slean_base::ring::{Mon, Poly};

pub mod beats;
pub mod cnstr;

impl Key for Mon {
    /// `instHashableMon.hash`: of `mult { x, k } m`, and of `unit` at the end.
    fn hash(&self) -> u64 {
        let powers = self.powers().into_iter().rev();
        powers.fold(0, |rest, (x, k)| {
            let power = hash_of(0, [x.low_u64(), k.low_u64()]);
            hash_of(1, [power, rest])
        })
    }
}

impl Key for Poly {
    /// `instHashablePoly.hash`: of `add k m p`, and of `num k` at the end.
    fn hash(&self) -> u64 {
        let last = hash_of(0, [hash_int(self.constant())]);
        let terms = self.terms().iter().rev();
        terms.fold(last, |rest, (k, m)| {
            hash_of(1, [hash_int(k), m.hash(), rest])
        })
    }
}
