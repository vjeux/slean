//! `grind`'s solver for operators that are associative, and perhaps commutative (`src/Lean/Meta/Tactic/Grind/AC/`): its constraints and the
//! rules that make one of another (spec 027 FR81). Its sequences are [`slean_base::ac`]'s.

pub mod beats;
pub mod cnstr;

use crate::lean_map::{Key, hash_of};
use slean_base::ac::Seq;

impl Key for Seq {
    /// `instHashableSeq_lean.hash`: of `cons x s`, and of `var x` at the end.
    fn hash(&self) -> u64 {
        let mut xs = self.numbers().into_iter().rev();
        let x = xs.next().expect("a variable");
        let last = hash_of(0, [x.low_u64()]);
        xs.fold(last, |rest, x| hash_of(1, [x.low_u64(), rest]))
    }
}
