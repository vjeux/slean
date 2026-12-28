//! What a solver of `grind`'s does with constraints whose proofs name others, whichever kinds it has (spec 027 FR81).

use slean_base::hash::table::FxHashSet;
use smallvec::SmallVec;

/// What a proof names, in Lean's order.
pub type Named<C> = SmallVec<[C; 3]>;

/// A constraint of any of a solver's kinds, as whoever names it has it.
pub trait Names: Clone {
    /// Its address: what tells it from others.
    fn at(&self) -> usize;

    /// The constraints that its proof names, in Lean's order.
    fn named(&self) -> Named<Self>;

    /// Those that it names, where nobody else has it: it's freed without them.
    fn into_named(self) -> Named<Self>;
}

/// `f` on each constraint of `of`, and on each that one of these names, once.
pub fn each<C: Names>(of: impl IntoIterator<Item = C>, mut f: impl FnMut(&C)) {
    let mut seen = FxHashSet::default();
    let mut left: Vec<C> = of.into_iter().collect();
    while let Some(c) = left.pop() {
        if seen.insert(c.at()) {
            f(&c);
            left.extend(c.named());
        }
    }
}

/// Frees `left`, and what only those name, one after the other. (A chain of proofs can be long, and each freed inside the one before would need a
/// deep stack: so whoever frees a constraint takes it apart, and those that nobody else names after it.)
pub fn free<C: Names>(mut left: Named<C>) {
    while let Some(c) = left.pop() {
        left.extend(c.into_named());
    }
}
