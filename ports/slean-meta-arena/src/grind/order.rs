//! `grind`'s solver for orders (`src/Lean/Meta/Tactic/Grind/Order/`): its weights, its constraints, and the graph of the shortest paths that
//! it knows (spec 027 FR81).
//!
//! A path from `u` to `v` of weight `k` says `u ≤ v + k`, or `u < v + k`; between two nodes the graph has the shortest one alone. `E` is what
//! the caller has for a term.

use slean_base::number::Integer;
use slean_base::sync::Arc;
use std::cmp::Ordering;

/// The number of a node.
pub type Node = u32;

/// `Weight`: `k`, or a little less than `k` where it's strict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Weight(Form);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Form {
    /// `2 * k`, one less where it's strict: so weights are in the order of these numbers. (Lean has `x < y + k` as `x ≤ y + (k - ε)`.)
    Word(i64),
    /// One that isn't in a word.
    Long(Arc<(Integer, bool)>),
}

use Form::{Long, Word};

impl Weight {
    /// `{}`
    pub const ZERO: Weight = Weight(Word(0));

    /// `{ k, strict }`
    pub fn new(k: Integer, strict: bool) -> Weight {
        let n = k.magnitude().to_u64().map(i128::from);
        let n = n.map(|n| if k.is_below_zero() { -n } else { n });
        match n.map(|n| i64::try_from(2 * n - i128::from(strict))) {
            Some(Ok(n)) => Weight(Word(n)),
            _ => Weight(Long(Arc::new((k, strict)))),
        }
    }

    /// `k`
    pub fn k(&self) -> Integer {
        match &self.0 {
            Word(n) => ((n >> 1) + (n & 1)).into(),
            Long(w) => w.0.clone(),
        }
    }

    /// `strict`
    pub fn strict(&self) -> bool {
        match &self.0 {
            Word(n) => n & 1 == 1,
            Long(w) => w.1,
        }
    }

    /// `Weight.compare`: by `k`, and of two with one `k` the strict one is less.
    pub fn compare(&self, other: &Weight) -> Ordering {
        if let (Word(a), Word(b)) = (&self.0, &other.0) {
            return a.cmp(b);
        }
        let by_k = self.k().cmp(&other.k());
        by_k.then_with(|| other.strict().cmp(&self.strict()))
    }

    /// `Weight.add`
    pub fn plus(&self, other: &Weight) -> Weight {
        if let (Word(a), Word(b)) = (&self.0, &other.0)
            && let Some(n) = a.checked_add(*b)
        {
            // (of two strict ones the sum is strict once)
            return Weight(Word(n + (a & b & 1)));
        }
        Weight::new(self.k() + other.k(), self.strict() || other.strict())
    }

    /// `Weight.isNeg`
    pub fn is_neg(&self) -> bool {
        match &self.0 {
            Word(n) => *n < 0,
            Long(w) => w.0.is_below_zero(),
        }
    }

    /// `Weight.isZero`
    pub fn is_zero(&self) -> bool {
        self.0 == Word(0)
    }
}

/// `instToStringWeight`
impl std::fmt::Display for Weight {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let less = if self.strict() { "-ε" } else { "" };
        write!(f, "{}{less}", self.k())
    }
}

/// What the solver's steps count as heartbeats (spec 001 FR5): what Lean v4.36.0's compiled functions allocate for each, measured on graphs
/// made for them; where a step's count goes by what it finds, the least. ([`crate::beats::charged`] takes a quarter off.)
pub mod beats {
    /// `addEdge`, of any edge.
    pub const EDGE: usize = 6;
    /// `updateIfShorter`, of a path that isn't.
    pub const LOOKED_AT: usize = 4;
    /// `setDist` and `setProof`, of a new path, with `checkToPropagate`'s own.
    pub const PATH: usize = 17;
    /// `checkEqTrue` and `checkEqFalse`, of one constraint.
    pub const CONSTRAINT: usize = 3;
}

/// `Cnstr NodeId`: `u ≤ v + k`, or `u < v + k`.
#[derive(Clone, Debug)]
pub struct Cnstr<E> {
    /// The left side.
    pub u: Node,
    /// The right side.
    pub v: Node,
    /// `k`, strict for `<`: `Cnstr.getWeight`.
    pub weight: Weight,
    /// The constraint as a term.
    pub e: E,
    /// The proof that the term it was made of is `e`, where the two differ.
    pub h: Option<E>,
}

/// `ProofInfo`: the last step of a path.
#[derive(Clone, Debug)]
pub struct Step<E> {
    /// The node before the path's end.
    pub w: Node,
    /// The step's weight.
    pub k: Weight,
    /// Its proof.
    pub proof: E,
}

/// `ToPropagate`: what the paths say of a term, told once the graph is whole again.
#[derive(Clone, Debug)]
pub enum Told<E> {
    /// The term `e` of the constraint `c` is true (`holds`) or false, by the path from `u` to `v` of weight `k`.
    Cnstr {
        /// Which of the two.
        holds: bool,
        /// The constraint.
        c: Arc<Cnstr<E>>,
        /// Its term.
        e: E,
        /// Where the path begins.
        u: Node,
        /// Where it ends.
        v: Node,
        /// Its weight.
        k: Weight,
        /// The constraint's.
        k2: Weight,
    },
    /// The two nodes are equal.
    Eq(Node, Node),
}

/// `AssocList NodeId α`, turned round: what stands in front there is the last here.
#[derive(Clone, Debug)]
pub struct Ends<T> {
    nodes: Vec<Node>,
    what: Vec<T>,
}

impl<T> Default for Ends<T> {
    fn default() -> Self {
        let (nodes, what) = (Vec::new(), Vec::new());
        Ends { nodes, what }
    }
}

/// How many nodes are compared at once.
const AT_ONCE: usize = 16;

impl<T> Ends<T> {
    /// Where the entry of `v` is that Lean's functions find: the first one there.
    fn place(&self, v: Node) -> Option<usize> {
        let mut end = self.nodes.len();
        for part in self.nodes.rchunks(AT_ONCE) {
            end -= part.len();
            if part.iter().fold(false, |any, n| any | (*n == v)) {
                return part.iter().rposition(|n| *n == v).map(|i| end + i);
            }
        }
        None
    }

    /// `find? v`
    pub fn find(&self, v: Node) -> Option<&T> {
        self.place(v).map(|i| &self.what[i])
    }

    /// `insert v x`: a known one is changed where it stands, a new one comes in front.
    pub fn insert(&mut self, v: Node, x: T) {
        match self.place(v) {
            Some(i) => self.what[i] = x,
            None => self.insert_new(v, x),
        }
    }

    /// `insertNew v x`
    pub fn insert_new(&mut self, v: Node, x: T) {
        self.nodes.push(v);
        self.what.push(x);
    }

    /// The entries in the order of Lean's list.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (Node, &T)> {
        self.nodes.iter().copied().zip(&self.what).rev()
    }

    /// How many it has.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether it has none.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::number::Natural;
    use slean_base::random::Random;

    /// Lean's `Weight`, and its functions as `Order/Util.lean` has them.
    type Lean = (Integer, bool);

    fn compare(a: &Lean, b: &Lean) -> Ordering {
        match () {
            _ if a.0 < b.0 => Ordering::Less,
            _ if a.0 > b.0 => Ordering::Greater,
            _ if a.1 == b.1 => Ordering::Equal,
            _ if a.1 && !b.1 => Ordering::Less,
            _ => Ordering::Greater,
        }
    }

    /// spec 027 FR81: `Weight`'s functions give what Lean's do, at the ends of a word too, and one weight has one form.
    #[test]
    fn weights_are_numbers_and_a_little_less() {
        let mut ks: Vec<Integer> = (-3..4).map(Integer::from).collect();
        for shift in [61, 62, 63, 64, 130] {
            let n = &Natural::ONE << shift;
            for below_zero in [false, true] {
                let k = Integer::new(below_zero, n.clone());
                ks.extend((-2..3).map(|d| &k + Integer::from(d)));
            }
        }
        let all: Vec<Lean> = ks
            .into_iter()
            .flat_map(|k| [(k.clone(), true), (k, false)])
            .collect();
        let of = |w: &Lean| Weight::new(w.0.clone(), w.1);
        for a in &all {
            let x = of(a);
            assert_eq!((x.k(), x.strict()), *a);
            let is_neg = a.0 < Integer::ZERO || (a.0 == Integer::ZERO && a.1);
            assert_eq!(x.is_neg(), is_neg, "{x}");
            assert_eq!(x.is_zero(), a.0 == Integer::ZERO && !a.1, "{x}");
            assert_eq!(
                x.to_string(),
                if a.1 {
                    format!("{}-ε", a.0)
                } else {
                    a.0.to_string()
                }
            );
            for b in &all {
                let y = of(b);
                assert_eq!(x.compare(&y), compare(a, b), "{x} {y}");
                assert_eq!(x == y, a == b, "{x} {y}");
                assert_eq!(x.plus(&y), of(&(&a.0 + &b.0, a.1 || b.1)), "{x} {y}");
            }
        }
    }

    /// spec 027 FR81: the lists are `Lean.AssocList`s: a new entry in front, a known one changed where it is, and of two for one node, which
    /// a program can put there, the first.
    #[test]
    fn the_lists_are_leans() {
        let mut random = Random::new(3);
        for round in 0..300 {
            let mut ends = Ends::default();
            let mut list: Vec<(Node, usize)> = Vec::new();
            for step in 0..random.below(90) {
                let v = random.below(40) as Node;
                if round % 3 == 0 && step % 7 == 0 {
                    ends.insert_new(v, step);
                    list.insert(0, (v, step));
                    continue;
                }
                ends.insert(v, step);
                match list.iter().position(|x| x.0 == v) {
                    Some(i) => list[i].1 = step,
                    None => list.insert(0, (v, step)),
                }
                assert!(ends.iter().map(|(v, x)| (v, *x)).eq(list.iter().copied()));
                for v in 0..41 {
                    let first = list.iter().find(|x| x.0 == v).map(|x| &x.1);
                    assert_eq!(ends.find(v), first);
                }
            }
        }
    }
}
