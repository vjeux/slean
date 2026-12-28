//! `Lean.Grind.AC.Seq` (Lean v4.37.0's `src/Init/Grind/AC.lean`) and the operations on it (`src/Lean/Meta/Tactic/Grind/AC/Seq.lean`): a
//! sequence of variables, `var x` or `cons x s`, so never an empty one. Here its variables stand in one block. Each function gives, on
//! its blocks, what Lean's gives on the chains that these stand for.
//!
//! **A variable is any natural number** (spec 002 FR35). `grind` counts them from 0 on, so a block has words, and one with a number that
//! no word holds, which only a program writes, has the numbers themselves.

use crate::number::{Cut, Natural};
use crate::sync::Arc;
use std::cmp::Ordering;

/// `hugeFuel`
const HUGE_FUEL: usize = 1_000_000;

/// A sequence: at least one variable.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Seq(Vars);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Vars {
    Words(Arc<[u32]>),
    /// (only where one is no word, so that equal sequences are equal blocks)
    Any(Arc<[Natural]>),
}

/// What the variables of a block are.
trait Var: Ord + Clone {
    fn is_zero(&self) -> bool;
    fn block(xs: &[Self]) -> Vars;
}

impl Var for u32 {
    fn is_zero(&self) -> bool {
        *self == 0
    }
    fn block(xs: &[u32]) -> Vars {
        Vars::Words(xs.into())
    }
}

impl Var for Natural {
    fn is_zero(&self) -> bool {
        *self == Natural::ZERO
    }
    fn block(xs: &[Natural]) -> Vars {
        let words: Option<Vec<u32>> = xs.iter().map(Natural::to_u32).collect();
        words.map_or_else(|| Vars::Any(xs.into()), |w| Vars::Words(w.into()))
    }
}

/// Extend the longest matching prefix by one variable. The caller stops at a full
/// match, so `k` is strictly below the pattern length on entry.
#[inline]
fn kmp_step<V: Eq>(p: &[V], pi: &[usize], x: &V, mut k: usize) -> usize {
    while k > 0 && p[k] != *x {
        k = pi[k - 1];
    }
    k + usize::from(p[k] == *x)
}

/// Prefix function `pi[i]` = length of the longest proper prefix of `p[..=i]` that is also a
/// suffix of `p[..=i]`. (`pi` has `p.len()` zeros at first.)
fn kmp_prefix<V: Eq>(p: &[V], pi: &mut [usize]) {
    let mut k = 0usize;
    for i in 1..p.len() {
        k = kmp_step(p, pi, &p[i], k);
        pi[i] = k;
    }
}

/// `f` of [`kmp_prefix`] of `p`, which is on the stack where it's short: the solver's sequences have a few variables, and an
/// allocation takes longer than a search in them.
fn with_kmp_prefix<V: Eq, R>(p: &[V], f: impl FnOnce(&[usize]) -> R) -> R {
    let (mut short, mut long) = ([0usize; 16], Vec::new());
    let pi = match short.get_mut(..p.len()) {
        Some(pi) => pi,
        None => {
            long.resize(p.len(), 0);
            &mut long
        }
    };
    kmp_prefix(p, pi);
    f(pi)
}

/// First index `i` with `i + needle.len() <= hay.len()` and `hay[i..i + needle.len()] == needle`,
/// in O(`needle.len() + hay.len()`) via Knuth-Morris-Pratt (proved in `proofs/AcSequences.lean`).
fn find_subslice<V: Eq>(needle: &[V], hay: &[V]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if needle.len() > hay.len() {
        return None;
    }
    if needle.len() == 1 {
        return hay.iter().position(|x| x == &needle[0]);
    }
    with_kmp_prefix(needle, |pi| {
        let mut k = 0usize;
        for (j, x) in hay.iter().enumerate() {
            k = kmp_step(needle, pi, x, k);
            if k == needle.len() {
                return Some(j + 1 - needle.len());
            }
        }
        None
    })
}

/// First index `i` in `1..a.len()` such that `b.starts_with(&a[i..])`, in
/// O(`min(a.len(), b.len())`) via Knuth-Morris-Pratt (proved in `proofs/AcSequences.lean`).
fn find_overlap<V: Eq>(a: &[V], b: &[V]) -> Option<usize> {
    if a.len() <= 1 || b.is_empty() {
        return None;
    }
    let m = b.len().min(a.len() - 1);
    let pat = &b[..m];
    with_kmp_prefix(pat, |pi| {
        let mut k = 0usize;
        for x in &a[a.len() - m..] {
            k = kmp_step(pat, pi, x, k);
        }
        (k > 0).then(|| a.len() - k)
    })
}

/// The sequence of `xs`, if there are any.
fn of<V: Var>(xs: &[V]) -> Option<Seq> {
    (!xs.is_empty()).then(|| Seq(V::block(xs)))
}

/// `insert x`: `x` in front of the first of `a` that is greater.
fn inserted<V: Var>(x: &V, a: &[V]) -> Vec<V> {
    let at = a.iter().position(|y| x < y).unwrap_or(a.len());
    [&a[..at], std::slice::from_ref(x), &a[at..]].concat()
}

fn some<V: Var>(xs: &[V]) -> Seq {
    of(xs).expect("a variable")
}

/// `$f` with the variables of one sequence, or of two, as slices of one kind.
macro_rules! with {
    ($a:expr, |$x:ident| $f:expr) => {
        match &$a.0 {
            Vars::Words($x) => $f,
            Vars::Any($x) => $f,
        }
    };
    ($a:expr, $b:expr, |$x:ident, $y:ident| $f:expr) => {
        match (&$a.0, &$b.0) {
            (Vars::Words($x), Vars::Words($y)) => $f,
            _ => {
                let (x, y) = ($a.numbers(), $b.numbers());
                let ($x, $y) = (&x[..], &y[..]);
                $f
            }
        }
    };
}

impl Seq {
    /// The sequence of `xs`, if there are any.
    pub fn new(xs: &[Natural]) -> Option<Seq> {
        of(xs)
    }

    /// The sequence of `xs`, if there are any.
    pub fn of_words(xs: &[u32]) -> Option<Seq> {
        of(xs)
    }

    /// `var x`
    pub fn var(x: &Natural) -> Seq {
        some(std::slice::from_ref(x))
    }

    /// Its variables.
    pub fn numbers(&self) -> Vec<Natural> {
        match &self.0 {
            Vars::Words(xs) => xs.iter().map(|&x| x.into()).collect(),
            Vars::Any(xs) => xs.to_vec(),
        }
    }

    /// `length`
    pub fn length(&self) -> usize {
        with!(self, |a| a.len())
    }

    /// `isVar`
    pub fn is_var(&self) -> bool {
        self.length() == 1
    }

    /// `firstVar`, `startsWithVar`: the first one, as a sequence.
    pub fn first(&self) -> Seq {
        with!(self, |a| some(&a[..1]))
    }

    /// `lastVar`, `endsWithVar`: the last one, as a sequence.
    pub fn last(&self) -> Seq {
        with!(self, |a| some(&a[a.len() - 1..]))
    }

    /// `s₁.concat s₂`
    pub fn concat(&self, other: &Seq) -> Seq {
        with!(self, other, |a, b| some(&[&a[..], &b[..]].concat()))
    }

    /// `insert x`, of the one variable of `x`.
    pub fn insert(&self, x: &Seq) -> Seq {
        with!(self, x, |a, x| some(&inserted(&x[0], a)))
    }

    /// `sort`: each variable inserted, one after the other. (Equal ones are the same, so any sorting gives this.)
    pub fn sort(&self) -> Seq {
        with!(self, |a| {
            let mut a = a.to_vec();
            a.sort_unstable();
            some(&a)
        })
    }

    /// `erase0`: without the neutral element, but for one where nothing else is left.
    pub fn erase0(&self) -> Seq {
        with!(self, |a| {
            let (last, rest) = a.split_last().expect("a variable");
            let mut left: Vec<_> = rest.iter().filter(|x| !x.is_zero()).cloned().collect();
            if !last.is_zero() || left.is_empty() {
                left.push(last.clone());
            }
            some(&left)
        })
    }

    /// `eraseDup`: of equal neighbours one.
    pub fn erase_dup(&self) -> Seq {
        with!(self, |a| {
            let mut a = a.to_vec();
            a.dedup();
            some(&a)
        })
    }

    /// `s₁.union s₂`: `unionFuel hugeFuel`. (Of two sorted ones that's the sorted one of all their variables.)
    pub fn union(&self, other: &Seq) -> Seq {
        self.union_fuel(other, HUGE_FUEL.into())
    }

    /// `unionFuel fuel s₁ s₂`
    pub fn union_fuel(&self, other: &Seq, fuel: Cut) -> Seq {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let mut out = Vec::with_capacity(a.len() + b.len());
            // (one step of Lean's is for the last variable of a side)
            while a.len() > 1 && b.len() > 1 && fuel > out.len() {
                let side = if a[0] < b[0] { &mut a } else { &mut b };
                out.push(side[0].clone());
                *side = &side[1..];
            }
            match (a, b) {
                _ if fuel <= out.len() => out.extend([a, b].concat()),
                ([x], _) => out.extend(inserted(x, b)),
                (_, [y]) => out.extend(inserted(y, a)),
                _ => unreachable!("one side has its last variable left"),
            }
            some(&out)
        })
    }

    /// `contains x`, of the one variable of `x`.
    pub fn contains(&self, x: &Seq) -> bool {
        with!(self, x, |a, x| a.contains(&x[0]))
    }

    /// `contains 0`
    pub fn has_neutral(&self) -> bool {
        with!(self, |a| a.iter().any(Var::is_zero))
    }

    /// `isSorted`
    pub fn is_sorted(&self) -> bool {
        with!(self, |a| a.is_sorted())
    }

    /// `noAdjacentDuplicates`
    pub fn no_adjacent_duplicates(&self) -> bool {
        with!(self, |a| a.windows(2).all(|w| w[0] != w[1]))
    }

    /// `compare`: the shorter one first, then variable by variable.
    pub fn compare(&self, other: &Seq) -> Ordering {
        with!(self, other, |a, b| a
            .len()
            .cmp(&b.len())
            .then_with(|| a.cmp(b)))
    }

    /// `s₁.sharesVar s₂`, both sorted.
    pub fn shares_var(&self, other: &Seq) -> bool {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            while let ([x, a1 @ ..], [y, b1 @ ..]) = (a, b) {
                match x.cmp(y) {
                    Ordering::Equal => return true,
                    // (the last one of a sequence is held against all that's left of the other)
                    Ordering::Less if a1.is_empty() => return b1.contains(x),
                    Ordering::Greater if b1.is_empty() => return a1.contains(y),
                    Ordering::Less => a = a1,
                    Ordering::Greater => b = b1,
                }
            }
            false
        })
    }

    /// `s₁.subseq s₂`: whether `s₁` is a part of `s₂`, one beside the other: the first such place.
    pub fn subseq(&self, other: &Seq) -> Option<Beside> {
        with!(self, other, |a, b| {
            let i = find_subslice(a, b)?;
            Some(Beside {
                front: of(&b[..i]),
                behind: of(&b[i + a.len()..]),
            })
        })
    }

    /// `s₁.subset s₂`, both sorted: whether every variable of `s₁` is one of `s₂`, as often, and what's left of `s₂`.
    pub fn subset(&self, other: &Seq) -> Option<Option<Seq>> {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let mut rest = Vec::new();
            while let [x, a1 @ ..] = a {
                match b {
                    [y, b1 @ ..] if x == y => (a, b) = (a1, b1),
                    [y, b1 @ ..] if x > y => {
                        rest.push(y.clone());
                        b = b1;
                    }
                    _ => return None,
                }
            }
            rest.extend_from_slice(b);
            Some(of(&rest))
        })
    }

    /// `s₁.superposeAC? s₂`, both sorted: `(r₁, c, r₂)` with `s₁ = r₁ ∪ c` and `s₂ = r₂ ∪ c`, if none of them is empty.
    pub fn superpose_ac(&self, other: &Seq) -> Option<[Seq; 3]> {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let (mut r1, mut c, mut r2) = (Vec::new(), Vec::new(), Vec::new());
            while let ([x, a1 @ ..], [y, b1 @ ..]) = (a, b) {
                match x.cmp(y) {
                    Ordering::Equal => {
                        c.push(x.clone());
                        (a, b) = (a1, b1);
                    }
                    Ordering::Less => {
                        r1.push(x.clone());
                        a = a1;
                    }
                    Ordering::Greater => {
                        r2.push(y.clone());
                        b = b1;
                    }
                }
            }
            r1.extend_from_slice(a);
            r2.extend_from_slice(b);
            Some([of(&r1)?, of(&c)?, of(&r2)?])
        })
    }

    /// `s₁.superpose? s₂`: `(p, c, s)` with `s₁ = p ++ c` and `s₂ = c ++ s`, if none of them is empty: for the longest such `c`.
    pub fn superpose(&self, other: &Seq) -> Option<[Seq; 3]> {
        with!(self, other, |a, b| {
            let i = find_overlap(a, b)?;
            // (`.exact`: Lean gives up there)
            Some([of(&a[..i])?, of(&a[i..])?, of(&b[a.len() - i..])?])
        })
    }
}

/// `SubseqResult`: what's in front of the part, and behind it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Beside {
    /// `p` of `p ++ s₁ ++ s`
    pub front: Option<Seq>,
    /// `s` of `p ++ s₁ ++ s`
    pub behind: Option<Seq>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seq(xs: &[u32]) -> Seq {
        Seq::of_words(xs).expect("a variable")
    }

    /// spec 027 FR81: Lean's own examples beside its definitions (`AC/Seq.lean`).
    #[test]
    fn as_leans_examples_say() {
        let beside = |f: &[u32], b: &[u32]| {
            let (front, behind) = (Seq::of_words(f), Seq::of_words(b));
            Some(Beside { front, behind })
        };
        for (a, b, r) in [
            (&[1][..], &[1][..], beside(&[], &[])),
            (&[1], &[2], None),
            (&[1, 2], &[2], None),
            (&[1], &[1, 2], beside(&[], &[2])),
            (&[2], &[0, 1, 2], beside(&[0, 1], &[])),
            (&[1, 2], &[0, 1, 2, 3], beside(&[0], &[3])),
            (&[2, 2], &[0, 1, 2, 2, 3, 4], beside(&[0, 1], &[3, 4])),
        ] {
            assert_eq!(seq(a).subseq(&seq(b)), r, "{a:?} {b:?}");
        }
        for (a, b, r) in [
            (&[1][..], &[1][..], Some(&[][..])),
            (&[1], &[2], None),
            (&[1, 2], &[2], None),
            (&[2], &[0, 1, 2], Some(&[0, 1])),
            (&[2, 2], &[0, 1, 2, 2, 3, 4], Some(&[0, 1, 3, 4])),
            (
                &[1, 2],
                &[0, 1, 1, 1, 2, 2, 3, 4],
                Some(&[0, 1, 1, 2, 3, 4]),
            ),
        ] {
            assert_eq!(seq(a).subset(&seq(b)), r.map(Seq::of_words), "{a:?} {b:?}");
        }
        for (a, b, r) in [
            (&[0, 1, 2][..], &[2, 3][..], true),
            (&[2, 3], &[0, 1, 2], true),
            (&[0, 1, 2], &[3, 3], false),
            (&[0, 2, 3], &[0, 1, 2], true),
        ] {
            assert_eq!(seq(a).shares_var(&seq(b)), r, "{a:?} {b:?}");
        }
        for (a, r) in [
            (&[1, 0][..], &[1][..]),
            (&[0, 1], &[1]),
            (&[0, 1, 2], &[1, 2]),
            (&[0, 0], &[0]),
        ] {
            assert_eq!(seq(a).erase0(), seq(r), "{a:?}");
        }
    }

    /// spec 002 FR35, spec 027 FR81: a variable that's no word is another one than each word, and stands where the number does.
    #[test]
    fn a_variable_is_any_number() {
        let big = &Natural::ONE << 64;
        let of = |xs: &[&Natural]| {
            let xs: Vec<Natural> = xs.iter().map(|&x| x.clone()).collect();
            Seq::new(&xs).expect("a variable")
        };
        let (zero, one) = (Natural::ZERO, Natural::ONE);
        let (a, b) = (of(&[&zero, &big]), of(&[&zero, &one]));
        assert_ne!(Seq::var(&big), Seq::var(&zero));
        assert_eq!(
            (a.compare(&b), b.compare(&a)),
            (Ordering::Greater, Ordering::Less)
        );
        assert_eq!(b.union(&a), of(&[&zero, &zero, &one, &big]));
        // without the large one it's a block of words again
        assert_eq!(Seq::var(&big).subset(&a), Some(Some(seq(&[0]))));
        assert_eq!(
            b.concat(&a).numbers(),
            [&zero, &one, &zero, &big].map(Clone::clone)
        );
        assert!(a.has_neutral() && a.contains(&Seq::var(&big)) && !b.contains(&Seq::var(&big)));
    }

    /// spec 027 FR81, spec 006 FR19: KMP `subseq` and `superpose` match the naive definition
    /// across periodic/repetitive sequences, `.exact` overlaps, and big `Natural` variables.
    #[test]
    fn kmp_subseq_and_superpose_match_definition() {
        let naive_subseq = |a: &[u32], b: &[u32]| {
            (0..=b.len().checked_sub(a.len())?).find(|&i| b[i..].starts_with(a))
        };
        let naive_overlap = |a: &[u32], b: &[u32]| (1..a.len()).find(|&i| b.starts_with(&a[i..]));

        // `.exact` case: [1, 2, 2] and [2, 2] overlap at i = 1 with exact match, so Lean gives None
        // (must NOT skip to i = 2).
        assert_eq!(seq(&[1, 2, 2]).superpose(&seq(&[2, 2])), None);
        assert_eq!(
            seq(&[1, 2, 2]).superpose(&seq(&[2, 2, 3])),
            Some([seq(&[1]), seq(&[2, 2]), seq(&[3])])
        );
        assert_eq!(seq(&[1]).superpose(&seq(&[1, 2])), None);
        assert_eq!(seq(&[1, 2]).superpose(&seq(&[2])), None);

        // Adversarial repetitive patterns.
        let mut pat = vec![1u32; 500];
        pat.push(2);
        let mut hay = vec![1u32; 1000];
        hay.push(2);
        assert_eq!(find_subslice(&pat, &hay), Some(500));
        assert_eq!(find_overlap(&hay, &pat), Some(500));
        assert_eq!(seq(&hay).superpose(&seq(&pat)), None);
        let mut pat3 = vec![1u32; 500];
        pat3.push(3);
        assert_eq!(find_overlap(&pat, &pat3), None);
        assert_eq!(
            seq(&vec![1u32; 600]).superpose(&seq(&pat3)),
            Some([seq(&vec![1u32; 100]), seq(&vec![1u32; 500]), seq(&[3])])
        );

        // All pairs of binary words up to six letters, including the empty slices.
        let words: Vec<Vec<u32>> = (1u32..128)
            .map(|code| (0..code.ilog2()).map(|i| (code >> i) & 1).collect())
            .collect();
        for a in &words {
            for b in &words {
                assert_eq!(find_subslice(a, b), naive_subseq(a, b));
                assert_eq!(find_overlap(a, b), naive_overlap(a, b));
            }
        }

        // Longer sequences over small alphabets.
        let mut rng = crate::random::Random::new(42);
        for _ in 0..2000 {
            let la = 1 + rng.below(20);
            let lb = 1 + rng.below(24);
            let alpha = 1 + rng.below(3);
            let a: Vec<u32> = (0..la).map(|_| rng.below(alpha) as u32).collect();
            let b: Vec<u32> = (0..lb).map(|_| rng.below(alpha) as u32).collect();
            assert_eq!(
                find_subslice(&a, &b),
                naive_subseq(&a, &b),
                "{a:?} in {b:?}"
            );
            assert_eq!(
                find_overlap(&a, &b),
                naive_overlap(&a, &b),
                "{a:?} over {b:?}"
            );
        }

        // Big `Natural` variables (`Vars::Any` path).
        let big = &Natural::ONE << 80;
        let big2 = &big + Natural::ONE;
        let s1 = Seq::new(&[Natural::ZERO, big.clone(), big.clone()]).unwrap();
        let s2 = Seq::new(&[big.clone(), big.clone(), big2.clone()]).unwrap();
        assert_eq!(
            s1.superpose(&s2),
            Some([
                Seq::var(&Natural::ZERO),
                Seq::new(&[big.clone(), big.clone()]).unwrap(),
                Seq::var(&big2),
            ])
        );
        let s3 = Seq::new(&[big.clone(), big.clone()]).unwrap();
        assert_eq!(
            s3.subseq(&s2),
            Some(Beside {
                front: None,
                behind: Some(Seq::var(&big2)),
            })
        );
    }
}
