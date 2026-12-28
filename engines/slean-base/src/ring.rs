//! `Lean.Grind.CommRing.Mon` and `Poly` (Lean v4.37.0's `src/Init/Grind/Ring/CommSolver.lean`) and the operations on them (there, and in
//! `src/Lean/Meta/Sym/Arith/Poly.lean`). A monomial is a chain of powers of variables; here its powers stand in one block. A polynomial is
//! a chain of monomials with their coefficients, and a constant at its end; here the terms stand in one block, the constant beside them.
//! Each function gives, on its blocks, what Lean's gives on the chains that these stand for, whatever is in them: terms in no order, a
//! variable twice, an exponent or a coefficient that's 0.
//!
//! **What Lean's functions allocate is counted here** ([`heartbeats`](crate::heartbeats)), so that a large power ends at its limit as in
//! Lean: the coefficients that are objects there, and the cells of the chains that somebody holds (`in_place` where nobody does). A variable
//! or an exponent that's an object isn't counted.
//!
//! **A variable and an exponent are any natural numbers** (spec 002 FR35), a coefficient is any integer. `grind` counts variables from 0
//! on, so a block has words, and one with a number that no word holds has the numbers themselves.

use crate::heartbeats::{as_int, cells, in_place, int, nat, nat_abs};
use crate::number::{Cut, Integer, Natural};
use crate::sync::Arc;
use std::cmp::Ordering;

/// A monomial: powers, each a variable and its exponent. `unit` has none.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Mon(Powers);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Powers {
    Words(Arc<[(u32, u32)]>),
    /// (only where a number is no word, so that equal monomials are equal blocks)
    Any(Arc<[(Natural, Natural)]>),
}

/// What the numbers of a block are.
trait Number: Ord + Clone {
    /// The sum, if it's a number of this kind.
    fn plus(&self, other: &Self) -> Option<Self>;
    /// `a - b`, 0 where `b` is the greater one.
    fn minus(&self, other: &Self) -> Self;
    fn is_zero(&self) -> bool;
    fn block(powers: Vec<(Self, Self)>) -> Powers;
}

impl Number for u32 {
    fn plus(&self, other: &u32) -> Option<u32> {
        self.checked_add(*other)
    }
    fn minus(&self, other: &u32) -> u32 {
        self.saturating_sub(*other)
    }
    fn is_zero(&self) -> bool {
        *self == 0
    }
    fn block(powers: Vec<(u32, u32)>) -> Powers {
        Powers::Words(powers.into())
    }
}

impl Number for Natural {
    fn plus(&self, other: &Natural) -> Option<Natural> {
        Some(self + other)
    }
    fn minus(&self, other: &Natural) -> Natural {
        self - other
    }
    fn is_zero(&self) -> bool {
        *self == Natural::ZERO
    }
    fn block(powers: Vec<(Natural, Natural)>) -> Powers {
        let words = powers.iter().map(|(x, k)| Some((x.to_u32()?, k.to_u32()?)));
        let words: Option<Vec<(u32, u32)>> = words.collect();
        words.map_or_else(|| Powers::Any(powers.into()), |w| Powers::Words(w.into()))
    }
}

fn of<N: Number>(powers: Vec<(N, N)>) -> Mon {
    Mon(N::block(powers))
}

/// `$f` with the powers of one monomial, or of two, as slices of one kind.
macro_rules! with {
    ($a:expr, |$x:ident| $f:expr) => {
        match &$a.0 {
            Powers::Words($x) => $f,
            Powers::Any($x) => $f,
        }
    };
    ($a:expr, $b:expr, |$x:ident, $y:ident| $f:expr) => {
        match (&$a.0, &$b.0) {
            (Powers::Words($x), Powers::Words($y)) => $f,
            _ => {
                let (x, y) = ($a.powers(), $b.powers());
                let ($x, $y) = (&x[..], &y[..]);
                $f
            }
        }
    };
}

/// `Mon.mul.go fuel`: two monomials in the order of their variables, and a variable that both have once. `None`: an exponent isn't a number of
/// this kind any more.
fn product<N: Number>(mut a: &[(N, N)], mut b: &[(N, N)], fuel: Cut) -> Option<Vec<(N, N)>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut made = 0;
    while let ([(x, k), a1 @ ..], [(y, l), b1 @ ..]) = (a, b) {
        if fuel <= out.len() {
            break;
        }
        out.push(match x.cmp(y) {
            Ordering::Less => {
                a = a1;
                (x.clone(), k.clone())
            }
            Ordering::Greater => {
                b = b1;
                (y.clone(), l.clone())
            }
            Ordering::Equal => {
                (a, b) = (a1, b1);
                made += 1;
                (x.clone(), k.plus(l)?)
            }
        });
    }
    cells(made + out.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    Some(out)
}

/// `Mon.mul_nc`: one behind the other, and where the last power of `a` and the first of `b` are of one variable, one of these two.
fn side_by_side<N: Number>(a: &[(N, N)], b: &[(N, N)]) -> Option<Vec<(N, N)>> {
    let mut out = a.to_vec();
    let mut b = b;
    if let (Some((x, k)), [(y, l), b1 @ ..]) = (out.last_mut(), b)
        && x == y
    {
        *k = k.plus(l)?;
        b = b1;
        cells(1);
    }
    cells(a.len());
    out.extend_from_slice(b);
    Some(out)
}

impl Mon {
    /// The monomial of these powers.
    pub fn new(powers: Vec<(Natural, Natural)>) -> Mon {
        of(powers)
    }

    /// `unit`
    pub fn unit() -> Mon {
        of::<u32>(Vec::new())
    }

    /// Its powers.
    pub fn powers(&self) -> Vec<(Natural, Natural)> {
        match &self.0 {
            Powers::Words(a) => a.iter().map(|&(x, k)| (x.into(), k.into())).collect(),
            Powers::Any(a) => a.to_vec(),
        }
    }

    /// `size`: how many powers.
    pub fn size(&self) -> usize {
        with!(self, |a| a.len())
    }

    /// `m == unit`
    pub fn is_unit(&self) -> bool {
        self.size() == 0
    }

    /// `degree`: the sum of the exponents.
    pub fn degree(&self) -> Natural {
        match &self.0 {
            // (fewer than 2^32 of them, each below 2^32)
            Powers::Words(a) => a.iter().map(|(_, k)| u64::from(*k)).sum::<u64>().into(),
            Powers::Any(a) => a.iter().fold(Natural::ZERO, |d, (_, k)| &d + k),
        }
    }

    /// `m₁.mul m₂`. (Lean's fuel is one more than both lengths: it's never gone.)
    pub fn mul(&self, other: &Mon) -> Mon {
        self.mul_fuel(other, Cut::new(None))
    }

    /// `Mon.mul.go fuel m₁ m₂`; with fuel without end `mulPow` too, of a monomial that is one power.
    pub fn mul_fuel(&self, other: &Mon, fuel: Cut) -> Mon {
        let m = with!(self, other, |a, b| product(a, b, fuel).map(of));
        m.unwrap_or_else(|| of(product(&self.powers(), &other.powers(), fuel).expect("a sum")))
    }

    /// `m₁.mul_nc m₂`
    pub fn mul_nc(&self, other: &Mon) -> Mon {
        let m = with!(self, other, |a, b| side_by_side(a, b).map(of));
        m.unwrap_or_else(|| of(side_by_side(&self.powers(), &other.powers()).expect("a sum")))
    }

    /// `m₁.lcm m₂`: of a variable that both have the larger power.
    pub fn lcm(&self, other: &Mon) -> Mon {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let mut out = Vec::with_capacity(a.len() + b.len());
            while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
                match p.0.cmp(&q.0) {
                    Ordering::Less => {
                        out.push(p.clone());
                        a = a1;
                    }
                    Ordering::Greater => {
                        out.push(q.clone());
                        b = b1;
                    }
                    Ordering::Equal => {
                        out.push(if p.1 > q.1 { p } else { q }.clone());
                        (a, b) = (a1, b1);
                        cells(1);
                    }
                }
            }
            cells(out.len());
            out.extend_from_slice(a);
            out.extend_from_slice(b);
            of(out)
        })
    }

    /// `m₁.div m₂`. (Where `m₂` doesn't divide `m₁` it ends at the first power that says so.)
    pub fn div(&self, other: &Mon) -> Mon {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let mut out = Vec::with_capacity(a.len());
            while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
                match p.0.cmp(&q.0) {
                    Ordering::Less => {
                        out.push(p.clone());
                        a = a1;
                    }
                    Ordering::Greater => {
                        a = &[];
                    }
                    Ordering::Equal => {
                        let k = p.1.minus(&q.1);
                        if !k.is_zero() {
                            out.push((p.0.clone(), k));
                            cells(1);
                        }
                        (a, b) = (a1, b1);
                    }
                }
            }
            cells(out.len());
            out.extend_from_slice(a);
            of(out)
        })
    }

    /// `m₁.divides m₂`
    pub fn divides(&self, other: &Mon) -> bool {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
                match p.0.cmp(&q.0) {
                    Ordering::Less => return false,
                    Ordering::Greater => b = b1,
                    Ordering::Equal if p.1 > q.1 => return false,
                    Ordering::Equal => (a, b) = (a1, b1),
                }
            }
            a.is_empty()
        })
    }

    /// `m₁.sharesVar m₂`
    pub fn shares_var(&self, other: &Mon) -> bool {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
                match p.0.cmp(&q.0) {
                    Ordering::Equal => return true,
                    Ordering::Less => a = a1,
                    Ordering::Greater => b = b1,
                }
            }
            false
        })
    }

    /// `m₁.grevlex m₂`: by the degree, then `revlex`.
    pub fn grevlex(&self, other: &Mon) -> Ordering {
        let by_degree = self.degree().cmp(&other.degree());
        by_degree.then_with(|| self.revlex(other))
    }

    /// `m₁.revlex m₂`: by the last variable at which they differ, and the one with the smaller power of it is the larger one.
    pub fn revlex(&self, other: &Mon) -> Ordering {
        with!(self, other, |a, b| {
            let (mut a, mut b) = (&a[..], &b[..]);
            let mut last = Ordering::Equal;
            while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
                match p.0.cmp(&q.0) {
                    Ordering::Less => {
                        last = Ordering::Less;
                        a = a1;
                    }
                    Ordering::Greater => {
                        last = Ordering::Greater;
                        b = b1;
                    }
                    Ordering::Equal => {
                        if p.1 != q.1 {
                            last = q.1.cmp(&p.1);
                        }
                        (a, b) = (a1, b1);
                    }
                }
            }
            match (a, b) {
                ([], []) => last,
                ([], _) => Ordering::Greater,
                _ => Ordering::Less,
            }
        })
    }

    /// `m.degreeOf x`: the exponent of the first power of `x`, or 0.
    pub fn degree_of(&self, x: &Natural) -> Natural {
        let found = self.powers().into_iter().find(|(y, _)| y == x);
        found.map_or(Natural::ZERO, |(_, k)| k)
    }

    /// `m.cancelVar x`: without the first power of `x`.
    pub fn cancel_var(&self, x: &Natural) -> Mon {
        let mut powers = self.powers();
        let found = powers.iter().position(|(y, _)| y == x);
        cells(found.unwrap_or(powers.len()));
        if let Some(i) = found {
            powers.remove(i);
        }
        of(powers)
    }
}

/// A term of a polynomial: its coefficient and its monomial.
pub type Term = (Integer, Mon);

/// A polynomial: its terms (`add k m`), and then the constant (`num`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Poly {
    terms: Arc<[Term]>,
    constant: Integer,
}

/// The integers, or those modulo a characteristic: in that `Poly.combine` and `Poly.combineC` differ, and the others in such pairs.
#[derive(Clone, Copy, Debug)]
pub struct Modulo<'a>(pub Option<&'a Natural>);

impl Modulo<'_> {
    /// `k % c`, or `k` where there's no `c`.
    pub fn of(self, k: Integer) -> Integer {
        match self.0 {
            Some(c) => remainder(&k, &as_int(c).clone().into()),
            None => k,
        }
    }

    /// Whether a term with the coefficient `k` goes: with a characteristic one that's 0.
    fn drops(self, k: &Integer) -> bool {
        self.0.is_some() && k.is_zero()
    }
}

/// `k₁ % k₂`: by 0 it's `k₁`, and Lean makes no other number.
fn remainder(k1: &Integer, k2: &Integer) -> Integer {
    let left = k1.ediv_emod(k2).1;
    if k2.is_zero() { left } else { int(left) }
}

/// `k₂ ∣ k₁`
pub fn is_multiple(k1: &Integer, k2: &Integer) -> bool {
    remainder(k1, k2).is_zero()
}

/// `k₁/g` and `-k₂/g`, `g` the greatest common divisor of both.
fn cofactors(k1: &Integer, k2: &Integer) -> (Integer, Integer) {
    let g = nat(nat_abs(k1).gcd(nat_abs(k2)));
    let g = as_int(&g).clone().into();
    (int(k1.ediv_emod(&g).0), int(int(-k2).ediv_emod(&g).0))
}

/// Whether somebody else holds the one side of a sum, and the other. Lean's code makes a new cell for each term that comes from a side which
/// somebody holds, and writes over the cells of one that nobody does.
pub type Held = [bool; 2];

/// Both sides are somebody's.
pub const BOTH_HELD: Held = [true; 2];

/// Both were made for the sum alone.
pub const BOTH_NEW: Held = [false; 2];

/// `Poly.spol p₁ p₂`: `p = k₁m₁p₁ + k₂m₂p₂`, in which the leading terms cancel.
pub struct Spol {
    /// `spol`
    pub p: Poly,
    /// How many steps the sum took ([`Poly::combine_fuel`]).
    pub steps: usize,
    /// `k₁` and `m₁`
    pub by1: Term,
    /// `k₂` and `m₂`
    pub by2: Term,
}

/// `Poly.simpM? p₁ p₂`: `p = k₁p₁ + k₂m₂p₂`, in which the first term of `p₁` that `p₂`'s leading one divides is gone, or has a coefficient
/// that's smaller than `p₂`'s leading one.
pub struct Rewritten {
    /// The result.
    pub p: Poly,
    /// How many steps the sum took ([`Poly::combine_fuel`]).
    pub steps: usize,
    /// `k₁`
    pub k1: Integer,
    /// `k₂` and `m₂`
    pub by: Term,
    /// How many terms of `p₁` stand before that one.
    pub before: usize,
    /// Whether that one goes. (A remainder step leaves some of it, and doesn't multiply `p₁`.)
    pub goes: bool,
}

impl Poly {
    /// The polynomial of these terms and this constant.
    pub fn new(terms: Vec<Term>, constant: Integer) -> Poly {
        let terms = terms.into();
        Poly { terms, constant }
    }

    /// `num k`
    pub fn num(k: Integer) -> Poly {
        Poly::new(Vec::new(), k)
    }

    /// `num k`, where Lean makes it.
    pub fn new_num(k: Integer) -> Poly {
        cells(1);
        Poly::num(k)
    }

    /// `ofVar x`, or for another exponent `ofMon (.mult { x, k } .unit)`.
    pub fn power(x: Natural, k: Natural) -> Poly {
        cells(2);
        Poly::of_mon(of(vec![(x, k)]))
    }

    /// `ofMon`: `1 * m + 0`
    pub fn of_mon(m: Mon) -> Poly {
        cells(1);
        Poly::new(vec![(Integer::ONE, m)], Integer::ZERO)
    }

    /// Its terms.
    pub fn terms(&self) -> &[Term] {
        &self.terms
    }

    /// `getConst`
    pub fn constant(&self) -> &Integer {
        &self.constant
    }

    /// `k`, if it's `num k`.
    pub fn as_num(&self) -> Option<&Integer> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// `isZero`
    pub fn is_zero(&self) -> bool {
        self.as_num().is_some_and(Integer::is_zero)
    }

    /// `lc`: the first coefficient, or the constant.
    pub fn leading_coefficient(&self) -> &Integer {
        self.terms.first().map_or(&self.constant, |(k, _)| k)
    }

    /// `lm`: the first monomial, if there's one.
    pub fn leading_monomial(&self) -> Option<&Mon> {
        self.terms.first().map(|(_, m)| m)
    }

    /// `numTerms`, `length`: how many terms it has.
    pub fn length(&self) -> usize {
        self.terms.len()
    }

    /// `degree`: the first monomial's.
    pub fn degree(&self) -> Natural {
        self.leading_monomial()
            .map_or(Natural::ZERO, |m| m.degree())
    }

    /// `p.divides m`: whether its leading monomial does.
    pub fn divides(&self, m: &Mon) -> bool {
        self.leading_monomial().is_none_or(|n| n.divides(m))
    }

    /// `isSorted`: each monomial greater than the next one.
    pub fn is_sorted(&self) -> bool {
        let falls = |t: &[Term]| t[0].1.grevlex(&t[1].1) == Ordering::Greater;
        self.terms.windows(2).all(falls)
    }

    /// `checkCoeffs`: no coefficient is 0.
    pub fn check_coeffs(&self) -> bool {
        self.terms.iter().all(|(k, _)| !k.is_zero())
    }

    /// `checkNoUnitMon`: no monomial is `unit`.
    pub fn check_no_unit_mon(&self) -> bool {
        self.terms.iter().all(|(_, m)| !m.is_unit())
    }

    /// Its coefficients and its constant.
    fn numbers(&self) -> impl Iterator<Item = &Integer> {
        self.terms.iter().map(|(k, _)| k).chain([&self.constant])
    }

    /// `gcdCoeffs`: of the coefficients and the constant, until it's 1.
    pub fn gcd_coeffs(&self) -> Natural {
        let mut all = self.numbers();
        let first = all.next().map_or(Natural::ZERO, |k| nat_abs(k).clone());
        Poly::gcd_onto(first, all)
    }

    fn gcd_onto<'a>(mut g: Natural, all: impl Iterator<Item = &'a Integer>) -> Natural {
        for k in all {
            if g == Natural::ONE {
                break;
            }
            g = nat(g.gcd(nat_abs(k)));
        }
        g
    }

    /// `maxDegreeOf x`: the largest exponent of `x`.
    pub fn max_degree_of(&self, x: &Natural) -> Natural {
        let exponents = self.terms.iter().map(|(_, m)| m.degree_of(x));
        exponents.max().unwrap_or(Natural::ZERO)
    }

    /// `divConst a`: each coefficient by `/ a`.
    pub fn div_const(&self, a: &Integer) -> Poly {
        cells(self.length() + 1);
        let by = |k: &Integer| int(k.ediv_emod(a).0);
        let terms = self.terms.iter().map(|(k, m)| (by(k), m.clone()));
        Poly::new(terms.collect(), by(&self.constant))
    }

    /// `normEq0 c`: without the coefficients that `c` divides.
    pub fn norm_eq0(&self, c: &Natural) -> Poly {
        let by = c.clone().into();
        let stays = |k: &Integer| {
            as_int(c);
            !is_multiple(k, &by)
        };
        let terms = self.terms.iter().filter(|(k, _)| stays(k)).cloned();
        let terms: Vec<Term> = terms.collect();
        cells(terms.len());
        let constant = Some(&self.constant).filter(|k| stays(k));
        Poly::new(terms, constant.cloned().unwrap_or(Integer::ZERO))
    }

    /// `addConst`, `addConstC`
    pub fn add_const(&self, k: &Integer, modulo: Modulo<'_>) -> Poly {
        if modulo.0.is_none() && k.is_zero() {
            return self.clone();
        }
        cells(self.length() + 1);
        let constant = modulo.of(int(&self.constant + k));
        let terms = Arc::clone(&self.terms);
        Poly { terms, constant }
    }

    /// `insert k m`, `insertC k m`
    pub fn insert(&self, k: &Integer, m: &Mon, modulo: Modulo<'_>) -> Poly {
        let k = modulo.of(k.clone());
        if k.is_zero() {
            return self.clone();
        }
        // (`insertC` has no such case)
        if modulo.0.is_none() && m.is_unit() {
            return self.add_const(&k, modulo);
        }
        self.put(&k, m, modulo)
    }

    /// `insert k m`, `insertC k m` into one that nobody else holds.
    pub fn insert_into(self, k: &Integer, m: &Mon, modulo: Modulo<'_>) -> Poly {
        let p = in_place(|| self.insert(k, m, modulo));
        cells(p.length().saturating_sub(self.length()));
        p
    }

    /// `insert.go`, `insertC.go`: the term in front of the first one that's no larger, and added to that if it has the same monomial.
    fn put(&self, k: &Integer, m: &Mon, modulo: Modulo<'_>) -> Poly {
        let compared = self.terms.iter().map(|(_, n)| m.grevlex(n));
        let place = compared.enumerate().find(|(_, o)| *o != Ordering::Less);
        let (i, o) = place.unwrap_or((self.terms.len(), Ordering::Greater));
        let (mut terms, mut rest) = (self.terms[..i].to_vec(), &self.terms[i..]);
        let mut k = k.clone();
        if o == Ordering::Equal {
            k = modulo.of(int(&k + &rest[0].0));
            rest = &rest[1..];
        }
        if o == Ordering::Greater || !k.is_zero() {
            terms.push((k, m.clone()));
        }
        cells(terms.len());
        terms.extend_from_slice(rest);
        Poly::new(terms, self.constant.clone())
    }

    /// `mulConst`, `mulConstC`: by `k` as it came, whatever is left of it.
    pub fn mul_const(&self, k: &Integer, modulo: Modulo<'_>) -> Poly {
        let left = modulo.of(k.clone());
        if left.is_zero() {
            return Poly::num(left);
        }
        if left == Integer::ONE {
            return self.clone();
        }
        self.times_all(k, None, modulo)
    }

    /// `mulMon`, `mulMonC`
    pub fn mul_mon(&self, k: &Integer, m: &Mon, modulo: Modulo<'_>) -> Poly {
        let left = modulo.of(k.clone());
        if left.is_zero() {
            return Poly::num(left);
        }
        if m.is_unit() {
            return self.mul_const(&left, modulo);
        }
        self.times_all(k, Some(m), modulo)
    }

    /// `mulConst.go`, `mulConstC.go`, and with `m` `mulMon.go`, `mulMonC.go`.
    fn times_all(&self, k: &Integer, m: Option<&Mon>, modulo: Modulo<'_>) -> Poly {
        match m {
            Some(m) => self.times(k, modulo, |n| m.mul(n), Some(m)),
            None => self.times(k, modulo, Mon::clone, None),
        }
    }

    /// `k` times each coefficient, `f` of each monomial; the constant becomes a term with `last`, if there's one.
    fn times(
        &self,
        k: &Integer,
        modulo: Modulo<'_>,
        f: impl Fn(&Mon) -> Mon,
        last: Option<&Mon>,
    ) -> Poly {
        let mut terms = Vec::with_capacity(self.terms.len() + 1);
        for (c, m) in self.terms.iter() {
            let c = modulo.of(int(k * c));
            if !modulo.drops(&c) {
                terms.push((c, f(m)));
            }
        }
        let mut constant = modulo.of(int(k * &self.constant));
        let is_there = !self.constant.is_zero() && !modulo.drops(&constant);
        if let Some(m) = last.filter(|_| is_there) {
            terms.push((std::mem::replace(&mut constant, Integer::ZERO), m.clone()));
        }
        cells(terms.len() + usize::from(last.is_none()));
        Poly::new(terms, constant)
    }

    /// `mulMon_nc`, `mulMonC_nc`: each product put in at its place.
    pub fn mul_mon_nc(&self, k: &Integer, m: &Mon, modulo: Modulo<'_>) -> Poly {
        let left = modulo.of(k.clone());
        if left.is_zero() {
            return Poly::num(left);
        }
        if m.is_unit() {
            return self.mul_const(&left, modulo);
        }
        self.mul_mon_nc_onto(k, m, modulo, Poly::num(Integer::ZERO))
    }

    /// `mulMon_nc.go`, `mulMonC_nc.go`: the products put into `acc`.
    fn mul_mon_nc_onto(&self, k: &Integer, m: &Mon, modulo: Modulo<'_>, acc: Poly) -> Poly {
        let put = |acc: Poly, c: &Integer, m: &Mon| {
            let k = modulo.of(int(k * c));
            acc.insert_into(&k, m, Modulo(None))
        };
        let terms = self.terms.iter();
        let acc = terms.fold(acc, |acc, (c, n)| put(acc, c, &m.mul_nc(n)));
        put(acc, &self.constant, m)
    }

    /// `commonPart` of the normalizer's (`Sym/Arith/Norm.lean`): the terms that both have, each with the smaller coefficient.
    pub fn common_part(&self, other: &Poly) -> Poly {
        let (mut a, mut b) = (&self.terms[..], &other.terms[..]);
        let mut terms = Vec::new();
        while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
            match p.1.grevlex(&q.1) {
                Ordering::Greater => a = a1,
                Ordering::Less => b = b1,
                Ordering::Equal => {
                    let k = (&p.0).min(&q.0);
                    terms.push((k.clone(), p.1.clone()));
                    (a, b) = (a1, b1);
                }
            }
        }
        cells(terms.len() + 1);
        let constant = (&self.constant).min(&other.constant);
        Poly::new(terms, constant.clone())
    }

    /// `p₁.combine p₂`, `p₁.combineC p₂`: the sum of two whose terms stand by `grevlex`, the larger ones first. (Lean's fuel is one more than
    /// both lengths: it's never gone.)
    pub fn combine(&self, other: &Poly, modulo: Modulo<'_>, held: Held) -> Poly {
        self.combine_fuel(other, modulo, Cut::new(None), held).0
    }

    /// Whether its terms are `other`'s, and none of them its own.
    fn is_of(&self, other: &Poly) -> bool {
        Arc::ptr_eq(&self.terms, &other.terms)
    }

    /// `Poly.combine.go fuel p₁ p₂`, and how many steps it takes until one side has no term left. Where the fuel is gone, one side is put
    /// behind the other. (`combineC` has none.)
    pub fn combine_fuel(
        &self,
        other: &Poly,
        modulo: Modulo<'_>,
        fuel: Cut,
        held: Held,
    ) -> (Poly, usize) {
        let (mut a, mut b) = (&self.terms[..], &other.terms[..]);
        let mut terms = Vec::with_capacity(a.len() + b.len());
        let mut steps = 0;
        let [first, second] = held.map(usize::from);
        while let ([p, a1 @ ..], [q, b1 @ ..]) = (a, b) {
            if modulo.0.is_none() && fuel <= steps {
                break;
            }
            steps += 1;
            match p.1.grevlex(&q.1) {
                Ordering::Greater => {
                    terms.push(p.clone());
                    a = a1;
                    cells(first);
                }
                Ordering::Less => {
                    terms.push(q.clone());
                    b = b1;
                    cells(second);
                }
                Ordering::Equal => {
                    let k = modulo.of(int(&p.0 + &q.0));
                    if !k.is_zero() {
                        terms.push((k, p.1.clone()));
                        cells(second);
                    }
                    (a, b) = (a1, b1);
                }
            }
        }
        terms.extend_from_slice(a);
        terms.extend_from_slice(b);
        let mut constant = &self.constant + &other.constant;
        // `concat` puts the one's terms in front of the other, to which it adds the one's constant; and to what's left of one side Lean adds
        // the other one's constant. One that's 0 isn't added.
        let is_concat = modulo.0.is_none() && fuel <= steps;
        if is_concat {
            cells(first * a.len());
        }
        let (added, onto) = match (a, b) {
            ([_, ..], []) if !is_concat => (&other.constant, first * (a.len() + 1)),
            _ => (&self.constant, second * (b.len() + 1)),
        };
        let are_numbers = a.is_empty() && b.is_empty() && !is_concat;
        if are_numbers || modulo.0.is_some() || !added.is_zero() {
            constant = modulo.of(int(constant));
            cells(onto);
        }
        (Poly::new(terms, constant), steps)
    }

    /// `Poly.mul.go p₂ p₁ acc`, `mul_nc.go` and their `C` variants: each term of `p₁`, one after the other, times `p₂`, added to `acc`.
    /// (Lean's last step writes over `p₂`'s own cells where nobody else holds them, which isn't known here: they aren't counted.)
    pub fn mul_onto(&self, other: &Poly, commutative: bool, modulo: Modulo<'_>, acc: Poly) -> Poly {
        let add = |acc: Poly, (k, m): &Term| {
            let p = if commutative {
                other.mul_mon(k, m, modulo)
            } else {
                other.mul_mon_nc(k, m, modulo)
            };
            acc.combine(&p, modulo, [false, p.is_of(other)])
        };
        let acc = self.terms.iter().fold(acc, add);
        let last = in_place(|| other.mul_const(&self.constant, modulo));
        acc.combine(&last, modulo, BOTH_NEW)
    }

    /// `pow k`, `pow_nc k` and their `C` variants: `p * (p * …)`, or `(… * p) * p`.
    pub fn pow(&self, k: Cut, commutative: bool, modulo: Modulo<'_>) -> Poly {
        if k == 0 {
            return Poly::num(Integer::ONE);
        }
        let times = |acc: Poly, ()| {
            let (a, b) = if commutative {
                (self, &acc)
            } else {
                (&acc, self)
            };
            a.mul_onto(b, commutative, modulo, Poly::num(Integer::ZERO))
        };
        (k - 1).times().fold(self.clone(), times)
    }

    /// `Poly.spol p₁ p₂`, of two that have a leading term.
    pub fn spol(&self, other: &Poly, modulo: Modulo<'_>) -> Option<Spol> {
        let ([(k1, m1), t1 @ ..], [(k2, m2), t2 @ ..]) = (&self.terms[..], &other.terms[..]) else {
            return None;
        };
        let m = m1.lcm(m2);
        let (c1, c2) = cofactors(k2, k1);
        let (by1, by2) = ((c1, m.div(m1)), (c2, in_place(|| m.div(m2))));
        let rest = |t: &[Term], p: &Poly| Poly::new(t.to_vec(), p.constant.clone());
        let (r1, r2) = (rest(t1, self), rest(t2, other));
        let p1 = r1.mul_mon(&by1.0, &by1.1, modulo);
        let p2 = r2.mul_mon(&by2.0, &by2.1, modulo);
        let held = [p1.is_of(&r1), p2.is_of(&r2)];
        let (p, steps) = p1.combine_fuel(&p2, modulo, Cut::new(None), held);
        Some(Spol { p, steps, by1, by2 })
    }

    /// `Poly.simpM? p₁ p₂`; `whole`: `checkCoeffDvd` asks that `p₁` isn't multiplied. Then a term goes where `p₂`'s leading coefficient divides
    /// its own; where that one is smaller, a remainder step leaves `tmod` of it; else the term isn't rewritten.
    pub fn rewrite(&self, by: &Poly, whole: bool, modulo: Modulo<'_>) -> Option<Rewritten> {
        let [(k2, m2), rest @ ..] = &by.terms[..] else {
            return None;
        };
        let step = |(k1, m1): &Term| {
            let goes = m2.divides(m1).then(|| !whole || is_multiple(k1, k2))?;
            (goes || nat_abs(k2) < nat_abs(k1)).then_some(goes)
        };
        let mut terms = self.terms.iter().enumerate();
        let (before, goes) = terms.find_map(|(i, term)| Some((i, step(term)?)))?;
        let (k0, m1) = &self.terms[before];
        let m = m1.div(m2);
        let of = |t: &[Term], p: &Poly| Poly::new(t.to_vec(), p.constant.clone());
        let (rest, left) = (of(rest, by), of(&self.terms[before + 1..], self));
        let (k1, k, old, over) = if goes {
            let (k1, k) = cofactors(k2, k0);
            let old = left.mul_const(&k1, modulo);
            (k1, k, old, None)
        } else {
            let (q, r) = k0.tdiv_tmod(k2);
            let over = (int(r), m1.clone());
            (Integer::ONE, int(-int(q)), left.clone(), Some(over))
        };
        let new = rest.mul_mon(&k, &m, modulo);
        let held = [new.is_of(&rest), old.is_of(&left)];
        let (end, steps) = new.combine_fuel(&old, modulo, Cut::new(None), held);
        let front = self.terms[..before].iter();
        let front = front.map(|(k, m)| (modulo.of(int(k * &k1)), m.clone()));
        let mut terms: Vec<Term> = front.filter(|(k, _)| !modulo.drops(k)).collect();
        terms.extend(over);
        terms.extend_from_slice(&end.terms);
        let p = Poly::new(terms, end.constant);
        let by = (k, m);
        let made = Rewritten {
            p,
            steps,
            k1,
            by,
            before,
            goes,
        };
        Some(made)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mon(powers: &[(u64, u64)]) -> Mon {
        let powers = powers.iter().map(|&(x, k)| (x.into(), k.into()));
        Mon::new(powers.collect())
    }

    fn poly(terms: &[(i64, &Mon)], constant: i64) -> Poly {
        let terms = terms.iter().map(|&(k, m)| (k.into(), m.clone()));
        Poly::new(terms.collect(), constant.into())
    }

    /// spec 027 FR82: the examples in the comments of Lean's `src/Lean/Meta/Sym/Arith/Poly.lean`, with `w`, `x`, `y` and `z` as 0 to 3; and a
    /// superposition and a rewriting worked out by hand.
    #[test]
    fn as_leans_examples_say() {
        let (small, large) = (
            mon(&[(1, 2), (3, 1)]),
            mon(&[(0, 1), (1, 3), (2, 2), (3, 1)]),
        );
        assert!(small.divides(&large) && !large.divides(&small));
        assert_eq!(large.div(&small), mon(&[(0, 1), (1, 1), (2, 2)]));
        assert_eq!(large.div(&small).mul(&small), large);
        assert_eq!(large.lcm(&small), large);
        // 2x² - y and 3xz + 5: times 3z and times -2x
        let (x2, y, xz, z) = (
            mon(&[(1, 2)]),
            mon(&[(2, 1)]),
            mon(&[(1, 1), (3, 1)]),
            mon(&[(3, 1)]),
        );
        let (p, q) = (poly(&[(2, &x2), (-1, &y)], 0), poly(&[(3, &xz)], 5));
        let s = p.spol(&q, Modulo(None)).unwrap();
        let (yz, x) = (mon(&[(2, 1), (3, 1)]), mon(&[(1, 1)]));
        assert_eq!(s.p, poly(&[(-3, &yz), (-10, &x)], 0));
        assert_eq!(
            (s.by1, s.by2),
            ((3.into(), z.clone()), ((-2).into(), x.clone()))
        );
        // 3x²z + z + 1 by 2x² - y: twice it, less 3z times that
        let of = poly(&[(3, &x2.mul(&z)), (1, &z)], 1);
        let r = of.rewrite(&p, false, Modulo(None)).unwrap();
        assert_eq!(r.p, poly(&[(3, &yz), (2, &z)], 2));
        assert_eq!((r.k1, r.by), (2.into(), ((-3).into(), z.clone())));
        // without a multiple of it: less z times that, x²z is left; and x²z alone stays
        let r = of.rewrite(&p, true, Modulo(None)).unwrap();
        assert_eq!(r.p, poly(&[(1, &x2.mul(&z)), (1, &yz), (1, &z)], 1));
        assert_eq!((r.k1, r.by), (1.into(), ((-1).into(), z)));
        assert!(r.p.rewrite(&p, true, Modulo(None)).is_none());
    }

    /// spec 027 FR82, spec 002 FR35: a variable and an exponent are any numbers, at a word's end and past it, and equal monomials are equal
    /// blocks however they came about.
    #[test]
    fn a_power_is_any_number() {
        let max = u64::from(u32::MAX);
        let (a, b) = (mon(&[(0, max)]), mon(&[(0, 1), (max + 1, 2)]));
        let both = mon(&[(0, max + 1), (max + 1, 2)]);
        assert_eq!(a.mul(&b), both);
        assert_eq!(both.div(&mon(&[(0, 1), (max + 1, 2)])), a);
        assert_eq!(
            both.cancel_var(&(max + 1).into()).cancel_var(&0u64.into()),
            Mon::unit()
        );
        assert_eq!(a.mul_nc(&mon(&[(0, 1)])), mon(&[(0, max + 1)]));
        assert_eq!(both.degree(), Natural::from(max + 3));
        let past = Mon::new(vec![(
            &Natural::from(u64::MAX) + &Natural::ONE,
            Natural::ONE,
        )]);
        assert!(!past.divides(&mon(&[(0, 1)])) && past.divides(&past));
        // (of two with one degree the one with the smaller power of the last variable at which they differ is the larger one)
        assert_eq!(mon(&[(0, 1)]).grevlex(&past), Ordering::Greater);
        // modulo 6: a term whose coefficient becomes 0 goes, and 7·x + 8 is x + 2
        let (six, x) = (Natural::from(6u64), mon(&[(1, 1)]));
        let p = poly(&[(3, &past), (1, &x)], 2);
        assert_eq!(
            p.mul_const(&2.into(), Modulo(Some(&six))),
            poly(&[(2, &x)], 4)
        );
        let sum = p.combine(&poly(&[(3, &past)], 5), Modulo(Some(&six)), BOTH_HELD);
        assert_eq!(sum, poly(&[(1, &x)], 1));
    }
}
