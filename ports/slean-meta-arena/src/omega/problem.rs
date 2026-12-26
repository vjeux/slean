//! `omega`'s constraints, without a term in them: `src/Init/Omega/{IntList,Constraint,LinearCombo}.lean` and the `Problem` of
//! `src/Lean/Elab/Tactic/Omega/Core.lean` (Lean v4.36.0; Copyright (c) 2023 Lean FRO, LLC, Apache 2.0).
//!
//! The order in which Lean's hash maps give their entries says which variable is eliminated first and which fact is found
//! first, so what's here keeps them in the same order ([`slean_base::buckets`]).

use crate::beats;
use slean_base::buckets::Buckets;
use slean_base::hash::mix_hash;
use slean_base::number::{Integer, Natural};
use std::fmt::Write as _;
use std::rc::Rc;

/// `Coeffs`: one coefficient for each atom, zeros at the end left out or not.
pub(crate) type Coeffs = Rc<Vec<Integer>>;

/// `Coeffs.get xs i`
fn get(xs: &[Integer], i: usize) -> &Integer {
    const ZERO: &Integer = &Integer::ZERO;
    xs.get(i).unwrap_or(ZERO)
}

/// `List.zipWithAll` with 0 where a list has ended.
fn zip_all(
    xs: &[Integer],
    ys: &[Integer],
    f: impl Fn(&Integer, &Integer) -> Integer,
) -> Vec<Integer> {
    (0..xs.len().max(ys.len()))
        .map(|i| f(get(xs, i), get(ys, i)))
        .collect()
}

/// `Coeffs.isZero xs`
pub(crate) fn is_zero(xs: &[Integer]) -> bool {
    xs.iter().all(Integer::is_zero)
}

/// `Coeffs.leading xs`: the first that isn't 0.
fn leading(xs: &[Integer]) -> &Integer {
    let i = xs.iter().position(|x| !x.is_zero());
    get(xs, i.unwrap_or(xs.len()))
}

/// `Coeffs.gcd xs`
fn gcd(xs: &[Integer]) -> Natural {
    xs.iter()
        .rev()
        .fold(Natural::ZERO, |g, x| x.magnitude().gcd(&g))
}

/// `Coeffs.set xs i y`
fn set(mut xs: Vec<Integer>, i: usize, y: Integer) -> Vec<Integer> {
    if xs.len() <= i {
        xs.resize(i + 1, Integer::ZERO);
    }
    xs[i] = y;
    xs
}

/// `a / b` (`Int.ediv`)
pub(crate) fn div(a: &Integer, b: &Integer) -> Integer {
    a.ediv_emod(b).0
}

/// `Int.bmod x m`
fn bmod(x: &Integer, m: &Natural) -> Integer {
    let r = x.ediv_emod(&Integer::from(m.clone())).1;
    let half = &(m + &Natural::ONE) / &Natural::from(2u32);
    if r < Integer::from(half) {
        r
    } else {
        r - Integer::from(m.clone())
    }
}

/// `bmod_coeffs m i x`
fn bmod_coeffs(m: &Natural, i: usize, xs: &[Integer]) -> Vec<Integer> {
    let xs = xs.iter().map(|x| bmod(x, m)).collect();
    set(xs, i, m.clone().into())
}

/// `List.nonzeroMinimum xs`: the least that isn't 0, or 0.
pub fn nonzero_minimum<'a>(xs: impl Iterator<Item = &'a Natural>) -> Natural {
    let least = xs.filter(|n| !n.is_zero()).min();
    least.cloned().unwrap_or(Natural::ZERO)
}

/// `List.minNatAbs xs`
pub fn min_abs(xs: &[Integer]) -> Natural {
    nonzero_minimum(xs.iter().map(Integer::magnitude))
}

/// `List.maxNatAbs xs`
pub fn max_abs(xs: &[Integer]) -> Natural {
    let abs = xs.iter().map(Integer::magnitude);
    abs.max().cloned().unwrap_or(Natural::ZERO)
}

/// `x.natAbs = 1`
fn is_unit(x: &Integer) -> bool {
    *x.magnitude() == Natural::ONE
}

/// `LinearCombo`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Linear {
    pub constant: Integer,
    pub coeffs: Coeffs,
}

impl Linear {
    fn new(constant: Integer, coeffs: Vec<Integer>) -> Linear {
        Linear {
            constant,
            coeffs: Rc::new(coeffs),
        }
    }

    /// `{ const := i }`
    pub(crate) fn constant(i: Integer) -> Linear {
        Linear::new(i, Vec::new())
    }

    /// `LinearCombo.coordinate i`
    pub(crate) fn coordinate(i: usize) -> Linear {
        Linear::new(Integer::ZERO, set(Vec::new(), i, Integer::ONE))
    }

    /// `l₁ + l₂`
    pub(crate) fn add(&self, b: &Linear) -> Linear {
        let coeffs = zip_all(&self.coeffs, &b.coeffs, |x, y| x + y);
        Linear::new(&self.constant + &b.constant, coeffs)
    }

    /// `l₁ - l₂`
    pub(crate) fn sub(&self, b: &Linear) -> Linear {
        let coeffs = zip_all(&self.coeffs, &b.coeffs, |x, y| x - y);
        Linear::new(&self.constant - &b.constant, coeffs)
    }

    /// `-l`
    pub(crate) fn neg(&self) -> Linear {
        Linear::new(-&self.constant, self.coeffs.iter().map(|x| -x).collect())
    }

    /// `i * l`
    fn times(&self, i: &Integer) -> Linear {
        let coeffs = self.coeffs.iter().map(|x| i * x).collect();
        Linear::new(i * &self.constant, coeffs)
    }

    /// `LinearCombo.mul l₁ l₂`, right where one of them is a constant.
    pub(crate) fn mul(&self, b: &Linear) -> Linear {
        let sum = self.times(&b.constant).add(&b.times(&self.constant));
        sum.sub(&Linear::constant(&self.constant * &b.constant))
    }
}

/// `toString lc`
impl std::fmt::Display for Linear {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.constant)?;
        for (i, c) in self.coeffs.iter().enumerate() {
            write!(f, " + {c} * x{}", i + 1)?;
        }
        Ok(())
    }
}

/// `Constraint`: an interval of the integers.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Constraint {
    /// `lowerBound`
    pub lower: Option<Integer>,
    /// `upperBound`
    pub upper: Option<Integer>,
}

impl Constraint {
    /// `Constraint.trivial`
    const TRIVIAL: Constraint = Constraint {
        lower: None,
        upper: None,
    };
    /// `Constraint.impossible`
    const IMPOSSIBLE: Constraint = Constraint {
        lower: Some(Integer::ONE),
        upper: Some(Integer::ZERO),
    };

    /// `Constraint.exact r`
    fn exact(r: Integer) -> Constraint {
        Constraint {
            lower: Some(r.clone()),
            upper: Some(r),
        }
    }

    fn map(&self, f: impl Fn(&Integer) -> Integer) -> Constraint {
        Constraint {
            lower: self.lower.as_ref().map(&f),
            upper: self.upper.as_ref().map(&f),
        }
    }

    fn flip(self) -> Constraint {
        Constraint {
            lower: self.upper,
            upper: self.lower,
        }
    }

    /// `s.sat 0`
    fn has_zero(&self) -> bool {
        let zero = Integer::ZERO;
        self.lower.as_ref().is_none_or(|x| *x <= zero)
            && self.upper.as_ref().is_none_or(|y| zero <= *y)
    }

    /// How many bounds it has.
    fn bounds(&self) -> usize {
        usize::from(self.lower.is_some()) + usize::from(self.upper.is_some())
    }

    /// `s.isImpossible`
    pub(crate) fn is_impossible(&self) -> bool {
        matches!((&self.lower, &self.upper), (Some(x), Some(y)) if y < x)
    }

    /// `s.isExact`
    fn is_exact(&self) -> bool {
        self.lower.is_some() && self.lower == self.upper
    }

    /// `s.neg`
    fn neg(&self) -> Constraint {
        self.map(|x| -x).flip()
    }

    /// `s.scale k`
    fn scale(&self, k: &Integer) -> Constraint {
        if k.is_zero() {
            if self.is_impossible() {
                self.clone()
            } else {
                Constraint::exact(Integer::ZERO)
            }
        } else if k.is_below_zero() {
            self.map(|x| k * x).flip()
        } else {
            self.map(|x| k * x)
        }
    }

    /// `Constraint.combo a s b t`
    fn combo(a: &Integer, s: &Constraint, b: &Integer, t: &Constraint) -> Constraint {
        let (s, t) = (s.scale(a), t.scale(b));
        Constraint {
            lower: s.lower.zip(t.lower).map(|(a, b)| a + b),
            upper: s.upper.zip(t.upper).map(|(a, b)| a + b),
        }
    }

    /// `s.combine t`: both of them.
    fn combine(&self, t: &Constraint) -> Constraint {
        let merge = |a: &Option<Integer>, b: &Option<Integer>, of: fn(Integer, Integer) -> _| match (
            a.clone(),
            b.clone(),
        ) {
            (Some(a), Some(b)) => Some(of(a, b)),
            (a, b) => a.or(b),
        };
        Constraint {
            lower: merge(&self.lower, &t.lower, Integer::max),
            upper: merge(&self.upper, &t.upper, Integer::min),
        }
    }

    /// `s.div k`
    fn div(&self, k: &Integer) -> Constraint {
        Constraint {
            lower: self.lower.as_ref().map(|x| -div(&-x, k)),
            upper: self.upper.as_ref().map(|y| div(y, k)),
        }
    }
}

/// `toString s`
impl std::fmt::Display for Constraint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (&self.lower, &self.upper) {
            (None, None) => f.write_str("(-∞, ∞)"),
            (None, Some(y)) => write!(f, "(-∞, {y}]"),
            (Some(x), None) => write!(f, "[{x}, ∞)"),
            (Some(x), Some(y)) if y < x => f.write_str("∅"),
            (Some(x), Some(y)) if x == y => write!(f, "{{{x}}}"),
            (Some(x), Some(y)) => write!(f, "[{x}, {y}]"),
        }
    }
}

/// `normalize? (s, x)`: divided by the coefficients' greatest common divisor. (`made` is as for [`tidy`].)
fn normalize(s: &Constraint, xs: &Coeffs, made: &mut u64) -> Option<(Constraint, Coeffs)> {
    let g = gcd(xs);
    if g.is_zero() {
        let s = if s.has_zero() {
            Constraint::TRIVIAL
        } else {
            Constraint::IMPOSSIBLE
        };
        return Some((s, xs.clone()));
    }
    if g == Natural::ONE {
        return None;
    }
    *made += beats::omega_tidy(xs.len(), s.bounds());
    let g = Integer::from(g);
    let xs = xs.iter().map(|x| div(x, &g)).collect();
    Some((s.div(&g), Rc::new(xs)))
}

/// `tidy? (s, x)`: the first coefficient made positive, then [`normalize`]. `made` gets what Lean's code allocates.
fn tidy(s: &Constraint, xs: &Coeffs, made: &mut u64) -> Option<(Constraint, Coeffs)> {
    if !leading(xs).is_below_zero() {
        return normalize(s, xs, made);
    }
    *made += beats::omega_tidy(xs.len(), s.bounds());
    let (s, xs) = (s.neg(), Rc::new(xs.iter().map(|x| -x).collect::<Vec<_>>()));
    Some(normalize(&s, &xs, made).unwrap_or((s, xs)))
}

/// `Justification s x`: why the constraint `s` holds of the coefficients `x`. (What nobody names any more goes, as in Lean: an
/// elimination makes millions.)
#[derive(Debug)]
pub struct Justification {
    /// `s`
    pub constraint: Constraint,
    /// `x`
    pub coeffs: Rc<Vec<Integer>>,
    /// The step.
    pub why: Why,
}

/// The step that gave a constraint.
#[derive(Debug)]
pub enum Why {
    /// The assumption of this number in the problem (`Problem.assumptions[i]`), which is this one of all.
    Assumption(Natural, usize),
    /// `tidy j`
    Tidy(Rc<Justification>),
    /// `combine j k`
    Combine(Rc<Justification>, Rc<Justification>),
    /// `combo a j b k`
    Combo(Integer, Rc<Justification>, Integer, Rc<Justification>),
    /// `tidy (combo a j b k)`. (An elimination makes millions. What the combination was before isn't kept: [`combo`] gives it.)
    TidyCombo(Integer, Rc<Justification>, Integer, Rc<Justification>),
    /// `bmod m r i j`
    Bmod(Natural, Integer, Natural, Rc<Justification>),
}

impl Drop for Justification {
    /// (One after the other: each inside the one before, a long chain would need a deep stack.)
    fn drop(&mut self) {
        let mut left = Vec::new();
        let take = |why: &mut Why, left: &mut Vec<_>| match std::mem::replace(
            why,
            Why::Assumption(Natural::ZERO, 0),
        ) {
            Why::Assumption(..) => {}
            Why::Tidy(j) | Why::Bmod(.., j) => left.push(j),
            Why::Combine(j, k) | Why::Combo(_, j, _, k) | Why::TidyCombo(_, j, _, k) => {
                left.extend([j, k]);
            }
        };
        take(&mut self.why, &mut left);
        while let Some(j) = left.pop() {
            if let Some(mut j) = Rc::into_inner(j) {
                take(&mut j.why, &mut left);
            }
        }
    }
}

impl Justification {
    /// `toString j`: an indented tree.
    pub fn text(&self) -> String {
        let bullet = |j: &Justification| format!("• {}", j.text().replace('\n', "\n  "));
        let said = format!("{} ∈ {}", list(&self.coeffs), self.constraint);
        let tidied = |k: &Justification| {
            if (&k.constraint, &k.coeffs) == (&self.constraint, &self.coeffs) {
                return k.text();
            }
            format!("{said}: tidying up:\n{}", bullet(k))
        };
        match &self.why {
            Why::Assumption(i, _) => format!("{said}: assumption {i}"),
            Why::Tidy(k) => tidied(k),
            Why::TidyCombo(a, k, b, l) => tidied(&combo(a.clone(), k, b.clone(), l)),
            Why::Combine(k, l) => {
                format!("{said}: combination of:\n{}\n{}", bullet(k), bullet(l))
            }
            Why::Combo(a, k, b, l) => {
                let of = format!("{a} * x + {b} * y combo of");
                format!("{said}: {of}:\n{}\n{}", bullet(k), bullet(l))
            }
            Why::Bmod(m, _, i, k) => {
                format!("{said}: bmod with m={m} and i={i} of:\n{}", bullet(k))
            }
        }
    }
}

/// `toString (xs : List Int)`
pub fn list(xs: &[Integer]) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.iter().enumerate() {
        let sep = if i == 0 { "" } else { ", " };
        write!(s, "{sep}{x}").expect("a string takes all");
    }
    s.push(']');
    s
}

/// `Fact`: a constraint with its justification.
type Fact = Rc<Justification>;

fn fact(constraint: Constraint, coeffs: Coeffs, why: Why) -> Fact {
    Rc::new(Justification {
        constraint,
        coeffs,
        why,
    })
}

/// The constraint and the coefficients that `combo a j b k` is for.
fn combined(
    a: &Integer,
    j: &Justification,
    b: &Integer,
    k: &Justification,
) -> (Constraint, Coeffs) {
    let xs = zip_all(&j.coeffs, &k.coeffs, |x, y| a * x + b * y);
    let s = Constraint::combo(a, &j.constraint, b, &k.constraint);
    (s, Rc::new(xs))
}

/// `Fact.combo a j b k`
pub(super) fn combo(
    a: Integer,
    j: &Rc<Justification>,
    b: Integer,
    k: &Rc<Justification>,
) -> Rc<Justification> {
    let (s, xs) = combined(&a, j, &b, k);
    fact(s, xs, Why::Combo(a, j.clone(), b, k.clone()))
}

/// `hash (xs : List Int)`
fn hash(xs: &[Integer]) -> u64 {
    xs.iter().fold(7, |h, x| {
        // `hash (n : Int)`: twice a natural number, and `2 * n + 1` for `-n - 1`.
        let twice = x.magnitude().low_u64().wrapping_mul(2);
        let x = match x.is_below_zero() {
            true => twice.wrapping_sub(1),
            false => twice,
        };
        mix_hash(h, x)
    })
}

/// The end of a bucket's entries.
const END: u32 = u32::MAX;

/// `Std.HashMap Coeffs V`, its entries in Lean's order. Nothing leaves it.
#[derive(Clone, Debug)]
struct Map<V> {
    /// The first entry of each bucket.
    heads: Vec<u32>,
    /// The next in its bucket, the hash, the key and the value.
    entries: Vec<(u32, u64, Coeffs, V)>,
}

impl<V> Default for Map<V> {
    fn default() -> Self {
        Map {
            heads: vec![END; Buckets::DEFAULT.count()],
            entries: Vec::new(),
        }
    }
}

impl<V> Map<V> {
    fn buckets(&self) -> Buckets {
        Buckets::of(self.heads.len())
    }

    fn find(&self, h: u64, k: &Coeffs) -> Option<usize> {
        let mut i = self.heads[self.buckets().index(h)];
        while i != END {
            let e = &self.entries[i as usize];
            if e.1 == h && e.2 == *k {
                return Some(i as usize);
            }
            i = e.0;
        }
        None
    }

    fn get(&self, k: &Coeffs) -> Option<&V> {
        self.find(hash(k), k).map(|i| &self.entries[i].3)
    }

    /// An entry that's there gets the new value in its place; another comes first in its bucket.
    fn insert(&mut self, k: Coeffs, v: V) {
        let h = hash(&k);
        if let Some(i) = self.find(h, &k) {
            (self.entries[i].2, self.entries[i].3) = (k, v);
            return;
        }
        let i = u32::try_from(self.entries.len()).expect("fewer than 2^32 constraints");
        let b = self.buckets().index(h);
        let next = std::mem::replace(&mut self.heads[b], i);
        self.entries.push((next, h, k, v));
        if !self.buckets().hold(self.entries.len()) {
            self.expand();
        }
    }

    /// `expand`: the old buckets in order, each from its first entry, which comes first in its new one until the next does.
    fn expand(&mut self) {
        let buckets = self.buckets().doubled();
        let old = std::mem::replace(&mut self.heads, vec![END; buckets.count()]);
        for mut i in old {
            while i != END {
                let e = &mut self.entries[i as usize];
                let head = &mut self.heads[buckets.index(e.1)];
                let next = std::mem::replace(&mut e.0, *head);
                *head = i;
                i = next;
            }
        }
    }

    /// The entries as `fold`, `toList` and `for` give them: by buckets, each from its first.
    fn iter(&self) -> impl Iterator<Item = (&Coeffs, &V)> {
        let next = |i: &u32| Some(self.entries[*i as usize].0).filter(|i| *i != END);
        self.heads
            .iter()
            .filter(|i| **i != END)
            .flat_map(move |i| std::iter::successors(Some(*i), next))
            .map(|i| {
                let e = &self.entries[i as usize];
                (&e.2, &e.3)
            })
    }
}

/// `Problem`. (Its assumptions are where the justifications name them, but for their number.)
#[derive(Clone, Default)]
pub(crate) struct Problem {
    assumptions: usize,
    num_vars: usize,
    constraints: Rc<Map<Fact>>,
    equalities: Rc<Map<()>>,
    /// The solved equations, the oldest first, with the variable of each and its coefficient there.
    eliminations: Rc<Vec<(Fact, usize, Integer)>>,
    /// The impossible constraint that was found, for `proveFalse?`.
    pub contradiction: Option<Rc<Justification>>,
    /// What Lean's code allocated for the steps since somebody took this number.
    pub made: u64,
}

/// What `solveEqualities` does next.
pub(crate) enum Next {
    /// `dealWithHardEquality`: with `m`, for this equation.
    Hard(Natural, Fact),
    /// Nothing.
    Done,
}

/// The counts of a variable's `FourierMotzkinData`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Elimination {
    pub var: usize,
    lower: usize,
    upper: usize,
    irrelevant: usize,
    lower_exact: bool,
    upper_exact: bool,
}

impl Elimination {
    pub(crate) fn size(&self) -> usize {
        self.lower * self.upper
    }

    pub(crate) fn exact(&self) -> bool {
        self.lower_exact || self.upper_exact
    }
}

/// Which bounds `f` gives a variable with the coefficient `x`, which isn't 0 (`s.scale x`).
fn bounds(f: &Fact, x: &Integer) -> (bool, bool) {
    let s = &f.constraint;
    let (lower, upper) = (s.lower.is_some(), s.upper.is_some());
    match x.is_below_zero() {
        true => (upper, lower),
        false => (lower, upper),
    }
}

impl Problem {
    /// `p.possible`
    pub(crate) fn possible(&self) -> bool {
        self.contradiction.is_none()
    }

    /// `p.isEmpty`
    pub(crate) fn is_empty(&self) -> bool {
        self.constraints.entries.is_empty()
    }

    /// The constraints in Lean's order.
    pub(crate) fn constraints(&self) -> impl Iterator<Item = (&Coeffs, &Constraint)> {
        self.constraints.iter().map(|(xs, f)| (xs, &f.constraint))
    }

    /// The problem with these eliminations and no constraint yet.
    fn restarted(&self) -> Problem {
        Problem {
            assumptions: self.assumptions,
            eliminations: self.eliminations.clone(),
            made: self.made,
            ..Problem::default()
        }
    }

    /// `p.addConstraint (Fact.combo a f b g).tidy`
    fn add_combo(&mut self, a: Integer, f: &Fact, b: Integer, g: &Fact) {
        let (s, xs) = combined(&a, f, &b, g);
        self.made += beats::omega_combo(xs.len(), s.bounds());
        let (f, g) = (f.clone(), g.clone());
        let f = match tidy(&s, &xs, &mut self.made) {
            Some((s, xs)) => fact(s, xs, Why::TidyCombo(a, f, b, g)),
            None => fact(s, xs, Why::Combo(a, f, b, g)),
        };
        self.add(f);
    }

    /// `p.insertConstraint f`
    fn insert(&mut self, f: Fact) {
        if f.constraint.is_impossible() {
            self.contradiction = Some(f);
            return;
        }
        self.num_vars = self.num_vars.max(f.coeffs.len());
        if f.constraint.is_exact() {
            Rc::make_mut(&mut self.equalities).insert(f.coeffs.clone(), ());
        }
        Rc::make_mut(&mut self.constraints).insert(f.coeffs.clone(), f);
    }

    /// `p.addConstraint f`
    fn add(&mut self, f: Fact) {
        self.made += beats::OMEGA_ADD;
        if !self.possible() {
            return;
        }
        let Some(g) = self.constraints.get(&f.coeffs) else {
            if f.constraint != Constraint::TRIVIAL {
                self.insert(f);
            }
            return;
        };
        let both = f.constraint.combine(&g.constraint);
        if both == g.constraint {
            return;
        }
        if both == f.constraint {
            return self.insert(f);
        }
        let xs = f.coeffs.clone();
        self.insert(fact(both, xs, Why::Combine(f, g.clone())));
    }

    /// `p.addEquality c xs prf` and `p.addInequality c xs prf`, the proof being the assumption `which` of all.
    pub(crate) fn assume(&mut self, lc: &Linear, equality: bool, which: usize) {
        let bound = -&lc.constant;
        let s = Constraint {
            upper: equality.then(|| bound.clone()),
            lower: Some(bound),
        };
        let why = Why::Assumption(self.assumptions.into(), which);
        self.assumptions += 1;
        let mut f = fact(s, lc.coeffs.clone(), why);
        // `replayEliminations`
        for (g, i, sign) in self.eliminations.iter() {
            let y = get(&f.coeffs, *i);
            if !y.is_zero() {
                f = combo(&-sign * y, g, Integer::ONE, &f);
                self.made += beats::omega_combo(f.coeffs.len(), f.constraint.bounds());
            }
        }
        if let Some((s, xs)) = tidy(&f.constraint, &f.coeffs, &mut self.made) {
            f = fact(s, xs, Why::Tidy(f));
        }
        self.add(f);
    }

    /// `p.selectEquality`: the first with a coefficient ±1, else the one of the least coefficients.
    fn select_equality(&self) -> Option<(&Coeffs, Natural)> {
        let two = Natural::from(2u32);
        self.equalities.iter().fold(None, |best, (c, ())| {
            let Some((r, m)) = best else {
                return Some((c, min_abs(c)));
            };
            if m < two {
                return Some((r, m));
            }
            let n = min_abs(c);
            if n < m || (n == m && max_abs(c) < max_abs(r)) {
                return Some((c, n));
            }
            Some((r, m))
        })
    }

    /// The part of `p.solveEqualities` that asks nothing, up to an equation without a coefficient ±1.
    pub(crate) fn solve(&mut self) -> Next {
        while self.possible()
            && let Some((c, m)) = self.select_equality()
        {
            let f = self
                .constraints
                .get(c)
                .expect("an equation is a constraint");
            let f = f.clone();
            if m != Natural::ONE {
                return Next::Hard(&m + &Natural::ONE, f);
            }
            self.solve_easy(f);
        }
        Next::Done
    }

    /// `p.solveEasyEquality c`
    fn solve_easy(&mut self, f: Fact) {
        let i = f.coeffs.iter().position(is_unit);
        let i = i.expect("a coefficient ±1");
        let sign = f.coeffs[i].clone();
        let mut p = self.restarted();
        Rc::make_mut(&mut p.eliminations).push((f.clone(), i, sign.clone()));
        for (xs, g) in self.constraints.iter() {
            let c = get(xs, i);
            if c.is_zero() {
                p.add(g.clone());
            } else {
                let k = &-&sign * c;
                p.add_combo(k, &f, Integer::ONE, g);
            }
        }
        *self = p;
    }

    /// What `p.dealWithHardEquality` adds for the equation `f`, `i` being the new atom.
    pub(crate) fn add_bmod(&mut self, m: Natural, f: Rc<Justification>, i: usize) {
        let r = f.constraint.lower.clone().expect("an equation");
        let s = Constraint::exact(bmod(&r, &m));
        let coeffs = Rc::new(bmod_coeffs(&m, i, &f.coeffs));
        self.add(fact(s, coeffs, Why::Bmod(m, r, i.into(), f)));
    }

    /// `p.fourierMotzkinData`, counted, without the variables that no constraint bounds.
    pub(crate) fn eliminable(&mut self) -> Vec<Elimination> {
        let new = |var| Elimination {
            var,
            lower: 0,
            upper: 0,
            irrelevant: 0,
            lower_exact: true,
            upper_exact: true,
        };
        let mut data: Vec<_> = (0..self.num_vars).map(new).collect();
        for (xs, f) in self.constraints.iter() {
            for d in &mut data {
                let x = get(xs, d.var);
                if x.is_zero() {
                    d.irrelevant += 1;
                    continue;
                }
                let (lower, upper) = bounds(f, x);
                if lower {
                    d.lower += 1;
                    d.lower_exact &= is_unit(x);
                }
                if upper {
                    d.upper += 1;
                    d.upper_exact &= is_unit(x);
                }
            }
        }
        let made = data
            .iter()
            .map(|d| beats::omega_data(d.irrelevant, d.lower + d.upper));
        self.made += made.sum::<u64>();
        data.retain(|d| d.lower + d.upper != 0);
        data
    }

    /// `p.fourierMotzkin`, of the variable `var`.
    pub(crate) fn eliminate(&self, var: usize) -> Problem {
        let mut p = self.restarted();
        let (mut lower, mut upper, mut others) = (Vec::new(), Vec::new(), Vec::new());
        for (xs, f) in self.constraints.iter() {
            let x = get(xs, var);
            if x.is_zero() {
                others.push(f);
                continue;
            }
            let of = bounds(f, x);
            if of.0 {
                lower.push((f, x));
            }
            if of.1 {
                upper.push((f, x));
            }
        }
        // (Lean's lists have the last one first.)
        for f in others.into_iter().rev() {
            p.insert(f.clone());
        }
        for (f, b) in lower.into_iter().rev() {
            for (g, a) in upper.iter().rev() {
                // (`addConstraint` looks at nothing then)
                if !p.possible() {
                    return p;
                }
                p.add_combo((*a).clone(), f, -b, g);
            }
        }
        p
    }

    /// `toString p`
    pub(crate) fn text(&self) -> String {
        if !self.possible() {
            return "impossible".into();
        }
        if self.is_empty() {
            return "trivial".into();
        }
        let lines = self.constraints();
        let lines = lines.map(|(xs, s)| format!("{} ∈ {s}", list(xs)));
        lines.collect::<Vec<_>>().join("\n")
    }
}

/// `fourierMotzkinSelect data`, of data that aren't empty: which to eliminate, and whether it was the first or the search went on
/// to the end (the trace has a period then).
pub(crate) fn select(data: &[Elimination]) -> (&Elimination, bool) {
    let mut best = &data[0];
    if best.size() == 0 {
        return (best, true);
    }
    for d in &data[1..] {
        if d.size() == 0 {
            return (d, false);
        }
        if (!best.exact() && d.exact()) || (best.exact() == d.exact() && d.size() < best.size()) {
            best = d;
        }
    }
    (best, true)
}
