//! `omega`'s elimination over flat integer vectors: a port of Lean v4.37.0's
//! `Problem.elimination` and what it calls (`runOmega`, `solveEqualities`, `solveEasyEquality`,
//! `fourierMotzkin`, `addConstraint`, `insertConstraint`, `Fact.combo`, `Fact.tidy`:
//! src/Lean/Elab/Tactic/Omega/Core.lean), with Init/Omega/Constraint.lean's and IntList.lean's
//! operations on `i128`s. Copyright Lean FRO, Apache 2.0 (see NOTICE).
//!
//! slean-tactic's `omega` builds its proof from the justification of the impossible constraint
//! this finds, so the run must be Lean's step for step (spec 001 FR2: the same proof). Lean reads
//! its constraints in `Std.HashMap` order: which facts Fourier-Motzkin combines, and in which
//! order, follows the buckets of the hash maps it builds. [`LeanMap`] is that hash map: the same
//! hash, buckets, insertion, growth and fold order (Std/Data/DHashMap/Internal/Defs.lean).
//!
//! A run gives up ([`Abort`]) where it would leave the integers or the pure algorithm: a value
//! past `i128`, a hard equality (whose `bmod` term is a new atom, in `OmegaM`), or Lean's
//! `data[0]!` on an empty selection (a panic message); the caller then runs Lean's.

#![forbid(unsafe_code)]

use std::rc::Rc;

/// A list of coefficients (`Lean.Omega.Coeffs`, a `List Int`): its length counts, as in `List`'s
/// equality.
pub type Coeffs = Rc<[i128]>;

/// `Lean.Omega.Constraint`: optional lower and upper bounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Constraint {
    pub lower: Option<i128>,
    pub upper: Option<i128>,
}

/// The index of a justification in [`Justs`].
pub type JustId = usize;

/// `Lean.Elab.Tactic.Omega.Justification`, with the implicit constraints and coefficients its
/// Lean constructors carry.
#[derive(Clone, Debug)]
pub enum Just {
    /// The justification of the run's `i`th input fact.
    Input(usize),
    /// `Justification.tidy (j : Justification s x)`.
    Tidy { s: Constraint, x: Coeffs, j: JustId },
    /// `Justification.combine (j : Justification s x) (k : Justification t x)`.
    Combine {
        s: Constraint,
        t: Constraint,
        x: Coeffs,
        j: JustId,
        k: JustId,
    },
    /// `Justification.combo a (j : Justification s x) b (k : Justification t y)`.
    Combo {
        s: Constraint,
        t: Constraint,
        x: Coeffs,
        y: Coeffs,
        a: i128,
        j: JustId,
        b: i128,
        k: JustId,
    },
}

/// The justifications a run built, by [`JustId`].
#[derive(Default, Debug)]
pub struct Justs {
    pub nodes: Vec<Just>,
}

impl Justs {
    /// Adds `j`, returning its index.
    pub fn push(&mut self, j: Just) -> JustId {
        self.nodes.push(j);
        self.nodes.len() - 1
    }
}

/// `Lean.Elab.Tactic.Omega.Fact`.
#[derive(Clone, Debug)]
pub struct Fact {
    pub coeffs: Coeffs,
    pub constraint: Constraint,
    pub just: JustId,
}

/// Why a run gave up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// A value past `i128`.
    Overflow,
    /// A hard equality: `dealWithHardEquality` adds an atom (`OmegaM`).
    HardEquality,
    /// `fourierMotzkinSelect` on no relevant variable: Lean's `data[0]!` panics.
    NothingToEliminate,
}

/// How a run ended.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// No contradiction: the problem is satisfiable over the rationals' shadow Lean computes.
    Possible,
    /// `proveFalse?` is the proof built from this fact's (impossible) constraint.
    Impossible(Fact),
}

type R<T> = Result<T, Abort>;

/// A value of the run: any `i128` (a value past `i64` is a big number object in Lean, which a
/// module file may now share by value: spec 001 FR3, DEC-8).
fn small(v: Option<i128>) -> R<i128> {
    v.ok_or(Abort::Overflow)
}

fn add(a: i128, b: i128) -> R<i128> {
    small(a.checked_add(b))
}

fn mul(a: i128, b: i128) -> R<i128> {
    small(a.checked_mul(b))
}

fn neg(a: i128) -> R<i128> {
    small(a.checked_neg())
}

/// `Int./` (`Int.ediv`): rounded so that the remainder is nonnegative.
fn ediv(a: i128, b: i128) -> R<i128> {
    small(a.checked_div_euclid(b))
}

/// `Nat.gcd a.natAbs b`.
fn gcd(a: u128, b: u128) -> u128 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

// ----- Hashing: `Hashable Int` and `Hashable (List Int)` (Init/Data/Hashable.lean) -----

/// `hash (i : Int)`: `UInt64.ofNat (2 * n)` for `ofNat n`, `UInt64.ofNat (2 * n + 1)` for
/// `negSucc n`.
fn int_hash(i: i128) -> u64 {
    if i >= 0 {
        (i as u128).wrapping_mul(2) as u64
    } else {
        // `negSucc n` with `n = -i - 1`.
        let n = (-(i + 1)) as u128;
        n.wrapping_mul(2).wrapping_add(1) as u64
    }
}

/// `hash (xs : List Int)`: `xs.foldl (fun r a => mixHash r (hash a)) 7`.
pub fn coeffs_hash(xs: &[i128]) -> u64 {
    xs.iter()
        .fold(7u64, |r, &a| slean_base::hash::mix_hash(r, int_hash(a)))
}

/// `scrambleHash` (Std/Data/DHashMap/Internal/Index.lean).
fn scramble_hash(h: u64) -> u64 {
    let fold = h ^ (h >> 32);
    fold ^ (fold >> 16)
}

// ----- `Std.HashMap Coeffs α` -----

/// `Std.HashMap Coeffs V` as Lean lays it out: a power-of-two array of buckets, each an
/// association list (stored here with its head last), grown when `size * 4 / 3` passes the bucket
/// count. Folds visit the buckets in order, each from its head.
#[derive(Clone, Debug)]
pub struct LeanMap<V> {
    size: usize,
    buckets: Vec<Vec<(Coeffs, V)>>,
}

impl<V: Clone> Default for LeanMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V: Clone> LeanMap<V> {
    /// `∅`: `emptyWithCapacity 8`, `(8 * 4 / 3).nextPowerOfTwo` = 16 buckets.
    pub fn new() -> Self {
        LeanMap {
            size: 0,
            buckets: vec![Vec::new(); 16],
        }
    }

    /// `mkIdx`: the scrambled hash's low bits.
    fn index(&self, key: &[i128]) -> usize {
        (scramble_hash(coeffs_hash(key)) as usize) & (self.buckets.len() - 1)
    }

    pub fn len(&self) -> usize {
        self.size
    }

    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    /// `m[key]?`.
    pub fn get(&self, key: &[i128]) -> Option<&V> {
        self.buckets[self.index(key)]
            .iter()
            .rev()
            .find(|(k, _)| **k == *key)
            .map(|(_, v)| v)
    }

    /// `m.insert key v`: a present key's entry replaced where it is, else consed onto its bucket.
    pub fn insert(&mut self, key: Coeffs, v: V) {
        let i = self.index(&key);
        let bucket = &mut self.buckets[i];
        if let Some(e) = bucket.iter_mut().rev().find(|(k, _)| *k == key) {
            *e = (key, v);
            return;
        }
        bucket.push((key, v));
        self.size += 1;
        self.expand_if_necessary();
    }

    /// `m.insertIfNew key v` (`HashSet.insert`): a present key left as it is.
    pub fn insert_if_new(&mut self, key: Coeffs, v: V) {
        let i = self.index(&key);
        let bucket = &mut self.buckets[i];
        if bucket.iter().any(|(k, _)| *k == key) {
            return;
        }
        bucket.push((key, v));
        self.size += 1;
        self.expand_if_necessary();
    }

    /// `expandIfNecessary`: twice the buckets once `numBucketsForCapacity size` passes their
    /// count, the old buckets' entries consed onto the new ones in fold order (`expand.go`).
    fn expand_if_necessary(&mut self) {
        if self.size * 4 / 3 <= self.buckets.len() {
            return;
        }
        let old = std::mem::replace(&mut self.buckets, vec![Vec::new(); 0]);
        self.buckets = vec![Vec::new(); old.len() * 2];
        for bucket in old {
            for (k, v) in bucket.into_iter().rev() {
                let i = self.index(&k);
                self.buckets[i].push((k, v));
            }
        }
    }

    /// The entries in `fold` order.
    pub fn iter(&self) -> impl Iterator<Item = &(Coeffs, V)> {
        self.buckets.iter().flat_map(|b| b.iter().rev())
    }
}

// ----- Constraints (Init/Omega/Constraint.lean) -----

impl Constraint {
    pub const TRIVIAL: Constraint = Constraint {
        lower: None,
        upper: None,
    };
    pub const IMPOSSIBLE: Constraint = Constraint {
        lower: Some(1),
        upper: Some(0),
    };

    /// `isImpossible`.
    pub fn is_impossible(&self) -> bool {
        matches!(*self, Constraint { lower: Some(x), upper: Some(y) } if y < x)
    }

    /// `isExact`.
    pub fn is_exact(&self) -> bool {
        matches!(*self, Constraint { lower: Some(x), upper: Some(y) } if x == y)
    }

    /// `sat c 0`.
    fn sat_zero(&self) -> bool {
        self.lower.is_none_or(|x| x <= 0) && self.upper.is_none_or(|y| 0 <= y)
    }

    fn map(&self, f: impl Fn(i128) -> R<i128>) -> R<Constraint> {
        Ok(Constraint {
            lower: self.lower.map(&f).transpose()?,
            upper: self.upper.map(&f).transpose()?,
        })
    }

    fn flip(&self) -> Constraint {
        Constraint {
            lower: self.upper,
            upper: self.lower,
        }
    }

    /// `neg`: `c.flip.map (- ·)`.
    fn neg(&self) -> R<Constraint> {
        self.flip().map(neg)
    }

    /// `scale k c`.
    fn scale(&self, k: i128) -> R<Constraint> {
        if k == 0 {
            Ok(if self.is_impossible() {
                *self
            } else {
                Constraint {
                    lower: Some(0),
                    upper: Some(0),
                }
            })
        } else if 0 < k {
            self.map(|x| mul(k, x))
        } else {
            self.flip().map(|x| mul(k, x))
        }
    }

    /// `add x y`: a bound where both have one.
    fn add(&self, y: &Constraint) -> R<Constraint> {
        let both = |a: Option<i128>, b: Option<i128>| match (a, b) {
            (Some(a), Some(b)) => add(a, b).map(Some),
            _ => Ok(None),
        };
        Ok(Constraint {
            lower: both(self.lower, y.lower)?,
            upper: both(self.upper, y.upper)?,
        })
    }

    /// `combo a x b y`: `add (scale a x) (scale b y)`.
    fn combo(a: i128, x: &Constraint, b: i128, y: &Constraint) -> R<Constraint> {
        x.scale(a)?.add(&y.scale(b)?)
    }

    /// `combine x y`: `Option.merge max` of the lower bounds, `Option.merge min` of the upper.
    fn combine(&self, y: &Constraint) -> Constraint {
        let merge = |a: Option<i128>, b: Option<i128>, f: fn(i128, i128) -> i128| match (a, b) {
            (Some(a), Some(b)) => Some(f(a, b)),
            (None, b) => b,
            (a, None) => a,
        };
        Constraint {
            lower: merge(self.lower, y.lower, i128::max),
            upper: merge(self.upper, y.upper, i128::min),
        }
    }

    /// `div c k`: the lower bound rounded up, the upper rounded down.
    fn div(&self, k: i128) -> R<Constraint> {
        Ok(Constraint {
            lower: self.lower.map(|x| neg(ediv(neg(x)?, k)?)).transpose()?,
            upper: self.upper.map(|y| ediv(y, k)).transpose()?,
        })
    }
}

/// `IntList.combo a xs b ys`: `List.zipWithAll (fun x y => a * x.getD 0 + b * y.getD 0)`.
fn coeffs_combo(a: i128, xs: &[i128], b: i128, ys: &[i128]) -> R<Coeffs> {
    let n = xs.len().max(ys.len());
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        let x = xs.get(i).copied().unwrap_or(0);
        let y = ys.get(i).copied().unwrap_or(0);
        v.push(add(mul(a, x)?, mul(b, y)?)?);
    }
    Ok(v.into())
}

/// `IntList.get xs i`: `xs[i]?.getD 0`.
fn get(xs: &[i128], i: usize) -> i128 {
    xs.get(i).copied().unwrap_or(0)
}

/// `normalize? (s, x)`.
fn normalize_q(s: &Constraint, x: &Coeffs) -> R<Option<(Constraint, Coeffs)>> {
    let g = x.iter().rev().fold(0u128, |g, &a| gcd(a.unsigned_abs(), g));
    if g == 0 {
        Ok(Some((
            if s.sat_zero() {
                Constraint::TRIVIAL
            } else {
                Constraint::IMPOSSIBLE
            },
            x.clone(),
        )))
    } else if g == 1 {
        Ok(None)
    } else {
        let g = i128::try_from(g).map_err(|_| Abort::Overflow)?;
        let xs: R<Vec<i128>> = x.iter().map(|&a| ediv(a, g)).collect();
        Ok(Some((s.div(g)?, xs?.into())))
    }
}

/// `positivize? (s, x)`: negated when the first nonzero coefficient is negative.
fn positivize_q(s: &Constraint, x: &Coeffs) -> R<Option<(Constraint, Coeffs)>> {
    let leading = x.iter().copied().find(|&a| a != 0).unwrap_or(0);
    if 0 <= leading {
        return Ok(None);
    }
    let xs: R<Vec<i128>> = x.iter().map(|&a| mul(-1, a)).collect();
    Ok(Some((s.neg()?, xs?.into())))
}

/// `tidy? (s, x)`.
fn tidy_q(s: &Constraint, x: &Coeffs) -> R<Option<(Constraint, Coeffs)>> {
    Ok(match positivize_q(s, x)? {
        None => normalize_q(s, x)?,
        Some((s2, x2)) => Some(normalize_q(&s2, &x2)?.unwrap_or((s2, x2))),
    })
}

// ----- Facts -----

/// `Fact.tidy f`.
fn fact_tidy(justs: &mut Justs, f: Fact) -> R<Fact> {
    Ok(match tidy_q(&f.constraint, &f.coeffs)? {
        Some((s, x)) => {
            let just = justs.push(Just::Tidy {
                s: f.constraint,
                x: f.coeffs.clone(),
                j: f.just,
            });
            Fact {
                coeffs: x,
                constraint: s,
                just,
            }
        }
        None => f,
    })
}

/// `Fact.combo a f b g`.
fn fact_combo(justs: &mut Justs, a: i128, f: &Fact, b: i128, g: &Fact) -> R<Fact> {
    let coeffs = coeffs_combo(a, &f.coeffs, b, &g.coeffs)?;
    let constraint = Constraint::combo(a, &f.constraint, b, &g.constraint)?;
    let just = justs.push(Just::Combo {
        s: f.constraint,
        t: g.constraint,
        x: f.coeffs.clone(),
        y: g.coeffs.clone(),
        a,
        j: f.just,
        b,
        k: g.just,
    });
    Ok(Fact {
        coeffs,
        constraint,
        just,
    })
}

// ----- Problems -----

/// The parts of `Lean.Elab.Tactic.Omega.Problem` elimination reads (the assumptions and the
/// eliminations it only carries are the caller's).
#[derive(Clone, Debug)]
struct Problem {
    possible: bool,
    /// The impossible fact `proveFalse?` was built from.
    impossible: Option<Fact>,
    num_vars: usize,
    constraints: LeanMap<Fact>,
    equalities: LeanMap<()>,
}

impl Problem {
    /// `{ assumptions, eliminations }`: the other fields at their defaults.
    fn fresh() -> Problem {
        Problem {
            possible: true,
            impossible: None,
            num_vars: 0,
            constraints: LeanMap::new(),
            equalities: LeanMap::new(),
        }
    }

    /// `insertConstraint p f`.
    fn insert_constraint(mut self, f: Fact) -> Problem {
        if f.constraint.is_impossible() {
            self.possible = false;
            self.impossible = Some(f);
            return self;
        }
        self.num_vars = self.num_vars.max(f.coeffs.len());
        let exact = f.constraint.is_exact();
        let x = f.coeffs.clone();
        self.constraints.insert(x.clone(), f);
        if exact {
            self.equalities.insert_if_new(x, ());
        }
        self
    }

    /// `addConstraint p f`.
    fn add_constraint(self, justs: &mut Justs, f: Fact) -> Problem {
        if !self.possible {
            return self;
        }
        match self.constraints.get(&f.coeffs) {
            None => {
                if f.constraint == Constraint::TRIVIAL {
                    self
                } else {
                    self.insert_constraint(f)
                }
            }
            Some(g) => {
                let (s, t) = (f.constraint, g.constraint);
                let r = s.combine(&t);
                if r == t {
                    self
                } else if r == s {
                    self.insert_constraint(f)
                } else {
                    let just = justs.push(Just::Combine {
                        s,
                        t,
                        x: f.coeffs.clone(),
                        j: f.just,
                        k: g.just,
                    });
                    self.insert_constraint(Fact {
                        coeffs: f.coeffs,
                        constraint: r,
                        just,
                    })
                }
            }
        }
    }

    /// `selectEquality p`.
    fn select_equality(&self) -> Option<(Coeffs, u128)> {
        let min_nat_abs = |c: &[i128]| {
            c.iter()
                .map(|a| a.unsigned_abs())
                .filter(|&a| a != 0)
                .min()
                .unwrap_or(0)
        };
        let max_nat_abs = |c: &[i128]| c.iter().map(|a| a.unsigned_abs()).max().unwrap_or(0);
        let mut acc: Option<(Coeffs, u128)> = None;
        for (c, ()) in self.equalities.iter() {
            acc = match acc {
                None => Some((c.clone(), min_nat_abs(c))),
                Some((r, m)) => {
                    if 2 <= m {
                        let m2 = min_nat_abs(c);
                        if m2 < m || (m2 == m && max_nat_abs(c) < max_nat_abs(&r)) {
                            Some((c.clone(), m2))
                        } else {
                            Some((r, m))
                        }
                    } else {
                        Some((r, m))
                    }
                }
            };
        }
        acc
    }

    /// `solveEasyEquality p c`.
    fn solve_easy_equality(self, justs: &mut Justs, c: &Coeffs) -> R<Problem> {
        let i = c.iter().position(|a| a.unsigned_abs() == 1).unwrap_or(0);
        let sign = get(c, i).signum();
        let Some(f) = self.constraints.get(c).cloned() else {
            return Ok(self); // unreachable
        };
        let mut r = Problem::fresh();
        for (coeffs, g) in self.constraints.iter() {
            r = match get(coeffs, i) {
                0 => r.add_constraint(justs, g.clone()),
                ci => {
                    let k = mul(mul(-1, sign)?, ci)?;
                    let h = fact_combo(justs, k, &f, 1, g)?;
                    let h = fact_tidy(justs, h)?;
                    r.add_constraint(justs, h)
                }
            };
        }
        Ok(r)
    }

    /// `solveEqualities p`, the easy ones (a hard one gives up).
    fn solve_equalities(mut self, justs: &mut Justs) -> R<Problem> {
        while self.possible {
            match self.select_equality() {
                None => break,
                Some((c, 1)) => self = self.solve_easy_equality(justs, &c)?,
                Some(_) => return Err(Abort::HardEquality),
            }
        }
        Ok(self)
    }

    /// `fourierMotzkin p`.
    fn fourier_motzkin(&self, justs: &mut Justs) -> R<Problem> {
        let d = fourier_motzkin_data_of(self, fourier_motzkin_select_var(self)?);
        let mut r = Problem::fresh();
        for f in d.irrelevant {
            r = r.insert_constraint(f);
        }
        for (f, b) in &d.lower {
            for (g, a) in &d.upper {
                let h = fact_combo(justs, *a, f, neg(*b)?, g)?;
                let h = fact_tidy(justs, h)?;
                r = r.add_constraint(justs, h);
            }
        }
        Ok(r)
    }
}

/// `FourierMotzkinData`, its lists in Lean's order (consed: the last fact folded first).
struct FmData {
    irrelevant: Vec<Fact>,
    lower: Vec<(Fact, i128)>,
    upper: Vec<(Fact, i128)>,
    lower_exact: bool,
    upper_exact: bool,
}

#[cfg(test)]
impl FmData {
    fn is_empty(&self) -> bool {
        self.lower.is_empty() && self.upper.is_empty()
    }
    fn size(&self) -> usize {
        self.lower.len() * self.upper.len()
    }
    fn exact(&self) -> bool {
        self.lower_exact || self.upper_exact
    }
}

/// `fourierMotzkinData p`: kept to check [`fourier_motzkin_select_var`] and
/// [`fourier_motzkin_data_of`] against.
#[cfg(test)]
fn fourier_motzkin_data(p: &Problem) -> Vec<FmData> {
    let n = p.num_vars;
    let mut data: Vec<FmData> = (0..n)
        .map(|_| FmData {
            irrelevant: Vec::new(),
            lower: Vec::new(),
            upper: Vec::new(),
            lower_exact: true,
            upper_exact: true,
        })
        .collect();
    for (_, f) in p.constraints.iter() {
        let (has_lower, has_upper) = (f.constraint.lower.is_some(), f.constraint.upper.is_some());
        for (i, d) in data.iter_mut().enumerate() {
            let x = get(&f.coeffs, i);
            if x == 0 {
                d.irrelevant.push(f.clone());
            } else {
                // `(s.scale x).lowerBound.isSome`: `scale` maps the bounds for a positive `x` and
                // swaps them for a negative one.
                let (lower, upper) = if x > 0 {
                    (has_lower, has_upper)
                } else {
                    (has_upper, has_lower)
                };
                if lower {
                    d.lower.push((f.clone(), x));
                    d.lower_exact = d.lower_exact && x.unsigned_abs() == 1;
                }
                if upper {
                    d.upper.push((f.clone(), x));
                    d.upper_exact = d.upper_exact && x.unsigned_abs() == 1;
                }
            }
        }
    }
    for d in &mut data {
        d.irrelevant.reverse();
        d.lower.reverse();
        d.upper.reverse();
    }
    data
}

/// What `fourierMotzkinSelect` reads of one variable's data: its bounds' counts and exactness.
#[derive(Clone, Copy)]
struct FmStats {
    lower: usize,
    upper: usize,
    lower_exact: bool,
    upper_exact: bool,
}

/// `fourierMotzkinSelect (fourierMotzkinData p)`'s variable, from the counts alone: the data of
/// every variable is not built to keep one (`O(facts × variables)` clones of facts).
fn fourier_motzkin_select_var(p: &Problem) -> R<usize> {
    let n = p.num_vars;
    let mut stats = vec![
        FmStats {
            lower: 0,
            upper: 0,
            lower_exact: true,
            upper_exact: true,
        };
        n
    ];
    for (_, f) in p.constraints.iter() {
        let (has_lower, has_upper) = (f.constraint.lower.is_some(), f.constraint.upper.is_some());
        for (i, d) in stats.iter_mut().enumerate() {
            let x = get(&f.coeffs, i);
            if x == 0 {
                continue;
            }
            let (lower, upper) = if x > 0 {
                (has_lower, has_upper)
            } else {
                (has_upper, has_lower)
            };
            if lower {
                d.lower += 1;
                d.lower_exact = d.lower_exact && x.unsigned_abs() == 1;
            }
            if upper {
                d.upper += 1;
                d.upper_exact = d.upper_exact && x.unsigned_abs() == 1;
            }
        }
    }
    let size = |d: &FmStats| d.lower * d.upper;
    let exact = |d: &FmStats| d.lower_exact || d.upper_exact;
    let mut candidates = (0..n).filter(|&i| stats[i].lower + stats[i].upper > 0);
    let Some(first) = candidates.next() else {
        return Err(Abort::NothingToEliminate);
    };
    let (mut best, mut best_size, mut best_exact) =
        (first, size(&stats[first]), exact(&stats[first]));
    if best_size == 0 {
        return Ok(best);
    }
    for i in candidates {
        let (e, sz) = (exact(&stats[i]), size(&stats[i]));
        if sz == 0 || (!best_exact && e) || (best_exact == e && sz < best_size) {
            if sz == 0 {
                return Ok(i);
            }
            best = i;
            best_exact = e;
            best_size = sz;
        }
    }
    Ok(best)
}

/// [`fourier_motzkin_data`] of the variable `var` alone.
fn fourier_motzkin_data_of(p: &Problem, var: usize) -> FmData {
    let mut d = FmData {
        irrelevant: Vec::new(),
        lower: Vec::new(),
        upper: Vec::new(),
        lower_exact: true,
        upper_exact: true,
    };
    for (_, f) in p.constraints.iter() {
        let (has_lower, has_upper) = (f.constraint.lower.is_some(), f.constraint.upper.is_some());
        let x = get(&f.coeffs, var);
        if x == 0 {
            d.irrelevant.push(f.clone());
            continue;
        }
        let (lower, upper) = if x > 0 {
            (has_lower, has_upper)
        } else {
            (has_upper, has_lower)
        };
        if lower {
            d.lower.push((f.clone(), x));
            d.lower_exact = d.lower_exact && x.unsigned_abs() == 1;
        }
        if upper {
            d.upper.push((f.clone(), x));
            d.upper_exact = d.upper_exact && x.unsigned_abs() == 1;
        }
    }
    d.irrelevant.reverse();
    d.lower.reverse();
    d.upper.reverse();
    d
}

/// `fourierMotzkinSelect data`.
#[cfg(test)]
fn fourier_motzkin_select(data: Vec<FmData>) -> R<FmData> {
    let mut data: Vec<FmData> = data.into_iter().filter(|d| !d.is_empty()).collect();
    if data.is_empty() {
        return Err(Abort::NothingToEliminate);
    }
    let mut best = 0;
    let mut best_size = data[0].size();
    let mut best_exact = data[0].exact();
    if best_size == 0 {
        return Ok(data.swap_remove(0));
    }
    for i in 1..data.len() {
        let (exact, size) = (data[i].exact(), data[i].size());
        if size == 0 || (!best_exact && exact) || (best_exact == exact && size < best_size) {
            if size == 0 {
                return Ok(data.swap_remove(i));
            }
            best = i;
            best_exact = exact;
            best_size = size;
        }
    }
    Ok(data.swap_remove(best))
}

/// `Problem.elimination p` for a possible problem whose constraints are `input` (in its hash
/// map's fold order; fact `i`'s justification is [`Just::Input`] `i`) over `num_vars` variables.
/// The justifications it builds go to `justs`.
pub fn elimination(input: &[Fact], num_vars: usize, justs: &mut Justs) -> R<Outcome> {
    // The input map is only folded (Fourier-Motzkin builds a new problem first): its entries in
    // order are all this reads of it.
    let mut p = Problem::fresh();
    p.num_vars = num_vars;
    let mut first = Some(input);
    loop {
        if !p.possible {
            break;
        }
        // `elimination p`: Fourier-Motzkin, then `runOmega`.
        let q = match first.take() {
            Some(facts) => {
                if facts.is_empty() {
                    return Ok(Outcome::Possible);
                }
                let mut constraints = Vec::with_capacity(facts.len());
                constraints.extend(facts.iter().cloned());
                fourier_motzkin_input(&constraints, num_vars, justs)?
            }
            None => {
                if p.constraints.is_empty() {
                    break;
                }
                p.fourier_motzkin(justs)?
            }
        };
        // `runOmega q`: equalities solved, then `elimination` again.
        if !q.possible {
            p = q;
            break;
        }
        p = q.solve_equalities(justs)?;
    }
    Ok(match p.impossible {
        Some(f) if !p.possible => Outcome::Impossible(f),
        _ => Outcome::Possible,
    })
}

/// `fourierMotzkin` on the input problem, whose constraints are given in fold order.
fn fourier_motzkin_input(facts: &[Fact], num_vars: usize, justs: &mut Justs) -> R<Problem> {
    // A problem whose map folds in the input's order: its fold is all `fourierMotzkinData` reads.
    let mut p = Problem::fresh();
    p.num_vars = num_vars;
    let mut ordered = LeanMap::new();
    ordered.size = facts.len();
    ordered.buckets = vec![
        facts
            .iter()
            .rev()
            .map(|f| (f.coeffs.clone(), f.clone()))
            .collect(),
    ];
    p.constraints = ordered;
    p.fourier_motzkin(justs)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lcg(s: u128) -> u128 {
        (s.wrapping_mul(6364136223846793005) + 1442695040888963407) % (1u128 << 64)
    }

    /// The keys HashOrder's Lean program inserts.
    fn keys(n: usize) -> Vec<Vec<i128>> {
        let mut s: u128 = 42;
        let mut out = Vec::new();
        for _ in 0..n {
            let mut k = Vec::new();
            s = lcg(s);
            let len = s % 5;
            for _ in 0..len {
                s = lcg(s);
                k.push(((s >> 33) % 7) as i128 - 3);
            }
            out.push(k);
        }
        out
    }

    fn show(k: &[i128]) -> String {
        format!(
            "[{}]",
            k.iter()
                .map(|a| a.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    /// spec 001 FR2: `Std.HashMap`'s fold order, as Lean v4.36.0 printed it for 60 inserts of
    /// 43 distinct keys (`HashMap.insert`, two growths) and for the same keys inserted backwards
    /// into a `HashSet` (`insertIfNew`).
    #[test]
    fn lean_map_folds_in_std_hash_map_order() {
        let ks = keys(60);
        let mut m: LeanMap<usize> = LeanMap::new();
        for (i, k) in ks.iter().enumerate() {
            m.insert(k.as_slice().into(), i);
        }
        let got: Vec<String> = m.iter().map(|(k, v)| format!("{}:{v}", show(k))).collect();
        let want = "[2, -3]:45, [3]:31, [3, 2]:15, []:57, [-3, -1]:56, [2, 2]:35, [3, -3]:4, \
            [-3, 3, 3]:34, [0, 1, 3]:12, [-2, 0, -3, 1]:47, [3, -1, -2]:3, [2, -3, 3, -3]:42, \
            [3, 0, 3]:18, [2, 3, 0, 1]:26, [-2, -2]:48, [2, -1]:13, [-1, -1, 3]:55, \
            [1, 3, -2, -1]:52, [2]:46, [-2, 1, -3, -1]:32, [-3, 1]:40, [0]:51, [2, 3, 0]:2, \
            [-3]:5, [2, -2, -1, 1]:41, [1, -1, -3, 1]:58, [-2, 2, 1]:27, [-1, 3]:36, \
            [-1, -3, -1]:0, [0, -2, -2]:59, [3, 0, -3]:8, [3, 0]:6, [0, 3, -2, 2]:37, \
            [0, 0, -2, -2]:39, [-2, 0]:9, [2, 2, -3]:28, [-2, 0, -2]:30, [2, 3, 3]:21, \
            [0, 0]:10, [-3, 2, -1, 3]:24, [0, 0, 1]:33, [3, -2]:44, [-2, 2]:29";
        assert_eq!(got.join(", "), want);
        let mut s: LeanMap<()> = LeanMap::new();
        for k in ks.iter().rev() {
            s.insert_if_new(k.as_slice().into(), ());
        }
        let got: Vec<String> = s.iter().map(|(k, ())| show(k)).collect();
        let want = "[2, -3], [3], [3, 2], [], [-3, -1], [3, -3], [2, 2], [-3, 3, 3], [0, 1, 3], \
            [3, -1, -2], [-2, 0, -3, 1], [2, -3, 3, -3], [3, 0, 3], [2, 3, 0, 1], [-2, -2], \
            [2, -1], [1, 3, -2, -1], [-1, -1, 3], [2], [-2, 1, -3, -1], [-3, 1], [2, 3, 0], [0], \
            [-3], [2, -2, -1, 1], [1, -1, -3, 1], [-2, 2, 1], [-1, -3, -1], [-1, 3], [3, 0], \
            [3, 0, -3], [0, -2, -2], [0, 3, -2, 2], [0, 0, -2, -2], [-2, 0], [2, 2, -3], \
            [-2, 0, -2], [2, 3, 3], [0, 0], [-3, 2, -1, 3], [0, 0, 1], [3, -2], [-2, 2]";
        assert_eq!(got.join(", "), want);
    }

    fn fact(
        justs: &mut Justs,
        i: usize,
        coeffs: &[i128],
        lower: Option<i128>,
        upper: Option<i128>,
    ) -> Fact {
        let just = justs.push(Just::Input(i));
        Fact {
            coeffs: coeffs.into(),
            constraint: Constraint { lower, upper },
            just,
        }
    }

    /// spec 001 FR2: the variable `fourierMotzkin` eliminates and its data, from the counts and
    /// one variable's walk, are those of `fourierMotzkinSelect (fourierMotzkinData p)` over
    /// random problems: the same facts in the same order, the same coefficients and exactness.
    #[test]
    fn selected_variable_data_matches_the_full_data() {
        let mut seed: u128 = 7;
        let mut next = |m: u128| {
            seed = lcg(seed);
            ((seed >> 33) % m) as i128
        };
        for _ in 0..500 {
            let mut justs = Justs::default();
            let mut p = Problem::fresh();
            let (vars, facts) = (1 + next(6) as usize, 1 + next(12) as usize);
            for i in 0..facts {
                let len = next(vars as u128 + 1) as usize;
                let coeffs: Vec<i128> = (0..len).map(|_| next(5) - 2).collect();
                let bound = |b: i128| (b != 0).then_some(b);
                let (lower, upper) = (bound(next(3) - 1), bound(next(3) - 1));
                let f = fact(&mut justs, i, &coeffs, lower.map(|_| -3), upper.map(|_| 3));
                p = p.insert_constraint(f);
            }
            let full = fourier_motzkin_select(fourier_motzkin_data(&p));
            let fast = fourier_motzkin_select_var(&p).map(|v| fourier_motzkin_data_of(&p, v));
            match (full, fast) {
                (Err(a), Err(b)) => assert_eq!(a, b),
                (Ok(a), Ok(b)) => {
                    let ids = |v: &[Fact]| v.iter().map(|f| f.just).collect::<Vec<_>>();
                    let pairs = |v: &[(Fact, i128)]| {
                        v.iter().map(|(f, x)| (f.just, *x)).collect::<Vec<_>>()
                    };
                    assert_eq!(ids(&a.irrelevant), ids(&b.irrelevant));
                    assert_eq!(pairs(&a.lower), pairs(&b.lower));
                    assert_eq!(pairs(&a.upper), pairs(&b.upper));
                    assert_eq!(
                        (a.lower_exact, a.upper_exact),
                        (b.lower_exact, b.upper_exact)
                    );
                }
                (a, b) => panic!("full {:?} vs fast {:?}", a.is_ok(), b.is_ok()),
            }
        }
    }

    /// spec 001 FR2: `x ≥ 1` and `x ≤ 0` (as `1 ≤ x` and `-x ≥ 0`): one Fourier-Motzkin step
    /// combines them into an impossible constant constraint, tidied.
    #[test]
    fn contradictory_bounds_are_impossible() {
        let mut justs = Justs::default();
        let a = fact(&mut justs, 0, &[1], Some(1), None);
        let b = fact(&mut justs, 1, &[-1], Some(0), None);
        let out = elimination(&[a, b], 1, &mut justs).unwrap();
        let Outcome::Impossible(f) = out else {
            panic!("expected a contradiction, got {out:?}");
        };
        assert!(f.constraint.is_impossible());
        assert!(matches!(justs.nodes[f.just], Just::Tidy { .. }));
    }

    /// Positive control: `x ≥ 1` and `x ≤ 5` are satisfiable.
    #[test]
    fn compatible_bounds_are_possible() {
        let mut justs = Justs::default();
        let a = fact(&mut justs, 0, &[1], Some(1), None);
        let b = fact(&mut justs, 1, &[-1], Some(-5), None);
        assert!(matches!(
            elimination(&[a, b], 1, &mut justs),
            Ok(Outcome::Possible)
        ));
    }

    /// `tidy`: a negative leading coefficient flipped, then divided by the gcd with the bounds
    /// tightened (`2 ≤ -2x - 4y ≤ 7` becomes `-3 ≤ x + 2y ≤ -1`).
    #[test]
    fn tidy_positivizes_and_normalizes() {
        let s = Constraint {
            lower: Some(2),
            upper: Some(7),
        };
        let x: Coeffs = vec![-2, -4].into();
        let (s2, x2) = tidy_q(&s, &x).unwrap().unwrap();
        assert_eq!(&*x2, &[1, 2]);
        assert_eq!(
            s2,
            Constraint {
                lower: Some(-3),
                upper: Some(-1)
            }
        );
    }
}
