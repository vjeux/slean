//! `gcd` of magnitudes (little-endian `u64` limbs without leading zeros). Lean computes `Nat.gcd`
//! of big numbers with GMP's `mpz_gcd`, in compiled code, in the kernel and in `Meta`; its time
//! grows a little faster than the numbers' length, and so does this one's (spec 014 FR92):
//!
//! - the twos are taken out of both first; two words of 64 bits or of 128 take differences and shifts
//!   ([`gcd_limb`], where one is much smaller a division before that, and [`gcd_words`]), and a second
//!   number of one limb one pass over the first before that ([`gcd_by_limb`]);
//! - two numbers of up to [`Limits::half_gcd`] limbs take Lehmer's algorithm, quadratic, about 64
//!   bits of both a step ([`lehmer_simulate`]), which `proofs/big-numbers` proves (`Lehmer.lean`);
//! - longer ones are first brought down by half-gcds ([`half_gcd`]) over [`mul_mag`]: Schönhage's
//!   algorithm (N. Möller, "On Schönhage's algorithm and subquadratic integer GCD computation",
//!   Mathematics of Computation 77, 2008).
//!
//! **Why the result is right whatever the estimates are.** Each step takes `(x, y)` to `m·(x, y)`
//! for an integer matrix `m` of determinant ±1, exactly: a division step, a run of Lehmer's steps
//! or a half-gcd's [`Cofactors`], each a product of division steps and exchanges. Such a matrix has an
//! integer inverse, so the common divisors of `m·(x, y)` are those of `(x, y)`. The quotients are
//! worked out from the top limbs alone; a wrong one would leave the numbers longer than they need
//! be, never change their `gcd`. And each round of [`gcd_mag`] ends with a division step, so `y`
//! shrinks in each. A half-gcd's matrix and numbers are besides checked modulo a prime of 61 bits
//! ([`Cofactors::take`]), and thrown away if they don't agree.

use super::div::exact_rem_limb;
use super::{
    add_mag, cmp_mag, divrem_mag, mul_mag, norm, rem_limb, shl_mag, shr_mag, sub_mag, trim, twos,
};
use core::cmp::Ordering as Ord;

/// Where one algorithm takes over from another.
#[derive(Clone, Copy)]
struct Limits {
    /// From this many limbs of the smaller number on, [`gcd_mag`] reduces both by a half-gcd.
    half_gcd: usize,
    /// Numbers below this many limbs take Lehmer's steps in [`half_gcd`], its base case (3 or more).
    base: usize,
}

/// The fastest of those measured on random numbers of 6,000 to 40,000 limbs.
const LIMITS: Limits = Limits {
    half_gcd: 1500,
    base: 600,
};

/// `gcd a b` of magnitudes. The twos are taken out first, as GMP does: of a number and a power of two, as the parts of a dyadic fraction are, nothing
/// is left to do then.
pub fn gcd_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    if let Some(g) = gcd_wide(a, b) {
        return of_wide(g);
    }
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    match b {
        [] => a.to_vec(),
        _ => {
            let (i, j) = (twos(a), twos(b));
            let odd = gcd_by(shr_mag(a, i), shr_mag(b, j), LIMITS);
            match i.min(j) {
                0 => odd,
                k => shl_mag(&odd, k),
            }
        }
    }
}

/// `gcd a b` in a word or two, without room of its own, where one of them has one limb or both have two at most; `None` for longer ones.
pub fn gcd_wide(a: &[u64], b: &[u64]) -> Option<u128> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    Some(match (a, b) {
        (&[], []) => 0,
        (&[p], []) => p.into(),
        (&[p0, p1], []) => wide(p0, p1),
        (&[p], &[d]) => gcd_limb(p, d).into(),
        (a, &[d]) => gcd_by_limb(a, d).into(),
        (&[p0, p1], &[q0, q1]) => gcd_words(wide(p0, p1), wide(q0, q1)),
        _ => return None,
    })
}

/// `gcd a d` for a `d` above 0: of its odd part and what's left of `a` by that, and the twos that both have.
fn gcd_by_limb(a: &[u64], d: u64) -> u64 {
    let odd = d >> d.trailing_zeros();
    let rest = match a.len() {
        ..24 => exact_rem_limb(a, odd),
        _ => rem_limb(a, odd),
    };
    gcd_limb(odd, rest) << (d | a[0]).trailing_zeros()
}

/// `gcd a b` of two numbers that aren't 0.
fn gcd_by(a: Vec<u64>, b: Vec<u64>, limits: Limits) -> Vec<u64> {
    // invariant: x >= y
    let (mut x, mut y) = match cmp_mag(&a, &b) {
        Ord::Less => (b, a),
        _ => (a, b),
    };
    while y.len() >= limits.half_gcd {
        // a half-gcd of the top third takes both down by a sixth
        let k = x.len() / 3 * 2;
        if y.len() > k + (x.len() - k) / 2 + 1 {
            let (_, nx, ny) = reduce_by_top(&x, &y, k, limits.base);
            (x, y) = (nx, ny);
        }
        if !y.is_empty() {
            let r = divrem_mag(&x, &y).1;
            x = core::mem::replace(&mut y, r);
        }
    }
    let mut next = (Vec::new(), Vec::new());
    while x.len() > 2 && y.len() > 1 {
        if lehmer_step(&mut x, &mut y, &mut next).is_none() {
            let r = divrem_mag(&x, &y).1;
            x = core::mem::replace(&mut y, r);
        }
    }
    match (&x[..], &y[..]) {
        (_, []) => x,
        (x, &[d]) => vec![gcd_by_limb(x, d)],
        (&[x0, x1], &[y0, y1]) => of_wide(gcd_words(wide(x0, x1), wide(y0, y1))),
        _ => unreachable!("the larger one has two limbs at most, or the smaller one has one"),
    }
}

pub(super) fn wide(low: u64, high: u64) -> u128 {
    u128::from(low) | u128::from(high) << 64
}

fn of_wide(n: u128) -> Vec<u64> {
    let mut a = vec![n as u64, (n >> 64) as u64];
    trim(&mut a);
    a
}

/// `gcd u v` of two words together, by differences and shifts, without a division (J. Stein's algorithm; "Binary GCD" in GMP's manual).
fn gcd_words(u: u128, v: u128) -> u128 {
    if u == 0 || v == 0 {
        return u | v;
    }
    let twos = (u | v).trailing_zeros();
    let (mut u, mut v) = (u >> u.trailing_zeros(), v >> v.trailing_zeros());
    // (of two odd numbers: the smaller one, and the odd part of their difference, whose twos are those of its low word; where that's 0, those of the
    // high one)
    while (u | v) >> 64 != 0 {
        let d = v.wrapping_sub(u);
        let low = d as u64;
        if low == 0 {
            if d == 0 {
                return u << twos;
            }
            let high = (u.abs_diff(v) >> 64) as u64;
            v = v.min(u);
            u = u128::from(high >> high.trailing_zeros());
            continue;
        }
        let (e, below) = u.overflowing_sub(v);
        v = if below { u } else { v };
        u = (if below { d } else { e }) >> low.trailing_zeros();
    }
    u128::from(gcd_odd(u as u64, v as u64)) << twos
}

/// [`gcd_words`] of two odd words: the difference that's left is there beside its twos, not after them.
#[inline(always)]
fn gcd_odd(mut u: u64, mut v: u64) -> u64 {
    let mut d = v.wrapping_sub(u);
    while d != 0 {
        let twos = d.trailing_zeros();
        let (e, below) = u.overflowing_sub(v);
        v = if below { u } else { v };
        u = (if below { d } else { e }) >> twos;
        d = v.wrapping_sub(u);
    }
    v
}

/// Of two words of which one is `2^MUCH` times the other or more, a division comes first ([`gcd_limb`]). Two random words of one length would have it at 5, by
/// a twentieth; with small numbers, as in sums of fractions, 2 is quicker, by up to a quarter.
const MUCH: u32 = 2;

/// `gcd u v` of two words. Differences take off a bit or two at a time, so where one number is much smaller a division comes first ("Binary GCD" in GMP's
/// manual), and again where it leaves a much smaller one: most `gcd`s that programs ask are of a number and a small one, as of a fraction's two parts.
pub fn gcd_limb(u: u64, v: u64) -> u64 {
    let (mut u, mut v) = if u < v { (v, u) } else { (u, v) };
    while v <= u >> MUCH {
        if v == 0 {
            return u;
        }
        (u, v) = (v, u % v);
    }
    let twos = (u | v).trailing_zeros();
    gcd_odd(u >> u.trailing_zeros(), v >> v.trailing_zeros()) << twos
}

// ---------------------------------------------------------------------------------------------
// Lehmer's algorithm (Knuth, TAOCP vol. 2, 4.5.2, Algorithm L; HAC 14.57).

/// The word cosequences of a run of Lehmer's steps, of determinant ±1: with `even`,
/// `x' = u0·x - v0·y` and `y' = v1·y - u1·x`; else the opposite signs.
#[derive(Clone, Copy)]
struct Lehmer {
    u0: u64,
    u1: u64,
    v0: u64,
    v1: u64,
    even: bool,
}

/// The run of steps the top words of `x` and `y` (`x >= y`, two limbs or more) are sure of, made
/// on the full numbers as two linear combinations, one pass each into the buffers `next`, which
/// become `x` and `y`. `None`, and both as they were, when the top words are sure of none: the
/// caller divides.
fn lehmer_step(
    x: &mut Vec<u64>,
    y: &mut Vec<u64>,
    next: &mut (Vec<u64>, Vec<u64>),
) -> Option<Lehmer> {
    let (u0, u1, v0, v1, even) = lehmer_simulate(x, y);
    if v0 == 0 {
        return None;
    }
    let (nx, ny) = next;
    let whole = if even {
        lin_comb_into(x, u0, y, v0, nx) && lin_comb_into(y, v1, x, u1, ny)
    } else {
        lin_comb_into(y, v0, x, u0, nx) && lin_comb_into(x, u1, y, v1, ny)
    };
    // Collins' condition makes them two remainders in a row, each smaller than the one it takes the place of. Were it wrong, a full division
    // would be made instead (and the loop of `gcd_by` ends, as both numbers get smaller in every step).
    if !whole
        || cmp_mag(nx, ny) == Ord::Less
        || cmp_mag(nx, x) != Ord::Less
        || cmp_mag(ny, y) != Ord::Less
    {
        debug_assert!(false, "Lehmer's steps are remainders, the larger first");
        return None;
    }
    core::mem::swap(x, nx);
    core::mem::swap(y, ny);
    Some(Lehmer {
        u0,
        u1,
        v0,
        v1,
        even,
    })
}

/// Lehmer's steps on the top 128 bits of `x` (three limbs or more) and the same bits of `y` (`y <= x`),
/// with Collins' stopping condition (Jebelean, "Improving the multiprecision Euclidean
/// algorithm", 1993, 4.2), one division a step: the cosequences `(u0, u1, v0, v1)` of the quotients
/// known to be the full numbers' too, and whether their count is even (the signs: even,
/// `x' = u0·x - v0·y` and `y' = v1·y - u1·x`; odd, the opposite). `v0 == 0` when no quotient is
/// known. Two words of precision (double-digit Lehmer) give about 64 bits of reduction a step of the
/// full numbers, with cosequences of one word each: a step whose cosequences would leave a word is
/// not taken.
fn lehmer_simulate(x: &[u64], y: &[u64]) -> (u64, u64, u64, u64, bool) {
    let n = x.len();
    let h = x[n - 1].leading_zeros();
    let limb = |v: &[u64], i: usize| v.get(i).copied().unwrap_or(0);
    let window = |v: &[u64]| -> u128 {
        let (hi, mid, lo) = (limb(v, n - 1), limb(v, n - 2), limb(v, n - 3));
        let (w1, w0) = if h == 0 {
            (hi, mid)
        } else {
            ((hi << h) | (mid >> (64 - h)), (mid << h) | (lo >> (64 - h)))
        };
        ((w1 as u128) << 64) | w0 as u128
    };
    let (mut a1, mut a2) = (window(x), window(y));
    let mut even = false;
    let (mut u0, mut u1, mut u2) = (0u64, 1u64, 0u64);
    let (mut v0, mut v1, mut v2) = (0u64, 0u64, 1u64);
    while a2 >= v2 as u128 && a1 - a2 >= v1 as u128 + v2 as u128 {
        let (q, r) = small_divrem(a1, a2);
        // `c1 + q·c2` while it fits a word (a quotient of more than a word never does)
        let Ok(q) = u64::try_from(q) else {
            break;
        };
        let next = |c1: u64, c2: u64| {
            let s = c2 as u128 * q as u128 + c1 as u128;
            (s >> 64 == 0).then_some(s as u64)
        };
        let (Some(nu), Some(nv)) = (next(u1, u2), next(v1, v2)) else {
            break;
        };
        (a1, a2) = (a2, r);
        (u0, u1, u2) = (u1, u2, nu);
        (v0, v1, v2) = (v1, v2, nv);
        even = !even;
    }
    (u0, u1, v0, v1, even)
}

/// `(a / b, a % b)` for `a >= b > 0`: subtractions for the quotients 1 to 8 (about 83% of a
/// Euclidean algorithm's steps; a two-word division is a library call), a word division when both
/// fit one.
#[inline(always)]
fn small_divrem(a: u128, b: u128) -> (u128, u128) {
    let mut r = a - b;
    for q in 1..8 {
        if r < b {
            return (q, r);
        }
        r -= b;
    }
    if r < b {
        return (8, r);
    }
    match (u64::try_from(a), u64::try_from(b)) {
        (Ok(a), Ok(b)) => ((a / b) as u128, (a % b) as u128),
        _ => (a / b, a % b),
    }
}

/// `pm·pv - nm·nv` into `out` (cleared first), a nonnegative difference as Lehmer's steps make
/// (`pv` and `nv` of any lengths): one pass, the carries of the two products and the borrow in
/// registers. `false` when the difference is negative (`out` is then of no use).
fn lin_comb_into(pv: &[u64], pm: u64, nv: &[u64], nm: u64, out: &mut Vec<u64>) -> bool {
    let n = pv.len().max(nv.len());
    let m = pv.len().min(nv.len());
    out.clear();
    out.resize(n + 1, 0);
    let (mut cp, mut cn, mut borrow) = (0u64, 0u64, false);
    let mut step = |p: u64, q: u64| -> u64 {
        let s = pm as u128 * p as u128 + cp as u128;
        let t = nm as u128 * q as u128 + cn as u128;
        cp = (s >> 64) as u64;
        cn = (t >> 64) as u64;
        let (d, o1) = (s as u64).overflowing_sub(t as u64);
        let (d, o2) = d.overflowing_sub(borrow as u64);
        borrow = o1 | o2;
        d
    };
    let (head, tail) = out.split_at_mut(m);
    for ((o, &p), &q) in head.iter_mut().zip(&pv[..m]).zip(&nv[..m]) {
        *o = step(p, q);
    }
    let tail = &mut tail[..n - m];
    if pv.len() > m {
        for (o, &p) in tail.iter_mut().zip(&pv[m..]) {
            *o = step(p, 0);
        }
    } else {
        for (o, &q) in tail.iter_mut().zip(&nv[m..]) {
            *o = step(0, q);
        }
    }
    // the products' top words, `cp·β^n` and `cn·β^n` above what is left of the difference
    let (top, o1) = cp.overflowing_sub(cn);
    let (top, o2) = top.overflowing_sub(borrow as u64);
    out[n] = top;
    trim(out);
    !(o1 | o2)
}

// ---------------------------------------------------------------------------------------------
// Half-gcd.

/// An integer: its sign and magnitude (zero has no sign).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Signed {
    neg: bool,
    mag: Vec<u64>,
}

impl Signed {
    fn new(neg: bool, mag: Vec<u64>) -> Signed {
        Signed {
            neg: neg && !mag.is_empty(),
            mag,
        }
    }

    fn add(self, o: Signed) -> Signed {
        if self.neg == o.neg {
            return Signed::new(self.neg, add_mag(&self.mag, &o.mag));
        }
        match cmp_mag(&self.mag, &o.mag) {
            Ord::Less => Signed::new(o.neg, sub_mag(&o.mag, &self.mag)),
            _ => Signed::new(self.neg, sub_mag(&self.mag, &o.mag)),
        }
    }

    fn mul(&self, o: &Signed) -> Signed {
        Signed::new(self.neg != o.neg, mul_mag(&self.mag, &o.mag))
    }

    /// `self · o` for a magnitude `o`.
    fn times(&self, o: &[u64]) -> Signed {
        Signed::new(self.neg, mul_mag(&self.mag, o))
    }

    fn negate(&mut self) {
        self.neg = !self.neg && !self.mag.is_empty();
    }
}

/// The prime that a half-gcd is checked by.
const CHECK: u64 = (1 << 61) - 1;

/// `a` modulo [`CHECK`]: `β` is 8 there, and four limbs at a time a number of 74 bits.
fn rest(a: &[u64]) -> u64 {
    // (below `2^75` to below `2^61 + 2^14`)
    let fold = |x: u128| (x as u64 & CHECK) + (x >> 61) as u64;
    let (fours, ones) = a.as_chunks();
    let high = ones.iter().rev().fold(0, |r, &x| (r << 3) + u128::from(x));
    let r = fours.iter().rev().fold(fold(high), |r, x: &[u64; 4]| {
        let [x0, x1, x2, x3] = x.map(u128::from);
        fold((u128::from(r) << 12) + x0 + (x1 << 3) + (x2 << 6) + (x3 << 9))
    });
    let r = fold(u128::from(r));
    if r >= CHECK { r - CHECK } else { r }
}

/// `a·b` modulo [`CHECK`].
fn mul_check(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(CHECK)) as u64
}

/// An integer matrix of determinant ±1 by its rows: what takes `(x, y)` to `(x', y')` in a
/// half-gcd. It is made of nothing but division steps, exchanges of the rows and changes of a
/// row's sign, and products of such.
#[derive(Clone, Debug)]
struct Cofactors([[Signed; 2]; 2]);

impl Cofactors {
    fn identity() -> Cofactors {
        let (one, zero) = (Signed::new(false, vec![1]), Signed::new(false, Vec::new()));
        Cofactors([[one.clone(), zero.clone()], [zero, one]])
    }

    /// The step `(x, y) ↦ (y, x - q·y)` after `self`.
    fn divide(&mut self, q: &[u64]) {
        let [r0, r1] = &mut self.0;
        core::mem::swap(r0, r1);
        for (a, b) in r1.iter_mut().zip(r0.iter()) {
            let mut qb = b.times(q);
            qb.negate();
            let old = core::mem::replace(a, Signed::new(false, Vec::new()));
            *a = old.add(qb);
        }
    }

    /// Whether this takes `(x, y)` to `(nx, ny)` and has a determinant of ±1, modulo [`CHECK`].
    /// The argument at the head of this module is what makes a half-gcd right; this only checks
    /// the arithmetic that carried it out, and catches a bug in it with a chance of all but 2^-61.
    fn take(&self, (x, y): (&[u64], &[u64]), (nx, ny): (&[u64], &[u64])) -> bool {
        let plus = |a: u64, b: u64| (a + b) % CHECK;
        let minus = |a: u64| (CHECK - a) % CHECK;
        let [x, y, nx, ny] = [x, y, nx, ny].map(rest);
        let [[a, b], [c, d]] = self.0.each_ref().map(|r| {
            r.each_ref().map(|e| {
                let v = rest(&e.mag);
                if e.neg { minus(v) } else { v }
            })
        });
        let det = plus(mul_check(a, d), minus(mul_check(b, c)));
        plus(mul_check(a, x), mul_check(b, y)) == nx
            && plus(mul_check(c, x), mul_check(d, y)) == ny
            && (det == 1 || det == CHECK - 1)
    }

    /// `self` after `first`: the product `self · first`.
    fn after(&self, first: &Cofactors) -> Cofactors {
        let at = |i: usize, j: usize| {
            let ([a, b], f) = (&self.0[i], &first.0);
            a.mul(&f[0][j]).add(b.mul(&f[1][j]))
        };
        Cofactors([[at(0, 0), at(0, 1)], [at(1, 0), at(1, 1)]])
    }
}

/// `(m, x', y')` with `(x', y') = m·(x, y)` and `x' >= y'`, for `x >= y` and `y` of more than `k`
/// limbs, where `m` is the half-gcd of the limbs from `k` on. What the limbs below `k` add is
/// about as long as the reduced top's, and may be negative: then the row changes its sign.
fn reduce_by_top(x: &[u64], y: &[u64], k: usize, base: usize) -> (Cofactors, Vec<u64>, Vec<u64>) {
    let (mut m, xh, yh) = half_gcd(&x[k..], &y[k..], base);
    let (x0, y0) = (norm(&x[..k]), norm(&y[..k]));
    let mut full = |i: usize, high: &[u64]| {
        let row = &mut m.0[i];
        let mut top = Vec::new();
        if !high.is_empty() {
            top.reserve(k + high.len());
            top.resize(k, 0);
            top.extend_from_slice(high);
        }
        let low = row[0].times(x0).add(row[1].times(y0));
        let v = low.add(Signed::new(false, top));
        if v.neg {
            row.iter_mut().for_each(Signed::negate);
        }
        v.mag
    };
    let (mut nx, mut ny) = (full(0, &xh), full(1, &yh));
    if cmp_mag(&nx, &ny) == Ord::Less {
        core::mem::swap(&mut nx, &mut ny);
        m.0.swap(0, 1);
    }
    // The larger never grows, so a half-gcd asks only for shorter ones.
    if cmp_mag(&nx, x) == Ord::Greater || !m.take((x, y), (&nx, &ny)) {
        debug_assert!(false, "a half-gcd's matrix makes its numbers, no larger");
        return (Cofactors::identity(), x.to_vec(), y.to_vec());
    }
    (m, nx, ny)
}

/// `(m, x', y')` with `(x', y') = m·(x, y)`, `x' >= y'` and `y'` of at most `len(x)/2 + 1` limbs,
/// for `x >= y`: the first half of Euclid's steps and their product. The top half of the numbers
/// gives the first quarter of the steps; the top half of what those leave gives the second.
fn half_gcd(x: &[u64], y: &[u64], base: usize) -> (Cofactors, Vec<u64>, Vec<u64>) {
    let n = x.len();
    let stop = n / 2 + 1;
    if y.len() <= stop {
        return (Cofactors::identity(), x.to_vec(), y.to_vec());
    }
    if n < base {
        return half_gcd_base(x.to_vec(), y.to_vec(), stop);
    }
    let (mut m, mut x, mut y) = reduce_by_top(x, y, n / 2, base);
    while y.len() > stop {
        // whatever the top half was sure of, `y` shrinks
        let (q, r) = divrem_mag(&x, &y);
        m.divide(&q);
        x = core::mem::replace(&mut y, r);
        if y.len() <= stop {
            break;
        }
        // a half-gcd of the top `2·(len(x) - stop)` limbs takes half of them off
        let k = (2 * stop).saturating_sub(x.len()).max(1);
        let (m2, nx, ny) = reduce_by_top(&x, &y, k, base);
        m = m2.after(&m);
        (x, y) = (nx, ny);
    }
    (m, x, y)
}

/// [`half_gcd`] by Lehmer's steps. The signs of the matrix alternate, so its entries only grow:
/// `[[a, -b], [-c, d]]` for an even number of steps, the opposite for an odd one.
fn half_gcd_base(mut x: Vec<u64>, mut y: Vec<u64>, stop: usize) -> (Cofactors, Vec<u64>, Vec<u64>) {
    let (mut a, mut b, mut c, mut d) = (vec![1u64], Vec::new(), Vec::new(), vec![1u64]);
    let mut even = true;
    let mut next = (Vec::new(), Vec::new());
    while y.len() > stop {
        if let Some(l) = lehmer_step(&mut x, &mut y, &mut next) {
            (a, c) = (sum_of(&a, l.u0, &c, l.v0), sum_of(&a, l.u1, &c, l.v1));
            (b, d) = (sum_of(&b, l.u0, &d, l.v0), sum_of(&b, l.u1, &d, l.v1));
            even = even == l.even;
        } else {
            let (q, r) = divrem_mag(&x, &y);
            x = core::mem::replace(&mut y, r);
            let (na, nb) = (add_mag(&a, &mul_mag(&q, &c)), add_mag(&b, &mul_mag(&q, &d)));
            a = core::mem::replace(&mut c, na);
            b = core::mem::replace(&mut d, nb);
            even = !even;
        }
    }
    let m = Cofactors([
        [Signed::new(!even, a), Signed::new(even, b)],
        [Signed::new(even, c), Signed::new(!even, d)],
    ]);
    (m, x, y)
}

/// `p·pm + q·qm`.
fn sum_of(p: &[u64], pm: u64, q: &[u64], qm: u64) -> Vec<u64> {
    let n = p.len().max(q.len());
    let mut out = Vec::with_capacity(n + 2);
    let at = |v: &[u64], i: usize| u128::from(v.get(i).copied().unwrap_or(0));
    let (mut c1, mut c2) = (0u64, 0u64);
    for i in 0..n {
        let s = u128::from(pm) * at(p, i) + u128::from(c1);
        let t = u128::from(qm) * at(q, i) + u128::from(c2) + u128::from(s as u64);
        out.push(t as u64);
        (c1, c2) = ((s >> 64) as u64, (t >> 64) as u64);
    }
    let top = u128::from(c1) + u128::from(c2);
    out.push(top as u64);
    out.push((top >> 64) as u64);
    trim(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::super::{bit_length, shl_mag, shr_mag};
    use super::*;
    use crate::random::Random;

    /// A magnitude of exactly `len` limbs, random or with runs of all-ones and zero limbs.
    fn some_mag(r: &mut Random, len: usize) -> Vec<u64> {
        let plain = r.bits() % 2 == 0;
        let mut v: Vec<u64> = (0..len)
            .map(|_| match (plain, r.bits() % 8) {
                (true, _) => r.bits(),
                (_, 0 | 1) => 0,
                (_, 2 | 3) => u64::MAX,
                (_, 4) => 1u64 << (r.bits() % 64),
                _ => r.bits(),
            })
            .collect();
        if len > 0 {
            v[len - 1] = (r.bits() >> (r.bits() % 64)).max(1);
        }
        v
    }

    /// Binary gcd (Stein), which divides nothing: the reference for [`gcd_mag`].
    fn gcd_binary(a: &[u64], b: &[u64]) -> Vec<u64> {
        let tz = |v: &[u64]| -> usize {
            let i = v.iter().position(|&l| l != 0).unwrap();
            i * 64 + v[i].trailing_zeros() as usize
        };
        if a.is_empty() {
            return b.to_vec();
        }
        if b.is_empty() {
            return a.to_vec();
        }
        let k = tz(a).min(tz(b));
        let mut x = shr_mag(a, tz(a));
        let mut y = shr_mag(b, tz(b));
        loop {
            if cmp_mag(&x, &y) == Ord::Less {
                core::mem::swap(&mut x, &mut y);
            }
            x = sub_mag(&x, &y);
            if x.is_empty() {
                return shl_mag(&y, k);
            }
            x = shr_mag(&x, tz(&x));
        }
    }

    /// The Fibonacci numbers `F(n)` and `F(n + 1)`.
    fn fibonacci(n: usize) -> (Vec<u64>, Vec<u64>) {
        let (mut f0, mut f1) = (Vec::new(), vec![1u64]);
        for _ in 0..n {
            let f2 = add_mag(&f0, &f1);
            f0 = core::mem::replace(&mut f1, f2);
        }
        (f0, f1)
    }

    /// spec 014 FR92: Lehmer's gcd agrees with binary gcd, on random inputs and on inputs with a
    /// large common factor (the Lehmer steps' linear combinations included).
    #[test]
    fn gcd_matches_binary_gcd() {
        let mut rng = Random::new(0x2545f4914f6cdd1d);
        let mut short = |max: usize| {
            let len = rng.below(max + 1);
            some_mag(&mut rng, len)
        };
        for i in 0..1500 {
            let (mut a, mut b) = (short(20), short(20));
            if i % 2 == 0 {
                let c = short(8);
                a = mul_mag(&a, &c);
                b = mul_mag(&b, &c);
            }
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
            assert_eq!(gcd_mag(&b, &a), gcd_binary(&a, &b));
        }
        // longer numbers (many Lehmer steps, the cosequences at their largest) and consecutive
        // Fibonacci numbers times small factors (every quotient 1: the longest runs of steps)
        for i in 0..40 {
            let (mut a, mut b) = (short(120), short(120));
            if i % 4 == 0 {
                let c = short(30);
                a = mul_mag(&a, &c);
                b = mul_mag(&b, &c);
            }
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
        }
        let (f0, f1) = fibonacci(3000);
        for k in [1u64, 3, 1 << 40, u64::MAX] {
            let (a, b) = (mul_mag(&f0, &[k]), mul_mag(&f1, &[k]));
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
        }
    }

    /// spec 014 FR92: the `gcd` of words and of pairs of them: a common factor of two numbers without one,
    /// and 0 as one of them or both.
    #[test]
    fn gcds_of_words() {
        let mut rng = Random::new(0x1409_1e6c_6a5b_33d2);
        for i in 0..4000 {
            let size = [20, 32, 60, 64][i % 4];
            let (a, b, c) = (
                rng.bits() >> (64 - size),
                rng.bits(),
                rng.bits() >> (64 - size),
            );
            let (a, b, c) = [a, b, c].map(u128::from).into();
            let (mut g, mut h) = (a, b);
            while h > 0 {
                (g, h) = (h, g % h);
            }
            assert_eq!(gcd_words(a, b), g);
            assert_eq!(gcd_words(a * c, b * c), g * c);
            assert_eq!((gcd_words(a, 0), gcd_words(0, a * b)), (a, a * b));
        }
        // two words whose low words are the same, once and again on the way
        for i in 0..4000u64 {
            let (low, a, b) = (
                rng.bits() | 1,
                rng.bits() >> (i % 64),
                rng.bits() >> (i % 61),
            );
            let (u, v) = (
                (u128::from(a) << 64) | u128::from(low),
                (u128::from(b) << 64) | u128::from(low),
            );
            let (mut g, mut h) = (u, v);
            while h > 0 {
                (g, h) = (h, g % h);
            }
            assert_eq!(gcd_words(u, v), g, "{u} {v}");
            assert_eq!(gcd_words(u << (i % 50), v << (i % 37)), {
                let (mut g, mut h) = (u << (i % 50), v << (i % 37));
                while h > 0 {
                    (g, h) = (h, g % h);
                }
                g
            });
        }
        assert_eq!(gcd_words(0, 0), 0);
        assert_eq!(gcd_words(u128::MAX, u64::MAX.into()), u64::MAX.into());
    }

    /// spec 014 FR92: the `gcd` of two words by definition, the other way round too: every two numbers up to 200, and of numbers of all sizes ones as long and
    /// much shorter, multiples of each other and powers of two among them.
    #[test]
    fn gcds_of_a_word_and_a_small_one() {
        let check = |a: u64, b: u64| {
            let (mut g, mut h) = (a, b);
            while h > 0 {
                (g, h) = (h, g % h);
            }
            assert_eq!((gcd_limb(a, b), gcd_limb(b, a)), (g, g), "{a} {b}");
        };
        for a in 0..=200 {
            (0..=a).for_each(|b| check(a, b));
        }
        let mut rng = Random::new(0x2f6b_90c1_d2a4_77e3);
        for i in 0..64 * 64 {
            let (a, b) = (rng.bits() >> (i % 64), rng.bits() >> (i / 64));
            check(a, b);
            check(a, a.wrapping_mul(b));
            check(a, 1 << (i % 64));
            check(a & !(u64::MAX >> (i / 64)), b);
            check(u64::MAX, b);
        }
    }

    /// Limits at which numbers of a few hundred limbs go through the half-gcd's recursion.
    const LOW: Limits = Limits {
        half_gcd: 40,
        base: 12,
    };

    /// spec 014 FR92: with half-gcds too, on numbers of like and unlike lengths, with and without
    /// a common factor, and on `2^m - 1` and `3^m - 1`.
    #[test]
    fn half_gcds_match_binary_gcd() {
        let mut rng = Random::new(0x452821e638d01377);
        for &(n, m, c, times) in &[
            (39, 39, 0, 40),
            (40, 40, 1, 40),
            (41, 40, 6, 40),
            (70, 65, 0, 40),
            (90, 45, 10, 40),
            (120, 119, 0, 40),
            (300, 290, 20, 10),
            (400, 400, 100, 5),
            (700, 660, 40, 3),
            (900, 450, 0, 3),
        ] {
            for _ in 0..times {
                let (a, b, c) = (
                    some_mag(&mut rng, n),
                    some_mag(&mut rng, m),
                    some_mag(&mut rng, c),
                );
                let (a, b) = if c.is_empty() {
                    (a, b)
                } else {
                    (mul_mag(&a, &c), mul_mag(&b, &c))
                };
                let g = gcd_binary(&a, &b);
                assert!(gcd_by(a.clone(), b.clone(), LOW) == g, "{n} and {m} limbs");
                assert!(gcd_by(b.clone(), a.clone(), LOW) == g, "{m} and {n} limbs");
                assert!(gcd_mag(&a, &b) == g, "{n} and {m} limbs");
            }
        }
        let two = sub_mag(&shl_mag(&[1], 1 << 16), &[1]);
        let three = sub_mag(&super::super::pow_mag(&[3], 1 << 16), &[1]);
        for limits in [LOW, LIMITS] {
            let g = gcd_by(two.clone(), three.clone(), limits);
            assert_eq!(g, vec![5 * 17 * 257 * 65537]);
        }
    }

    /// spec 014 FR92: the twos of both numbers, as many as they are and wherever they end in a limb: `gcd (2^i·a) (2^j·b)` for odd `a` and `b`, a power of two
    /// beside a long number, and the lengths at which words take over.
    #[test]
    fn the_twos_are_those_of_both() {
        let mut rng = Random::new(0x2222);
        for case in 0..3000u64 {
            let (n, m) = (rng.below(8usize), rng.below(8usize));
            let [i, j] = [(); 2].map(|()| *rng.pick(&[0usize, 1, 63, 64, 65, 200]));
            let a = if case % 5 == 0 {
                vec![1]
            } else {
                some_mag(&mut rng, n)
            };
            let (a, b) = (shl_mag(&a, i), shl_mag(&some_mag(&mut rng, m), j));
            assert!(gcd_mag(&a, &b) == gcd_binary(&a, &b), "{a:?} and {b:?}");
        }
    }

    /// spec 014 FR92: numbers too long for the binary gcd, made as `g·a` and `g·b` for `a` and `b`
    /// without a common divisor: two consecutive Fibonacci numbers, a number and the next one, and
    /// a number and a power of 2 times it plus 1. Their gcd is `g`.
    #[test]
    fn gcds_of_known_factors() {
        let mut rng = Random::new(0xbe5466cf34e90c6c);
        let one_more = |a: &[u64], k: usize| add_mag(&shl_mag(a, k), &[1]);
        for &(n, c) in &[
            (500, 3),
            (2000, 1000),
            (4999, 1),
            (5000, 1),
            (5000, 4000),
            (12000, 200),
        ] {
            let (a, g) = (some_mag(&mut rng, n), some_mag(&mut rng, c));
            for b in [
                one_more(&a, 0),
                one_more(&a, 64),
                one_more(&a, 64 * n / 2 + 5),
            ] {
                assert!(gcd_mag(&mul_mag(&a, &g), &mul_mag(&b, &g)) == g);
            }
        }
        // every quotient 1, so that a run of steps goes on as long as it can
        let (f0, f1) = fibonacci(100_000);
        let g = some_mag(&mut rng, 5000);
        assert!(gcd_mag(&mul_mag(&f0, &g), &mul_mag(&f1, &g)) == g);
        assert_eq!(gcd_by(f0.clone(), f1.clone(), LOW), vec![1]);
    }

    /// spec 014 FR92: a half-gcd's matrix has determinant ±1, takes the numbers to the ones it
    /// returns, and those are at most half as long and a limb.
    #[test]
    fn a_half_gcd_is_its_matrix() {
        let mut rng = Random::new(0xc0ac29b7c97c50dd);
        let dot = |r: &[Signed; 2], x: &[u64], y: &[u64]| r[0].times(x).add(r[1].times(y));
        for &(n, m) in &[
            (3, 3),
            (11, 11),
            (12, 10),
            (13, 13),
            (14, 14),
            (25, 24),
            (60, 59),
            (113, 100),
            (200, 200),
        ] {
            for i in 0..60 {
                let (mut x, mut y) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
                if i % 3 == 0 {
                    // tops that agree to the last limbs, so that the first quotient is long
                    y = x.clone();
                    y[0] ^= 1;
                    y[n / 3] ^= 1 << 7;
                }
                if cmp_mag(&x, &y) == Ord::Less {
                    core::mem::swap(&mut x, &mut y);
                }
                let (c, nx, ny) = half_gcd(&x, &y, LOW.base);
                assert_eq!(dot(&c.0[0], &x, &y), Signed::new(false, nx.clone()));
                assert_eq!(dot(&c.0[1], &x, &y), Signed::new(false, ny.clone()));
                assert!(cmp_mag(&nx, &ny) != Ord::Less);
                assert!(ny.len() <= x.len() / 2 + 1, "{} of {n}", ny.len());
                let mut minus = c.0[0][1].mul(&c.0[1][0]);
                minus.negate();
                let det = c.0[0][0].mul(&c.0[1][1]).add(minus);
                assert_eq!(det.mag, vec![1]);
                assert!(bit_length(&nx) <= bit_length(&x));
                assert!(c.take((&x, &y), (&nx, &ny)));
                let one_more = add_mag(&ny, &[1]);
                assert!(!c.take((&x, &y), (&nx, &one_more)));
                assert!(!c.take((&x, &y), (&one_more, &ny)));
                let mut wrong = c.clone();
                wrong.0[i % 2][i / 2 % 2].mag = vec![rng.bits() | 1 << 63, 1];
                assert!(!wrong.take((&x, &y), (&nx, &ny)));
            }
        }
    }

    /// spec 014 FR92: the remainder that a half-gcd is checked by, against division.
    #[test]
    fn remainders_that_check() {
        let mut rng = Random::new(0x3f84_d5b5_b547_0917);
        for n in 0..200 {
            let mut a = some_mag(&mut rng, n % 40);
            if n % 5 == 0 {
                a.fill(u64::MAX);
            }
            assert_eq!(rest(&a), super::super::rem_limb(&a, CHECK));
        }
        assert_eq!(
            [&[CHECK][..], &[2 * CHECK], &[CHECK + 1]].map(rest),
            [0, 0, 1]
        );
    }
}
