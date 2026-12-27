//! `gcd` of magnitudes (little-endian `u64` limbs without leading zeros). Lean computes `Nat.gcd`
//! of big numbers with GMP's `mpz_gcd`, in compiled code, in the kernel and in `Meta`; its time
//! grows a little faster than the numbers' length, and so does this one's (spec 014 FR92):
//!
//! - the twos are taken out of both first; two words of 64 bits or of 128 take differences and shifts
//!   ([`gcd_limb`], where one is much smaller a division before that, and [`gcd_words`]), and a second
//!   number of one limb one pass over the first before that ([`gcd_by_limb`]);
//! - two numbers of up to [`Limits::half_gcd`] limbs take Lehmer's algorithm as GMP's manual has it,
//!   quadratic: a half-gcd of the top two limbs of both, on a limb and a half in its second half
//!   ([`lehmer_simulate`]), gives a matrix of single limbs that takes about 61 bits off both, applied
//!   to both in one pass ([`apply_into`]); `proofs/big-numbers` proves it (`Lehmer.lean`);
//! - longer ones are first brought down by half-gcds ([`half_gcd`]) over [`mul_mag`]: Schönhage's
//!   algorithm (N. Möller, "On Schönhage's algorithm and subquadratic integer GCD computation",
//!   Mathematics of Computation 77, 2008).
//!
//! **Why the result is right whatever the estimates are.** Each step takes `(x, y)` to `m·(x, y)`
//! for an integer matrix `m` of determinant ±1, exactly: a division step, a run of Lehmer's steps
//! or a half-gcd's [`Cofactors`], each a product of division steps and exchanges. Such a matrix has an
//! integer inverse, so the common divisors of `m·(x, y)` are those of `(x, y)`. The quotients are
//! worked out from the top limbs alone; a wrong one would leave the numbers longer than they need
//! be, or one below 0, which is seen and not taken: never change their `gcd`. And each round of
//! [`gcd_by`] makes both numbers smaller, or is a division step, so `y` shrinks in each. A half-gcd's matrix and numbers are besides checked modulo a prime of 61 bits
//! ([`Cofactors::take`]), and thrown away if they don't agree.

use super::div::exact_rem_limb;
use super::{
    add_mag, cmp_mag, divrem_mag, in_room, mul_mag, norm, rem_limb, rem_mag_into, shl_mag_into,
    shr_mag_into, sub_mag, trim, twos,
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

/// `gcd a b` of magnitudes into `out` (at least [`gcd_room`] limbs, all 0): the result's length. The twos are taken out first, as GMP does: of a
/// number and a power of two, as the parts of a dyadic fraction are, nothing is left to do then. The odd parts, and the two numbers that each of
/// Lehmer's steps makes of them, lie in one room, on the stack for numbers of up to 31 limbs.
pub fn gcd_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    // (of a number and 0, or two equal ones: the number)
    if b.is_empty() || a == b {
        out[..a.len()].copy_from_slice(a);
        return a.len();
    }
    if let Some(g) = gcd_wide(a, b) {
        return wide_into(g, out);
    }
    let (i, j) = (twos(a), twos(b));
    let n = a.len() + 1;
    in_room(4 * n, |room| {
        let (x, room) = room.split_at_mut(n);
        let (y, room) = room.split_at_mut(n);
        let (u, v) = room.split_at_mut(n);
        let (lx, ly) = (shr_mag_into(a, i, x), shr_mag_into(b, j, y));
        let odd = gcd_by(Four { x, lx, y, ly, u, v }, LIMITS);
        // (`odd·2^min(i, j)` divides both: its limbs, and those of the shift, are in `out`)
        shl_mag_into(odd, i.min(j), out)
    })
}

/// The most limbs that `gcd a b` can have: those of the shorter one, or of the other where one is 0.
pub fn gcd_room(a: &[u64], b: &[u64]) -> usize {
    match a.is_empty() || b.is_empty() {
        true => a.len().max(b.len()),
        false => a.len().min(b.len()),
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

/// Two numbers, `x[..lx] >= y[..ly]`, and two rooms `u` and `v` as long as theirs, into which a step writes the next two, which take their places
/// then: all four are parts of one room.
struct Four<'a> {
    x: &'a mut [u64],
    lx: usize,
    y: &'a mut [u64],
    ly: usize,
    u: &'a mut [u64],
    v: &'a mut [u64],
}

impl Four<'_> {
    /// `(x, y) ↦ (y, x % y)`, for a `y` above 0.
    fn divide(&mut self) {
        let u = &mut self.u[..self.ly];
        u.fill(0);
        let r = rem_mag_into(&self.x[..self.lx], &self.y[..self.ly], u);
        core::mem::swap(&mut self.x, &mut self.y);
        core::mem::swap(&mut self.y, &mut self.u);
        (self.lx, self.ly) = (self.ly, r);
    }
}

/// `gcd x y` of two numbers that aren't 0, in their room: the larger one first; half-gcds while the smaller has [`Limits::half_gcd`] limbs or more;
/// Lehmer's steps while the larger has three limbs or more and the smaller two (a division where they give none); and what's left. Where the gcd
/// lies in the room.
fn gcd_by<'a>(mut f: Four<'a>, limits: Limits) -> &'a [u64] {
    if cmp_mag(&f.x[..f.lx], &f.y[..f.ly]) == Ord::Less {
        core::mem::swap(&mut f.x, &mut f.y);
        core::mem::swap(&mut f.lx, &mut f.ly);
    }
    if f.ly >= limits.half_gcd {
        let (x, y) = half_gcds(f.x[..f.lx].to_vec(), f.y[..f.ly].to_vec(), limits);
        f.x[..x.len()].copy_from_slice(&x);
        f.y[..y.len()].copy_from_slice(&y);
        (f.lx, f.ly) = (x.len(), y.len());
    }
    while f.lx > 2 && f.ly > 1 {
        if lehmer_step(&mut f).is_none() {
            f.divide();
        }
    }
    let Four {
        x, lx, y, ly, u, ..
    } = f;
    let (x, y): (&'a [u64], &'a [u64]) = (&x[..lx], &y[..ly]);
    let k = match (x, y) {
        (_, []) => return x,
        (x, &[d]) => wide_into(gcd_by_limb(x, d).into(), u),
        (&[x0, x1], &[y0, y1]) => wide_into(gcd_words(wide(x0, x1), wide(y0, y1)), u),
        _ => unreachable!("the larger one has two limbs at most, or the smaller one has one"),
    };
    let u: &'a [u64] = u;
    &u[..k]
}

/// [`gcd_by`]'s rounds of half-gcds, while the smaller of `x >= y` has [`Limits::half_gcd`] limbs or more: a half-gcd of the top third takes both down
/// by a sixth, and a division follows.
fn half_gcds(mut x: Vec<u64>, mut y: Vec<u64>, limits: Limits) -> (Vec<u64>, Vec<u64>) {
    while y.len() >= limits.half_gcd {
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
    (x, y)
}

pub(super) fn wide(low: u64, high: u64) -> u128 {
    u128::from(low) | u128::from(high) << 64
}

/// `n` into `out`, which has room for its limbs: how many it has.
fn wide_into(n: u128, out: &mut [u64]) -> usize {
    let k = 2 - usize::from(n >> 64 == 0) - usize::from(n == 0);
    for (i, o) in out[..k].iter_mut().enumerate() {
        *o = (n >> (64 * i)) as u64;
    }
    k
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
// Lehmer's algorithm, as GMP's manual has it ("Lehmer's algorithm"): a half-gcd of the top two limbs of both numbers, on two limbs while
// they're a limb and a half or more and on the top limb of what's left after that, gives a matrix of single limbs (Jebelean, "A Double-Digit
// Lehmer-Euclid Algorithm", 1993; the relaxed stopping condition of Möller's half-gcd), which is applied to both numbers in one pass.

/// The cosequences of a run of Euclid's steps, of determinant ±1, each below 2^63: with `even`, `x' = ua·x - va·y` and `y' = vb·y - ub·x`;
/// else the opposite signs.
#[derive(Clone, Copy)]
struct Lehmer {
    ua: u64,
    ub: u64,
    va: u64,
    vb: u64,
    even: bool,
}

impl Lehmer {
    /// The step `(x, y) ↦ (y, x - q·y)` after `self`: `false`, and `self` as it was, where an entry would be 2^63 or more.
    #[inline(always)]
    fn step(&mut self, q: u64) -> bool {
        let next = |c1: u64, c2: u64| u128::from(c1) + u128::from(q) * u128::from(c2);
        let (ub, vb) = (next(self.ua, self.ub), next(self.va, self.vb));
        if (ub | vb) >> 63 != 0 {
            return false;
        }
        *self = Lehmer {
            ua: self.ub,
            ub: ub as u64,
            va: self.vb,
            vb: vb as u64,
            even: !self.even,
        };
        true
    }
}

/// Where the half-gcd of the top two limbs stops: no remainder at or below `2^65` (on two limbs), `2^33` (on the top limb of a limb and a half). A
/// matrix whose entries are at most `2^128` over what it leaves of the top two limbs, and these above them, leaves both numbers at or above 0,
/// whatever their lower limbs (the first's error is below `va·2^k`, the second's below `ub·2^k`, or the opposite).
const LOW: u128 = 1 << 65;
const LOW_HALF: u64 = 1 << 33;

/// The half-gcd of the top two limbs of `x` (three limbs or more) and the same bits of `y` (`y <= x`), as GMP's manual has it: Euclid's steps on two
/// limbs while the larger is `2^96` or more, then on its top limb and the same bits of the smaller; none whose remainder is at or below [`LOW`]
/// (or [`LOW_HALF`]), the last quotient one less where that keeps it above: the "relaxed" half-gcd, after which the second number may be the larger.
/// `None` where it takes no step. Which quotients these are, and where they stop, doesn't make the gcd right or wrong: [`lehmer_step`] checks what
/// they give.
fn lehmer_simulate(x: &[u64], y: &[u64]) -> Option<Lehmer> {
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
        (u128::from(w1) << 64) | u128::from(w0)
    };
    let (mut a, mut b) = (window(x), window(y));
    let mut m = Lehmer {
        ua: 1,
        ub: 0,
        va: 0,
        vb: 1,
        even: true,
    };
    if b <= LOW {
        return None;
    }
    while a >> 96 != 0 {
        let (q, r) = div2(a, b);
        if r <= LOW {
            // (the last quotient one less, where that's a step and comes after another: alone, it would leave the smaller number as it was)
            if q > 1 && m.ub != 0 {
                m.step(q - 1);
            }
            return (m.ub != 0).then_some(m);
        }
        if !m.step(q) {
            return (m.ub != 0).then_some(m);
        }
        (a, b) = (b, r);
    }
    let (mut a, mut b) = ((a >> 32) as u64, (b >> 32) as u64);
    while b > LOW_HALF {
        let (q, r) = (a / b, a % b);
        if r <= LOW_HALF {
            if q > 1 {
                m.step(q - 1);
            }
            break;
        }
        if !m.step(q) {
            break;
        }
        (a, b) = (b, r);
    }
    (m.ub != 0).then_some(m)
}

/// `(a / b, a % b)` of two limbs for `a >= b > 2^65` and `a >= 2^96`: a subtraction for a quotient of 1 (two in five), else a division of the top
/// word of `a` by the bits of `b` beside it and one more, which gives the quotient or a little less, and subtractions up to it.
#[inline(always)]
fn div2(a: u128, b: u128) -> (u64, u128) {
    let r = a - b;
    if r < b {
        return (1, r);
    }
    let s = 64 - ((a >> 64) as u64).leading_zeros();
    let (top, below) = ((a >> s) as u64, (b >> s) as u64);
    if below >> 32 == 0 {
        // (a quotient of 2^31 or more)
        return ((a / b) as u64, a % b);
    }
    // (`below + 1` fits: `b <= a / 2`)
    let mut q = top / (below + 1);
    let mut r = a - u128::from(q) * b;
    while r >= b {
        q += 1;
        r -= b;
    }
    (q, r)
}

/// A run of Lehmer's steps on `x >= y` (three limbs and two or more): the matrix of [`lehmer_simulate`] applied to both, in one pass into the rooms `u`
/// and `v`, which take the places of `x` and `y`, the larger first; and whether it took them the other way round. `None`, and both as they were,
/// where it gives no step, a number below 0 or two that aren't smaller than they were: the caller divides then.
fn lehmer_step(f: &mut Four<'_>) -> Option<(Lehmer, bool)> {
    let (x, y) = (&f.x[..f.lx], &f.y[..f.ly]);
    let m = lehmer_simulate(x, y)?;
    let next = match m.even {
        true => apply_into(x, y, [m.ua, m.va, m.vb, m.ub], f.u, f.v),
        false => apply_into(y, x, [m.va, m.ua, m.ub, m.vb], f.u, f.v),
    };
    // Both get smaller, so that the loop of `gcd_by` ends. The stopping condition of `lehmer_simulate` makes them both at or above 0, too.
    let Some((mut nx, mut ny)) = next else {
        debug_assert!(false, "Lehmer's steps leave two numbers at or above 0");
        return None;
    };
    // (the relaxed half-gcd leaves the larger second at times)
    let swapped = cmp_mag(&f.u[..nx], &f.v[..ny]) == Ord::Less;
    if swapped {
        core::mem::swap(&mut f.u, &mut f.v);
        core::mem::swap(&mut nx, &mut ny);
    }
    if cmp_mag(&f.u[..nx], x) != Ord::Less || cmp_mag(&f.v[..ny], y) != Ord::Less {
        debug_assert!(false, "Lehmer's steps leave two smaller numbers");
        return None;
    }
    core::mem::swap(&mut f.x, &mut f.u);
    core::mem::swap(&mut f.y, &mut f.v);
    (f.lx, f.ly) = (nx, ny);
    Some((m, swapped))
}

/// `o1 = a1·s - b1·t` and `o2 = a2·t - b2·s` (`s` and `t` of any lengths, `o1` and `o2` with room for one limb more than the longer one, the
/// entries below 2^63), in one pass over both numbers: each limb of each is `a·s_i - b·t_i + c` with a carry `c` from below that may be below 0 (from
/// `-2^63` on and below `2^63`), and the last carry is the top limb. Their lengths where both are at or above 0.
fn apply_into(
    s: &[u64],
    t: &[u64],
    [a1, b1, a2, b2]: [u64; 4],
    o1: &mut [u64],
    o2: &mut [u64],
) -> Option<(usize, usize)> {
    let n = s.len().max(t.len());
    let m = s.len().min(t.len());
    let (o1, o2) = (&mut o1[..n + 1], &mut o2[..n + 1]);
    let (mut c1, mut c2) = (0i64, 0i64);
    let limb = |a: u64, s: u64, b: u64, t: u64, c: &mut i64| -> u64 {
        let v = (u128::from(a) * u128::from(s)) as i128 - (u128::from(b) * u128::from(t)) as i128
            + i128::from(*c);
        *c = (v >> 64) as i64;
        v as u64
    };
    let (head1, tail1) = o1.split_at_mut(m);
    let (head2, tail2) = o2.split_at_mut(m);
    for (((x, y), &si), &ti) in head1
        .iter_mut()
        .zip(head2.iter_mut())
        .zip(&s[..m])
        .zip(&t[..m])
    {
        *x = limb(a1, si, b1, ti, &mut c1);
        *y = limb(a2, ti, b2, si, &mut c2);
    }
    let (tail1, tail2) = (&mut tail1[..n - m], &mut tail2[..n - m]);
    if s.len() > m {
        for ((x, y), &si) in tail1.iter_mut().zip(tail2.iter_mut()).zip(&s[m..]) {
            *x = limb(a1, si, b1, 0, &mut c1);
            *y = limb(a2, 0, b2, si, &mut c2);
        }
    } else {
        for ((x, y), &ti) in tail1.iter_mut().zip(tail2.iter_mut()).zip(&t[m..]) {
            *x = limb(a1, 0, b1, ti, &mut c1);
            *y = limb(a2, ti, b2, 0, &mut c2);
        }
    }
    o1[n] = c1 as u64;
    o2[n] = c2 as u64;
    (c1 >= 0 && c2 >= 0).then(|| (norm(o1).len(), norm(o2).len()))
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
fn half_gcd_base(x: Vec<u64>, y: Vec<u64>, stop: usize) -> (Cofactors, Vec<u64>, Vec<u64>) {
    let (mut a, mut b, mut c, mut d) = (vec![1u64], Vec::new(), Vec::new(), vec![1u64]);
    let mut even = true;
    let n = x.len() + 1;
    let (x, y) = in_room(4 * n, |room| {
        let (rx, room) = room.split_at_mut(n);
        let (ry, room) = room.split_at_mut(n);
        let (u, v) = room.split_at_mut(n);
        rx[..x.len()].copy_from_slice(&x);
        ry[..y.len()].copy_from_slice(&y);
        let mut f = Four {
            x: rx,
            lx: x.len(),
            y: ry,
            ly: y.len(),
            u,
            v,
        };
        while f.ly > stop {
            if let Some((l, swapped)) = lehmer_step(&mut f) {
                (a, c) = (sum_of(&a, l.ua, &c, l.va), sum_of(&a, l.ub, &c, l.vb));
                (b, d) = (sum_of(&b, l.ua, &d, l.va), sum_of(&b, l.ub, &d, l.vb));
                even = even == l.even;
                if swapped {
                    // (the rows exchanged: the signs of the matrix turn)
                    core::mem::swap(&mut a, &mut c);
                    core::mem::swap(&mut b, &mut d);
                    even = !even;
                }
            } else {
                let q = divrem_mag(&f.x[..f.lx], &f.y[..f.ly]).0;
                f.divide();
                let (na, nb) = (add_mag(&a, &mul_mag(&q, &c)), add_mag(&b, &mul_mag(&q, &d)));
                a = core::mem::replace(&mut c, na);
                b = core::mem::replace(&mut d, nb);
                even = !even;
            }
        }
        (f.x[..f.lx].to_vec(), f.y[..f.ly].to_vec())
    });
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

    /// `gcd a b` as a vector.
    fn gcd_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        super::super::made(gcd_room(a, b), |o| gcd_mag_into(a, b, o))
    }

    /// [`gcd_by`] of two numbers that aren't 0, with these limits.
    fn gcd_by_with(a: &[u64], b: &[u64], limits: Limits) -> Vec<u64> {
        let n = a.len().max(b.len()) + 1;
        in_room(4 * n, |room| {
            let (x, room) = room.split_at_mut(n);
            let (y, room) = room.split_at_mut(n);
            let (u, v) = room.split_at_mut(n);
            x[..a.len()].copy_from_slice(a);
            y[..b.len()].copy_from_slice(b);
            let f = Four {
                x,
                lx: a.len(),
                y,
                ly: b.len(),
                u,
                v,
            };
            gcd_by(f, limits).to_vec()
        })
    }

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

    /// spec 014 FR92: Lehmer's half-gcd of the top two limbs, on random numbers and on awkward ones (the top limbs alike but for one bit, every
    /// quotient 1, one number much smaller, both alike): its matrix has determinant ±1 and entries below 2^63, the two numbers that it makes of the
    /// whole ones are at or above 0, and put in order they're both smaller than they were. So `lehmer_step` turns down no step that it was given
    /// (and the division that it would leave to `gcd_by` never comes), which a mistake that only costs time would break.
    #[test]
    fn lehmer_steps_are_taken() {
        let mut rng = Random::new(0x6c65_686d_6572);
        // F(0) to F(1000): from F(200) on, three limbs to eleven
        let fib: Vec<Vec<u64>> = (0..1000)
            .scan((Vec::new(), vec![1u64]), |(f0, f1), _| {
                let f2 = add_mag(f0, f1);
                Some(core::mem::replace(f0, core::mem::replace(f1, f2)))
            })
            .collect();
        let (mut taken, mut none) = (0, 0);
        for case in 0..30_000 {
            let n = 3 + rng.below(8);
            let x = some_mag(&mut rng, n);
            let mut y = match case % 6 {
                0 | 1 => some_mag(&mut rng, n),
                2 => some_mag(&mut rng, n - 1),
                3 => {
                    // (the top limbs alike but for a bit somewhere below)
                    let mut y = x.clone();
                    let bit = rng.below(64 * n);
                    y[bit / 64] ^= 1 << (bit % 64);
                    y
                }
                4 => {
                    // (two consecutive Fibonacci numbers, every quotient 1; and the number with itself, which gives no step)
                    let k = 200 + rng.below(798);
                    check(&fib[k + 1], &fib[k], &mut taken, &mut none);
                    x.clone()
                }
                _ => {
                    // (much smaller in its top limbs: a quotient of 2^62 or so, or none at all)
                    let mut y = some_mag(&mut rng, n);
                    y[n - 1] >>= 60 + rng.below(4);
                    y
                }
            };
            trim(&mut y);
            let (x, y) = if cmp_mag(&x, &y) == Ord::Less {
                (y, x)
            } else {
                (x, y)
            };
            if x.len() >= 3 && y.len() >= 2 {
                check(&x, &y, &mut taken, &mut none);
            }
        }
        assert!(
            taken > 22_000 && none > 1_000,
            "{taken} steps, {none} without one"
        );

        fn check(x: &[u64], y: &[u64], taken: &mut usize, none: &mut usize) {
            let Some(m) = lehmer_simulate(x, y) else {
                *none += 1;
                return;
            };
            *taken += 1;
            let det = i128::from(m.ua) * i128::from(m.vb) - i128::from(m.ub) * i128::from(m.va);
            assert_eq!(det, if m.even { 1 } else { -1 }, "{x:?} {y:?}");
            assert!((m.ua | m.ub | m.va | m.vb) >> 63 == 0);
            let n = x.len() + 1;
            let (mut u, mut v, mut xs, mut ys) = (vec![0; n], vec![0; n], x.to_vec(), y.to_vec());
            xs.resize(n, 0);
            ys.resize(n, 0);
            let f = &mut Four {
                x: &mut xs,
                lx: x.len(),
                y: &mut ys,
                ly: y.len(),
                u: &mut u,
                v: &mut v,
            };
            let (step, _) = lehmer_step(f).expect("Lehmer's steps are taken");
            assert!(step.ua == m.ua && step.vb == m.vb);
            let (nx, ny) = (&f.x[..f.lx], &f.y[..f.ly]);
            assert!(
                cmp_mag(ny, nx) != Ord::Greater
                    && cmp_mag(nx, x) == Ord::Less
                    && cmp_mag(ny, y) == Ord::Less
            );
            // (each a combination of both with the matrix's entries: the gcd is theirs)
            let (xm, ym) = (
                Signed::new(false, x.to_vec()),
                Signed::new(false, y.to_vec()),
            );
            let entry = |e: u64, neg: bool| Signed::new(neg, vec![e]);
            let e = m.even;
            let (p, q) = (
                entry(m.ua, !e).mul(&xm).add(entry(m.va, e).mul(&ym)),
                entry(m.ub, e).mul(&xm).add(entry(m.vb, !e).mul(&ym)),
            );
            let mut both = [p.mag, q.mag];
            both.sort_by(|a, b| cmp_mag(b, a));
            assert!(both[0] == nx && both[1] == ny);
        }
    }

    /// spec 014 FR92: a step of the cosequences turns its parity and keeps the determinant ±1, and none is taken that makes an entry 2^63 or more,
    /// which an `i128` of [`apply_into`] couldn't hold.
    #[test]
    fn steps_stay_below_2_63() {
        let mut m = Lehmer {
            ua: 1,
            ub: 0,
            va: 0,
            vb: 1,
            even: true,
        };
        for q in [1, 2, 7, 1 << 20, 3] {
            assert!(m.step(q));
            let det = i128::from(m.ua) * i128::from(m.vb) - i128::from(m.ub) * i128::from(m.va);
            assert_eq!(det, if m.even { 1 } else { -1 });
        }
        let (ub, vb) = (m.ub, m.vb);
        // (the largest quotient that keeps both below 2^63, and one more)
        let q = ((1u64 << 63) - 1 - m.ua.max(m.va)) / ub.max(vb);
        let mut n = m;
        assert!(n.step(q) && (n.ub | n.vb) >> 63 == 0);
        let mut n = m;
        assert!(!n.step(q + 1) && (n.ub, n.vb) == (ub, vb));
    }

    /// spec 014 FR92: the one pass says where either of the two numbers that it makes is below 0, and gives them where both aren't.
    #[test]
    fn a_number_below_zero_is_said() {
        let (mut o1, mut o2) = (vec![0; 4], vec![0; 4]);
        let (s, t) = ([5u64, 1, 7], [6u64, 1]);
        // 1·s - 1·t and 1·t - 0·s: both at or above 0
        assert!(apply_into(&s, &t, [1, 1, 1, 0], &mut o1, &mut o2) == Some((3, 2)));
        assert!(o1[..3] == [u64::MAX, u64::MAX, 6] && o2[..2] == t);
        // the first, the second, and both below 0
        assert!(apply_into(&t, &s, [1, 1, 1, 0], &mut o1, &mut o2).is_none());
        assert!(apply_into(&s, &t, [1, 0, 1, 1], &mut o1, &mut o2).is_none());
        assert!(apply_into(&t, &s, [1, 1, 1, 9], &mut o1, &mut o2).is_none());
        // entries just below 2^63 on limbs of all ones: the carries at their largest either way
        let big = (1u64 << 63) - 1;
        let ones = [u64::MAX; 3];
        assert!(apply_into(&ones, &[1], [big, big, big, 0], &mut o1, &mut o2).is_some());
        assert!(apply_into(&ones, &ones, [big, big, big, big], &mut o1, &mut o2) == Some((0, 0)));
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
                assert!(gcd_by_with(&a, &b, LOW) == g, "{n} and {m} limbs");
                assert!(gcd_by_with(&b, &a, LOW) == g, "{m} and {n} limbs");
                assert!(gcd_mag(&a, &b) == g, "{n} and {m} limbs");
            }
        }
        let two = sub_mag(&shl_mag(&[1], 1 << 16), &[1]);
        let three = sub_mag(&super::super::pow_mag(&[3], 1 << 16), &[1]);
        for limits in [LOW, LIMITS] {
            let g = gcd_by_with(&two, &three, limits);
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
        assert_eq!(gcd_by_with(&f0, &f1, LOW), vec![1]);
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
