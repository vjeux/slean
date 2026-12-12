//! Subquadratic division of magnitudes (little-endian `u64` limbs without leading zeros):
//! Burnikel and Ziegler's recursive division (C. Burnikel and J. Ziegler, "Fast Recursive
//! Division", MPI-I-98-1-022, 1998) over the Karatsuba multiplication of [`mul_mag`]. Lean's
//! runtime divides big numbers with GMP's `mpz_tdiv_qr`, which is subquadratic too; quotients and
//! remainders are the same for every input (spec 010 FR2).
//!
//! - A quotient of at least as many limbs as the divisor ([`divrem_blocks`]): the dividend is cut
//!   into blocks of the (padded, normalized) divisor's length and divided block by block, each
//!   step a two-blocks-by-one division ([`div_2n_1n`]) that recurses on halves.
//! - A shorter quotient ([`divrem_short_quotient`]): the quotient of the top limbs, as many as the
//!   quotient's, is the quotient or one above it; one multiplication by the whole divisor decides.
//!
//! Schoolbook division (Knuth's algorithm D, `divrem_school`) takes `n · (m − n)` limb products for
//! an `m`-limb dividend and an `n`-limb divisor; these take a few Karatsuba multiplications of the
//! quotient's size. lean4's tests/elab/lean_nat_gcd.lean divides a 25k-limb number by a 16.8k-limb
//! one.

use super::{add_mag, bit_length, cmp_mag, divrem_school, mul_mag, shl_mag, shr_mag, sub_mag};
use core::cmp::Ordering as Ord;

/// Divisors and quotients below this many limbs divide by Knuth's algorithm D, which is faster at
/// those sizes; it is also the recursion's base case.
const BZ_THRESHOLD: usize = 96;

/// Whether [`divrem_large`] divides an `m`-limb dividend by an `n`-limb divisor (`m ≥ n`).
pub(super) fn subquadratic(m: usize, n: usize) -> bool {
    n >= BZ_THRESHOLD && m - n + 1 >= BZ_THRESHOLD
}

/// `s` without its leading zero limbs.
fn norm(s: &[u64]) -> &[u64] {
    let mut n = s.len();
    while n > 0 && s[n - 1] == 0 {
        n -= 1;
    }
    &s[..n]
}

/// `⌊a / β^lo⌋ mod β^(hi − lo)`: limbs `lo..hi` of `a` (none past its end), without leading zeros.
fn limbs(a: &[u64], lo: usize, hi: usize) -> &[u64] {
    let hi = hi.min(a.len());
    if lo >= hi {
        return &[];
    }
    norm(&a[lo..hi])
}

/// `hi · β^k + lo` for `lo < β^k`.
fn join(hi: &[u64], k: usize, lo: &[u64]) -> Vec<u64> {
    debug_assert!(lo.len() <= k);
    if hi.is_empty() {
        return lo.to_vec();
    }
    let mut r = Vec::with_capacity(k + hi.len());
    r.extend_from_slice(lo);
    r.resize(k, 0);
    r.extend_from_slice(hi);
    r
}

/// `(⌊a / b⌋, a mod b)` for `a ≥ b` of [`subquadratic`] sizes.
pub(super) fn divrem_large(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if a.len() - b.len() + 1 < b.len() {
        divrem_short_quotient(a, b)
    } else {
        divrem_blocks(a, b)
    }
}

/// The paper's `RecursiveDivision` (§3) for a quotient of at least as many limbs as `b`: `b` is
/// shifted to `nb` limbs with its top bit set, where `nb = j · 2^k ≥ len(b)` halves `k` times
/// down to the base case (`j ≤ BZ_THRESHOLD`); `a` is shifted alike and cut into `t` blocks of
/// `nb` limbs, the top one below `b`, which are divided from the top, two blocks by one.
fn divrem_blocks(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let n = b.len();
    let m = (n / BZ_THRESHOLD + 1).next_power_of_two();
    let nb = n.div_ceil(m) * m;
    let sigma = nb * 64 - bit_length(b);
    let b = shl_mag(b, sigma);
    debug_assert!(b.len() == nb && b[nb - 1] >> 63 == 1);
    let a = shl_mag(a, sigma);
    // room for `a` and one more bit, so that the top block is below `b` (at least β^nb / 2)
    let t = ((bit_length(&a) + nb * 64) / (nb * 64)).max(2);
    let mut q = vec![0u64; (t - 1) * nb];
    let mut z = limbs(&a, (t - 2) * nb, t * nb).to_vec();
    let mut i = t - 2;
    loop {
        // z = [r, block i] with r below b: z < β^nb · b
        let (qi, ri) = div_2n_1n(&z, &b, nb);
        q[i * nb..i * nb + qi.len()].copy_from_slice(&qi);
        if i == 0 {
            super::trim(&mut q);
            return (q, shr_mag(&ri, sigma));
        }
        i -= 1;
        z = join(&ri, nb, limbs(&a, i * nb, (i + 1) * nb));
    }
}

/// `(⌊a / b⌋, a mod b)` for `b` of `n` limbs with its top bit set and `a < β^n · b` (the paper's
/// Algorithm 1, `RecursiveDivision2n1n`): the quotient's high and low halves, each by a
/// three-halves-by-two division.
fn div_2n_1n(a: &[u64], b: &[u64], n: usize) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() == n && b[n - 1] >> 63 == 1);
    if n % 2 == 1 || n < BZ_THRESHOLD {
        return if cmp_mag(a, b) == Ord::Less {
            (Vec::new(), a.to_vec())
        } else {
            divrem_school(a, b)
        };
    }
    let h = n / 2;
    // a = [a1, a2, a3, a4] in h-limb digits: [a1, a2, a3] = q1·b + r1, then [r1, a4] = q0·b + r
    let (q1, r1) = div_3n_2n(limbs(a, h, a.len()), b, h);
    let (q0, r) = div_3n_2n(&join(&r1, h, limbs(a, 0, h)), b, h);
    (join(&q1, h, &q0), r)
}

/// `(⌊a / b⌋, a mod b)` for `b` of `2n` limbs with its top bit set and `a < β^n · b` (the paper's
/// Algorithm 2, `RecursiveDivision3n2n`). With `a = [a1, a2, a3]` and `b = [b1, b2]` in `n`-limb
/// digits, the quotient `q̂` of `[a1, a2]` by `b1` (at most `β^n − 1`) is at least `⌊a / b⌋` and
/// at most two above it (Lemma 2, `b` normalized): `a − q̂·b`, computed as
/// `[r1, a3] − q̂·b2` with `r1 = [a1, a2] − q̂·b1`, is brought into `[0, b)` by adding `b`.
fn div_3n_2n(a: &[u64], b: &[u64], n: usize) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() == 2 * n);
    let (b2, b1) = (norm(&b[..n]), &b[n..]);
    // a < β^n · b puts a1 at or below b1
    let (mut q, r1) = if cmp_mag(limbs(a, 2 * n, a.len()), b1) == Ord::Less {
        div_2n_1n(limbs(a, n, a.len()), b1, n)
    } else {
        // a1 = b1: q̂ = β^n − 1 and [a1, a2] − q̂·b1 = a2 + b1
        (vec![u64::MAX; n], add_mag(limbs(a, n, 2 * n), b1))
    };
    let d = mul_mag(&q, b2);
    let mut r = join(&r1, n, limbs(a, 0, n));
    let mut steps = 0;
    while cmp_mag(&r, &d) == Ord::Less {
        r = add_mag(&r, b);
        q = sub_mag(&q, &[1]);
        steps += 1;
    }
    debug_assert!(steps <= 2, "Lemma 2: q̂ is at most two above the quotient");
    (q, sub_mag(&r, &d))
}

/// `(⌊a / b⌋, a mod b)` for a quotient of fewer limbs than `b`. With `b` shifted to have its top
/// bit set and `k` the shifted quotient's limb bound, `q̂`, the quotient of `a`'s top `2k − 1` limbs
/// by `b`'s top `k` limbs, is the quotient or one above it: with `a'`, `b'` those top limbs (`b'`
/// at least `β^k / 2`, `a' / b'` below `2β^(k−1)`), `q̂ − a / b ≤ a'/b' − a'/(b' + 1) < 4 / β`.
fn divrem_short_quotient(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let s = b[b.len() - 1].leading_zeros() as usize;
    let (a, b) = (shl_mag(a, s), shl_mag(b, s));
    let (n, k) = (b.len(), a.len() - b.len() + 1);
    let (q, r) = if k >= n {
        // the shift added a limb to `a`
        divrem_blocks(&a, &b)
    } else {
        let p = n - k;
        let mut q = super::divrem_mag(&a[p..], &b[p..]).0;
        let mut qb = mul_mag(&q, &b);
        let mut steps = 0;
        while cmp_mag(&qb, &a) == Ord::Greater {
            qb = sub_mag(&qb, &b);
            q = sub_mag(&q, &[1]);
            steps += 1;
        }
        debug_assert!(steps <= 1, "the top limbs' quotient is at most one above");
        let r = sub_mag(&a, &qb);
        (q, r)
    };
    (q, shr_mag(&r, s))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A xorshift generator.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
        /// A magnitude of exactly `len` limbs (top limb nonzero), random or with runs of
        /// all-ones and zero limbs, which reach the corner cases of the quotient estimates.
        fn mag(&mut self, len: usize) -> Vec<u64> {
            let style = self.next() % 4;
            let mut v: Vec<u64> = (0..len)
                .map(|_| match (style, self.next() % 8) {
                    (0, _) => self.next(),
                    (1, 0..=5) => u64::MAX,
                    (2, 0..=3) => 0,
                    (_, 0) => 0,
                    (_, 1) => u64::MAX,
                    (_, 2) => 1u64 << (self.next() % 64),
                    _ => self.next(),
                })
                .collect();
            if len > 0 {
                // a top limb with any number of leading zeros
                let top = self.next() >> (self.next() % 64);
                v[len - 1] = top.max(1);
            }
            v
        }
    }

    fn check(a: &[u64], b: &[u64]) {
        let expected = if cmp_mag(a, b) == Ord::Less {
            (Vec::new(), a.to_vec())
        } else {
            divrem_school(a, b)
        };
        assert_eq!(
            super::super::divrem_mag(a, b),
            expected,
            "{} by {} limbs",
            a.len(),
            b.len()
        );
    }

    /// spec 010 FR2: both recursive paths (long and short quotients) give algorithm D's quotient
    /// and remainder, at and around the threshold, the block size and its halvings.
    #[test]
    fn recursive_division_matches_schoolbook() {
        let mut rng = Rng(0x243f6a8885a308d3);
        for &n in &[64, 95, 96, 97, 128, 191, 192, 193, 300, 513] {
            for &extra in &[0, 1, 94, 95, 96, 97, 100, 255, 256, 600] {
                for _ in 0..3 {
                    let b = rng.mag(n);
                    let a = rng.mag(n + extra);
                    check(&a, &b);
                }
            }
            for _ in 0..4 {
                let b = rng.mag(n);
                let len = n + n / 2 + rng.below(3 * n);
                let a = rng.mag(len);
                check(&a, &b);
            }
        }
    }

    /// spec 010 FR2: dividends built as `q·b + r` divide back into `q` and `r`, for sizes where
    /// algorithm D would be slow, and for the extreme quotients and remainders (`β^k − 1`,
    /// `b − 1`, all-ones divisors) that take the estimates' `a1 = b1` and correction branches.
    #[test]
    fn recursive_division_recovers_quotient_and_remainder() {
        let mut rng = Rng(0x13198a2e03707344);
        let mut cases: Vec<(Vec<u64>, Vec<u64>, Vec<u64>)> = Vec::new();
        for &(qn, n) in &[
            (96, 96),
            (97, 191),
            (700, 900),
            (1500, 1100),
            (3000, 2000),
            (2100, 4100),
            (100, 2500),
        ] {
            for _ in 0..2 {
                let b = rng.mag(n);
                let q = rng.mag(qn);
                // fewer limbs than b: below it
                let len = rng.below(n);
                let r = rng.mag(len);
                cases.push((q, b, r));
            }
            let ones = |k: usize| vec![u64::MAX; k];
            let b = ones(n);
            let b1 = sub_mag(&b, &[1]);
            cases.push((ones(qn), b.clone(), b1.clone()));
            cases.push((ones(qn), rng.mag(n), Vec::new()));
            let mut top = vec![0u64; n];
            top[n - 1] = 1;
            cases.push((ones(qn), top.clone(), sub_mag(&top, &[1])));
            cases.push((rng.mag(qn), top, vec![7]));
        }
        for (q, b, r) in cases {
            let r = if cmp_mag(&r, &b) == Ord::Less {
                r
            } else {
                sub_mag(&b, &[1])
            };
            let a = add_mag(&mul_mag(&q, &b), &r);
            let (q2, r2) = super::super::divrem_mag(&a, &b);
            assert!(q2 == q && r2 == r, "{} by {} limbs", a.len(), b.len());
        }
    }

    /// spec 010 FR2: the three-halves-by-two step's `a1 = b1` branch (`q̂ = β^n − 1`) and its
    /// corrections give algorithm D's quotient and remainder.
    #[test]
    fn three_halves_by_two_with_equal_top_digits() {
        let n = 96;
        let b = vec![u64::MAX; 2 * n];
        // a = b·β^n − 1: a1 = b1, quotient β^n − 1, remainder b − 1
        let a = sub_mag(&join(&b, n, &[]), &[1]);
        assert_eq!(div_3n_2n(&a, &b, n), (vec![u64::MAX; n], sub_mag(&b, &[1])));
        let mut rng = Rng(0xa4093822299f31d0);
        for _ in 0..200 {
            let mut b = rng.mag(2 * n);
            b[2 * n - 1] |= 1 << 63;
            // a = [b1, a2, a3] with a2 < b2, so that a < β^n · b
            let b2 = norm(&b[..n]).to_vec();
            if b2.is_empty() {
                continue;
            }
            let len = rng.below(b2.len() + 1);
            let mut a2 = rng.mag(len);
            if cmp_mag(&a2, &b2) != Ord::Less {
                a2 = sub_mag(&b2, &[1]);
            }
            let a3 = rng.mag(n);
            let a = join(&join(&b[n..], n, &a2), n, norm(&a3));
            assert_eq!(div_3n_2n(&a, &b, n), divrem_school(&a, &b));
        }
    }

    /// Timing of the recursive division against algorithm D around the threshold, for tuning
    /// `BZ_THRESHOLD` (`cargo test -p slean-rt-core --release --lib -- --ignored --nocapture
    /// division_sizes_timing`). `SLEAN_DIV_CASE=<quotient limbs>,<divisor limbs>,<fast|school|none>`
    /// runs one case only, untimed, for an instruction count (`perf stat -e instructions:u`; `none`
    /// is the setup alone).
    #[test]
    #[ignore]
    fn division_sizes_timing() {
        let mut rng = Rng(0xbe5466cf34e90c6c);
        let case = std::env::var("SLEAN_DIV_CASE").ok();
        let cases: Vec<(usize, usize, &str)> = match &case {
            Some(c) => {
                let p: Vec<&str> = c.split(',').collect();
                vec![(p[0].parse().unwrap(), p[1].parse().unwrap(), p[2])]
            }
            None => [
                (48, 48),
                (64, 64),
                (96, 96),
                (128, 128),
                (256, 256),
                (512, 512),
                (2048, 2048),
                (64, 512),
                (128, 1024),
                (512, 4096),
                (4096, 128),
            ]
            .iter()
            .map(|&(q, n)| (q, n, "both"))
            .collect(),
        };
        for (qn, n, which) in cases {
            let b = rng.mag(n);
            let a = add_mag(&mul_mag(&rng.mag(qn), &b), &rng.mag(n - 1));
            let reps = (40_000_000 / (qn * n)).max(1);
            let run = |f: &dyn Fn() -> (Vec<u64>, Vec<u64>)| {
                let t = std::time::Instant::now();
                for _ in 0..reps {
                    std::hint::black_box(f());
                }
                t.elapsed() / reps as u32
            };
            let fast = || super::super::divrem_mag(&a, &b);
            let school = || divrem_school(&a, &b);
            match which {
                "fast" => drop(run(&fast)),
                "school" => drop(run(&school)),
                "none" => {}
                _ => eprintln!(
                    "quotient {qn:5} divisor {n:5}: divrem_mag {:?}, schoolbook {:?}",
                    run(&fast),
                    run(&school)
                ),
            }
        }
    }

    /// Timing of the largest division in lean4's tests/elab/lean_nat_gcd.lean (Lehmer's first step
    /// on `m 756839 · m 859433` and `m 216091 · m 859433`, `m p = 2^p − 1`): 25k by 16.8k limbs,
    /// against algorithm D (`cargo test -p slean-rt-core --release --lib -- --ignored --nocapture
    /// division_timing`).
    #[test]
    #[ignore]
    fn division_timing() {
        let m = |p: usize| sub_mag(&shl_mag(&[1], p), &[1]);
        let a = mul_mag(&m(756839), &m(859433));
        let b = mul_mag(&m(216091), &m(859433));
        let t = std::time::Instant::now();
        let fast = super::super::divrem_mag(&a, &b);
        let recursive = t.elapsed();
        let t = std::time::Instant::now();
        let school = divrem_school(&a, &b);
        let schoolbook = t.elapsed();
        assert_eq!(fast, school);
        eprintln!(
            "{} by {} limbs: recursive {recursive:?}, schoolbook {schoolbook:?}",
            a.len(),
            b.len()
        );
    }
}
