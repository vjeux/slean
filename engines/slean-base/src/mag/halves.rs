//! The lower half of a product, as GMP takes it (R. Brent and P. Zimmermann, "Modern Computer Arithmetic", 3.3, "Short products"): of two
//! numbers of `n` limbs, the `n` lowest limbs of their product, in less time than the whole.
//!
//! - Up to [`LOW_ROWS`] limbs, the schoolbook's rows, each only as long as what's left below `β^n` ([`by_rows`]).
//! - Then T. Mulders' way ("On short multiplications and divisions", AAECC 11, 2000): the whole product of the lowest `k` limbs of both, three
//!   quarters of them, and the lower halves of the two products of those by the other `n − k` ([`mul_low_into`]).
//! - From [`LOW_WHOLE`] limbs on the whole product, whose lower half is taken.

use super::{add_to, mul};

/// Below this many limbs, a lower half is the schoolbook's.
const LOW_ROWS: usize = 48;

/// From this many limbs on, a lower half is that of the whole product.
const LOW_WHOLE: usize = 2500;

/// Of so many hundredths of the limbs, those of the lowest ones, Mulders' way takes the whole product.
const LOW_SHARE: usize = 75;

/// `r = a·b` modulo `β^n`, for the `n` limbs of `r`, and an `a` and a `b` of `n` limbs or more, whose others aren't read.
pub(super) fn mul_low_into(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = r.len();
    let (a, b) = (&a[..n], &b[..n]);
    if n < LOW_ROWS {
        return by_rows(r, a, b);
    }
    if n >= LOW_WHOLE {
        let mut t = vec![0; 2 * n];
        mul::product_into(&mut t, a, b);
        return r.copy_from_slice(&t[..n]);
    }
    // (from half of them on the product of the higher ones is above `β^n`)
    let k = (LOW_SHARE * n).div_ceil(100);
    let l = n - k;
    let mut t = vec![0; 2 * k];
    mul::product_into(&mut t, &a[..k], &b[..k]);
    r.copy_from_slice(&t[..n]);
    let mut s = vec![0; l];
    mul_low_into(&mut s, &a[k..], b);
    add_to(&mut r[k..], &s);
    mul_low_into(&mut s, a, &b[k..]);
    add_to(&mut r[k..], &s);
}

/// [`mul_low_into`] by the schoolbook's rows: four limbs of `a` at a time, by the limbs of `b` that are below `β^n` in their place.
fn by_rows(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = r.len();
    r.fill(0);
    let (fours, ones) = a.as_chunks::<4>();
    for (i, x) in fours.iter().enumerate() {
        let i = 4 * i;
        mul::add_mul(&mut r[i..], &b[..n - i], x);
    }
    for (i, &x) in ones.iter().enumerate() {
        let i = 4 * fours.len() + i;
        mul::add_mul(&mut r[i..], &b[..n - i], &[x]);
    }
}

#[cfg(test)]
mod tests {
    use super::super::{mul::by_school, trim};
    use super::*;
    use crate::random::Random;

    fn some(r: &mut Random, len: usize) -> Vec<u64> {
        let style = r.below(3);
        (0..len)
            .map(|_| match (style, r.below(4)) {
                (1, 0) => 0,
                (1, 1) | (2, _) => u64::MAX,
                _ => r.bits(),
            })
            .collect()
    }

    /// spec 010 FR2: a lower half is the whole product's, by the schoolbook, for every length up to some more than where Mulders' way begins, at
    /// and around where the whole product is taken, and for numbers of all ones, which carry the furthest.
    #[test]
    fn lower_halves_are_the_whole_products() {
        let mut rng = Random::new(0x6a09e667f3bcc908);
        let mut lengths: Vec<usize> = (1..3 * LOW_ROWS).collect();
        lengths.extend([LOW_WHOLE - 1, LOW_WHOLE, LOW_WHOLE + 1, 2 * LOW_WHOLE + 3]);
        for n in lengths {
            for case in 0..3 {
                let (a, b) = match case {
                    0 => (vec![u64::MAX; n], vec![u64::MAX; n]),
                    _ => (some(&mut rng, n), some(&mut rng, n)),
                };
                let mut whole = by_school(&a, &b);
                whole.resize(2 * n, 0);
                let mut r = vec![0; n];
                mul_low_into(&mut r, &a, &b);
                let mut low = whole[..n].to_vec();
                trim(&mut low);
                trim(&mut r);
                assert!(r == low, "{n} limbs, case {case}");
            }
        }
    }
}
