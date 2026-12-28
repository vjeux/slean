//! spec 001 FR5: a number of the engine's counts as a heartbeat where Lean's own compiled function makes an object of it, asked in the test's
//! own run: for `Rat`'s operators and for the operations on `grind`'s and `simp`'s polynomials.

use slean_base::heartbeats::{made, start_again};
use slean_base::linarith::{Poly as Row, Term, combine_multiples};
use slean_base::linear::{Poly, cdiv};
use slean_base::number::{Integer, Natural};
use slean_base::random::Random;
use slean_base::rational::Rational;
use std::fmt::Write as _;

/// How many objects Lean would make of the numbers in `f`.
fn objects<T>(f: impl FnOnce() -> T) -> u64 {
    start_again();
    f();
    made()
}

/// `±(base ^ e + more)`
fn power(sign: i64, base: u32, e: usize, more: i64) -> Integer {
    Integer::from(sign) * (Integer::from(Natural::from(base).pow(e)) + Integer::from(more))
}

fn rationals(out: &mut String) {
    let small = [0i64, 1, -1, 7].map(Integer::from);
    let more = [
        power(1, 2, 31, -1),
        power(1, 2, 31, 0),
        power(-1, 2, 31, 0),
        power(-1, 2, 31, 1),
        power(1, 2, 63, -1),
        power(1, 2, 63, 0),
        power(-1, 2, 63, 1),
        power(1, 3, 90, 0),
        power(-1, 7, 60, 0),
    ];
    let two = |e| Natural::from(2u32).pow(e);
    let denominators = [
        Natural::ONE,
        Natural::from(6u32),
        two(31),
        two(63) - Natural::ONE,
        two(63),
        two(80) * Natural::from(5u32),
    ];
    let of = |n: &Integer| {
        let n = n.clone();
        denominators.clone().map(|d| Rational::new(n.clone(), d))
    };
    let all: Vec<Rational> = small.iter().chain(&more).flat_map(of).collect();
    for a in &all {
        let alone = [
            objects(|| -a),
            objects(|| a.inverse()),
            objects(|| a.floor()),
            objects(|| a.ceil()),
        ];
        line(out, &format!("{a}: "), &alone);
        for b in &all {
            let both = [
                objects(|| a + b),
                objects(|| a - b),
                objects(|| a * b),
                objects(|| a / b),
                objects(|| a < b),
            ];
            line(out, &format!("{a}, {b}: "), &both);
        }
    }
}

fn line(out: &mut String, before: &str, counts: &[u64]) {
    let counts: Vec<String> = counts.iter().map(u64::to_string).collect();
    writeln!(out, "{before}{}", counts.join(" ")).expect("a string takes it");
}

fn coefficient(random: &mut Random) -> Integer {
    let all = [
        Integer::from(1),
        Integer::from(-1),
        Integer::from(2),
        Integer::from(-3),
        power(1, 2, 31, -1),
        power(1, 2, 31, 0),
        power(-1, 2, 31, 0),
        power(-1, 2, 31, 1),
        power(1, 2, 63, -1),
        power(-1, 2, 63, 0),
        power(1, 2, 63, 0),
        power(1, 3, 50, 0),
        power(-1, 5, 40, 0),
        power(1, 2, 100, 0),
        power(-1, 2, 100, 0),
    ];
    random.pick(&all).clone()
}

fn terms(random: &mut Random) -> Vec<Term> {
    let n = random.below(6);
    let mut x = 12u32;
    let term = |_| {
        let k = coefficient(random);
        x -= 1 + random.below(2);
        (k, Natural::from(x))
    };
    (0..n).map(term).collect()
}

fn polynomials(out: &mut String) {
    let mut random = Random::new(4711);
    for _ in 0..1000 {
        let (a, b) = (terms(&mut random), terms(&mut random));
        let [k, l, c, d] = std::array::from_fn(|_| coefficient(&mut random));
        writeln!(out, "{a:?} {b:?} {k} {l} {c} {d}").expect("a string takes it");
        let five = &Natural::from(5u32);
        let (p, q) = (Row::new(a.clone()), Row::new(b.clone()));
        let row = [
            objects(|| combine_multiples(&a, Some(&k), &b, Some(&l), usize::MAX)),
            objects(|| p.mul(&k)),
            objects(|| p.combine(&q)),
            objects(|| p.insert(&k, five)),
            objects(|| p.div(&l)),
            objects(|| p.gcd_coeffs()),
        ];
        line(out, "", &row);
        let (p, q) = (Poly::new(a, c), Poly::new(b, d));
        let with_a_number = [
            objects(|| p.combine_multiples(&k, &q, &l)),
            objects(|| p.mul(&k)),
            objects(|| p.combine(&q)),
            objects(|| p.insert(&k, five)),
            objects(|| p.div(&l)),
            objects(|| p.gcd_coeffs(&l)),
            objects(|| p.add_const(&k)),
            objects(|| p.is_unsat_dvd(&l)),
            objects(|| cdiv(&k, &l)),
        ];
        line(out, "", &with_a_number);
    }
}

/// spec 001 FR5: 6,162 lines for numbers around the ends of what's no object, one or two of them; 1,000 pairs of polynomials with such
/// coefficients.
#[test]
fn numbers_count_as_in_stock_lean() {
    let mut out = String::new();
    rationals(&mut out);
    polynomials(&mut out);
    slean_test_env::as_in_stock("ports/slean-init/tests/stock/objects_of_numbers.lean", &out);
}
