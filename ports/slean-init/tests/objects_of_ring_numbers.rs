//! spec 001 FR5, spec 027 FR82: a coefficient of `grind`'s polynomials of a ring counts as a heartbeat where Lean's own compiled function
//! makes an object of it, and so does a cell of a polynomial or of a monomial, asked in the test's own run.

use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::Expr;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_base::random::Random;
use slean_base::ring::{BOTH_HELD, Modulo, Mon, Poly};
use slean_init::tactics::init::grind::ring::comm_solver::{cancel_var, poly_of};
use slean_init::tactics::init::grind::ring::field_solver::to_poly_q;
use std::fmt::Write as _;

/// What `f` takes in heartbeats.
fn took<T>(f: impl FnOnce() -> T) -> u64 {
    let before = lean_obj::heartbeats();
    let made = f();
    let after = lean_obj::heartbeats();
    drop(made);
    after - before
}

fn small(random: &mut Random, mons: &[Mon]) -> Small {
    let mut terms = Vec::new();
    for m in mons {
        if *random.pick(&[true, false]) {
            let k = *random.pick(&[1, -1, 2, -2, 3, 4, 5, -5, 6, -7, 9]);
            terms.push((k, m.clone()));
        }
    }
    let constant = *random.pick(&[0, 2, -2, 3, -3, 5, -6, 9]);
    Small { terms, constant }
}

fn of(powers: &[(u32, u32)]) -> Mon {
    let powers = powers.iter().map(|&(x, k)| (x.into(), k.into()));
    Mon::new(powers.collect())
}

fn mons() -> Vec<Mon> {
    let mut all = vec![
        of(&[(0, 2), (1, 1)]),
        of(&[(0, 1), (1, 1), (2, 1)]),
        of(&[(1, 3)]),
        of(&[(0, 1), (2, 1)]),
        of(&[(1, 2)]),
        of(&[(0, 1)]),
        of(&[(1, 1)]),
        of(&[(2, 1)]),
    ];
    all.sort_by(|a, b| b.grevlex(a));
    all
}

/// Terms in their order, and a constant.
struct Small {
    terms: Vec<(i64, Mon)>,
    constant: i64,
}

impl Small {
    fn by(&self, b: &Integer) -> Poly {
        let terms = self.terms.iter().map(|(k, m)| (times(b, *k), m.clone()));
        Poly::new(terms.collect(), times(b, self.constant))
    }

    /// `constant - k₁ * m₁ - …` times `b`, `mᵢ` the first power of the monomial, without those where `kᵢ` is 1.
    fn expr(&self, b: &Integer) -> Expr {
        let number = |k: &Integer| Expr::num(Int::from(k));
        let first = number(&times(b, self.constant));
        self.terms
            .iter()
            .filter(|t| t.0 != 1)
            .fold(first, |e, (k, m)| {
                let (x, n) = m.powers()[0].clone();
                let power = Expr::pow(Expr::var(Nat::from(&x)), Nat::from(&n));
                Expr::sub(e, Expr::mul(number(&times(b, *k)), power))
            })
    }

    fn coefficients(&self) -> Vec<i64> {
        self.terms.iter().map(|t| t.0).collect()
    }
}

fn times(b: &Integer, k: i64) -> Integer {
    b * &Integer::from(k)
}

/// The operations on `p` and `q` by `b`, and on `k` by `d`.
fn all(p: &Small, q: &Small, k: i64, m: &Mon, c: u32, [b, d]: [&Integer; 2]) -> Vec<u64> {
    let (none, zero) = (Modulo(None), || Poly::num(Integer::ZERO));
    let fuel = slean_base::ring::HUGE_FUEL.into();
    let c = b.magnitude() * &Natural::from(c);
    let some = Modulo(Some(&c));
    let (pb, qb, pd, qd) = (p.by(b), q.by(b), p.by(d), q.by(d));
    let (bk, dk, k) = (times(b, k), times(d, k), Integer::from(k));
    let positive = Small {
        terms: p.terms.iter().map(|(k, m)| (k.abs(), m.clone())).collect(),
        constant: p.constant.abs(),
    };
    let positive = positive.by(&Integer::ONE);
    let e = p.expr(b);
    let five = Natural::from(5u32);
    let square = Expr::pow(e.clone(), Nat::small(2));
    let inverses = [(Natural::ONE, five.clone())];
    vec![
        took(|| pb.combine(&qb, none, BOTH_HELD)),
        took(|| pb.combine(&qb, some, BOTH_HELD)),
        took(|| pb.add_const(&bk, none)),
        took(|| pb.add_const(&bk, some)),
        took(|| pb.insert(&bk, m, none)),
        took(|| pb.insert(&bk, m, some)),
        took(|| pb.mul_const(&dk, none)),
        took(|| pb.mul_const(&k, some)),
        took(|| pb.mul_mon(&dk, m, none)),
        took(|| pb.mul_mon(&k, m, some)),
        took(|| pb.mul_mon_nc(&dk, m, none)),
        took(|| pb.mul_mon_nc(&k, m, some)),
        took(|| pb.mul_onto(&qd, true, none, zero())),
        took(|| positive.mul_onto(&qb, true, some, zero())),
        took(|| pb.mul_onto(&qd, false, none, zero())),
        took(|| pb.pow(3.into(), true, none)),
        took(|| pd.div_const(&bk)),
        took(|| pb.norm_eq0(&c)),
        took(|| pb.spol(&qb, none, fuel)),
        took(|| pb.spol(&qb, some, fuel)),
        took(|| cancel_var(&five.clone().into(), &Natural::ONE, &pb)),
        took(|| poly_of(&e, true, none)),
        took(|| poly_of(&e, false, none)),
        took(|| poly_of(&square, true, none)),
        took(|| to_poly_q(&pb, &inverses, &[])),
        took(|| pb.gcd_coeffs()),
    ]
}

/// The operations that count each cell that Lean's functions make. (The others can't know who holds what they're given, and count fewer.)
const WHOLE: [usize; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17];

/// spec 001 FR5, spec 027 FR82: 26 operations on 2,000 pairs of polynomials, whose coefficients are small ones times a number up to 2^100: what
/// long coefficients add to each one's count, and the whole count of 14 of them.
#[test]
fn numbers_of_a_ring_count_as_in_stock_lean() {
    let two = |e| Integer::from(Natural::from(2u32).pow(e));
    let less = |e| &two(e) - &Integer::ONE;
    let fifty = Integer::from(Natural::from(3u32).pow(50));
    let scales = [
        Integer::ONE,
        two(27),
        two(29),
        less(31),
        two(31),
        two(62),
        less(63),
        two(63),
        two(64),
        fifty,
        two(100),
    ];
    let (mons, mut random, mut out) = (mons(), Random::new(815), String::new());
    for _ in 0..2000 {
        let (p, q) = (small(&mut random, &mons), small(&mut random, &mons));
        let k = *random.pick(&[2, -1, -2, 3, 5, -6, 9]);
        let m = random.pick(&mons).clone();
        let c = *random.pick(&[11, 12, 13, 25, 30]);
        let [b, d] = std::array::from_fn(|_| random.pick(&scales).clone());
        let few = all(&p, &q, k, &m, c, [&Integer::ONE; 2]);
        let more = all(&p, &q, k, &m, c, [&b, &d]);
        let counts: Vec<u64> = more.iter().zip(&few).map(|(a, b)| a - b).collect();
        let whole: Vec<u64> = WHOLE.iter().map(|i| few[*i]).collect();
        let (x, y) = (p.coefficients(), q.coefficients());
        let (i, j) = (p.constant, q.constant);
        writeln!(
            out,
            "{x:?} {i} {y:?} {j} {k} {c} {b} {d}: {counts:?} {whole:?}"
        )
        .expect("a string takes it");
    }
    let stock = "ports/slean-init/tests/stock/objects_of_ring_numbers.lean";
    slean_test_env::as_in_stock(stock, &out);
}
