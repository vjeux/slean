//! spec 027 FR82: each operation on `grind`'s monomials and polynomials of a ring, on slean's blocks, gives what Lean's own function gives on the
//! chains that these stand for, asked in the test's own run.

use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::Expr;
use lean_types::prelude::*;
use slean_base::number::{Cut, Integer, Natural};
use slean_base::random::Random;
use slean_base::ring::{BOTH_HELD, Modulo, Mon, Poly, Spol, Term};
use slean_init::tactics::init::grind::ring::comm_solver::{
    cancel_var, lean_poly, poly_of, poly_of_semiring_nc, terms_of,
};
use slean_init::tactics::init::grind::ring::field_solver::{cancel_invs, to_poly_q};
use std::cmp::Ordering;
use std::fmt::Write as _;

fn two(e: usize) -> Natural {
    Natural::from(2u32).pow(e)
}

/// The other side's numbers at random.
struct Dice(Random);

impl Dice {
    fn below(&mut self, n: u32) -> u32 {
        self.0.below(n)
    }

    fn variable(&mut self) -> Natural {
        if self.below(40) == 0 {
            return &Natural::from(u32::MAX) + &self.small(3);
        }
        if self.below(60) == 0 {
            return &two(64) + &self.small(3);
        }
        self.small(5)
    }

    fn small(&mut self, n: u32) -> Natural {
        self.below(n).into()
    }

    fn exponent(&mut self) -> Natural {
        if self.below(40) == 0 {
            return &Natural::from(u32::MAX - 1) + &self.small(4);
        }
        if self.below(60) == 0 {
            return &two(64) + &self.small(2);
        }
        self.small(4)
    }

    fn coefficient(&mut self) -> Integer {
        if self.below(25) == 0 {
            let of = |e| Integer::from(two(e));
            let (three, one) = (Integer::from(3), Integer::ONE);
            let all = [
                of(64),
                -&of(64),
                of(63),
                -&of(63),
                of(31),
                -&of(31),
                &three * &of(70),
                &of(62) + &one,
            ];
            return self.0.pick(&all).clone();
        }
        Integer::from(i64::from(self.below(13)) - 6)
    }

    /// Up to four powers, by their variables or as they come.
    fn monomial(&mut self) -> Mon {
        let sorted = self.below(5) != 0;
        let n = self.below(5);
        let mut powers: Vec<(Natural, Natural)> = Vec::new();
        for _ in 0..n {
            let x = self.variable();
            powers.push((x, self.exponent()));
        }
        if sorted {
            powers.sort();
            let all = std::mem::take(&mut powers);
            for p in all {
                if powers.last().is_none_or(|q| q.0 != p.0) && !p.1.is_zero() {
                    powers.push(p);
                }
            }
        }
        Mon::new(powers)
    }

    /// Up to six terms, the larger ones first or as they come.
    fn polynomial(&mut self) -> Poly {
        let sorted = self.below(5) != 0;
        let last = match self.below(3) {
            0 => Integer::ZERO,
            _ => self.coefficient(),
        };
        let n = self.below(7);
        let mut terms: Vec<Term> = Vec::new();
        for _ in 0..n {
            let k = self.coefficient();
            terms.push((k, self.monomial()));
        }
        if !sorted {
            return Poly::new(terms, last);
        }
        let put = |p: Poly, (k, m): Term| p.insert(&k, &m, Modulo(None));
        terms.into_iter().fold(Poly::num(last), put)
    }

    fn expression(&mut self, depth: u32) -> Expr {
        let stops = self.below(5) == 0;
        if depth == 0 || stops {
            return match self.below(4) {
                0 => Expr::num(Int::from(&self.coefficient())),
                1 => Expr::nat_cast(Nat::from(&self.small(9))),
                2 => Expr::int_cast(Int::from(&self.coefficient())),
                _ => Expr::var(Nat::from(&self.variable())),
            };
        }
        let a = self.expression(depth - 1);
        match self.below(6) {
            0 => Expr::neg(a),
            1 => Expr::sub(a, self.expression(depth - 1)),
            2 | 3 => Expr::add(a, self.expression(depth - 1)),
            4 => Expr::mul(a, self.expression(depth - 1)),
            _ => Expr::pow(a, Nat::from(&self.small(4))),
        }
    }
}

fn mon(m: &Mon) -> String {
    let powers = m.powers().into_iter().map(|(x, k)| format!("{x}^{k}."));
    powers.chain(["1".into()]).collect()
}

fn poly(p: &Poly) -> String {
    let terms = p.terms().iter().map(|(k, m)| format!("{k}*{} + ", mon(m)));
    terms.chain([p.constant().to_string()]).collect()
}

fn order(o: Ordering) -> &'static str {
    match o {
        Ordering::Less => "<",
        Ordering::Equal => "=",
        Ordering::Greater => ">",
    }
}

fn spol(s: Option<Spol>) -> String {
    let term = |(k, m): &Term| format!("{k}*{}", mon(m));
    s.map_or_else(
        || "0 by 0*1, 0*1".into(),
        |s| format!("{} by {}, {}", poly(&s.p), term(&s.by1), term(&s.by2)),
    )
}

/// What two monomials and two polynomials, an expression and some numbers go through.
struct Given {
    m: Mon,
    n: Mon,
    p: Poly,
    q: Poly,
    e: Expr,
    x: Natural,
    y: Natural,
    fuel: u32,
    c: Natural,
    k: Integer,
}

fn answers(g: &Given) -> Vec<(&'static str, String)> {
    let Given { m, n, p, q, .. } = g;
    let Given { e, x, y, k, .. } = g;
    let (none, some) = (Modulo(None), Modulo(Some(&g.c)));
    let steps = g.fuel as usize;
    let (fuel, times) = (Cut::from(steps), Cut::from(steps % 4));
    let (few, huge) = (Natural::from(g.fuel), slean_base::ring::HUGE_FUEL.into());
    let power = Mon::new(vec![(x.clone(), few.clone())]);
    let low = p.max_degree_of(x) < Natural::from(40u32);
    let if_low = |f: &dyn Fn() -> String| if low { f() } else { String::new() };
    let (inverses, atoms) = ([(x.clone(), few.clone())], [(y.clone(), x.clone())]);
    let onto = |commutative| poly(&q.mul_onto(p, commutative, none, p.clone()));
    let pow = |commutative, modulo| poly(&p.pow(times, commutative, modulo));
    let times_q = |commutative| {
        let zero = Poly::num(Integer::ZERO);
        poly(&p.mul_onto(q, commutative, some, zero))
    };
    vec![
        ("m", mon(m)),
        ("n", mon(n)),
        ("p", poly(p)),
        ("q", poly(q)),
        ("mul", mon(&m.mul(n))),
        ("mul.go", mon(&m.mul_fuel(n, fuel))),
        ("mulPow", mon(&power.mul_fuel(m, huge))),
        ("mul_nc", mon(&m.mul_nc(n))),
        ("degree", m.degree().to_string()),
        ("revlex", order(m.revlex(n)).into()),
        ("grevlex", order(m.grevlex(n)).into()),
        ("sharesVar", m.shares_var(n).to_string()),
        ("lcm", mon(&m.lcm(n))),
        ("divides", m.divides(n).to_string()),
        ("div", mon(&m.div(n))),
        ("div of a product", mon(&m.mul(n).div(n))),
        ("size", m.size().to_string()),
        ("degreeOf", m.degree_of(x).to_string()),
        ("cancelVar of a monomial", mon(&m.cancel_var(x))),
        ("ofMon", poly(&Poly::of_mon(m.clone()))),
        ("isSorted", p.is_sorted().to_string()),
        ("addConst", poly(&p.add_const(k, none))),
        ("addConstC", poly(&p.add_const(k, some))),
        ("insert", poly(&p.insert(k, m, none))),
        ("insertC", poly(&p.insert(k, m, some))),
        ("mulConst", poly(&p.mul_const(k, none))),
        ("mulConstC", poly(&p.mul_const(k, some))),
        ("mulMon", poly(&p.mul_mon(k, m, none))),
        ("mulMonC", poly(&p.mul_mon(k, m, some))),
        ("mulMon_nc", poly(&p.mul_mon_nc(k, m, none))),
        ("mulMonC_nc", poly(&p.mul_mon_nc(k, m, some))),
        ("combine", poly(&p.combine(q, none, BOTH_HELD))),
        ("combineC", poly(&p.combine(q, some, BOTH_HELD))),
        (
            "combine.go",
            poly(&p.combine_fuel(q, none, fuel, BOTH_HELD).0),
        ),
        ("mul.go of polynomials", onto(true)),
        ("mulC", times_q(true)),
        ("mul_nc.go", onto(false)),
        ("mulC_nc", times_q(false)),
        ("pow", pow(true, none)),
        ("powC", pow(true, some)),
        ("pow_nc", pow(false, none)),
        ("powC_nc", pow(false, some)),
        ("toPoly", poly(&poly_of(e, true, none))),
        ("toPolyC", poly(&poly_of(e, true, some))),
        ("toPoly_nc", poly(&poly_of(e, false, none))),
        ("toPolyC_nc", poly(&poly_of(e, false, some))),
        ("toPolyS_nc", poly(&poly_of_semiring_nc(e))),
        ("cancelVar", if_low(&|| poly(&cancel_var(k, x, p)))),
        ("gcdCoeffs", p.gcd_coeffs().to_string()),
        ("divConst", poly(&p.div_const(k))),
        ("maxDegreeOf", p.max_degree_of(x).to_string()),
        ("normEq0", poly(&p.norm_eq0(&g.c))),
        ("spol", spol(p.spol(q, none, huge))),
        ("spol with a characteristic", spol(p.spol(q, some, huge))),
        ("degree of a polynomial", p.degree().to_string()),
        ("length", p.length().to_string()),
        ("p.divides m", p.divides(m).to_string()),
        ("lc", p.leading_coefficient().to_string()),
        ("lm", p.leading_monomial().map_or("1".into(), mon)),
        ("isZero", p.is_zero().to_string()),
        ("getConst", p.constant().to_string()),
        ("checkCoeffs", p.check_coeffs().to_string()),
        ("checkNoUnitMon", p.check_no_unit_mon().to_string()),
        (
            "cancelInvs",
            poly(&cancel_invs(p, &[(x.clone(), y.clone()), (y.clone(), few)])),
        ),
        (
            "toPolyQ",
            if_low(&|| {
                let (p, den) = to_poly_q(p, &inverses, &atoms);
                format!("{} / {den}", poly(&p))
            }),
        ),
        ("==", (p == q || m == n).to_string()),
    ]
}

/// spec 027 FR82: 66 operations on 1,000 pairs of monomials and of polynomials, in order or not, with a variable twice, an exponent or a coefficient
/// that's 0, and with numbers past a word; and a chain made of a block, and a block of a chain, is the same again.
#[test]
fn operations_of_a_ring_as_in_stock_lean() {
    let (mut dice, mut out) = (Dice(Random::new(20_261_228)), String::new());
    for i in 0..1000 {
        let (p, q) = (dice.polynomial(), dice.polynomial());
        let (m, n) = (dice.monomial(), dice.monomial());
        let e = dice.expression(3);
        let q = match dice.below(4) {
            0 => {
                let less = p.mul_const(&Integer::from(-1), Modulo(None));
                less.combine(&q, Modulo(None), BOTH_HELD)
            }
            _ => q,
        };
        let n = if dice.below(4) == 0 { m.mul(&n) } else { n };
        let (x, y, fuel) = (dice.variable(), dice.variable(), dice.below(9));
        let small = [1u32, 2, 3, 4, 6, 12].map(Natural::from);
        let large = [two(32), &two(64) + &Natural::from(13u32)];
        let all = [small.as_slice(), &large].concat();
        let c = dice.0.pick(&all).clone();
        let k = dice.coefficient();
        assert_eq!(terms_of(&lean_poly(&p)), p);
        let (of_m, back) = (Poly::of_mon(m.clone()), lean_poly(&p));
        assert_eq!(terms_of(&lean_poly(&of_m)), of_m);
        assert_eq!(lean_poly(&terms_of(&back)), back);
        let given = Given {
            m,
            n,
            p,
            q,
            e,
            x,
            y,
            fuel,
            c,
            k,
        };
        for (what, a) in answers(&given) {
            writeln!(out, "{i} {what}: {a}").expect("a string takes it");
        }
    }
    slean_test_env::as_in_stock("ports/slean-init/tests/stock/ring_operations.lean", &out);
}
