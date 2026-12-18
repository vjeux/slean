//! Port of Lean v4.36.0's `src/Init/Grind/Ring/CommSolver.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the commutative ring solver's monomials and polynomials in normal form
//! (graded reverse lexicographic order), and the conversion of ring expressions into them. The
//! certificate checkers and the `_k` variants are noncomputable (the kernel evaluates them); the
//! `C` variants reduce coefficients modulo the characteristic `c`.

use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr, ExprApi as _, ExprView, Mon, MonApi as _, MonView, Poly, PolyApi as _, PolyView, Power,
    PowerApi as _,
};
use std::cmp::Ordering;

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

fn is_zero(k: &Int) -> bool {
    *k == int(0)
}

/// `Ordering` as Lean's C ABI passes it (`lt`, `eq`, `gt`).
fn ord_u8(o: Ordering) -> u8 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `a.then b`: `b` when `a` is `.eq`.
fn then(a: Ordering, b: impl FnOnce() -> Ordering) -> Ordering {
    match a {
        Ordering::Equal => b(),
        o => o,
    }
}

/// `k % c` (`Int.emod` by the characteristic).
fn emod_c(k: &Int, c: &Nat) -> Int {
    k.emod(&c.to_int())
}

/// `n ^ k` on `Int` (`Int.pow`, by repeated squaring: the same value).
fn int_pow(n: &Int, k: &Nat) -> Int {
    let mut k = k.clone();
    let (mut base, mut acc) = (n.clone(), int(1));
    let two = Nat::small(2);
    while !k.is_zero() {
        if k.modulo(&two) == Nat::small(1) {
            acc = acc.mul(&base);
        }
        k = k.div(&two);
        if !k.is_zero() {
            base = base.mul(&base);
        }
    }
    acc
}

fn power(x: Nat, k: Nat) -> Power {
    Power::mk(x, k)
}

fn is_unit(m: &Mon) -> bool {
    matches!(m.view(), MonView::Unit)
}

// ---------------------------------------------------------------------------------------------
// Monomials

/// `Power.varLt p₁ p₂`: `p₁.x < p₂.x`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Power.varLt", boxed)]
pub fn power_var_lt(p1: &Power, p2: &Power) -> bool {
    p1.x() < p2.x()
}

/// `Mon.ofVar x`: `x ^ 1`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.ofVar")]
pub fn mon_of_var(x: Nat) -> Mon {
    Mon::mult(power(x, Nat::small(1)), Mon::unit())
}

/// `Mon.concat m₁ m₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.concat", boxed)]
pub fn mon_concat(m1: Mon, m2: &Mon) -> Mon {
    let mut pws = Vec::new();
    let mut cur = m1;
    while let MonView::Mult { p, m } = cur.view() {
        pws.push(p.clone());
        let next = m.clone();
        cur = next;
    }
    pws.into_iter()
        .rev()
        .fold(m2.clone(), |acc, p| Mon::mult(p, acc))
}

/// `Mon.mulPow pw m`: `pw` multiplied into the sorted monomial `m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.mulPow")]
pub fn mon_mul_pow(pw: Power, m: Mon) -> Mon {
    match m.view() {
        MonView::Unit => Mon::mult(pw, Mon::unit()),
        MonView::Mult { p: pw2, m: rest } => {
            let (pw2, rest) = (pw2.clone(), rest.clone());
            if power_var_lt(&pw, &pw2) {
                Mon::mult(pw, Mon::mult(pw2, rest))
            } else if power_var_lt(&pw2, &pw) {
                Mon::mult(pw2, mon_mul_pow(pw, rest))
            } else {
                let k = pw.k().add(pw2.k());
                Mon::mult(power(pw.x().clone(), k), rest)
            }
        }
    }
}

/// `Mon.mulPow_nc pw m`: `pw` multiplied on the left of the non-commutative monomial `m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.mulPow_nc")]
pub fn mon_mul_pow_nc(pw: Power, m: Mon) -> Mon {
    match m.view() {
        MonView::Unit => Mon::mult(pw, Mon::unit()),
        MonView::Mult { p: pw2, m: rest } => {
            let (pw2, rest) = (pw2.clone(), rest.clone());
            if pw.x() == pw2.x() {
                let k = pw.k().add(pw2.k());
                Mon::mult(power(pw.x().clone(), k), rest)
            } else {
                Mon::mult(pw, Mon::mult(pw2, rest))
            }
        }
    }
}

/// `Mon.length m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.length", boxed)]
pub fn mon_length(m: &Mon) -> Nat {
    let mut n = 0u64;
    let mut cur = m.clone();
    while let MonView::Mult { m: rest, .. } = cur.view() {
        n += 1;
        let next = rest.clone();
        cur = next;
    }
    Nat::from_u64(n)
}

/// `Mon.mul.go fuel m₁ m₂`: the merge of two sorted monomials.
fn mon_mul_go(fuel: u64, m1: Mon, m2: Mon) -> Mon {
    if fuel == 0 {
        return mon_concat(m1, &m2);
    }
    let fuel = fuel - 1;
    match (m1.view(), m2.view()) {
        (_, MonView::Unit) => m1,
        (MonView::Unit, _) => m2,
        (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) => {
            let (pw1, r1, pw2, r2) = (pw1.clone(), r1.clone(), pw2.clone(), r2.clone());
            if power_var_lt(&pw1, &pw2) {
                Mon::mult(pw1, mon_mul_go(fuel, r1, Mon::mult(pw2, r2)))
            } else if power_var_lt(&pw2, &pw1) {
                Mon::mult(pw2, mon_mul_go(fuel, Mon::mult(pw1, r1), r2))
            } else {
                let k = pw1.k().add(pw2.k());
                Mon::mult(power(pw1.x().clone(), k), mon_mul_go(fuel, r1, r2))
            }
        }
    }
}

/// `Mon.mul.go fuel m₁ m₂`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.mul.go", boxed)]
pub fn mon_mul_go_entry(fuel: &Nat, m1: Mon, m2: Mon) -> Mon {
    mon_mul_go(fuel.to_u64().unwrap_or(u64::MAX), m1, m2)
}

/// `Mon.mul m₁ m₂`: `go (m₁.length + m₂.length + 1) m₁ m₂`. Each step of `go` shortens one of the
/// two monomials, so that fuel never runs out: unbounded fuel computes the same product without
/// the two length walks.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.mul")]
pub fn mon_mul(m1: Mon, m2: Mon) -> Mon {
    mon_mul_go(u64::MAX, m1, m2)
}

/// `Mon.mul_nc m₁ m₂`: the non-commutative product (the last power of `m₁` merged with the first
/// of `m₂`).
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.mul_nc")]
pub fn mon_mul_nc(m1: Mon, m2: Mon) -> Mon {
    match m1.view() {
        MonView::Unit => m2,
        MonView::Mult { p, m } if is_unit(m) => mon_mul_pow_nc(p.clone(), m2),
        MonView::Mult { p, m } => {
            let (p, m) = (p.clone(), m.clone());
            Mon::mult(p, mon_mul_nc(m, m2))
        }
    }
}

/// `Mon.degree m`: the sum of the exponents.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.degree", boxed)]
pub fn degree(m: &Mon) -> Nat {
    let mut d = Nat::small(0);
    let mut cur = m.clone();
    while let MonView::Mult { p, m: rest } = cur.view() {
        d = p.k().add(&d);
        let next = rest.clone();
        cur = next;
    }
    d
}

/// `Var.revlex x y`: the reverse of the order on variables.
fn var_revlex_ord(x: &Nat, y: &Nat) -> Ordering {
    y.cmp(x)
}

/// `Var.revlex x y`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Var.revlex", boxed, ret_repr = u8)]
pub fn var_revlex(x: &Nat, y: &Nat) -> u8 {
    ord_u8(var_revlex_ord(x, y))
}

/// `powerRevlex k₁ k₂`: the reverse of the order on exponents.
fn power_revlex_ord(k1: &Nat, k2: &Nat) -> Ordering {
    k2.cmp(k1)
}

/// `powerRevlex k₁ k₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.powerRevlex", boxed, ret_repr = u8)]
pub fn power_revlex(k1: &Nat, k2: &Nat) -> u8 {
    ord_u8(power_revlex_ord(k1, k2))
}

/// `Power.revlex p₁ p₂`: by variable, then by exponent, both reversed.
#[lean_obj::lean_export("Lean.Grind.CommRing.Power.revlex", boxed, ret_repr = u8)]
pub fn power_revlex_p(p1: &Power, p2: &Power) -> u8 {
    ord_u8(then(var_revlex_ord(p1.x(), p2.x()), || {
        power_revlex_ord(p1.k(), p2.k())
    }))
}

/// `Mon.revlexWF m₁ m₂` (and `Mon.revlexFuel`, which computes the same order with fuel).
fn mon_revlex_ord(m1: &Mon, m2: &Mon) -> Ordering {
    match (m1.view(), m2.view()) {
        (MonView::Unit, MonView::Unit) => Ordering::Equal,
        (MonView::Unit, MonView::Mult { .. }) => Ordering::Greater,
        (MonView::Mult { .. }, MonView::Unit) => Ordering::Less,
        (MonView::Mult { p: pw1, m: r1 }, MonView::Mult { p: pw2, m: r2 }) => {
            if pw1.x() == pw2.x() {
                then(mon_revlex_ord(r1, r2), || {
                    power_revlex_ord(pw1.k(), pw2.k())
                })
            } else if pw1.x() < pw2.x() {
                then(mon_revlex_ord(r1, m2), || Ordering::Less)
            } else {
                then(mon_revlex_ord(m1, r2), || Ordering::Greater)
            }
        }
    }
}

/// `Mon.revlexWF m₁ m₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.revlexWF", boxed, ret_repr = u8)]
pub fn mon_revlex_wf(m1: &Mon, m2: &Mon) -> u8 {
    ord_u8(mon_revlex_ord(m1, m2))
}

/// `Mon.revlexFuel fuel m₁ m₂`: `revlexWF` once the fuel runs out, the same order before.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.revlexFuel", boxed, ret_repr = u8)]
pub fn mon_revlex_fuel(_fuel: &Nat, m1: &Mon, m2: &Mon) -> u8 {
    ord_u8(mon_revlex_ord(m1, m2))
}

/// `Mon.revlex m₁ m₂`: `revlexFuel (m₁.length + m₂.length + 1) m₁ m₂`, fuel that never runs out.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.revlex", boxed, ret_repr = u8)]
pub fn mon_revlex(m1: &Mon, m2: &Mon) -> u8 {
    ord_u8(mon_revlex_ord(m1, m2))
}

/// `Mon.grevlex m₁ m₂`: by degree, then reverse lexicographically.
fn mon_grevlex_ord(m1: &Mon, m2: &Mon) -> Ordering {
    then(degree(m1).cmp(&degree(m2)), || mon_revlex_ord(m1, m2))
}

/// `Mon.grevlex m₁ m₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.grevlex", boxed, ret_repr = u8)]
pub fn grevlex(m1: &Mon, m2: &Mon) -> u8 {
    ord_u8(mon_grevlex_ord(m1, m2))
}

/// `Mon.degreeOf m x`: the exponent of `x` in `m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.degreeOf", boxed)]
pub fn degree_of(m: &Mon, x: &Nat) -> Nat {
    let mut cur = m.clone();
    while let MonView::Mult { p, m: rest } = cur.view() {
        if p.x() == x {
            return p.k().clone();
        }
        let next = rest.clone();
        cur = next;
    }
    Nat::small(0)
}

/// `Mon.cancelVar m x`: `m` without its power of `x`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.cancelVar", boxed)]
pub fn mon_cancel_var(m: Mon, x: &Nat) -> Mon {
    match m.view() {
        MonView::Unit => Mon::unit(),
        MonView::Mult { p, m: rest } => {
            let (p, rest) = (p.clone(), rest.clone());
            if p.x() == x {
                rest
            } else {
                Mon::mult(p, mon_cancel_var(rest, x))
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Polynomials

/// The terms of `p` and its constant.
fn terms(p: &Poly) -> (Vec<(Int, Mon)>, Int) {
    let mut ts = Vec::new();
    let mut cur = p.clone();
    loop {
        match cur.view() {
            PolyView::Num { k } => return (ts, k.clone()),
            PolyView::Add { k, v, p } => {
                ts.push((k.clone(), v.clone()));
                let next = p.clone();
                cur = next;
            }
        }
    }
}

/// `p`'s terms in front of `tail`.
fn prepend(ts: Vec<(Int, Mon)>, tail: Poly) -> Poly {
    ts.into_iter()
        .rev()
        .fold(tail, |acc, (k, m)| Poly::add(k, m, acc))
}

/// `Poly.ofMon m`: `1 * m + 0`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.ofMon")]
pub fn of_mon(m: Mon) -> Poly {
    Poly::add(int(1), m, Poly::num(int(0)))
}

/// `Poly.ofVar x`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.ofVar")]
pub fn poly_of_var(x: Nat) -> Poly {
    of_mon(mon_of_var(x))
}

/// `Poly.isSorted p`: each monomial greater than the next.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.isSorted", boxed)]
pub fn is_sorted(p: &Poly) -> bool {
    let (ts, _) = terms(p);
    ts.windows(2)
        .all(|w| mon_grevlex_ord(&w[0].1, &w[1].1) == Ordering::Greater)
}

/// `Poly.addConst.go k p`: `k` added to the constant.
fn add_const_go(k: &Int, p: Poly) -> Poly {
    let (ts, c) = terms(&p);
    prepend(ts, Poly::num(c.add(k)))
}

/// `Poly.addConst.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.addConst.go", boxed)]
pub fn poly_add_const_go(k: &Int, p: Poly) -> Poly {
    add_const_go(k, p)
}

/// `Poly.addConst p k`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.addConst", boxed)]
pub fn add_const(p: Poly, k: &Int) -> Poly {
    if is_zero(k) { p } else { add_const_go(k, p) }
}

/// `Poly.insert.go k m p`: `k * m` inserted in order into the sorted `p`.
fn insert_go(k: &Int, m: &Mon, p: Poly) -> Poly {
    match p.view() {
        PolyView::Num { .. } => Poly::add(k.clone(), m.clone(), p),
        PolyView::Add {
            k: k2,
            v: m2,
            p: rest,
        } => match mon_grevlex_ord(m, m2) {
            Ordering::Equal => {
                let s = k.add(k2);
                if is_zero(&s) {
                    rest.clone()
                } else {
                    Poly::add(s, m.clone(), rest.clone())
                }
            }
            Ordering::Greater => Poly::add(k.clone(), m.clone(), p.clone()),
            Ordering::Less => {
                let (k2, m2, rest) = (k2.clone(), m2.clone(), rest.clone());
                Poly::add(k2, m2, insert_go(k, m, rest))
            }
        },
    }
}

/// `Poly.insert.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.insert.go")]
pub fn poly_insert_go(k: Int, m: Mon, p: Poly) -> Poly {
    insert_go(&k, &m, p)
}

/// `Poly.insert k m p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.insert")]
pub fn poly_insert(k: Int, m: Mon, p: Poly) -> Poly {
    if is_zero(&k) {
        p
    } else if is_unit(&m) {
        add_const(p, &k)
    } else {
        insert_go(&k, &m, p)
    }
}

/// `Poly.concat p₁ p₂`: `p₁`'s terms in front of `p₂`, `p₁`'s constant added to `p₂`'s.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.concat")]
pub fn poly_concat(p1: Poly, p2: Poly) -> Poly {
    let (ts, c) = terms(&p1);
    prepend(ts, add_const(p2, &c))
}

/// `Poly.mulConst.go k p`.
fn mul_const_go(k: &Int, p: &Poly) -> Poly {
    let (ts, c) = terms(p);
    prepend(
        ts.into_iter().map(|(k2, m)| (k.mul(&k2), m)).collect(),
        Poly::num(k.mul(&c)),
    )
}

/// `Poly.mulConst.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConst.go", boxed)]
pub fn poly_mul_const_go(k: &Int, p: Poly) -> Poly {
    mul_const_go(k, &p)
}

/// `Poly.mulConst k p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConst", boxed)]
pub fn mul_const(k: &Int, p: Poly) -> Poly {
    if is_zero(k) {
        Poly::num(int(0))
    } else if *k == int(1) {
        p
    } else {
        mul_const_go(k, &p)
    }
}

/// `Poly.mulMon.go k m p`.
fn mul_mon_go(k: &Int, m: &Mon, p: &Poly) -> Poly {
    let (ts, c) = terms(p);
    let tail = if is_zero(&c) {
        Poly::num(int(0))
    } else {
        Poly::add(k.mul(&c), m.clone(), Poly::num(int(0)))
    };
    prepend(
        ts.into_iter()
            .map(|(k2, m2)| (k.mul(&k2), mon_mul(m.clone(), m2)))
            .collect(),
        tail,
    )
}

/// `Poly.mulMon.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMon.go", boxed)]
pub fn poly_mul_mon_go(k: &Int, m: Mon, p: Poly) -> Poly {
    mul_mon_go(k, &m, &p)
}

/// `Poly.mulMon k m p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMon", boxed)]
pub fn mul_mon(k: &Int, m: Mon, p: Poly) -> Poly {
    if is_zero(k) {
        Poly::num(int(0))
    } else if is_unit(&m) {
        mul_const(k, p)
    } else {
        mul_mon_go(k, &m, &p)
    }
}

/// `Poly.mulMon_nc.go k m p acc`.
fn mul_mon_nc_go(k: &Int, m: &Mon, p: &Poly, acc: Poly) -> Poly {
    let (ts, c) = terms(p);
    let mut acc = acc;
    for (k2, m2) in ts {
        acc = poly_insert(k.mul(&k2), mon_mul_nc(m.clone(), m2), acc);
    }
    poly_insert(k.mul(&c), m.clone(), acc)
}

/// `Poly.mulMon_nc.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMon_nc.go", boxed)]
pub fn poly_mul_mon_nc_go(k: &Int, m: Mon, p: Poly, acc: Poly) -> Poly {
    mul_mon_nc_go(k, &m, &p, acc)
}

/// `Poly.mulMon_nc k m p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMon_nc", boxed)]
pub fn mul_mon_nc(k: &Int, m: Mon, p: Poly) -> Poly {
    if is_zero(k) {
        Poly::num(int(0))
    } else if is_unit(&m) {
        mul_const(k, p)
    } else {
        mul_mon_nc_go(k, &m, &p, Poly::num(int(0)))
    }
}

/// `Poly.combine.go fuel p₁ p₂`: the sum of two sorted polynomials.
fn combine_go(fuel: u64, p1: Poly, p2: Poly) -> Poly {
    let mut out: Vec<(Int, Mon)> = Vec::new();
    let (mut fuel, mut p1, mut p2) = (fuel, p1, p2);
    let tail = loop {
        if fuel == 0 {
            break poly_concat(p1, p2);
        }
        fuel -= 1;
        match (p1.view(), p2.view()) {
            (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => break Poly::num(k1.add(k2)),
            (PolyView::Num { k: k1 }, PolyView::Add { .. }) => {
                let k1 = k1.clone();
                break add_const(p2, &k1);
            }
            (PolyView::Add { .. }, PolyView::Num { k: k2 }) => {
                let k2 = k2.clone();
                break add_const(p1, &k2);
            }
            (
                PolyView::Add {
                    k: k1,
                    v: m1,
                    p: r1,
                },
                PolyView::Add {
                    k: k2,
                    v: m2,
                    p: r2,
                },
            ) => match mon_grevlex_ord(m1, m2) {
                Ordering::Equal => {
                    let s = k1.add(k2);
                    if !is_zero(&s) {
                        out.push((s, m1.clone()));
                    }
                    let (r1, r2) = (r1.clone(), r2.clone());
                    p1 = r1;
                    p2 = r2;
                }
                Ordering::Greater => {
                    out.push((k1.clone(), m1.clone()));
                    let r1 = r1.clone();
                    p1 = r1;
                }
                Ordering::Less => {
                    out.push((k2.clone(), m2.clone()));
                    let r2 = r2.clone();
                    p2 = r2;
                }
            },
        }
    };
    prepend(out, tail)
}

/// `Poly.combine.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.combine.go")]
pub fn poly_combine_go(fuel: Nat, p1: Poly, p2: Poly) -> Poly {
    combine_go(fuel.to_u64().unwrap_or(u64::MAX), p1, p2)
}

/// `Poly.combine p₁ p₂`: `go (p₁.length + p₂.length + 1) p₁ p₂`. Each step of `go` shortens one
/// of the two polynomials, so that fuel never runs out: unbounded fuel computes the same sum
/// without the two length walks.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.combine")]
pub fn combine(p1: Poly, p2: Poly) -> Poly {
    combine_go(u64::MAX, p1, p2)
}

/// `Poly.mul.go p₂ p₁ acc`.
fn mul_go(p2: &Poly, p1: &Poly, acc: Poly) -> Poly {
    let (ts, c) = terms(p1);
    let mut acc = acc;
    for (k, m) in ts {
        acc = combine(acc, mul_mon(&k, m, p2.clone()));
    }
    combine(acc, mul_const(&c, p2.clone()))
}

/// `Poly.mul.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mul.go")]
pub fn poly_mul_go(p2: Poly, p1: Poly, acc: Poly) -> Poly {
    mul_go(&p2, &p1, acc)
}

/// `Poly.mul p₁ p₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mul")]
pub fn poly_mul(p1: Poly, p2: Poly) -> Poly {
    mul_go(&p2, &p1, Poly::num(int(0)))
}

/// `Poly.mul_nc.go p₂ p₁ acc`.
fn mul_nc_go(p2: &Poly, p1: &Poly, acc: Poly) -> Poly {
    let (ts, c) = terms(p1);
    let mut acc = acc;
    for (k, m) in ts {
        acc = combine(acc, mul_mon_nc(&k, m, p2.clone()));
    }
    combine(acc, mul_const(&c, p2.clone()))
}

/// `Poly.mul_nc.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mul_nc.go")]
pub fn poly_mul_nc_go(p2: Poly, p1: Poly, acc: Poly) -> Poly {
    mul_nc_go(&p2, &p1, acc)
}

/// `Poly.mul_nc p₁ p₂`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mul_nc")]
pub fn poly_mul_nc(p1: Poly, p2: Poly) -> Poly {
    mul_nc_go(&p2, &p1, Poly::num(int(0)))
}

/// `Poly.pow p k`: `p * (p * (… * p))`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.pow", boxed)]
pub fn poly_pow(p: Poly, k: &Nat) -> Poly {
    let Some(k) = k.to_u64() else {
        panic!("Poly.pow: an exponent that fits no memory");
    };
    match k {
        0 => Poly::num(int(1)),
        1 => p,
        k => {
            let mut acc = p.clone();
            for _ in 1..k {
                acc = poly_mul(p.clone(), acc);
            }
            acc
        }
    }
}

/// `Poly.pow_nc p k`: `((p * p) * …) * p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.pow_nc", boxed)]
pub fn poly_pow_nc(p: Poly, k: &Nat) -> Poly {
    let Some(k) = k.to_u64() else {
        panic!("Poly.pow_nc: an exponent that fits no memory");
    };
    match k {
        0 => Poly::num(int(1)),
        1 => p,
        k => {
            let mut acc = p.clone();
            for _ in 1..k {
                acc = poly_mul_nc(acc, p.clone());
            }
            acc
        }
    }
}

/// `Expr.toPoly e`.
/// `Poly.length p` (v4.37): the number of monomials.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.length", boxed)]
pub fn poly_length(p: &Poly) -> Nat {
    let mut n: u64 = 0;
    let mut p = p;
    while let PolyView::Add { p: rest, .. } = p.view() {
        n += 1;
        p = rest;
    }
    Nat::from_u64(n)
}

/// `Power.toExpr pw` (v4.37): `x` or `x ^ k`.
pub fn power_to_expr(pw: &Power) -> Expr {
    let var = Expr::var(pw.x().clone());
    if *pw.k() == Nat::small(1) {
        var
    } else {
        Expr::pow(var, pw.k().clone())
    }
}

/// `Mon.toExpr m` (v4.37): the product of the powers, left-nested, or `1`.
pub fn mon_to_expr(m: &Mon) -> Expr {
    match m.view() {
        MonView::Mult { p: pw, m } => mon_to_expr_go(m.clone(), power_to_expr(pw)),
        _ => Expr::num(int(1)),
    }
}

/// `Mon.toExpr.go m acc`: `acc` times the powers of `m`, left-nested.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.toExpr.go")]
pub fn mon_to_expr_go(m: Mon, acc: Expr) -> Expr {
    let mut acc = acc;
    let mut m = m;
    loop {
        let next = match m.view() {
            MonView::Mult { p: pw, m: rest } => {
                acc = Expr::mul(acc, power_to_expr(pw));
                rest.clone()
            }
            _ => return acc,
        };
        m = next;
    }
}

/// `Poly.toExpr p` (v4.37): the sum of the terms, left-nested, the constant last unless it is `0`.
pub fn poly_to_expr(p: &Poly) -> Expr {
    match p.view() {
        PolyView::Add { k, v: m, p: rest } => poly_to_expr_go(rest.clone(), term_to_expr(k, m)),
        PolyView::Num { k } => Expr::num(k.clone()),
        _ => unreachable!("Poly has two constructors"),
    }
}

/// `Poly.toExpr.goTerm k m`: `m` or `k * m`.
fn term_to_expr(k: &Int, m: &Mon) -> Expr {
    if *k == int(1) {
        mon_to_expr(m)
    } else {
        Expr::mul(Expr::num(k.clone()), mon_to_expr(m))
    }
}

/// The export of `Poly.toExpr.goTerm k m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toExpr.goTerm")]
pub fn poly_to_expr_go_term(k: Int, m: Mon) -> Expr {
    term_to_expr(&k, &m)
}

/// `Poly.toExpr.go p acc`: `acc` plus the terms of `p`, left-nested, the constant last unless it
/// is `0`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toExpr.go")]
pub fn poly_to_expr_go(p: Poly, acc: Expr) -> Expr {
    let mut acc = acc;
    let mut p = p;
    loop {
        let next = match p.view() {
            PolyView::Num { k } => {
                return if is_zero(k) {
                    acc
                } else {
                    Expr::add(acc, Expr::num(k.clone()))
                };
            }
            PolyView::Add { k, v: m, p: rest } => {
                acc = Expr::add(acc, term_to_expr(k, m));
                rest.clone()
            }
            _ => unreachable!("Poly has two constructors"),
        };
        p = next;
    }
}

/// The export of `Power.toExpr pw`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Power.toExpr")]
pub fn entry_power_to_expr(pw: Power) -> Expr {
    power_to_expr(&pw)
}

/// The export of `Mon.toExpr m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.toExpr")]
pub fn entry_mon_to_expr(m: Mon) -> Expr {
    mon_to_expr(&m)
}

/// The export of `Poly.toExpr p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.toExpr")]
pub fn entry_poly_to_expr(p: Poly) -> Expr {
    poly_to_expr(&p)
}

#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPoly")]
pub fn to_poly(e: Expr) -> Poly {
    to_poly_ref(&e)
}

fn to_poly_ref(e: &Expr) -> Poly {
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => Poly::num(k.clone()),
        ExprView::NatCast { k } => Poly::num(k.to_int()),
        ExprView::Var { i } => poly_of_var(i.clone()),
        ExprView::Add { a, b } => combine(to_poly_ref(a), to_poly_ref(b)),
        ExprView::Mul { a, b } => poly_mul(to_poly_ref(a), to_poly_ref(b)),
        ExprView::Neg { a } => mul_const(&int(-1), to_poly_ref(a)),
        ExprView::Sub { a, b } => combine(to_poly_ref(a), mul_const(&int(-1), to_poly_ref(b))),
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Poly::num(int(1));
            }
            match a.view() {
                ExprView::Num { k: n } | ExprView::IntCast { k: n } => Poly::num(int_pow(n, k)),
                ExprView::NatCast { k: n } => Poly::num(int_pow(&n.to_int(), k)),
                ExprView::Var { i } => of_mon(Mon::mult(power(i.clone(), k.clone()), Mon::unit())),
                _ => poly_pow(to_poly_ref(a), k),
            }
        }
    }
}

/// `Expr.toPoly_nc e`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPoly_nc")]
pub fn to_poly_nc(e: Expr) -> Poly {
    to_poly_nc_ref(&e)
}

fn to_poly_nc_ref(e: &Expr) -> Poly {
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => Poly::num(k.clone()),
        ExprView::NatCast { k } => Poly::num(k.to_int()),
        ExprView::Var { i } => poly_of_var(i.clone()),
        ExprView::Add { a, b } => combine(to_poly_nc_ref(a), to_poly_nc_ref(b)),
        ExprView::Mul { a, b } => poly_mul_nc(to_poly_nc_ref(a), to_poly_nc_ref(b)),
        ExprView::Neg { a } => mul_const(&int(-1), to_poly_nc_ref(a)),
        ExprView::Sub { a, b } => {
            combine(to_poly_nc_ref(a), mul_const(&int(-1), to_poly_nc_ref(b)))
        }
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Poly::num(int(1));
            }
            match a.view() {
                ExprView::Num { k: n } | ExprView::IntCast { k: n } => Poly::num(int_pow(n, k)),
                ExprView::NatCast { k: n } => Poly::num(int_pow(&n.to_int(), k)),
                ExprView::Var { i } => of_mon(Mon::mult(power(i.clone(), k.clone()), Mon::unit())),
                _ => poly_pow_nc(to_poly_nc_ref(a), k),
            }
        }
    }
}

/// `Poly.cancelVar' c x p acc`: each term divisible by `c ^ n` (`n` its degree in `x`, `n > 0`)
/// divided by it with `x` removed, the terms inserted into `acc`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.cancelVar'", boxed)]
pub fn cancel_var_prime(c: &Int, x: &Nat, p: Poly, acc: Poly) -> Poly {
    let (ts, k0) = terms(&p);
    let mut acc = acc;
    for (k, m) in ts {
        let n = degree_of(&m, x);
        let cn = int_pow(c, &n);
        if !n.is_zero() && is_zero(&k.emod(&cn)) {
            acc = poly_insert(k.ediv(&cn), mon_cancel_var(m, x), acc);
        } else {
            acc = poly_insert(k, m, acc);
        }
    }
    add_const(acc, &k0)
}

/// `Poly.cancelVar c x p`: `cancelVar' c x p (.num 0)`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.cancelVar", boxed)]
pub fn poly_cancel_var(c: &Int, x: &Nat, p: Poly) -> Poly {
    cancel_var_prime(c, x, p, Poly::num(int(0)))
}

/// `Poly.gcdCoeffs.go p acc`: the gcd of `acc` and the coefficients of `p`, stopping at `1`.
fn gcd_coeffs_go(p: &Poly, acc: Nat) -> Nat {
    let mut acc = acc;
    let mut cur = p.clone();
    loop {
        if acc == Nat::small(1) {
            return acc;
        }
        match cur.view() {
            PolyView::Num { k } => return acc.gcd(&k.nat_abs()),
            PolyView::Add { k, p, .. } => {
                acc = acc.gcd(&k.nat_abs());
                let next = p.clone();
                cur = next;
            }
        }
    }
}

/// `Poly.gcdCoeffs.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.gcdCoeffs.go", boxed)]
pub fn poly_gcd_coeffs_go(p: &Poly, acc: Nat) -> Nat {
    gcd_coeffs_go(p, acc)
}

/// `Poly.gcdCoeffs p`: the gcd of the coefficients, the constant included.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.gcdCoeffs", boxed)]
pub fn gcd_coeffs(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Num { k } => k.nat_abs(),
        PolyView::Add { k, p, .. } => gcd_coeffs_go(p, k.nat_abs()),
    }
}

/// `Poly.divConst p a`: each coefficient divided by `a` (`Int.ediv`).
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.divConst", boxed)]
pub fn div_const(p: Poly, a: &Int) -> Poly {
    let (ts, c) = terms(&p);
    prepend(
        ts.into_iter().map(|(k, m)| (k.ediv(a), m)).collect(),
        Poly::num(c.ediv(a)),
    )
}

/// `Poly.maxDegreeOf.go x p max`.
fn max_degree_of_go(x: &Nat, p: &Poly, max: Nat) -> Nat {
    let (ts, _) = terms(p);
    ts.iter()
        .fold(max, |acc, (_, m)| std::cmp::max(acc, degree_of(m, x)))
}

/// `Poly.maxDegreeOf.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.maxDegreeOf.go", boxed)]
pub fn poly_max_degree_of_go(x: &Nat, p: &Poly, max: Nat) -> Nat {
    max_degree_of_go(x, p, max)
}

/// `Poly.maxDegreeOf p x`: the largest exponent of `x`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.maxDegreeOf", boxed)]
pub fn max_degree_of(p: &Poly, x: &Nat) -> Nat {
    max_degree_of_go(x, p, Nat::small(0))
}

/// `Poly.normEq0 p c`: the terms whose coefficient is divisible by `c` dropped.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.normEq0")]
pub fn norm_eq0(p: Poly, c: Nat) -> Poly {
    let (ts, k) = terms(&p);
    let tail = if is_zero(&emod_c(&k, &c)) {
        Poly::num(int(0))
    } else {
        Poly::num(k)
    };
    prepend(
        ts.into_iter()
            .filter(|(a, _)| !is_zero(&emod_c(a, &c)))
            .collect(),
        tail,
    )
}

// ---------------------------------------------------------------------------------------------
// The `IsCharP` variants: coefficients modulo the characteristic `c`.

/// `Poly.addConstC p k c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.addConstC", boxed)]
pub fn add_const_c(p: Poly, k: &Int, c: Nat) -> Poly {
    let (ts, k2) = terms(&p);
    prepend(ts, Poly::num(emod_c(&k2.add(k), &c)))
}

/// `Poly.insertC.go m c k p`.
fn insert_c_go(m: &Mon, c: &Nat, k: &Int, p: Poly) -> Poly {
    match p.view() {
        PolyView::Num { .. } => Poly::add(k.clone(), m.clone(), p),
        PolyView::Add {
            k: k2,
            v: m2,
            p: rest,
        } => match mon_grevlex_ord(m, m2) {
            Ordering::Equal => {
                let s = emod_c(&k.add(k2), c);
                if is_zero(&s) {
                    rest.clone()
                } else {
                    Poly::add(s, m.clone(), rest.clone())
                }
            }
            Ordering::Greater => Poly::add(k.clone(), m.clone(), p.clone()),
            Ordering::Less => {
                let (k2, m2, rest) = (k2.clone(), m2.clone(), rest.clone());
                Poly::add(k2, m2, insert_c_go(m, c, k, rest))
            }
        },
    }
}

/// `Poly.insertC.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.insertC.go")]
pub fn poly_insert_c_go(m: Mon, c: Nat, k: Int, p: Poly) -> Poly {
    insert_c_go(&m, &c, &k, p)
}

/// `Poly.insertC k m p c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.insertC", boxed)]
pub fn poly_insert_c(k: &Int, m: Mon, p: Poly, c: Nat) -> Poly {
    let k = emod_c(k, &c);
    if is_zero(&k) {
        p
    } else {
        insert_c_go(&m, &c, &k, p)
    }
}

/// `Poly.mulConstC.go k c p`.
fn mul_const_c_go(k: &Int, c: &Nat, p: &Poly) -> Poly {
    let (ts, k0) = terms(p);
    let out: Vec<(Int, Mon)> = ts
        .into_iter()
        .filter_map(|(k2, m)| {
            let s = emod_c(&k.mul(&k2), c);
            (!is_zero(&s)).then_some((s, m))
        })
        .collect();
    prepend(out, Poly::num(emod_c(&k.mul(&k0), c)))
}

/// `Poly.mulConstC.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConstC.go", boxed)]
pub fn poly_mul_const_c_go(k: &Int, c: Nat, p: Poly) -> Poly {
    mul_const_c_go(k, &c, &p)
}

/// `Poly.mulConstC k p c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConstC", boxed)]
pub fn mul_const_c(k: &Int, p: Poly, c: Nat) -> Poly {
    let k = emod_c(k, &c);
    if is_zero(&k) {
        Poly::num(int(0))
    } else if k == int(1) {
        p
    } else {
        mul_const_c_go(&k, &c, &p)
    }
}

/// `Poly.mulMonC.go m c k p`.
fn mul_mon_c_go(m: &Mon, c: &Nat, k: &Int, p: &Poly) -> Poly {
    let (ts, k0) = terms(p);
    let out: Vec<(Int, Mon)> = ts
        .into_iter()
        .filter_map(|(k2, m2)| {
            let s = emod_c(&k.mul(&k2), c);
            (!is_zero(&s)).then(|| (s, mon_mul(m.clone(), m2)))
        })
        .collect();
    let s0 = emod_c(&k.mul(&k0), c);
    let tail = if is_zero(&s0) {
        Poly::num(int(0))
    } else {
        Poly::add(s0, m.clone(), Poly::num(int(0)))
    };
    prepend(out, tail)
}

/// `Poly.mulMonC.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonC.go", boxed)]
pub fn poly_mul_mon_c_go(k: &Int, m: Mon, c: Nat, p: Poly) -> Poly {
    mul_mon_c_go(&m, &c, k, &p)
}

/// `Poly.mulMonC k m p c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonC", boxed)]
pub fn mul_mon_c(k: &Int, m: Mon, p: Poly, c: Nat) -> Poly {
    let k = emod_c(k, &c);
    if is_zero(&k) {
        Poly::num(int(0))
    } else if is_unit(&m) {
        mul_const_c(&k, p, c)
    } else {
        mul_mon_c_go(&m, &c, &k, &p)
    }
}

/// `Poly.mulMonC_nc.go m c k p acc`.
fn mul_mon_c_nc_go(m: &Mon, c: &Nat, k: &Int, p: &Poly, acc: Poly) -> Poly {
    let (ts, k0) = terms(p);
    let mut acc = acc;
    for (k2, m2) in ts {
        acc = poly_insert(emod_c(&k.mul(&k2), c), mon_mul_nc(m.clone(), m2), acc);
    }
    poly_insert(emod_c(&k.mul(&k0), c), m.clone(), acc)
}

/// `Poly.mulMonC_nc.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonC_nc.go", boxed)]
pub fn poly_mul_mon_c_nc_go(k: &Int, m: Mon, c: Nat, p: Poly, acc: Poly) -> Poly {
    mul_mon_c_nc_go(&m, &c, k, &p, acc)
}

/// `Poly.mulMonC_nc k m p c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonC_nc", boxed)]
pub fn mul_mon_c_nc(k: &Int, m: Mon, p: Poly, c: Nat) -> Poly {
    let k = emod_c(k, &c);
    if is_zero(&k) {
        Poly::num(int(0))
    } else if is_unit(&m) {
        mul_const_c(&k, p, c)
    } else {
        mul_mon_c_nc_go(&m, &c, &k, &p, Poly::num(int(0)))
    }
}

/// `Poly.combineC p₁ p₂ c`: the sum of two sorted polynomials, coefficients modulo `c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.combineC")]
pub fn combine_c(p1: Poly, p2: Poly, c: Nat) -> Poly {
    let mut out: Vec<(Int, Mon)> = Vec::new();
    let (mut p1, mut p2) = (p1, p2);
    let tail = loop {
        match (p1.view(), p2.view()) {
            (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => {
                break Poly::num(emod_c(&k1.add(k2), &c));
            }
            (PolyView::Num { k: k1 }, PolyView::Add { .. }) => {
                let k1 = k1.clone();
                break add_const_c(p2, &k1, c);
            }
            (PolyView::Add { .. }, PolyView::Num { k: k2 }) => {
                let k2 = k2.clone();
                break add_const_c(p1, &k2, c);
            }
            (
                PolyView::Add {
                    k: k1,
                    v: m1,
                    p: r1,
                },
                PolyView::Add {
                    k: k2,
                    v: m2,
                    p: r2,
                },
            ) => match mon_grevlex_ord(m1, m2) {
                Ordering::Equal => {
                    let s = emod_c(&k1.add(k2), &c);
                    if !is_zero(&s) {
                        out.push((s, m1.clone()));
                    }
                    let (r1, r2) = (r1.clone(), r2.clone());
                    p1 = r1;
                    p2 = r2;
                }
                Ordering::Greater => {
                    out.push((k1.clone(), m1.clone()));
                    let r1 = r1.clone();
                    p1 = r1;
                }
                Ordering::Less => {
                    out.push((k2.clone(), m2.clone()));
                    let r2 = r2.clone();
                    p2 = r2;
                }
            },
        }
    };
    prepend(out, tail)
}

/// `Poly.mulC.go p₂ c p₁ acc`.
fn mul_c_go(p2: &Poly, c: &Nat, p1: &Poly, acc: Poly) -> Poly {
    let (ts, k0) = terms(p1);
    let mut acc = acc;
    for (k, m) in ts {
        acc = combine_c(acc, mul_mon_c(&k, m, p2.clone(), c.clone()), c.clone());
    }
    combine_c(acc, mul_const_c(&k0, p2.clone(), c.clone()), c.clone())
}

/// `Poly.mulC.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulC.go")]
pub fn poly_mul_c_go(p2: Poly, c: Nat, p1: Poly, acc: Poly) -> Poly {
    mul_c_go(&p2, &c, &p1, acc)
}

/// `Poly.mulC p₁ p₂ c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulC")]
pub fn poly_mul_c(p1: Poly, p2: Poly, c: Nat) -> Poly {
    mul_c_go(&p2, &c, &p1, Poly::num(int(0)))
}

/// `Poly.mulC_nc.go p₂ c p₁ acc`.
fn mul_c_nc_go(p2: &Poly, c: &Nat, p1: &Poly, acc: Poly) -> Poly {
    let (ts, k0) = terms(p1);
    let mut acc = acc;
    for (k, m) in ts {
        acc = combine_c(acc, mul_mon_c_nc(&k, m, p2.clone(), c.clone()), c.clone());
    }
    combine_c(acc, mul_const_c(&k0, p2.clone(), c.clone()), c.clone())
}

/// `Poly.mulC_nc.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulC_nc.go")]
pub fn poly_mul_c_nc_go(p2: Poly, c: Nat, p1: Poly, acc: Poly) -> Poly {
    mul_c_nc_go(&p2, &c, &p1, acc)
}

/// `Poly.mulC_nc p₁ p₂ c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulC_nc")]
pub fn poly_mul_c_nc(p1: Poly, p2: Poly, c: Nat) -> Poly {
    mul_c_nc_go(&p2, &c, &p1, Poly::num(int(0)))
}

/// `Poly.powC p k c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.powC", boxed)]
pub fn poly_pow_c(p: Poly, k: &Nat, c: Nat) -> Poly {
    let Some(k) = k.to_u64() else {
        panic!("Poly.powC: an exponent that fits no memory");
    };
    match k {
        0 => Poly::num(int(1)),
        1 => p,
        k => {
            let mut acc = p.clone();
            for _ in 1..k {
                acc = poly_mul_c(p.clone(), acc, c.clone());
            }
            acc
        }
    }
}

/// `Poly.powC_nc p k c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.powC_nc", boxed)]
pub fn poly_pow_c_nc(p: Poly, k: &Nat, c: Nat) -> Poly {
    let Some(k) = k.to_u64() else {
        panic!("Poly.powC_nc: an exponent that fits no memory");
    };
    match k {
        0 => Poly::num(int(1)),
        1 => p,
        k => {
            let mut acc = p.clone();
            for _ in 1..k {
                acc = poly_mul_c_nc(acc, p.clone(), c.clone());
            }
            acc
        }
    }
}

/// `Expr.toPolyC.go c e` (and `toPolyC_nc.go` with `nc`).
fn to_poly_c_go(c: &Nat, nc: bool, e: &Expr) -> Poly {
    let go = |e: &Expr| to_poly_c_go(c, nc, e);
    match e.view() {
        ExprView::Num { k } | ExprView::IntCast { k } => Poly::num(emod_c(k, c)),
        ExprView::NatCast { k } => Poly::num(emod_c(&k.to_int(), c)),
        ExprView::Var { i } => poly_of_var(i.clone()),
        ExprView::Add { a, b } => combine_c(go(a), go(b), c.clone()),
        ExprView::Mul { a, b } => {
            if nc {
                poly_mul_c_nc(go(a), go(b), c.clone())
            } else {
                poly_mul_c(go(a), go(b), c.clone())
            }
        }
        ExprView::Neg { a } => mul_const_c(&int(-1), go(a), c.clone()),
        ExprView::Sub { a, b } => {
            combine_c(go(a), mul_const_c(&int(-1), go(b), c.clone()), c.clone())
        }
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Poly::num(int(1));
            }
            match a.view() {
                ExprView::Num { k: n } => Poly::num(emod_c(&int_pow(n, k), c)),
                ExprView::Var { i } => of_mon(Mon::mult(power(i.clone(), k.clone()), Mon::unit())),
                _ => {
                    if nc {
                        poly_pow_c_nc(go(a), k, c.clone())
                    } else {
                        poly_pow_c(go(a), k, c.clone())
                    }
                }
            }
        }
    }
}

/// `Expr.toPolyC.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyC.go")]
pub fn expr_to_poly_c_go(c: Nat, e: Expr) -> Poly {
    to_poly_c_go(&c, false, &e)
}

/// `Expr.toPolyC e c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyC")]
pub fn expr_to_poly_c(e: Expr, c: Nat) -> Poly {
    to_poly_c_go(&c, false, &e)
}

/// `Expr.toPolyC_nc.go`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyC_nc.go")]
pub fn expr_to_poly_c_nc_go(c: Nat, e: Expr) -> Poly {
    to_poly_c_go(&c, true, &e)
}

/// `Expr.toPolyC_nc e c`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyC_nc")]
pub fn to_poly_c_nc(e: Expr, c: Nat) -> Poly {
    to_poly_c_go(&c, true, &e)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::nat;
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "comm_solver/derived.rs"]
pub mod derived;
