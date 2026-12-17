//! `Init.Data.Nat.Internal.SOM` (src/Init/Data/Nat/Internal/SOM.lean, Lean v4.36.0): sums of
//! monomials, the normal form `ac_nf` and `simp_arith` give `Nat` polynomials.

use crate::arith::init::data::nat::internal::linear::HUGE_FUEL;
use lean_obj::{Nat, Value};
use lean_types::containers::ListView;
use lean_types::prelude::*;
use lean_types::{List, Prod};

/// `Mon`: a monomial, its variables sorted.
type Mon = List<Nat>;
/// `Poly`: a polynomial, coefficient and monomial pairs sorted by monomial.
type Poly = List<Prod<Nat, Mon>>;

/// `items ++ tail`.
fn prepend<T: Value + Clone>(items: Vec<T>, tail: List<T>) -> List<T> {
    items
        .into_iter()
        .rev()
        .fold(tail, |acc, x| List::cons(x, acc))
}

/// `Mon.mul.go fuel m₁ m₂`: the merge of two sorted monomials (`v₁ :: go fuel m₁ (v₂ :: m₂)`
/// when `v₁ < v₂`, `v₂ :: go fuel (v₁ :: m₁) m₂` when `v₂ < v₁`, else both); when the fuel runs
/// out, the rest appended.
fn mon_mul_go(fuel: u64, m1: &Mon, m2: &Mon) -> Mon {
    let (mut a, mut b) = (m1.clone(), m2.clone());
    let mut out: Vec<Nat> = Vec::new();
    let mut fuel = fuel;
    let tail = loop {
        if fuel == 0 {
            let mut rest: Vec<Nat> = Vec::new();
            let mut l = a.clone();
            while let ListView::Cons { head, tail } = l.view() {
                rest.push(head.clone());
                let next = tail.clone();
                l = next;
            }
            break prepend(rest, b);
        }
        fuel -= 1;
        let (na, nb) = match (a.view(), b.view()) {
            (_, ListView::Nil) => break a.clone(),
            (ListView::Nil, _) => break b.clone(),
            (ListView::Cons { head: v1, tail: t1 }, ListView::Cons { head: v2, tail: t2 }) => {
                if v1 < v2 {
                    out.push(v1.clone());
                    (t1.clone(), b.clone())
                } else if v2 < v1 {
                    out.push(v2.clone());
                    (a.clone(), t2.clone())
                } else {
                    out.push(v1.clone());
                    out.push(v2.clone());
                    (t1.clone(), t2.clone())
                }
            }
        };
        a = na;
        b = nb;
    };
    prepend(out, tail)
}

/// `Mon.mul m₁ m₂`: `go hugeFuel m₁ m₂`.
fn mon_mul(m1: &Mon, m2: &Mon) -> Mon {
    mon_mul_go(HUGE_FUEL, m1, m2)
}

/// `m < m'` on `List Nat`: the lexicographic order, a proper prefix first.
fn mon_lt(m: &Mon, m2: &Mon) -> bool {
    let (mut a, mut b) = (m.clone(), m2.clone());
    loop {
        let (na, nb) = match (a.view(), b.view()) {
            (_, ListView::Nil) => return false,
            (ListView::Nil, ListView::Cons { .. }) => return true,
            (ListView::Cons { head: x, tail: xs }, ListView::Cons { head: y, tail: ys }) => {
                if x < y {
                    return true;
                }
                if x != y {
                    return false;
                }
                (xs.clone(), ys.clone())
            }
        };
        a = na;
        b = nb;
    }
}

/// `Poly.insertSorted k m p`: `(k, m)` inserted before the first monomial `m'` with `m < m'`
/// (`(k, m) :: (k', m') :: p` when `m < m'`, else `(k', m') :: insertSorted k m p`).
fn insert_sorted(k: Nat, m: Mon, p: &Poly) -> Poly {
    let mut before: Vec<Prod<Nat, Mon>> = Vec::new();
    let mut l = p.clone();
    let rest = loop {
        let next = match l.view() {
            ListView::Nil => break List::nil(),
            ListView::Cons { head, tail } => {
                if mon_lt(&m, head.snd()) {
                    break l.clone();
                }
                before.push(head.clone());
                tail.clone()
            }
        };
        l = next;
    };
    before.push(Prod::new(k, m));
    prepend(before, rest)
}

/// `Poly.mulMon.go k m p acc` (private): each `(k', m')` of `p` inserted into `acc` as
/// `(k * k', m.mul m')` (`| [] => acc | (k', m') :: p => go p (acc.insertSorted (k*k') (m.mul
/// m'))`).
#[lean_obj::lean_export(
    "_private.Init.Data.Nat.Internal.SOM.0.Nat.Internal.SOM.Poly.mulMon.go",
    boxed
)]
pub fn mul_mon_go(k: &Nat, m: Mon, p: Poly, acc: Poly) -> Poly {
    let mut acc = acc;
    let mut l = p;
    while let ListView::Cons { head, tail } = l.view() {
        acc = insert_sorted(k.mul(head.fst()), mon_mul(&m, head.snd()), &acc);
        let next = tail.clone();
        l = next;
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    fn mon(vs: &[u64]) -> Mon {
        prepend(vs.iter().map(|&v| nat(v)).collect(), List::nil())
    }

    fn vars(m: &Mon) -> Vec<u64> {
        let mut out = Vec::new();
        let mut l = m.clone();
        while let ListView::Cons { head, tail } = l.view() {
            out.push(head.to_u64().unwrap());
            let next = tail.clone();
            l = next;
        }
        out
    }

    fn poly(ps: &[(u64, &[u64])]) -> Poly {
        prepend(
            ps.iter()
                .map(|&(k, vs)| Prod::new(nat(k), mon(vs)))
                .collect(),
            List::nil(),
        )
    }

    fn terms(p: &Poly) -> Vec<(u64, Vec<u64>)> {
        let mut out = Vec::new();
        let mut l = p.clone();
        while let ListView::Cons { head, tail } = l.view() {
            out.push((head.fst().to_u64().unwrap(), vars(head.snd())));
            let next = tail.clone();
            l = next;
        }
        out
    }

    /// spec 002 FR29: monomials multiply by merging their sorted variables, and a monomial
    /// times a polynomial inserts each product in monomial order.
    #[test]
    fn monomials_merge_and_products_insert_in_order() {
        assert_eq!(
            vars(&mon_mul(&mon(&[0, 2, 2, 5]), &mon(&[1, 2, 6]))),
            vec![0, 1, 2, 2, 2, 5, 6]
        );
        assert_eq!(vars(&mon_mul(&mon(&[]), &mon(&[3]))), vec![3]);
        assert_eq!(
            vars(&mon_mul_go(2, &mon(&[1, 4]), &mon(&[2, 3]))),
            vec![1, 2, 4, 3]
        );
        assert!(mon_lt(&mon(&[1, 2]), &mon(&[1, 3])));
        assert!(mon_lt(&mon(&[1]), &mon(&[1, 0])));
        assert!(!mon_lt(&mon(&[1, 2]), &mon(&[1, 2])));
        assert!(!mon_lt(&mon(&[2]), &mon(&[1, 9])));
        // 3·x1 · (2·x0 + 5·x2 + 1·x1x1) into [7·x1x1x1]: products sorted, ties after the earlier.
        let p = poly(&[(2, &[0]), (5, &[2]), (1, &[1, 1])]);
        let acc = poly(&[(7, &[1, 1, 1])]);
        assert_eq!(
            terms(&mul_mon_go(&nat(3), mon(&[1]), p, acc)),
            vec![
                (6, vec![0, 1]),
                (7, vec![1, 1, 1]),
                (3, vec![1, 1, 1]),
                (15, vec![1, 2])
            ]
        );
    }
}
