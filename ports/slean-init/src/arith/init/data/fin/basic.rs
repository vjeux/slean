//! `Init.Data.Fin.Basic` (src/Init/Data/Fin/Basic.lean, Lean v4.36.0): arithmetic and bitwise
//! operations on `Fin n`, the natural numbers below `n`, each reducing its result modulo `n` as
//! Lean's definition does (`Fin.div` and `Fin.mod` need no reduction).

use lean_obj::Nat;
use lean_types::init::prelude::Fin;
use lean_types::prelude::*;

/// `⟨v % n, _⟩`.
fn reduce(n: &Nat, v: Nat) -> Fin {
    Fin::mk(v.modulo(n))
}

/// `Fin.add a b`: `(a + b) % n`.
#[lean_obj::lean_export("Fin.add", boxed)]
pub fn add(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().add(b.val()))
}

/// `Fin.sub a b`: `((n - b) + a) % n`.
#[lean_obj::lean_export("Fin.sub", boxed)]
pub fn sub(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, n.sub(b.val()).add(a.val()))
}

/// `Fin.mul a b`: `(a * b) % n`.
#[lean_obj::lean_export("Fin.mul", boxed)]
pub fn mul(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().mul(b.val()))
}

/// `Fin.div a b`: `a / b` (`a / 0 = 0`).
#[lean_obj::lean_export("Fin.div", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn div(_n: &Nat, a: &Fin, b: &Fin) -> Fin {
    Fin::mk(a.val().div(b.val()))
}

/// `Fin.mod a b`: `a % b` (`a % 0 = a`).
#[lean_obj::lean_export("Fin.mod", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn r_mod(_n: &Nat, a: &Fin, b: &Fin) -> Fin {
    Fin::mk(a.val().modulo(b.val()))
}

/// `Fin.land a b`: `(a &&& b) % n`.
#[lean_obj::lean_export("Fin.land", boxed)]
pub fn land(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().land(b.val()))
}

/// `Fin.lor a b`: `(a ||| b) % n`.
#[lean_obj::lean_export("Fin.lor", boxed)]
pub fn lor(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().lor(b.val()))
}

/// `Fin.xor a b`: `(a ^^^ b) % n`.
#[lean_obj::lean_export("Fin.xor", boxed)]
pub fn xor(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().lxor(b.val()))
}

/// `Fin.shiftLeft a b`: `(a <<< b) % n`.
#[lean_obj::lean_export("Fin.shiftLeft", boxed)]
pub fn shift_left(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().shiftl(b.val()))
}

/// `Fin.shiftRight a b`: `(a >>> b) % n`.
#[lean_obj::lean_export("Fin.shiftRight", boxed)]
pub fn shift_right(n: &Nat, a: &Fin, b: &Fin) -> Fin {
    reduce(n, a.val().shiftr(b.val()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;

    /// spec 002 FR29: `Fin n` arithmetic is arithmetic modulo `n` on every pair below `n`.
    #[test]
    fn bounded_arithmetic_is_modular() {
        for n in 1u64..=12 {
            let nn = nat(n);
            for a in 0..n {
                for b in 0..n {
                    let (fa, fb) = (Fin::mk(nat(a)), Fin::mk(nat(b)));
                    let v = |f: Fin| f.val().to_u64().expect("small");
                    assert_eq!(v(add(&nn, &fa, &fb)), (a + b) % n);
                    assert_eq!(v(sub(&nn, &fa, &fb)), (a + n - b) % n);
                    assert_eq!(v(mul(&nn, &fa, &fb)), (a * b) % n);
                    assert_eq!(v(div(&nn, &fa, &fb)), if b == 0 { 0 } else { a / b });
                    assert_eq!(v(r_mod(&nn, &fa, &fb)), if b == 0 { a } else { a % b });
                    assert_eq!(v(land(&nn, &fa, &fb)), (a & b) % n);
                    assert_eq!(v(lor(&nn, &fa, &fb)), (a | b) % n);
                    assert_eq!(v(xor(&nn, &fa, &fb)), (a ^ b) % n);
                    assert_eq!(v(shift_left(&nn, &fa, &fb)), (a << b) % n);
                    assert_eq!(v(shift_right(&nn, &fa, &fb)), (a >> b) % n);
                }
            }
        }
    }
}
