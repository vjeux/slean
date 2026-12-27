//! spec 010 FR111: `BitVec`'s functions, `Int`'s shifts and `Nat.toDigits` where the runtime's have no answer: for a number of more than `w` bits, which `⟨300, sorry⟩ : BitVec 8`, an axiom
//! or `unsafe` code can make a `BitVec w` of, and for one below zero or an object around a small number (spec 010 FR87), they give what Lean's own compiled code does, asked in the test's own run.

use lean_obj::{Int, Nat, Value as _};
use lean_types::init::prelude::{BitVec, BitVecApi as _, Fin, FinApi as _};
use lean_types::{BoxedApi as _, ListApi as _};
use slean_init::arith::init::data::bit_vec::{basic as bv, basic_aux as aux};
use slean_init::arith::init::data::int::bitwise::basic as int;
use slean_init::arith::init::data::nat::power2::basic::next_power_of_two;
use slean_init::arith::init::data::nat::sqrt::basic::sqrt;
use slean_init::core_data::init::data::repr::nat_to_digits;
use slean_init::core_data::init::prelude::bit_vec_of_nat;
use slean_rt::nat;
use std::fmt::Write as _;

fn n(v: usize) -> Nat {
    Nat::small(v)
}

fn power(k: usize) -> Nat {
    n(1).shiftl(&n(k))
}

fn vector(v: &Nat) -> BitVec {
    BitVec::mk(Fin::mk(v.clone()))
}

fn number(x: &BitVec) -> String {
    shown(x.to_fin().val())
}

/// `n` as an object of Lean's `Int` where a `Nat` is asked for.
fn as_nat(n: Int) -> Nat {
    Nat::from_obj(n.into_obj())
}

/// The number, and what an integer of the same words is.
fn shown(n: &Nat) -> String {
    format!("{n}/{}", Int::from_obj(n.clone().into_obj()))
}

fn numbers(w: usize) -> [Nat; 15] {
    [
        n(0),
        n(1),
        power(w.saturating_sub(1)),
        power(w).sub(&n(1)),
        power(w),
        power(w).add(&n(1)),
        power(w + 1).sub(&n(1)),
        power(w + 70).add(&power(w)).sub(&n(1)),
        n(300),
        Nat::from_u64(0x9e37_79b9_7f4a_7c15).pow(&n(5)),
        as_nat(Int::from_i64(-0x8000_0005)),
        as_nat(Int::of_nat(&power(64).add(&n(1))).neg()),
        as_nat(Int::of_nat(&power(w + 64).add(&n(3))).neg()),
        as_nat(Int::from_i64(0x8000_0005)),
        as_nat(Int::from_i64(1 << 40)),
    ]
}

/// As `tests/stock/any_bits.lean` prints them.
fn render() -> String {
    let mut out = String::new();
    for width in [0, 1, 7, 8, 63, 64, 65, 100, 128, 130, 200] {
        let w = &n(width);
        for v in numbers(width) {
            let (x, i) = (&vector(&v), Int::of_nat(&v));
            let vectors = [
                bv::neg(w, x),
                bv::not(w, x),
                bv::reverse(w, x),
                bv::clz_fast(w, x),
                bv::ctz(w, x),
                bv::cpop(w.clone(), x),
            ];
            write!(out, "{w} {}:", shown(&v)).unwrap();
            vectors
                .iter()
                .for_each(|r| write!(out, " {}", number(r)).unwrap());
            let (int, msb, hash) = (bv::to_int(w, x.clone()), bv::msb(w, x), bv::hash(w, x));
            write!(out, " {int} {msb} {hash}").unwrap();
            let vectors = [
                bit_vec_of_nat(w, &v),
                bv::of_int(w, &i),
                bv::of_int(w, &i.neg()),
            ];
            vectors
                .iter()
                .for_each(|r| write!(out, " {}", number(r)).unwrap());
            out.push('\n');
            let at = |k: &Nat| nat::test_bit(&v, k);
            let (root, next) = (shown(&sqrt(&v)), shown(&next_power_of_two(&v)));
            write!(out, "{w} {} at {w}: {} {}", shown(&v), at(w), at(&n(64))).unwrap();
            writeln!(out, " {} {root} {next} {}", at(&n(1)), v.log2()).unwrap();
            for base in [0, 2, 3, 7, 10, 16, 36] {
                let digits = nat_to_digits(&n(base), v.clone());
                let digits: String = digits
                    .iter()
                    .filter_map(|c| char::from_u32(c.get()))
                    .collect();
                writeln!(out, "{w} {} in {base}: {digits}", shown(&v)).unwrap();
            }
            for count in [0, 1, width.saturating_sub(1), width, width + 3, 64, 65, 200] {
                let k = &n(count);
                let vectors = [
                    bv::shift_left(w, x, k),
                    bv::sshift_right(w, x.clone(), k),
                    bv::rotate_left(w, x, k),
                    bv::rotate_right(w, x, k),
                    bv::sign_extend(w, k, x.clone()),
                    bv::extract_lsb_prime(w, k, &n(7), x),
                    bv::extract_lsb_prime(w, k, &n(70), x),
                ];
                write!(out, "{w} {} by {k}:", shown(&v)).unwrap();
                vectors
                    .iter()
                    .for_each(|r| write!(out, " {}", number(r)).unwrap());
                let ints = [
                    int::shift_left(&i, k),
                    int::shift_right(&i, k),
                    int::shift_left(&i.neg(), k),
                    int::shift_right(&i.neg(), k),
                ];
                ints.iter().for_each(|r| write!(out, " {r}").unwrap());
                out.push('\n');
            }
            for u in numbers(width) {
                let y = &vector(&u);
                let vectors = [
                    aux::add(w, x, y),
                    aux::sub(w, x, y),
                    bv::mul(w, x, y),
                    bv::append(w, w, x, y),
                ];
                write!(out, "{w} {} and {}:", shown(&v), shown(&u)).unwrap();
                vectors
                    .iter()
                    .for_each(|r| write!(out, " {}", number(r)).unwrap());
                let less = bv::slt(w, x.clone(), y.clone());
                writeln!(out, " {less} {}", bv::sle(w, x.clone(), y.clone())).unwrap();
            }
        }
    }
    out
}

#[test]
fn any_bits_are_as_in_stock_lean() {
    slean_test_env::as_in_stock("ports/slean-init/tests/stock/any_bits.lean", &render());
}
