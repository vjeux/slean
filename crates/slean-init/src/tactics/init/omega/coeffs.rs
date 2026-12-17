//! Port of Lean v4.36.0's `src/Init/Omega/Coeffs.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `Coeffs`, a type synonym for `IntList`, and its operations (each the `IntList` one).

use super::int_list;
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::prelude::*;

/// `Coeffs.get xs i`: `IntList.get xs i`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.get", boxed)]
pub fn get(xs: &List<Int>, i: Nat) -> Int {
    int_list::get(xs, i)
}

/// `Coeffs.set xs i y`: `IntList.set xs i y`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.set", boxed)]
pub fn set(xs: List<Int>, i: &Nat, y: Int) -> List<Int> {
    int_list::set(xs, i, y)
}

/// `Coeffs.gcd xs`: `IntList.gcd xs`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.gcd", boxed)]
pub fn gcd(xs: &List<Int>) -> Nat {
    int_list::gcd(xs)
}

/// `Coeffs.smul xs g`: `IntList.smul xs g`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.smul", boxed)]
pub fn smul(xs: List<Int>, g: &Int) -> List<Int> {
    int_list::smul(xs, g)
}

/// `Coeffs.sdiv xs g`: `IntList.sdiv xs g`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.sdiv", boxed)]
pub fn sdiv(xs: List<Int>, g: &Int) -> List<Int> {
    int_list::sdiv(xs, g)
}

/// `Coeffs.dot xs ys`: `IntList.dot xs ys`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.dot", boxed)]
pub fn dot(xs: &List<Int>, ys: List<Int>) -> Int {
    int_list::dot(xs, ys)
}

/// `Coeffs.add xs ys`: `IntList.add xs ys`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.add")]
pub fn add(xs: List<Int>, ys: List<Int>) -> List<Int> {
    int_list::add(xs, ys)
}

/// `Coeffs.sub xs ys`: `IntList.sub xs ys`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.sub")]
pub fn sub(xs: List<Int>, ys: List<Int>) -> List<Int> {
    int_list::sub(xs, ys)
}

/// `Coeffs.neg xs`: `IntList.neg xs`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.neg")]
pub fn neg(xs: List<Int>) -> List<Int> {
    int_list::neg(xs)
}

/// `Coeffs.combo a xs b ys`: `IntList.combo a xs b ys`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.combo", boxed)]
pub fn combo(a: &Int, xs: List<Int>, b: &Int, ys: List<Int>) -> List<Int> {
    int_list::combo(a, xs, b, ys)
}

/// `Coeffs.length xs`: `List.length xs`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.length", boxed)]
pub fn length(xs: &List<Int>) -> Nat {
    Nat::from_u64(xs.iter().count() as u64)
}

/// `Coeffs.leading xs`: `IntList.leading xs`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.leading", boxed)]
pub fn leading(xs: &List<Int>) -> Int {
    int_list::leading(xs)
}

/// `Coeffs.bmod x m`: `IntList.bmod x m`.
#[lean_obj::lean_export("Lean.Omega.Coeffs.bmod")]
pub fn bmod(x: List<Int>, m: Nat) -> List<Int> {
    int_list::bmod(x, m)
}
