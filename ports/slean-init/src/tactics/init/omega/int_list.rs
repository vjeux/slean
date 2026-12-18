//! Port of Lean v4.37.0's `src/Init/Omega/IntList.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `IntList := List Int` as vectors padded with zeroes, the operations `omega` computes with.

use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::prelude::*;

fn zero() -> Int {
    Int::from_i64(0)
}

/// `xs.getD`-style indexing: the `i`-th element, `None` past the end (or for an index no list
/// can reach).
fn nth(xs: &List<Int>, i: &Nat) -> Option<Int> {
    let i = usize::try_from(i.to_u64()?).ok()?;
    xs.iter().nth(i).cloned()
}

/// `List.zipWithAll f xs ys`, `f` getting `x.getD 0` and `y.getD 0`: as long as the longer list.
fn zip_with_all(xs: &List<Int>, ys: &List<Int>, f: impl Fn(&Int, &Int) -> Int) -> List<Int> {
    let (mut a, mut b) = (xs.iter(), ys.iter());
    let z = zero();
    let mut out = Vec::new();
    loop {
        match (a.next(), b.next()) {
            (None, None) => break,
            (x, y) => out.push(f(x.unwrap_or(&z), y.unwrap_or(&z))),
        }
    }
    List::from_vec(out)
}

/// `IntList.get xs i`: `xs[i]?.getD 0`.
#[lean_obj::lean_export("Lean.Omega.IntList.get", boxed)]
pub fn get(xs: &List<Int>, i: Nat) -> Int {
    nth(xs, &i).unwrap_or_else(zero)
}

/// `IntList.set xs i y`: `List.set`, right-padded with zeroes first as necessary.
#[lean_obj::lean_export("Lean.Omega.IntList.set", boxed)]
pub fn set(xs: List<Int>, i: &Nat, y: Int) -> List<Int> {
    let i = usize::try_from(i.to_u64().expect("an IntList index fits in memory"))
        .expect("an IntList index fits in memory");
    let mut v: Vec<Int> = xs.iter().cloned().collect();
    if i < v.len() {
        v[i] = y;
    } else {
        v.resize_with(i, zero);
        v.push(y);
    }
    List::from_vec(v)
}

/// `IntList.leading xs`: the first non-zero entry, `0` if there is none.
#[lean_obj::lean_export("Lean.Omega.IntList.leading", boxed)]
pub fn leading(xs: &List<Int>) -> Int {
    let z = zero();
    xs.iter().find(|x| **x != z).cloned().unwrap_or(z)
}

/// `IntList.add xs ys`: `List.zipWithAll (fun x y => x.getD 0 + y.getD 0) xs ys`.
#[lean_obj::lean_export("Lean.Omega.IntList.add")]
pub fn add(xs: List<Int>, ys: List<Int>) -> List<Int> {
    zip_with_all(&xs, &ys, |x, y| x.add(y))
}

/// `IntList.mulImpl xs ys` (`IntList.mul`'s runtime form, `@[csimp] mul_eq_mulImpl`): the
/// products of the two lists' entries, as far as the shorter goes.
#[lean_obj::lean_export("Lean.Omega.IntList.mulImpl", boxed)]
pub fn mul(xs: &List<Int>, ys: List<Int>) -> List<Int> {
    List::from_vec(xs.iter().zip(ys.iter()).map(|(x, y)| x.mul(y)).collect())
}

/// `IntList.neg xs`: `xs.map fun x => -x`.
#[lean_obj::lean_export("Lean.Omega.IntList.neg")]
pub fn neg(xs: List<Int>) -> List<Int> {
    List::from_vec(xs.iter().map(Int::neg).collect())
}

/// `IntList.sub xs ys`: `List.zipWithAll (fun x y => x.getD 0 - y.getD 0) xs ys`.
#[lean_obj::lean_export("Lean.Omega.IntList.sub")]
pub fn sub(xs: List<Int>, ys: List<Int>) -> List<Int> {
    zip_with_all(&xs, &ys, |x, y| x.sub(y))
}

/// `IntList.smul xs i`: `xs.map fun x => i * x`.
#[lean_obj::lean_export("Lean.Omega.IntList.smul", boxed)]
pub fn smul(xs: List<Int>, i: &Int) -> List<Int> {
    List::from_vec(xs.iter().map(|x| i.mul(x)).collect())
}

/// `IntList.combo a xs b ys`: `List.zipWithAll (fun x y => a * x.getD 0 + b * y.getD 0) xs ys`.
#[lean_obj::lean_export("Lean.Omega.IntList.combo", boxed)]
pub fn combo(a: &Int, xs: List<Int>, b: &Int, ys: List<Int>) -> List<Int> {
    zip_with_all(&xs, &ys, |x, y| a.mul(x).add(&b.mul(y)))
}

/// `IntList.sumImpl xs` (`IntList.sum`'s runtime form, `@[csimp] sum_eq_sumImpl`): the sum of
/// the entries.
#[lean_obj::lean_export("Lean.Omega.IntList.sumImpl", boxed)]
pub fn sum(xs: &List<Int>) -> Int {
    let v: Vec<&Int> = xs.iter().collect();
    v.into_iter().rev().fold(zero(), |acc, x| x.add(&acc))
}

/// `IntList.dot xs ys`: `(xs * ys).sum`.
#[lean_obj::lean_export("Lean.Omega.IntList.dot", boxed)]
pub fn dot(xs: &List<Int>, ys: List<Int>) -> Int {
    sum(&mul(xs, ys))
}

/// `IntList.sdiv xs g`: `xs.map fun x => x / g` (`Int.ediv`).
#[lean_obj::lean_export("Lean.Omega.IntList.sdiv", boxed)]
pub fn sdiv(xs: List<Int>, g: &Int) -> List<Int> {
    List::from_vec(xs.iter().map(|x| x.ediv(g)).collect())
}

/// `IntList.gcdImpl xs` (`IntList.gcd`'s runtime form, `@[csimp] gcd_eq_gcdImpl`): the gcd of
/// the entries' absolute values.
#[lean_obj::lean_export("Lean.Omega.IntList.gcdImpl", boxed)]
pub fn gcd(xs: &List<Int>) -> Nat {
    let v: Vec<&Int> = xs.iter().collect();
    v.into_iter()
        .rev()
        .fold(Nat::small(0), |g, x| x.nat_abs().gcd(&g))
}

/// `Int.bmod x m` (src/Init/Data/Int/DivMod/Basic.lean): `x % m`, shifted by `m` into
/// `[-(m / 2), (m + 1) / 2)`.
pub(crate) fn int_bmod(x: &Int, m: &Nat) -> Int {
    let mi = m.to_int();
    let r = x.emod(&mi);
    let half = m.add(&Nat::small(1)).div(&Nat::small(2)).to_int();
    if r < half { r } else { r.sub(&mi) }
}

/// `IntList.bmod x m`: `x.map (Int.bmod · m)`.
#[lean_obj::lean_export("Lean.Omega.IntList.bmod")]
pub fn bmod(x: List<Int>, m: Nat) -> List<Int> {
    List::from_vec(x.iter().map(|v| int_bmod(v, &m)).collect())
}

/// `instance : HMul Int IntList IntList := ⟨fun i xs => xs.smul i⟩` (`_lam_0`; spec 002 FR28;
/// frontend, at the coordinator's request).
#[lean_obj::lean_export("Lean.Omega.IntList.instHMulInt._lam_0", boxed)]
pub fn inst_hmul_int_lam(i: &lean_obj::Obj, xs: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    smul(List::from_obj(xs), Int::cast_ref(i)).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_omega_intlist_add_0() -> lean_obj::closure::Closure = "l_Lean_Omega_IntList_add" / 2;
        pap fn p_l_lean_omega_intlist_insthmulint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Omega_IntList_instHMulInt___lam__0___boxed" / 2;
        pap fn p_l_lean_omega_intlist_mul_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Omega_IntList_mulImpl___boxed" / 2;
        pap fn p_l_lean_omega_intlist_neg_0() -> lean_obj::closure::Closure = "l_Lean_Omega_IntList_neg" / 1;
        pap fn p_l_lean_omega_intlist_sub_0() -> lean_obj::closure::Closure = "l_Lean_Omega_IntList_sub" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.IntList.instAdd", module = "Init.Omega.IntList")] pub c_l_lean_omega_intlist_instadd "Lean.Omega.IntList.instAdd" = { obj(p_l_lean_omega_intlist_add_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.IntList.instHMulInt", module = "Init.Omega.IntList")] pub c_l_lean_omega_intlist_insthmulint "Lean.Omega.IntList.instHMulInt" = { obj(p_l_lean_omega_intlist_insthmulint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.IntList.instMul", module = "Init.Omega.IntList")] pub c_l_lean_omega_intlist_instmul "Lean.Omega.IntList.instMul" = { obj(p_l_lean_omega_intlist_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.IntList.instNeg", module = "Init.Omega.IntList")] pub c_l_lean_omega_intlist_instneg "Lean.Omega.IntList.instNeg" = { obj(p_l_lean_omega_intlist_neg_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Omega.IntList.instSub", module = "Init.Omega.IntList")] pub c_l_lean_omega_intlist_instsub "Lean.Omega.IntList.instSub" = { obj(p_l_lean_omega_intlist_sub_0()) } }
}
