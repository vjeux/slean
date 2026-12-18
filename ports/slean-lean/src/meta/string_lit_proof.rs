//! Port of Lean v4.37.0's `src/Lean/Meta/StringLitProof.lean` (Copyright Lean FRO, Apache 2.0)
//! on SAFETY.md's safe API: kernel-checkable proofs about string literals: `mkStringLitNeProof`
//! (two different literals are different, `String.Internal.ofList_ne_ofList` at their first
//! differing position) and `mkStringLitCodeProof` (`String.Internal.code s = n`).

#![forbid(unsafe_code)]

use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;

use lean_obj::LString;

use lean_obj::Nat;

use crate::core::rt::views::*;

crate::static_name! {
    N_CHAR = "Char";
    N_CHAR_OF_NAT = "Char.ofNat";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_EQ_REFL = "Eq.refl";
    N_BOOL = "Bool";
    N_NAT = "Nat";
    N_FALSE = "Bool.false";
    N_OF_LIST_NE_OF_LIST = "String.Internal.ofList_ne_ofList";
    N_CODE_OF_LIST = "String.Internal.code_ofList";
}

fn c0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn c(n: &Name, us: &[Level]) -> Expr {
    Expr::r#const(
        n.clone(),
        us.iter()
            .rev()
            .fold(List::nil(), |l, u| List::cons(u.clone(), l)),
    )
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn one() -> Level {
    Level::succ(Level::zero())
}

/// `toExpr (c : Char)`.
fn char_to_expr(ch: char) -> Expr {
    Expr::app(
        c0(N_CHAR_OF_NAT.get()),
        crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(ch as usize)),
    )
}

/// `toExpr (l : List Char)`.
fn list_char_to_expr(l: &[char]) -> Expr {
    let ty = c0(N_CHAR.get());
    let nil = Expr::app(c(N_LIST_NIL.get(), &[Level::zero()]), ty.clone());
    let cons = Expr::app(c(N_LIST_CONS.get(), &[Level::zero()]), ty);
    l.iter().rev().fold(nil, |acc, &ch| {
        app_n(cons.clone(), &[char_to_expr(ch), acc])
    })
}

/// `mkStringLitNeProof s₁ s₂`: `String.Internal.ofList_ne_ofList l₁ l₂ i (Eq.refl false)`, where
/// `i` is the first position where the two strings differ (the shorter one's length if one is a
/// prefix of the other).
pub fn mk_string_lit_ne_proof(_m: &mut MetaM<'_>, s1: &str, s2: &str) -> MetaResult<Expr> {
    let l1: Vec<char> = s1.chars().collect();
    let l2: Vec<char> = s2.chars().collect();
    // `firstDiff l₁ l₂ 0`.
    let i = l1.iter().zip(l2.iter()).take_while(|(a, b)| a == b).count();
    let h = app_n(
        c(N_EQ_REFL.get(), &[one()]),
        &[c0(N_BOOL.get()), c0(N_FALSE.get())],
    );
    Ok(app_n(
        c0(N_OF_LIST_NE_OF_LIST.get()),
        &[
            list_char_to_expr(&l1),
            list_char_to_expr(&l2),
            crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(i)),
            h,
        ],
    ))
}

/// `stringLitCode s`: the value of `String.Internal.code s`, `s.toList.foldr (fun c n => c.toNat +
/// 1 + 2097152 * n) 0`.
pub fn string_lit_code(s: &str) -> Nat {
    let base = Nat::small(2097152);
    s.chars().rev().fold(Nat::small(0), |n, ch| {
        Nat::small(ch as usize + 1).add(&base.mul(&n))
    })
}

/// `mkStringLitCodeProof s`: the numeral `n := stringLitCode s` and a proof of `String.Internal.code
/// s = n` (`String.Internal.code_ofList s.toList n (Eq.refl n)`).
pub fn mk_string_lit_code_proof(s: &str) -> (Expr, Expr) {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(string_lit_code(s));
    let h = app_n(c(N_EQ_REFL.get(), &[one()]), &[c0(N_NAT.get()), n.clone()]);
    let l: Vec<char> = s.chars().collect();
    let proof = app_n(
        c0(N_CODE_OF_LIST.get()),
        &[list_char_to_expr(&l), n.clone(), h],
    );
    (n, proof)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "Lean.Meta.mkStringLitNeProof",
        boxed,
        red_arg(x0, x1, void),
        red_arg_boxed
    )]
    pub fn mk_string_lit_ne_proof(m: &mut MetaM<'_>, s1: LString, s2: LString) -> MetaResult<Expr> {
        super::mk_string_lit_ne_proof(m, s1.as_str(), s2.as_str())
    }

    #[lean_obj::lean_export("Lean.Meta.stringLitCode")]
    pub fn string_lit_code(s: LString) -> Nat {
        super::string_lit_code(s.as_str())
    }

    #[lean_obj::lean_export("Lean.Meta.mkStringLitCodeProof")]
    pub fn mk_string_lit_code_proof(s: LString) -> lean_types::Prod<Expr, Expr> {
        let (n, h) = super::mk_string_lit_code_proof(s.as_str());
        lean_types::Prod::new(n, h)
    }
}
