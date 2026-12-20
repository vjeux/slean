//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/StringLitProof.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on SAFETY.md's safe API: kernel-checkable proofs about string and byte-array
//! literals (`mkStringLitNeProof`, `mkByteArrayLitNeProof`).

#![forbid(unsafe_code)]

use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;

use lean_obj::{LString, Nat};
use lean_types::ByteArray;

use crate::core::rt::views::*;

crate::static_name! {
    N_EQ_REFL = "Eq.refl";
    N_BOOL = "Bool";
    N_FALSE = "Bool.false";
    N_STR_SIZE_NE = "String.Internal.ne_of_toByteArray_size_beq_false";
    N_STR_IDX_NE = "String.Internal.ne_of_toByteArray_getAsNat!_beq_false";
    N_BA_SIZE_NE = "ByteArray.Internal.ne_of_size_beq_false";
    N_BA_IDX_NE = "ByteArray.Internal.ne_of_getAsNat!_beq_false";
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

/// `mkLitNeProof sizeThm idxThm a b ba bb`.
fn mk_lit_ne_proof(
    size_thm: &Name,
    idx_thm: &Name,
    a: Expr,
    b: Expr,
    ba: &[u8],
    bb: &[u8],
) -> Expr {
    let h = app_n(
        c(N_EQ_REFL.get(), &[one()]),
        &[c0(N_BOOL.get()), c0(N_FALSE.get())],
    );
    if ba.len() != bb.len() {
        app_n(c0(size_thm), &[a, b, h])
    } else {
        let i = ba.iter().zip(bb.iter()).take_while(|(x, y)| x == y).count();
        app_n(
            c0(idx_thm),
            &[
                a,
                b,
                crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(i)),
                h,
            ],
        )
    }
}

/// `mkStringLitNeProof s₁ s₂`.
pub fn mk_string_lit_ne_proof(_m: &mut MetaM<'_>, s1: &str, s2: &str) -> MetaResult<Expr> {
    let a = Expr::lit(Literal::str_val(LString::new(s1)));
    let b = Expr::lit(Literal::str_val(LString::new(s2)));
    Ok(mk_lit_ne_proof(
        N_STR_SIZE_NE.get(),
        N_STR_IDX_NE.get(),
        a,
        b,
        s1.as_bytes(),
        s2.as_bytes(),
    ))
}

/// `mkByteArrayLitNeProof a b`.
pub fn mk_byte_array_lit_ne_proof(a: ByteArray, b: ByteArray) -> Expr {
    use lean_obj::Value as _;
    let ba = lean_obj::LByteArray::cast_ref(a.as_obj())
        .as_slice()
        .to_vec();
    let bb = lean_obj::LByteArray::cast_ref(b.as_obj())
        .as_slice()
        .to_vec();
    let ea = Expr::lit(Literal::byte_array_val(a));
    let eb = Expr::lit(Literal::byte_array_val(b));
    mk_lit_ne_proof(N_BA_SIZE_NE.get(), N_BA_IDX_NE.get(), ea, eb, &ba, &bb)
}

/// Legacy helper retained for `match_eqs` until v4.38 string-switch proof migration.
pub fn mk_string_lit_code_proof(s: &str) -> (Expr, Expr) {
    let base = Nat::small(2097152);
    let code = s.chars().rev().fold(Nat::small(0), |n, ch| {
        Nat::small(ch as usize + 1).add(&base.mul(&n))
    });
    let n = crate::data::vocab::expr::mk_raw_nat_lit(code);
    let h = app_n(
        c(N_EQ_REFL.get(), &[one()]),
        &[
            c0(&Name::str(Name::anonymous(), LString::new("Nat"))),
            n.clone(),
        ],
    );
    (n, h)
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

    #[lean_obj::lean_export("Lean.Meta.mkByteArrayLitNeProof")]
    pub fn mk_byte_array_lit_ne_proof(a: ByteArray, b: ByteArray) -> Expr {
        super::mk_byte_array_lit_ne_proof(a, b)
    }
}
