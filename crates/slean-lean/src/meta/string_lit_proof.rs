//! Port of Lean v4.36.0's `src/Lean/Meta/StringLitProof.lean` (Copyright Lean FRO, Apache 2.0)
//! on SAFETY.md's safe API: `mkStringLitNeProof`, a kernel-checkable proof that two different
//! string literals are different, through their character lists (`String.ofList_injective`): a
//! differing character's code, or the list tail past the shorter string.

#![forbid(unsafe_code)]

use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;

use lean_obj::LString;

// Used up to v4.36 only (the ports below are held on v4.37).
use lean_obj::Nat;

use crate::core::rt::views::*;

crate::static_name! {
    N_CHAR = "Char";
    N_CHAR_OF_NAT = "Char.ofNat";
    N_CHAR_TO_NAT = "Char.toNat";
    N_CHAR_INST_INHABITED = "Char.instInhabited";
    N_LIST = "List";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_LIST_GET_INTERNAL = "List.get!Internal";
    N_LIST_DROP = "List.drop";
    N_LIST_CONS_NE_NIL = "List.cons_ne_nil";
    N_EQ = "Eq";
    N_NAT = "Nat";
    N_CONGR_ARG = "congrArg";
    N_NAT_NE_OF_BEQ_EQ_FALSE = "Nat.ne_of_beq_eq_false";
    N_FALSE = "Bool.false";
    N_MT = "mt";
    N_NE_SYMM = "Ne.symm";
    N_STRING = "String";
    N_STRING_OF_LIST = "String.ofList";
    N_STRING_OF_LIST_INJECTIVE = "String.ofList_injective";
    N_L = "l";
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

/// `mkStringLitNeProof s₁ s₂`.
pub fn mk_string_lit_ne_proof(m: &mut MetaM<'_>, s1: &str, s2: &str) -> MetaResult<Expr> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        let l1: Vec<char> = s1.chars().collect();
        let l2: Vec<char> = s2.chars().collect();
        let l1e = list_char_to_expr(&l1);
        let l2e = list_char_to_expr(&l2);
        let char_const = c0(N_CHAR.get());
        let list_char_ty = Expr::app(c(N_LIST.get(), &[Level::zero()]), char_const.clone());
        let min_len = l1.len().min(l2.len());
        let diff_idx = (0..min_len).find(|&i| l1[i] != l2[i]).unwrap_or(min_len);
        let eq1 = |a: Expr, b: Expr, t: Expr| app_n(c(N_EQ.get(), &[one()]), &[t, a, b]);
        let list_eq = eq1(l1e.clone(), l2e.clone(), list_char_ty.clone());
        let list_ne_proof = if diff_idx < min_len {
            let inhab = c0(N_CHAR_INST_INHABITED.get());
            let nat_const = c0(N_NAT.get());
            let i_expr = crate::data::vocab::expr::mk_nat_lit(Nat::small(diff_idx));
            let get = |l: Expr| {
                Expr::app(
                    c0(N_CHAR_TO_NAT.get()),
                    app_n(
                        c(N_LIST_GET_INTERNAL.get(), &[Level::zero()]),
                        &[char_const.clone(), inhab.clone(), l, i_expr.clone()],
                    ),
                )
            };
            let proj_fn = Expr::lam(
                N_L.get().clone(),
                list_char_ty.clone(),
                get(Expr::bvar(Nat::small(0))),
                BinderInfo::Default,
            );
            let p1 = get(l1e.clone());
            let p2 = get(l2e.clone());
            let proj_eq = eq1(p1.clone(), p2.clone(), nat_const.clone());
            let congr = app_n(
                c(N_CONGR_ARG.get(), &[one(), one()]),
                &[
                    list_char_ty.clone(),
                    nat_const,
                    l1e.clone(),
                    l2e.clone(),
                    proj_fn,
                ],
            );
            let refl = crate::meta::app_builder::mk_eq_refl(m, c0(N_FALSE.get()))?;
            let proj_ne = app_n(c0(N_NAT_NE_OF_BEQ_EQ_FALSE.get()), &[p1, p2, refl]);
            app_n(c0(N_MT.get()), &[list_eq.clone(), proj_eq, congr, proj_ne])
        } else {
            let n_expr = crate::data::vocab::expr::mk_nat_lit(Nat::small(min_len));
            let drop = |l: Expr| {
                app_n(
                    c(N_LIST_DROP.get(), &[Level::zero()]),
                    &[char_const.clone(), n_expr.clone(), l],
                )
            };
            let drop_fn = Expr::lam(
                N_L.get().clone(),
                list_char_ty.clone(),
                drop(Expr::bvar(Nat::small(0))),
                BinderInfo::Default,
            );
            let d1 = drop(l1e.clone());
            let d2 = drop(l2e.clone());
            let drop_eq = eq1(d1, d2, list_char_ty.clone());
            let congr = app_n(
                c(N_CONGR_ARG.get(), &[one(), one()]),
                &[
                    list_char_ty.clone(),
                    list_char_ty.clone(),
                    l1e.clone(),
                    l2e.clone(),
                    drop_fn,
                ],
            );
            let dropped: &[char] = if l1.len() <= l2.len() {
                &l2[min_len..]
            } else {
                &l1[min_len..]
            };
            // `dropped.head!`/`dropped.tail!`: the strings differ, so the longer one has a character left.
            let (hd, tl) = match dropped.split_first() {
                Some((h, t)) => (*h, t),
                None => ('A', &[][..]),
            };
            let hd_e = char_to_expr(hd);
            let tl_e = list_char_to_expr(tl);
            let cons_ne_nil = app_n(
                c(N_LIST_CONS_NE_NIL.get(), &[Level::zero()]),
                &[char_const.clone(), hd_e.clone(), tl_e.clone()],
            );
            let drop_ne = if l1.len() <= l2.len() {
                app_n(
                    c(N_NE_SYMM.get(), &[one()]),
                    &[
                        list_char_ty.clone(),
                        app_n(
                            c(N_LIST_CONS.get(), &[Level::zero()]),
                            &[char_const.clone(), hd_e, tl_e],
                        ),
                        Expr::app(c(N_LIST_NIL.get(), &[Level::zero()]), char_const.clone()),
                        cons_ne_nil,
                    ],
                )
            } else {
                cons_ne_nil
            };
            app_n(c0(N_MT.get()), &[list_eq.clone(), drop_eq, congr, drop_ne])
        };
        let str_ty = c0(N_STRING.get());
        let str_eq = eq1(
            Expr::app(c0(N_STRING_OF_LIST.get()), l1e.clone()),
            Expr::app(c0(N_STRING_OF_LIST.get()), l2e.clone()),
            str_ty,
        );
        Ok(app_n(
            c0(N_MT.get()),
            &[
                str_eq,
                list_eq,
                app_n(c0(N_STRING_OF_LIST_INJECTIVE.get()), &[l1e, l2e]),
                list_ne_proof,
            ],
        ))
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.mkStringLitNeProof", boxed)]
    pub fn mk_string_lit_ne_proof(m: &mut MetaM<'_>, s1: LString, s2: LString) -> MetaResult<Expr> {
        super::mk_string_lit_ne_proof(m, s1.as_str(), s2.as_str())
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.Lean.Meta.mkStringLitNeProof.spec_1._redArg._boxed_const_1", module = "Lean.Meta.StringLitProof")] pub c_l_private_init_data_range_basic_0_std_legacy_range_forin_x27_loop_at_00lean_meta_mkstringlitneproof_spec_1_redarg_boxed_const_1 "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_.Lean.Meta.mkStringLitNeProof.spec_1._redArg._boxed_const_1" = {
        let x_1 = 65u32;
        boxed(x_1 as usize)
    } }
}
