//! Ports of Lean v4.37.0's `src/Lean/Meta/HasNotBit.lean`, `src/Lean/Meta/NatTable.lean` and
//! `src/Lean/Meta/SameCtorUtils.lean` (Copyright Lean FRO, Apache 2.0) on SAFETY.md's safe API:
//! the `Nat.hasNotBit` mask terms and proofs, `Nat.ble`-indexed lookup tables, and the
//! constructor-field occurrence test. `withSharedCtorIndices` (continuation-passing, generic in
//! its result) stays compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use slean_leanobj::fx::FxHashSet;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_NAT_HAS_NOT_BIT = "Nat.hasNotBit";
    N_NAT_NE_OF_BEQ_EQ_FALSE = "Nat.ne_of_beq_eq_false";
    N_NAT_EQ_OF_BEQ_EQ_TRUE = "Nat.eq_of_beq_eq_true";
    N_EQ_REFL = "Eq.refl";
    N_BOOL = "Bool";
    N_BOOL_FALSE = "Bool.false";
    N_COND = "cond";
    N_NAT_BLE = "Nat.ble";
}

fn konst(n: &Name, us: &[Level]) -> Expr {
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

/// `mkHasNotBit e ns`.
pub fn mk_has_not_bit(e: &Expr, ns: &[Nat]) -> Expr {
    let mut mask = Nat::small(0);
    for n in ns {
        mask = mask.lor(&Nat::small(1).shiftl(n));
    }
    app_n(
        konst(N_NAT_HAS_NOT_BIT.get(), &[]),
        &[crate::data::vocab::expr::mk_raw_nat_lit(mask), e.clone()],
    )
}

/// `mkHasNotBitProof e ns`.
pub fn mk_has_not_bit_proof(m: &mut MetaM<'_>, e: &Expr, ns: &[Nat]) -> R<Expr> {
    let Some((_, lhs, rhs)) = crate::meta::match_util::match_ne_q(m, &mk_has_not_bit(e, ns))?
    else {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.mkHasNotBitProof",
            "Lean.Meta.HasNotBit",
            35,
            57,
            "unreachable code has been reached",
        );
    };
    let refl = app_n(
        konst(N_EQ_REFL.get(), &[Level::succ(Level::zero())]),
        &[konst(N_BOOL.get(), &[]), konst(N_BOOL_FALSE.get(), &[])],
    );
    Ok(app_n(
        konst(N_NAT_NE_OF_BEQ_EQ_FALSE.get(), &[]),
        &[lhs, rhs, refl],
    ))
}

/// `isHasNotBit? e`.
pub fn is_has_not_bit_q(e: &Expr) -> Option<Expr> {
    crate::meta::expr_match::safe::app_args(e, N_NAT_HAS_NOT_BIT.get(), 2).map(|a| a[1].clone())
}

/// `refutableHasNotBit? e`.
pub fn refutable_has_not_bit_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Expr>> {
    let Some(a) = crate::meta::expr_match::safe::app_args_m(m, e, N_NAT_HAS_NOT_BIT.get(), 2)
    else {
        return Ok(None);
    };
    let (mask, bit) = (a[0].clone(), a[1].clone());
    let bit2 = m.whnf(bit)?;
    if lean_types::expr_data::ExprDataApi::has_fvar(&bit2) {
        return Ok(None);
    }
    let t = app_n(konst(N_NAT_HAS_NOT_BIT.get(), &[]), &[mask, bit2]);
    let Some((_, lhs, rhs)) = crate::meta::match_util::match_ne_q(m, &t)? else {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.refutableHasNotBit?",
            "Lean.Meta.HasNotBit",
            55,
            84,
            "unreachable code has been reached",
        );
    };
    if m.is_def_eq(lhs.clone(), rhs.clone())? {
        Ok(Some(app_n(
            konst(N_NAT_EQ_OF_BEQ_EQ_TRUE.get(), &[]),
            &[
                lhs,
                rhs,
                crate::lean_globals::lean::expr::REFL_BOOL_TRUE
                    .get()
                    .clone(),
            ],
        )))
    } else {
        Ok(None)
    }
}

/// `mkNatLookupTable i type es`.
pub fn mk_nat_lookup_table(m: &mut MetaM<'_>, i: &Expr, ty: &Expr, es: &[Expr]) -> R<Expr> {
    if es.is_empty() {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.mkNatLookupTable",
            "Lean.Meta.NatTable",
            27,
            4,
            "mkNatLookupTable: expected non-empty array",
        );
    }
    let u = crate::meta::infer_type::get_level(m, ty)?;
    fn go(i: &Expr, ty: &Expr, u: &Level, es: &[Expr], start: usize, stop: usize) -> Expr {
        if start + 1 == stop {
            return es[start].clone();
        }
        let mid = (start + stop) / 2;
        let low = go(i, ty, u, es, start, mid);
        let high = go(i, ty, u, es, mid, stop);
        let cond = app_n(
            konst(N_NAT_BLE.get(), &[]),
            &[
                i.clone(),
                crate::data::vocab::expr::mk_raw_nat_lit(Nat::small(mid - 1)),
            ],
        );
        app_n(
            konst(N_COND.get(), &[u.clone()]),
            &[ty.clone(), cond, low, high],
        )
    }
    Ok(go(i, ty, &u, es, 0, es.len()))
}

/// `occursOrInType lctx e t`: some subterm of `t` is `e`, or a free variable whose type
/// mentions `e`.
pub fn occurs_or_in_type(lctx: &LocalContext, e: &Expr, t: &Expr) -> bool {
    let test = |s: &Expr| -> bool {
        if let ExprView::Fvar { fvar_id } = s.view() {
            if let Some(decl) = crate::meta::meta_basic::lctx_find(lctx, fvar_id) {
                return s == e
                    || crate::data::util::find_expr::occurs(
                        e.clone(),
                        &crate::data::vocab::local_context::ty(decl),
                    );
            }
        }
        s == e
    };
    // `t.find? go |>.isSome`: a preorder search, subterms visited once by identity.
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo = vec![t.clone()];
    while let Some(s) = todo.pop() {
        if !seen.insert(s.as_obj().addr()) {
            continue;
        }
        if test(&s) {
            return true;
        }
        match s.view() {
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// The compiled entries.
pub mod exports {

    use super::*;

    fn nats(a: &LArray<Nat>) -> Vec<Nat> {
        a.iter().cloned().collect()
    }

    pub fn mk_has_not_bit(e: Expr, ns: &LArray<Nat>) -> Expr {
        super::mk_has_not_bit(&e, &nats(ns))
    }
    #[lean_obj::lean_export("Lean.mkHasNotBitProof", boxed)]
    pub fn mk_has_not_bit_proof(m: &mut MetaM<'_>, e: Expr, ns: &LArray<Nat>) -> R<Expr> {
        super::mk_has_not_bit_proof(m, &e, &nats(ns))
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.isHasNotBit?", boxed)]
    pub fn is_has_not_bit_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_has_not_bit_q(e))
||||||| base
    /// `e` is borrowed in v4.37's compiled signature and owned before.
    #[lean_obj::lean_export("Lean.isHasNotBit?", types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn is_has_not_bit_q(e: impl std::borrow::Borrow<Expr>) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_has_not_bit_q(e.borrow()))
=======
    /// `e` is borrowed in v4.37's compiled signature and owned before.
    pub fn is_has_not_bit_q(e: impl std::borrow::Borrow<Expr>) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_has_not_bit_q(e.borrow()))
>>>>>>> main
    }
    #[lean_obj::lean_export("Lean.refutableHasNotBit?", boxed)]
    pub fn refutable_has_not_bit_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::refutable_has_not_bit_q(m, &e)?,
        ))
    }
    #[lean_obj::lean_export("Lean.mkNatLookupTable", boxed)]
    pub fn mk_nat_lookup_table(m: &mut MetaM<'_>, i: Expr, ty: Expr, es: &LArray<Expr>) -> R<Expr> {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::mk_nat_lookup_table(m, &i, &ty, &es)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1", module = "Lean.Meta.NatTable")] pub c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1" = {
        c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_26()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_0 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_1 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_10 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_10" = { s("omega") } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_2 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_26 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_26" = {
        let v2124_x_1 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let v2124_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_9();
        let v2124_x_3 = boxed(2);
        let v2125_x_1 = ctor(1, [v2124_x_3.clone(), v2124_x_2.clone(), v2124_x_1.clone()], 0).finish();
        let v2125_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let v2126_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2125_x_2.clone()).push(v2125_x_1.clone()));
        let v2123_x_1 = s("optConfig");
        let v2123_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_2();
        let v2123_x_3 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_1();
        let v2123_x_4 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_0();
        let v2126_x_2 = f_l_lean_name_mkstr4(v2123_x_4.clone(), v2123_x_3.clone(), v2123_x_2.clone(), v2123_x_1.clone());
        let v2126_x_3 = boxed(2);
        let v2127_x_1 = ctor(1, [v2126_x_3.clone(), v2126_x_2.clone(), v2126_x_1.clone()], 0).finish();
        let v2120_x_1 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_10();
        let v2121_x_1 = f_l_lean_mkatom(v2120_x_1.clone());
        let v2121_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let v2127_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2121_x_2.clone()).push(v2121_x_1.clone()));
        let v2128_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2127_x_2.clone()).push(v2127_x_1.clone()));
        let v2119_x_1 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_10();
        let v2119_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_2();
        let v2119_x_3 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_1();
        let v2119_x_4 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_0();
        let v2128_x_2 = f_l_lean_name_mkstr4(v2119_x_4.clone(), v2119_x_3.clone(), v2119_x_2.clone(), v2119_x_1.clone());
        let v2128_x_3 = boxed(2);
        let v2129_x_1 = ctor(1, [v2128_x_3.clone(), v2128_x_2.clone(), v2128_x_1.clone()], 0).finish();
        let v2129_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let v2130_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2129_x_2.clone()).push(v2129_x_1.clone()));
        let v2130_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_9();
        let v2130_x_3 = boxed(2);
        let v2131_x_1 = ctor(1, [v2130_x_3.clone(), v2130_x_2.clone(), v2130_x_1.clone()], 0).finish();
        let v2131_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let v2132_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2131_x_2.clone()).push(v2131_x_1.clone()));
        let v2137_x_1 = s("tacticSeq1Indented");
        let v2137_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_2();
        let v2137_x_3 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_1();
        let v2137_x_4 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_0();
        let v2132_x_2 = f_l_lean_name_mkstr4(v2137_x_4.clone(), v2137_x_3.clone(), v2137_x_2.clone(), v2137_x_1.clone());
        let v2132_x_3 = boxed(2);
        let v2133_x_1 = ctor(1, [v2132_x_3.clone(), v2132_x_2.clone(), v2132_x_1.clone()], 0).finish();
        let v2133_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2133_x_2.clone()).push(v2133_x_1.clone()));
        let v2135_x_1 = s("tacticSeq");
        let v2135_x_2 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_2();
        let v2135_x_3 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_1();
        let v2135_x_4 = c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v2135_x_4.clone(), v2135_x_3.clone(), v2135_x_2.clone(), v2135_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_5 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_9 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_1._closed_9" = {
        let x_1 = s("null");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_3", module = "Lean.Meta.NatTable")] pub c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_3 "_private.Lean.Meta.NatTable.0.Lean.mkNatLookupTable._auto_3" = {
        c_l_private_lean_meta_nattable_0_lean_mknatlookuptable_auto_1_closed_26()
    } }
}
