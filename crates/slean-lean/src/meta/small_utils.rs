//! Ports of Lean v4.36.0's `src/Lean/Meta/HasNotBit.lean`, `src/Lean/Meta/NatTable.lean` and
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

/// `occursInCtorTypeMask ctorName`.
pub fn occurs_in_ctor_type_mask(m: &mut MetaM<'_>, ctor_name: &Name) -> R<Vec<bool>> {
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _,
    };
    // `getConstInfoCtor ctorName`.
    let Some(cinfo) = crate::meta::imports::environment_find_q(&m.env(), ctor_name) else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, ctor_name.clone())
            .map(|_| unreachable!("a throw returned"));
    };
    let ctor = match cinfo.view() {
        ConstantInfoView::CtorInfo { val } => val.clone(),
        _ => {
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            );
            return crate::meta::imports::throw_error_meta(m, msg);
        }
    };
    let num_params = ctor.num_params().to_u64().unwrap_or(0) as usize;
    let num_fields = ctor.num_fields().to_u64().unwrap_or(0) as usize;
    let ty = ctor.to_constant_val().r#type().clone();
    m.forall_telescope_reducing_aux(ty, Some(num_params), false, false, |m, _, ctor_ret| {
        m.forall_telescope_reducing_aux(
            ctor_ret,
            Some(num_fields),
            false,
            false,
            |m, ys, ctor_ret| {
                let ctor_ret = m.whnf(ctor_ret)?;
                let ctor_ret =
                    crate::meta::transform::exports::beta_reduce(m.core_mut(), ctor_ret)?;
                let lctx = m.lctx().clone();
                Ok(ys
                    .iter()
                    .map(|y| occurs_or_in_type(&lctx, y, &ctor_ret))
                    .collect())
            },
        )
    })
}

/// `withSharedCtorIndices.go zs2 mask todo acc` (`assert!` with Lean's text and position).
#[allow(clippy::too_many_arguments)]
fn with_shared_ctor_indices_go(
    m: &mut MetaM<'_>,
    ctor: &Expr,
    mut zs2: Vec<Expr>,
    mask: &[bool],
    todo: &[Expr],
    mut acc: Vec<Expr>,
    k: &lean_obj::Obj,
    indices: &LArray<Expr>,
    zs: &[Expr],
) -> R<lean_obj::Obj> {
    match (mask.split_first(), todo.split_first()) {
        (Some((true, mask2)), Some((z, todo2))) => {
            zs2.push(z.clone());
            with_shared_ctor_indices_go(m, ctor, zs2, mask2, todo2, acc, k, indices, zs)
        }
        (Some((false, mask2)), Some((_, todo2))) => {
            use lean_types::init::prelude::InhabitedApi as _;
            let app = zs2
                .iter()
                .fold(ctor.clone(), |f, z| Expr::app(f, z.clone()));
            let t = m.infer_type(app)?;
            let t = crate::meta::meta_basic::exports::whnf_forall(m, t)?;
            let ExprView::ForallE {
                binder_name,
                binder_type,
                ..
            } = t.view()
            else {
                let _: Nat = lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
                    lean_obj::LString::new(
                        "PANIC at Lean.Meta.withSharedCtorIndices.go Lean.Meta.SameCtorUtils:91:8: assertion violation: t.isForall\n        ",
                    ),
                );
                return Err(
                    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone(),
                );
            };
            let n = slean_init::core_data::init::meta::defs::name_append_after(
                binder_name.clone(),
                lean_obj::LString::new("'"),
            );
            let d = binder_type.clone();
            m.with_local_decl(
                n,
                lean_types::lean::expr::BinderInfo::Default,
                d,
                |m, z2| {
                    zs2.push(z2.clone());
                    acc.push(z2);
                    with_shared_ctor_indices_go(m, ctor, zs2, mask2, todo2, acc, k, indices, zs)
                },
            )
        }
        _ => <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k.clone())
            .call(
                m,
                vec![
                    LArray::from_vec(acc).into_obj(),
                    indices.clone().into_obj(),
                    LArray::from_vec(zs.to_vec()).into_obj(),
                    LArray::from_vec(zs2).into_obj(),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj),
    }
}

/// `withSharedCtorIndices ctor k`: in the constructor type's telescope, its result reduced
/// (`whnf`, `Core.betaReduce`) gives the inductive's indices; the fields that occur in the
/// result type are shared, the others get a primed copy; `k` gets the fields followed by the
/// copies, the indices, the fields and the second application's fields.
pub fn with_shared_ctor_indices(
    m: &mut MetaM<'_>,
    ctor: Expr,
    k: lean_obj::Obj,
) -> R<lean_obj::Obj> {
    use lean_types::lean::declaration::InductiveValApi as _;
    let ctor_type = m.infer_type(ctor.clone())?;
    m.forall_telescope_reducing(ctor_type, false, false, |m, zs, ctor_ret| {
        let ctor_ret = m.whnf(ctor_ret)?;
        let ctor_ret = crate::meta::transform::beta_reduce(m.inner_mut(), &ctor_ret)?;
        let ind_name = crate::data::vocab::expr::const_name_bang(
            &crate::data::vocab::expr::get_app_fn(&ctor_ret),
        );
        let ind = match crate::meta::imports::environment_find_q(&m.env(), &ind_name)
            .as_ref()
            .map(|c| c.view())
        {
            Some(lean_types::lean::declaration::ConstantInfoView::InductInfo { val }) => {
                val.clone()
            }
            _ => {
                return crate::meta::imports::throw_error_meta(
                    m,
                    crate::m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(
                            ind_name.clone(),
                            false
                        ),
                        "` is not an inductive type"
                    ),
                );
            }
        };
        let indices = crate::data::vocab::expr_odb::entries::get_app_args_n(
            ctor_ret,
            ind.num_indices().clone(),
        );
        let ctor_name =
            crate::data::vocab::expr::const_name_bang(&crate::data::vocab::expr::get_app_fn(&ctor));
        let mask = occurs_in_ctor_type_mask(m, &ctor_name)?;
        // `go #[] mask.toList zs.toList zs`: the copies are appended to the fields.
        with_shared_ctor_indices_go(
            m,
            &ctor,
            Vec::new(),
            &mask,
            zs,
            zs.to_vec(),
            &k,
            &indices,
            zs,
        )
    })
}

/// The compiled entries.
pub mod exports {

    /// `withSharedCtorIndices ctor k`.
    #[lean_obj::lean_export("Lean.Meta.withSharedCtorIndices", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_shared_ctor_indices(
        m: &mut MetaM<'_>,
        ctor: Expr,
        k: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        super::with_shared_ctor_indices(m, ctor, k)
    }
    use super::*;

    fn nats(a: &LArray<Nat>) -> Vec<Nat> {
        a.iter().cloned().collect()
    }

    #[lean_obj::lean_export("Lean.mkHasNotBit", boxed)]
    pub fn mk_has_not_bit(e: Expr, ns: &LArray<Nat>) -> Expr {
        super::mk_has_not_bit(&e, &nats(ns))
    }
    #[lean_obj::lean_export("Lean.mkHasNotBitProof", boxed)]
    pub fn mk_has_not_bit_proof(m: &mut MetaM<'_>, e: Expr, ns: &LArray<Nat>) -> R<Expr> {
        super::mk_has_not_bit_proof(m, &e, &nats(ns))
    }
    /// `e` is borrowed in v4.37's compiled signature and owned before.
    #[lean_obj::lean_export("Lean.isHasNotBit?", types(x0 = "lean_types::lean::expr::Expr"))]
    pub fn is_has_not_bit_q(e: impl std::borrow::Borrow<Expr>) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::is_has_not_bit_q(e.borrow()))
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
    #[lean_obj::lean_export("Lean.Meta.occursOrInType", boxed)]
    pub fn occurs_or_in_type(lctx: LocalContext, e: Expr, t: &Expr) -> bool {
        super::occurs_or_in_type(&lctx, &e, t)
    }
    #[lean_obj::lean_export("Lean.Meta.occursInCtorTypeMask", boxed)]
    pub fn occurs_in_ctor_type_mask(
        m: &mut MetaM<'_>,
        ctor_name: Name,
    ) -> R<LArray<lean_types::Boxed<bool>>> {
        Ok(LArray::from_vec(
            super::occurs_in_ctor_type_mask(m, &ctor_name)?
                .into_iter()
                .map(lean_types::Boxed::new)
                .collect(),
        ))
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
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
