//! Lean/ToExpr.lean: `Name.toExprAux`, the `ToExpr Name` instance's expression (a `Name.mkStrN`
//! application for up to eight string components, else `Name.str`/`Name.num` applications).

use super::expr::{mk_app_n, mk_app2, mk_const, mk_nat_lit, mk_str_lit};
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

fn c(s: &str) -> Expr {
    mk_const(super::closed::mk_name(s), List::nil())
}
/// `Name.toExprAux.isSimple n sz`.
fn is_simple(n: &Name, sz: usize) -> bool {
    match n.view() {
        NameView::Anonymous => 0 < sz && sz <= 8,
        NameView::Str { pre, .. } => is_simple(pre, sz + 1),
        _ => false,
    }
}
/// `Name.toExprAux.go`.
fn go(n: &Name) -> Expr {
    match n.view() {
        NameView::Str { pre, str } => mk_app2(c("Lean.Name.str"), go(pre), mk_str_lit(str.clone())),
        NameView::Num { pre, i } => mk_app2(c("Lean.Name.num"), go(pre), mk_nat_lit(i.clone())),
        _ => c("Lean.Name.anonymous"),
    }
}
/// `Name.toExprAux n`.
pub fn name_to_expr_aux(n: Name) -> Expr {
    let n = &n;
    if !is_simple(n, 0) {
        return go(n);
    }
    // `mkStr n 0 #[]`: the components pushed innermost-last, then reversed.
    let mut args: Vec<Expr> = Vec::new();
    let mut cur = n;
    while let NameView::Str { pre, str } = cur.view() {
        args.push(mk_str_lit(str.clone()));
        cur = pre;
    }
    let f = mk_const(
        Name::str(
            super::closed::mk_name("Lean.Name"),
            LString::new(&format!("mkStr{}", args.len())),
        ),
        List::nil(),
    );
    args.reverse();
    mk_app_n(f, &LArray::from_vec(args))
}

/// `instToExprInt.mkNat n`: `@OfNat.ofNat Int (rawNatLit n) (instOfNat (rawNatLit n))`.
pub fn inst_to_expr_int_mk_nat(n: lean_obj::Nat) -> lean_types::lean::expr::Expr {
    use crate::vocab::expr::{mk_app3, mk_const, mk_raw_nat_lit};
    let name = |s: &str| {
        s.split('.')
            .fold(lean_types::init::prelude::Name::anonymous(), |n, p| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(p))
            })
    };
    let zero = lean_calls::lean::level::LEVEL_ZERO.get().clone();
    let r = mk_raw_nat_lit(n);
    let of_nat = mk_const(name("OfNat.ofNat"), lean_types::List::from_vec(vec![zero]));
    let int = mk_const(name("Int"), lean_types::List::nil());
    let inst = lean_types::lean::expr::Expr::app(
        mk_const(name("instOfNat"), lean_types::List::nil()),
        r.clone(),
    );
    mk_app3(of_nat, int, r, inst)
}

/// Lean/ToExpr.lean's instances of the parametric types and the `mkNat`/`mkInt` helpers of the
/// signed integers and `Rat`. An instance's `toExpr` is a closure of the instance's compiled
/// lambda (`_lam_0`, exported from here) over the instance's arguments, as Lean builds it.
pub mod instances {
    use super::super::expr::{mk_app, mk_app_b, mk_app2, mk_app3, mk_app4, mk_nat_lit};
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Int, LeanLazy, Nat, Obj, Value};
    use lean_types::lean::level::Level;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    use lean_types::lean::to_level::{ToLevel, ToLevelApi};

    lean_obj::import! {
        /// `instToExprArrayOfToLevel`'s `toExpr`, over `toLevel.{u}`, the element type and the
        /// element instance.
        pap fn array_lam_0_pap(u: Obj, ty: Obj, inst: Obj) -> Closure = "l_Lean_instToExprArrayOfToLevel___redArg___lam__0" / 4;
        /// `instToExprProdOfToLevel`'s `toExpr`, over the levels, the components' `toExpr` and
        /// types.
        pap fn prod_lam_0_pap(v: Obj, u: Obj, to_expr_a: Obj, to_expr_b: Obj, ty_a: Obj, ty_b: Obj) -> Closure = "l_Lean_instToExprProdOfToLevel___redArg___lam__0" / 7;
        /// `instToExprFin n`'s `toExpr`, over `n`.
        pap fn fin_lam_0_pap(n: Obj) -> Closure = "l_Lean_instToExprFin___lam__0" / 2;
        /// `instToExprBitVec n`'s `toExpr`, over `n`.
        pap fn bit_vec_lam_0_pap(n: Obj) -> Closure = "l_Lean_instToExprBitVec___lam__0" / 2;
    }

    fn name(s: &str) -> Name {
        super::super::closed::mk_name(s)
    }
    fn konst(s: &str) -> Expr {
        mk_const(name(s), List::nil())
    }
    /// `.const n [0]` (one universe, `Level.ofNat 0`).
    fn konst0(s: &str) -> Expr {
        mk_const(name(s), List::cons(Level::zero(), List::nil()))
    }
    fn levels(us: &[&Level]) -> List<Level> {
        us.iter()
            .rev()
            .fold(List::nil(), |acc, u| List::cons((*u).clone(), acc))
    }

    // The closed terms (spec 002 FR16): built once.
    static OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst0("OfNat.ofNat"));
    static NEG: LeanLazy<Expr> = LeanLazy::new(|| konst0("Neg.neg"));
    static C_FIN: LeanLazy<Expr> = LeanLazy::new(|| konst("Fin"));
    static FIN_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Fin.instOfNat"));
    static NAT_INST_NE_ZERO_SUCC: LeanLazy<Expr> = LeanLazy::new(|| konst("Nat.instNeZeroSucc"));
    static C_BIT_VEC: LeanLazy<Expr> = LeanLazy::new(|| konst("BitVec"));
    static BIT_VEC_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("BitVec.ofNat"));
    static C_RAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Rat"));
    static RAT_INST_NEG: LeanLazy<Expr> = LeanLazy::new(|| konst("Rat.instNeg"));
    static RAT_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Rat.instOfNat"));
    static C_INT8: LeanLazy<Expr> = LeanLazy::new(|| konst("Int8"));
    static INT8_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Int8.instOfNat"));
    static C_INT16: LeanLazy<Expr> = LeanLazy::new(|| konst("Int16"));
    static INT16_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Int16.instOfNat"));
    static C_INT32: LeanLazy<Expr> = LeanLazy::new(|| konst("Int32"));
    static INT32_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Int32.instOfNat"));
    static C_INT64: LeanLazy<Expr> = LeanLazy::new(|| konst("Int64"));
    static INT64_INST_OF_NAT: LeanLazy<Expr> = LeanLazy::new(|| konst("Int64.instOfNat"));
    static N_LIST_TO_ARRAY: LeanLazy<Name> = LeanLazy::new(|| name("List.toArray"));
    static N_LIST_NIL: LeanLazy<Name> = LeanLazy::new(|| name("List.nil"));
    static N_LIST_CONS: LeanLazy<Name> = LeanLazy::new(|| name("List.cons"));
    static N_ARRAY: LeanLazy<Name> = LeanLazy::new(|| name("Array"));
    static N_PROD: LeanLazy<Name> = LeanLazy::new(|| name("Prod"));
    static N_PROD_MK: LeanLazy<Name> = LeanLazy::new(|| name("Prod.mk"));

    /// `mkApp3 (.const ``OfNat.ofNat [0]) ty r (.app inst r)` with `r := mkRawNatLit n`: the
    /// numeral `n` of the type `ty` (its `OfNat` instance `inst`).
    fn of_nat_lit(ty: &Expr, inst: &Expr, n: Nat) -> Expr {
        let r = super::super::expr::mk_raw_nat_lit(n);
        mk_app3(
            OF_NAT.get().clone(),
            ty.clone(),
            r.clone(),
            mk_app(inst.clone(), r),
        )
    }

    /// `List.toExprAux nilFn consFn as` (private): `consFn (toExpr a) (…)` over the list.
    pub fn list_to_expr_aux(
        inst: &ToExpr<Obj>,
        nil_fn: &Expr,
        cons_fn: &Expr,
        xs: &List<Obj>,
    ) -> Expr {
        let f = Closure::cast_ref(inst.to_expr());
        let items: Vec<Obj> = xs.iter().cloned().collect();
        items.into_iter().rev().fold(nil_fn.clone(), |acc, a| {
            mk_app2(cons_fn.clone(), Expr::from_obj(f.apply1(a)), acc)
        })
    }

    /// `toExpr xs` of the `List` instance at level `u` and element type `ty`.
    fn list_to_expr(u: &Level, ty: &Expr, inst: &ToExpr<Obj>, xs: &List<Obj>) -> Expr {
        let us = levels(&[u]);
        let nil_fn = mk_app(mk_const(N_LIST_NIL.get().clone(), us.clone()), ty.clone());
        let cons_fn = mk_app(mk_const(N_LIST_CONS.get().clone(), us), ty.clone());
        list_to_expr_aux(inst, &nil_fn, &cons_fn, xs)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `instToExprArrayOfToLevel`'s `toExpr as`: `mkApp2 (mkConst ``List.toArray [u]) type
        /// (toExpr as.toList)`.
        pub fn array_lam_0(u: Obj, ty: Obj, inst: Obj, xs: Obj) -> Obj {
            let (u, ty, inst, xs) = (
                Level::from_obj(u),
                Expr::from_obj(ty),
                ToExpr::<Obj>::from_obj(inst),
                lean_obj::LArray::<Obj>::from_obj(xs),
            );
            let to_array = mk_const(N_LIST_TO_ARRAY.get().clone(), levels(&[&u]));
            let list = List::from_vec(xs.iter().cloned().collect());
            mk_app_b(to_array, ty.clone(), list_to_expr(&u, &ty, &inst, &list)).into_obj()
        }

        /// `instToExprProdOfToLevel`'s `toExpr ⟨a, b⟩`: `mkApp4 (mkConst ``Prod.mk [u, v]) αType
        /// βType (toExpr a) (toExpr b)`.
        pub fn prod_lam_0(
            v: Obj,
            u: Obj,
            to_expr_a: Obj,
            to_expr_b: Obj,
            ty_a: Obj,
            ty_b: Obj,
            p: Obj,
        ) -> Obj {
            let (v, u, ty_a, ty_b) = (
                Level::from_obj(v),
                Level::from_obj(u),
                Expr::from_obj(ty_a),
                Expr::from_obj(ty_b),
            );
            let p = lean_types::Prod::<Obj, Obj>::from_obj(p);
            let f = mk_const(N_PROD_MK.get().clone(), levels(&[&u, &v]));
            let a = Expr::from_obj(Closure::cast_ref(&to_expr_a).apply1(p.fst().clone()));
            let b = Expr::from_obj(Closure::cast_ref(&to_expr_b).apply1(p.snd().clone()));
            mk_app4(f, ty_a, ty_b, a, b).into_obj()
        }

        /// `instToExprFin n`'s `toExpr a`.
        pub fn fin_lam_0(n: Obj, a: Obj) -> Obj {
            let (n, a) = (Nat::from_obj(n), Nat::from_obj(a));
            let r = super::super::super::expr::mk_raw_nat_lit(a);
            let n_lit = mk_nat_lit(n.clone());
            let ty = mk_app(C_FIN.get().clone(), n_lit.clone());
            let pred = mk_nat_lit(n.sub(&Nat::small(1)));
            let inst = mk_app3(
                FIN_INST_OF_NAT.get().clone(),
                n_lit,
                mk_app(NAT_INST_NE_ZERO_SUCC.get().clone(), pred),
                r.clone(),
            );
            mk_app3(OF_NAT.get().clone(), ty, r, inst).into_obj()
        }

        /// `instToExprBitVec n`'s `toExpr a`: `mkApp2 (.const ``BitVec.ofNat []) (toExpr n)
        /// (toExpr a.toNat)`.
        pub fn bit_vec_lam_0(n: Obj, a: Obj) -> Obj {
            let (n, a) = (Nat::from_obj(n), Nat::from_obj(a));
            mk_app_b(BIT_VEC_OF_NAT.get().clone(), mk_nat_lit(n), mk_nat_lit(a)).into_obj()
        }
    }

    /// `instToExprArrayOfToLevel` (`_redArg`: `toLevel.{u}` and the element instance).
    pub fn inst_to_expr_array_of_to_level(
        u: ToLevel,
        inst: ToExpr<Obj>,
    ) -> ToExpr<lean_obj::LArray<Obj>> {
        let u = u.to_level().clone();
        let ty = inst.to_type_expr().clone();
        let to_expr = array_lam_0_pap(u.clone().into_obj(), ty.clone().into_obj(), inst.into_obj());
        let type_expr = mk_app(mk_const(N_ARRAY.get().clone(), levels(&[&u])), ty);
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprProdOfToLevel` (`_redArg`).
    pub fn inst_to_expr_prod_of_to_level(
        u: ToLevel,
        v: ToLevel,
        inst_a: ToExpr<Obj>,
        inst_b: ToExpr<Obj>,
    ) -> ToExpr<lean_types::Prod<Obj, Obj>> {
        let (u, v) = (u.to_level().clone(), v.to_level().clone());
        let (ty_a, ty_b) = (inst_a.to_type_expr().clone(), inst_b.to_type_expr().clone());
        let to_expr = prod_lam_0_pap(
            v.clone().into_obj(),
            u.clone().into_obj(),
            inst_a.to_expr().clone(),
            inst_b.to_expr().clone(),
            ty_a.clone().into_obj(),
            ty_b.clone().into_obj(),
        );
        let type_expr = mk_app_b(
            mk_const(N_PROD.get().clone(), levels(&[&u, &v])),
            ty_a,
            ty_b,
        );
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprFin n`.
    pub fn inst_to_expr_fin(n: Nat) -> ToExpr<lean_types::init::prelude::Fin> {
        let to_expr = fin_lam_0_pap(n.clone().into_obj());
        let type_expr = mk_app(C_FIN.get().clone(), mk_nat_lit(n));
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprBitVec n`.
    pub fn inst_to_expr_bit_vec(n: Nat) -> ToExpr<lean_types::init::prelude::BitVec> {
        let to_expr = bit_vec_lam_0_pap(n.clone().into_obj());
        let type_expr = mk_app(C_BIT_VEC.get().clone(), mk_nat_lit(n));
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprRat.mkNat n`.
    pub fn rat_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_RAT.get(), RAT_INST_OF_NAT.get(), n)
    }

    /// `instToExprRat.mkInt i`.
    pub fn rat_mk_int(i: &Int) -> Expr {
        if Int::from_i64(0) <= *i {
            rat_mk_nat(i.to_nat())
        } else {
            mk_app3(
                NEG.get().clone(),
                C_RAT.get().clone(),
                RAT_INST_NEG.get().clone(),
                rat_mk_nat(i.neg().to_nat()),
            )
        }
    }

    /// `instToExprInt8.mkNat n`.
    pub fn int8_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT8.get(), INT8_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt16.mkNat n`.
    pub fn int16_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT16.get(), INT16_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt32.mkNat n`.
    pub fn int32_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT32.get(), INT32_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt64.mkNat n`.
    pub fn int64_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT64.get(), INT64_INST_OF_NAT.get(), n)
    }
}

/// The entries of the private helper.
pub mod to_expr_entries {
    use super::*;
    use lean_obj::Obj;
    use lean_types::lean::to_expr::ToExpr;

    pub fn list_to_expr_aux(
        inst: ToExpr<Obj>,
        nil_fn: &Expr,
        cons_fn: Expr,
        xs: List<Obj>,
    ) -> Expr {
        super::instances::list_to_expr_aux(&inst, nil_fn, &cons_fn, &xs)
    }

    pub fn rat_mk_int(i: &lean_obj::Int) -> Expr {
        super::instances::rat_mk_int(i)
    }
}
