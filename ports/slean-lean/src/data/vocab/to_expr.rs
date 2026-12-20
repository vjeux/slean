//! Lean/ToExpr.lean: `Name.toExprAux`, the `ToExpr Name` instance's expression (a `Name.mkStrN`
//! application for up to eight string components, else `Name.str`/`Name.num` applications).

use super::expr::{mk_app_n, mk_app2, mk_const, mk_nat_lit, mk_str_lit};
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `Name.toExprAux.go`'s and `mkStr`'s closed terms (spec 002 FR16): built once, as the compiled
/// code's `_closed_N` are (a per-call `mkConst` of a parsed name is what made these entries cost
/// +13 G instructions on core/omega, oracle Dec 10).
static NAME_STR: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| mk_const(super::closed::mk_name("Lean.Name.str"), List::nil()));
static NAME_NUM: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| mk_const(super::closed::mk_name("Lean.Name.num"), List::nil()));
static NAME_ANONYMOUS: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    mk_const(super::closed::mk_name("Lean.Name.anonymous"), List::nil())
});
static N_LEAN_NAME: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| super::closed::mk_name("Lean.Name"));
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
        NameView::Str { pre, str } => {
            mk_app2(NAME_STR.get().clone(), go(pre), mk_str_lit(str.clone()))
        }
        NameView::Num { pre, i } => mk_app2(NAME_NUM.get().clone(), go(pre), mk_nat_lit(i.clone())),
        _ => NAME_ANONYMOUS.get().clone(),
    }
}
/// `Name.toExprAux n`.
#[lean_obj::lean_export("_private.Lean.ToExpr.0.Lean.Name.toExprAux")]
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
            N_LEAN_NAME.get().clone(),
            LString::new(&format!("mkStr{}", args.len())),
        ),
        List::nil(),
    );
    args.reverse();
    mk_app_n(f, &LArray::from_vec(args))
}

/// `Name.toExprAux`'s `where` helpers at their compiled signatures (spec 004).
pub mod aux_entries {
    use super::*;
    use lean_obj::Nat;

    /// `Name.toExprAux.isSimple n sz`.
    #[lean_obj::lean_export("_private.Lean.ToExpr.0.Lean.Name.toExprAux.isSimple", boxed)]
    pub fn is_simple_e(n: &Name, sz: Nat) -> bool {
        // A size past `usize` only grows: `sz ≤ 8` fails at the anonymous root.
        match sz.to_u64() {
            Some(s) if s <= 8 => is_simple(n, s as usize),
            _ => false,
        }
    }
    /// `Name.toExprAux.go n`.
    #[lean_obj::lean_export("_private.Lean.ToExpr.0.Lean.Name.toExprAux.go")]
    pub fn go_e(n: Name) -> Expr {
        go(&n)
    }
    /// `Name.toExprAux.mkStr n sz args`.
    #[lean_obj::lean_export("_private.Lean.ToExpr.0.Lean.Name.toExprAux.mkStr")]
    pub fn mk_str_e(n: Name, sz: Nat, args: LArray<Expr>) -> Expr {
        let mut args: Vec<Expr> = args.iter().cloned().collect();
        let mut sz = sz;
        let mut cur = n;
        loop {
            match cur.view() {
                NameView::Anonymous => {
                    let s = slean_init::core_data::init::data::repr::nat_repr_fast(sz);
                    let f = mk_const(
                        Name::str(
                            N_LEAN_NAME.get().clone(),
                            LString::new(&format!("mkStr{}", s.as_str())),
                        ),
                        List::nil(),
                    );
                    args.reverse();
                    return mk_app_n(f, &LArray::from_vec(args));
                }
                NameView::Str { pre, str } => {
                    args.push(mk_str_lit(str.clone()));
                    sz = sz.add(&Nat::from_u64(1));
                    let pre = pre.clone();
                    cur = pre;
                }
                NameView::Num { .. } => {
                    static MSG: lean_obj::LeanLazy<LString> = lean_obj::LeanLazy::new(|| {
                        slean_init::system::init::util::mk_panic_message_with_decl(
                            &LString::new("Lean.ToExpr"),
                            &LString::new("_private.Lean.ToExpr.0.Lean.Name.toExprAux.mkStr"),
                            Nat::from_u64(221),
                            Nat::from_u64(11),
                            &LString::new("unreachable code has been reached"),
                        )
                    });
                    return lean_types::externs::init::prelude::panic_core(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                        MSG.get().clone(),
                    );
                }
            }
        }
    }
}

/// `instToExprInt.mkNat n`: `@OfNat.ofNat Int (rawNatLit n) (instOfNat (rawNatLit n))`.
#[lean_obj::lean_export("Lean.instToExprInt.mkNat")]
pub fn inst_to_expr_int_mk_nat(n: lean_obj::Nat) -> lean_types::lean::expr::Expr {
    use crate::data::vocab::expr::{mk_app3, mk_raw_nat_lit};
    // `instToExprInt.mkNat._closed_5/_8/_11`: built once.
    static OF_NAT0: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
        let zero = crate::lean_globals::lean::level::LEVEL_ZERO.get().clone();
        mk_const(
            super::closed::mk_name("OfNat.ofNat"),
            lean_types::List::from_vec(vec![zero]),
        )
    });
    static INT: lean_obj::LeanLazy<Expr> =
        lean_obj::LeanLazy::new(|| mk_const(super::closed::mk_name("Int"), List::nil()));
    static INST_OF_NAT: lean_obj::LeanLazy<Expr> =
        lean_obj::LeanLazy::new(|| mk_const(super::closed::mk_name("instOfNat"), List::nil()));
    let r = mk_raw_nat_lit(n);
    let inst = lean_types::lean::expr::Expr::app(INST_OF_NAT.get().clone(), r.clone());
    mk_app3(OF_NAT0.get().clone(), INT.get().clone(), r, inst)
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
        #[lean_obj::lean_export("Lean.instToExprArrayOfToLevel._redArg._lam_0")]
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
        #[lean_obj::lean_export("Lean.instToExprProdOfToLevel._redArg._lam_0")]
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
        #[lean_obj::lean_export("Lean.instToExprFin._lam_0")]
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
        #[lean_obj::lean_export("Lean.instToExprBitVec._lam_0")]
        pub fn bit_vec_lam_0(n: Obj, a: Obj) -> Obj {
            let (n, a) = (Nat::from_obj(n), Nat::from_obj(a));
            mk_app_b(BIT_VEC_OF_NAT.get().clone(), mk_nat_lit(n), mk_nat_lit(a)).into_obj()
        }
    }

    /// `instToExprArrayOfToLevel` (`_redArg`: `toLevel.{u}` and the element instance).
    #[lean_obj::lean_export("Lean.instToExprArrayOfToLevel", erased = [0], red_arg(x1, x2))]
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
    #[lean_obj::lean_export("Lean.instToExprProdOfToLevel", erased = [0, 1], red_arg(x2, x3, x4, x5))]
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
    #[lean_obj::lean_export("Lean.instToExprFin")]
    pub fn inst_to_expr_fin(n: Nat) -> ToExpr<lean_types::init::prelude::Fin> {
        let to_expr = fin_lam_0_pap(n.clone().into_obj());
        let type_expr = mk_app(C_FIN.get().clone(), mk_nat_lit(n));
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprBitVec n`.
    #[lean_obj::lean_export("Lean.instToExprBitVec")]
    pub fn inst_to_expr_bit_vec(n: Nat) -> ToExpr<lean_types::init::prelude::BitVec> {
        let to_expr = bit_vec_lam_0_pap(n.clone().into_obj());
        let type_expr = mk_app(C_BIT_VEC.get().clone(), mk_nat_lit(n));
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprRat.mkNat n`.
    #[lean_obj::lean_export("Lean.instToExprRat.mkNat")]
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
    #[lean_obj::lean_export("Lean.instToExprInt8.mkNat")]
    pub fn int8_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT8.get(), INT8_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt16.mkNat n`.
    #[lean_obj::lean_export("Lean.instToExprInt16.mkNat")]
    pub fn int16_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT16.get(), INT16_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt32.mkNat n`.
    #[lean_obj::lean_export("Lean.instToExprInt32.mkNat")]
    pub fn int32_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT32.get(), INT32_INST_OF_NAT.get(), n)
    }
    /// `instToExprInt64.mkNat n`.
    #[lean_obj::lean_export("Lean.instToExprInt64.mkNat")]
    pub fn int64_mk_nat(n: Nat) -> Expr {
        of_nat_lit(C_INT64.get(), INT64_INST_OF_NAT.get(), n)
    }
}

/// The entries of the private helper.
pub mod to_expr_entries {
    use super::*;
    use lean_obj::Obj;
    use lean_types::lean::to_expr::ToExpr;

    #[lean_obj::lean_export("_private.Lean.ToExpr.0.Lean.List.toExprAux", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4), red_arg_boxed)]
    pub fn list_to_expr_aux(
        inst: ToExpr<Obj>,
        nil_fn: &Expr,
        cons_fn: Expr,
        xs: List<Obj>,
    ) -> Expr {
        super::instances::list_to_expr_aux(&inst, nil_fn, &cons_fn, &xs)
    }

    #[lean_obj::lean_export("Lean.instToExprRat.mkInt", boxed)]
    pub fn rat_mk_int(i: &lean_obj::Int) -> Expr {
        super::instances::rat_mk_int(i)
    }
}

/// Lean/ToExpr.lean's nullary `ToExpr` instances: closed terms (spec 002 FR16), `ToExpr.mk` of the
/// compiled code's closures (of the functions or of their lambdas, exported below) and the type.
pub mod insts {
    use super::super::expr::{mk_app, mk_app_b, mk_app3, mk_raw_nat_lit};
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Int, LeanLazy, Nat, Obj, Value};
    use lean_types::lean::expr::LiteralView;
    use lean_types::lean::level::Level;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};

    lean_obj::import! {
        pap fn mk_nat_lit_pap() -> Closure = "l_Lean_mkNatLit" / 1;
        pap fn mk_str_lit_pap() -> Closure = "l_Lean_mkStrLit" / 1;
        pap fn name_to_expr_pap() -> Closure = "l___private_Lean_ToExpr_0__Lean_Name_toExprAux" / 1;
        pap fn bool_lam_pap() -> Closure = "l_Lean_instToExprBool___lam__0___boxed" / 1;
        pap fn char_lam_pap() -> Closure = "l_Lean_instToExprChar___lam__0___boxed" / 1;
        pap fn unit_lam_pap() -> Closure = "l_Lean_instToExprUnit___lam__0" / 1;
        pap fn fvar_id_lam_pap() -> Closure = "l_Lean_instToExprFVarId___lam__0" / 1;
        pap fn literal_lam_pap() -> Closure = "l_Lean_instToExprLiteral___lam__0" / 1;
        pap fn file_path_lam_pap() -> Closure = "l_Lean_instToExprFilePath___lam__0" / 1;
        pap fn uint8_lam_pap() -> Closure = "l_Lean_instToExprUInt8___lam__0___boxed" / 1;
        pap fn uint16_lam_pap() -> Closure = "l_Lean_instToExprUInt16___lam__0___boxed" / 1;
        pap fn uint32_lam_pap() -> Closure = "l_Lean_instToExprUInt32___lam__0___boxed" / 1;
        pap fn uint64_lam_pap() -> Closure = "l_Lean_instToExprUInt64___lam__0___boxed" / 1;
        pap fn usize_lam_pap() -> Closure = "l_Lean_instToExprUSize___lam__0___boxed" / 1;
        pap fn int_lam_pap() -> Closure = "l_Lean_instToExprInt___lam__0___boxed" / 1;
        pap fn int8_lam_pap() -> Closure = "l_Lean_instToExprInt8___lam__0___boxed" / 1;
        pap fn int16_lam_pap() -> Closure = "l_Lean_instToExprInt16___lam__0___boxed" / 1;
        pap fn int32_lam_pap() -> Closure = "l_Lean_instToExprInt32___lam__0___boxed" / 1;
        pap fn int64_lam_pap() -> Closure = "l_Lean_instToExprInt64___lam__0___boxed" / 1;
        pap fn isize_lam_pap() -> Closure = "l_Lean_instToExprISize___lam__0___boxed" / 1;
        pap fn preresolved_lam_pap(inst: Obj) -> Closure = "l_Lean_instToExprPreresolved___lam__0" / 2;
    }

    fn name(s: &str) -> Name {
        super::super::closed::mk_name(s)
    }
    fn konst(s: &str) -> Expr {
        mk_const(name(s), List::nil())
    }
    fn konst0(s: &str) -> Expr {
        mk_const(name(s), List::cons(Level::zero(), List::nil()))
    }
    fn inst(f: Closure, ty: &'static LeanLazy<Expr>) -> Obj {
        ToExpr::<Obj>::mk(f.into_obj(), ty.get().clone()).into_obj()
    }
    /// `mkApp3 (OfNat.ofNat.{0}) ty (lit n) (inst (lit n))`.
    fn of_nat_lit(ty: &Expr, of_nat_inst: &Expr, n: Nat) -> Expr {
        let r = mk_raw_nat_lit(n);
        mk_app3(
            OF_NAT0.get().clone(),
            ty.clone(),
            r.clone(),
            mk_app(of_nat_inst.clone(), r),
        )
    }

    macro_rules! konsts {
        ($($id:ident = $f:ident($s:literal);)*) => {
            $(static $id: LeanLazy<Expr> = LeanLazy::new(|| $f($s));)*
        };
    }
    konsts! {
        T_BOOL = konst("Bool");
        T_CHAR = konst("Char");
        T_UNIT = konst("Unit");
        T_NAT = konst("Nat");
        T_STRING = konst("String");
        T_NAME = konst("Lean.Name");
        T_FVAR_ID = konst("Lean.FVarId");
        T_LITERAL = konst("Lean.Literal");
        T_FILE_PATH = konst("System.FilePath");
        T_UINT8 = konst("UInt8");
        T_UINT16 = konst("UInt16");
        T_UINT32 = konst("UInt32");
        T_UINT64 = konst("UInt64");
        T_USIZE = konst("USize");
        T_INT = konst("Int");
        T_INT8 = konst("Int8");
        T_INT16 = konst("Int16");
        T_INT32 = konst("Int32");
        T_INT64 = konst("Int64");
        T_ISIZE = konst("ISize");
        T_PRERESOLVED = konst("Lean.Syntax.Preresolved");
        BOOL_FALSE = konst("Bool.false");
        BOOL_TRUE = konst("Bool.true");
        CHAR_OF_NAT = konst("Char.ofNat");
        UNIT_UNIT = konst("Unit.unit");
        FVAR_ID_MK = konst("Lean.FVarId.mk");
        LIT_NAT_VAL = konst("Lean.Literal.natVal");
        LIT_STR_VAL = konst("Lean.Literal.strVal");
        FILE_PATH_MK = konst("System.FilePath.mk");
        OF_NAT0 = konst0("OfNat.ofNat");
        NEG0 = konst0("Neg.neg");
        UINT8_INST_OF_NAT = konst("UInt8.instOfNat");
        UINT16_INST_OF_NAT = konst("UInt16.instOfNat");
        UINT32_INST_OF_NAT = konst("UInt32.instOfNat");
        UINT64_INST_OF_NAT = konst("UInt64.instOfNat");
        USIZE_INST_OF_NAT = konst("USize.instOfNat");
        ISIZE_INST_OF_NAT = konst("ISize.instOfNat");
        INT_INST_NEG_INT = konst("Int.instNegInt");
        INT8_INST_NEG = konst("Int8.instNeg");
        INT16_INST_NEG = konst("Int16.instNeg");
        INT32_INST_NEG = konst("Int32.instNeg");
        INT64_INST_NEG = konst("Int64.instNeg");
        ISIZE_INST_NEG = konst("ISize.instNeg");
        PRERES_NAMESPACE = konst("Lean.Syntax.Preresolved.namespace");
        PRERES_DECL = konst("Lean.Syntax.Preresolved.decl");
    }
    /// `List.nil.{0} String` and `List.cons.{0} String`.
    static LIST_NIL_STRING: LeanLazy<Expr> =
        LeanLazy::new(|| mk_app(konst0("List.nil"), T_STRING.get().clone()));
    static LIST_CONS_STRING: LeanLazy<Expr> =
        LeanLazy::new(|| mk_app(konst0("List.cons"), T_STRING.get().clone()));

    macro_rules! instances {
        ($($id:ident, $(#[$f_lean:meta])* $f:ident = $pap:ident, $ty:ident;)*) => {
            $(
                static $id: LeanLazy<Obj> = LeanLazy::new(|| inst($pap(), &$ty));
                $(#[$f_lean])* pub fn $f() -> Obj {
                    $id.get().clone()
                }
            )*
        };
    }
    instances! {
        INST_BOOL, #[lean_obj::lean_export("Lean.instToExprBool", module = "Lean.ToExpr")] inst_to_expr_bool = bool_lam_pap, T_BOOL;
        INST_CHAR, #[lean_obj::lean_export("Lean.instToExprChar", module = "Lean.ToExpr")] inst_to_expr_char = char_lam_pap, T_CHAR;
        INST_UNIT, #[lean_obj::lean_export("Lean.instToExprUnit", module = "Lean.ToExpr")] inst_to_expr_unit = unit_lam_pap, T_UNIT;
        INST_NAT, #[lean_obj::lean_export("Lean.instToExprNat", module = "Lean.ToExpr")] inst_to_expr_nat = mk_nat_lit_pap, T_NAT;
        INST_STRING, #[lean_obj::lean_export("Lean.instToExprString", module = "Lean.ToExpr")] inst_to_expr_string = mk_str_lit_pap, T_STRING;
        INST_NAME, #[lean_obj::lean_export("Lean.instToExprName", module = "Lean.ToExpr")] inst_to_expr_name = name_to_expr_pap, T_NAME;
        INST_FVAR_ID, #[lean_obj::lean_export("Lean.instToExprFVarId", module = "Lean.ToExpr")] inst_to_expr_fvar_id = fvar_id_lam_pap, T_FVAR_ID;
        INST_LITERAL, #[lean_obj::lean_export("Lean.instToExprLiteral", module = "Lean.ToExpr")] inst_to_expr_literal = literal_lam_pap, T_LITERAL;
        INST_FILE_PATH, #[lean_obj::lean_export("Lean.instToExprFilePath", module = "Lean.ToExpr")] inst_to_expr_file_path = file_path_lam_pap, T_FILE_PATH;
        INST_UINT8, #[lean_obj::lean_export("Lean.instToExprUInt8", module = "Lean.ToExpr")] inst_to_expr_uint8 = uint8_lam_pap, T_UINT8;
        INST_UINT16, #[lean_obj::lean_export("Lean.instToExprUInt16", module = "Lean.ToExpr")] inst_to_expr_uint16 = uint16_lam_pap, T_UINT16;
        INST_UINT32, #[lean_obj::lean_export("Lean.instToExprUInt32", module = "Lean.ToExpr")] inst_to_expr_uint32 = uint32_lam_pap, T_UINT32;
        INST_UINT64, #[lean_obj::lean_export("Lean.instToExprUInt64", module = "Lean.ToExpr")] inst_to_expr_uint64 = uint64_lam_pap, T_UINT64;
        INST_USIZE, #[lean_obj::lean_export("Lean.instToExprUSize", module = "Lean.ToExpr")] inst_to_expr_usize = usize_lam_pap, T_USIZE;
        INST_INT, #[lean_obj::lean_export("Lean.instToExprInt", module = "Lean.ToExpr")] inst_to_expr_int = int_lam_pap, T_INT;
        INST_INT8, #[lean_obj::lean_export("Lean.instToExprInt8", module = "Lean.ToExpr")] inst_to_expr_int8 = int8_lam_pap, T_INT8;
        INST_INT16, #[lean_obj::lean_export("Lean.instToExprInt16", module = "Lean.ToExpr")] inst_to_expr_int16 = int16_lam_pap, T_INT16;
        INST_INT32, #[lean_obj::lean_export("Lean.instToExprInt32", module = "Lean.ToExpr")] inst_to_expr_int32 = int32_lam_pap, T_INT32;
        INST_INT64, #[lean_obj::lean_export("Lean.instToExprInt64", module = "Lean.ToExpr")] inst_to_expr_int64 = int64_lam_pap, T_INT64;
        INST_ISIZE, #[lean_obj::lean_export("Lean.instToExprISize", module = "Lean.ToExpr")] inst_to_expr_isize = isize_lam_pap, T_ISIZE;
    }
    /// `instToExprPreresolved`: its lambda over `instToExprString`.
    static INST_PRERESOLVED: LeanLazy<Obj> =
        LeanLazy::new(|| inst(preresolved_lam_pap(inst_to_expr_string()), &T_PRERESOLVED));
    #[lean_obj::lean_export("Lean.instToExprPreresolved", module = "Lean.ToExpr")]
    pub fn inst_to_expr_preresolved() -> Obj {
        INST_PRERESOLVED.get().clone()
    }

    /// `instToExprISize.mkNat n`.
    #[lean_obj::lean_export("Lean.instToExprISize.mkNat")]
    pub fn isize_mk_nat(n: Nat) -> Expr {
        of_nat_lit(T_ISIZE.get(), ISIZE_INST_OF_NAT.get(), n)
    }

    /// `if 0 ≤ i then mkNat i.toNat else mkApp3 (Neg.neg.{0}) ty neg (mkNat (-i).toNat)`.
    fn signed(i: Int, ty: &Expr, neg: &Expr, mk_nat: fn(Nat) -> Expr) -> Expr {
        // `0 ≤ i`: its `toNat` is its absolute value.
        if i.to_nat() == i.nat_abs() {
            mk_nat(i.to_nat())
        } else {
            mk_app3(
                NEG0.get().clone(),
                ty.clone(),
                neg.clone(),
                mk_nat(i.neg().to_nat()),
            )
        }
    }

    /// The instances' lambdas.
    pub mod lambdas {
        use super::*;

        #[lean_obj::lean_export("Lean.instToExprBool._lam_0", boxed)]
        pub fn bool_lam_0(b: u8) -> Obj {
            if b != 0 {
                BOOL_TRUE.get().clone()
            } else {
                BOOL_FALSE.get().clone()
            }
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprChar._lam_0", boxed)]
        pub fn char_lam_0(c: u32) -> Obj {
            mk_app(
                CHAR_OF_NAT.get().clone(),
                mk_raw_nat_lit(Nat::from_u64(c as u64)),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUnit._lam_0")]
        pub fn unit_lam_0(_u: Obj) -> Obj {
            UNIT_UNIT.get().clone().into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprFVarId._lam_0")]
        pub fn fvar_id_lam_0(id: Obj) -> Obj {
            mk_app(
                FVAR_ID_MK.get().clone(),
                name_to_expr_aux(Name::from_obj(id)),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprLiteral._lam_0")]
        pub fn literal_lam_0(l: Obj) -> Obj {
            let lit = lean_types::lean::expr::Literal::from_obj(l);
            let c = match lit.view() {
                LiteralView::NatVal { .. } => LIT_NAT_VAL.get().clone(),
                LiteralView::StrVal { .. } => LIT_STR_VAL.get().clone(),
                LiteralView::ByteArrayVal { .. } => mk_const(
                    Name::str(
                        Name::str(
                            Name::str(Name::anonymous(), LString::new("Lean")),
                            LString::new("Literal"),
                        ),
                        LString::new("byteArrayVal"),
                    ),
                    List::nil(),
                ),
                _ => unreachable!(),
            };
            mk_app(c, Expr::lit(lit)).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprFilePath._lam_0")]
        pub fn file_path_lam_0(p: Obj) -> Obj {
            mk_app(FILE_PATH_MK.get().clone(), mk_str_lit(LString::from_obj(p))).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUInt8._lam_0", boxed)]
        pub fn uint8_lam_0(u: u8) -> Obj {
            of_nat_lit(
                T_UINT8.get(),
                UINT8_INST_OF_NAT.get(),
                Nat::from_u64(u as u64),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUInt16._lam_0", boxed)]
        pub fn uint16_lam_0(u: u16) -> Obj {
            of_nat_lit(
                T_UINT16.get(),
                UINT16_INST_OF_NAT.get(),
                Nat::from_u64(u as u64),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUInt32._lam_0", boxed)]
        pub fn uint32_lam_0(u: u32) -> Obj {
            of_nat_lit(
                T_UINT32.get(),
                UINT32_INST_OF_NAT.get(),
                Nat::from_u64(u as u64),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUInt64._lam_0", boxed)]
        pub fn uint64_lam_0(u: u64) -> Obj {
            of_nat_lit(T_UINT64.get(), UINT64_INST_OF_NAT.get(), Nat::from_u64(u)).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprUSize._lam_0", boxed)]
        pub fn usize_lam_0(u: usize) -> Obj {
            of_nat_lit(
                T_USIZE.get(),
                USIZE_INST_OF_NAT.get(),
                Nat::from_u64(u as u64),
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprInt._lam_0", boxed)]
        pub fn int_lam_0(i: &Obj) -> Obj {
            let i = Int::cast_ref(i).clone();
            signed(
                i,
                T_INT.get(),
                INT_INST_NEG_INT.get(),
                inst_to_expr_int_mk_nat,
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprInt8._lam_0", boxed)]
        pub fn int8_lam_0(i: u8) -> Obj {
            let i = Int::from_i64(i as i8 as i64);
            signed(
                i,
                T_INT8.get(),
                INT8_INST_NEG.get(),
                super::super::instances::int8_mk_nat,
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprInt16._lam_0", boxed)]
        pub fn int16_lam_0(i: u16) -> Obj {
            let i = Int::from_i64(i as i16 as i64);
            signed(
                i,
                T_INT16.get(),
                INT16_INST_NEG.get(),
                super::super::instances::int16_mk_nat,
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprInt32._lam_0", boxed)]
        pub fn int32_lam_0(i: u32) -> Obj {
            let i = Int::from_i64(i as i32 as i64);
            signed(
                i,
                T_INT32.get(),
                INT32_INST_NEG.get(),
                super::super::instances::int32_mk_nat,
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprInt64._lam_0", boxed)]
        pub fn int64_lam_0(i: u64) -> Obj {
            let i = Int::from_i64(i as i64);
            signed(
                i,
                T_INT64.get(),
                INT64_INST_NEG.get(),
                super::super::instances::int64_mk_nat,
            )
            .into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprISize._lam_0", boxed)]
        pub fn isize_lam_0(i: usize) -> Obj {
            let i = Int::from_i64(i as isize as i64);
            signed(i, T_ISIZE.get(), ISIZE_INST_NEG.get(), isize_mk_nat).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToExprPreresolved._lam_0")]
        pub fn preresolved_lam_0(inst_string: Obj, p: Obj) -> Obj {
            use lean_types::init::prelude::{Preresolved, PreresolvedView};
            let p = Preresolved::from_obj(p);
            match p.view() {
                PreresolvedView::Namespace { ns } => {
                    mk_app(PRERES_NAMESPACE.get().clone(), name_to_expr_aux(ns.clone())).into_obj()
                }
                PreresolvedView::Decl { n, fields } => {
                    let inst = ToExpr::<Obj>::cast_ref(&inst_string).clone();
                    let fs = List::<Obj>::from_obj(fields.clone().into_obj());
                    let l = super::super::instances::list_to_expr_aux(
                        &inst,
                        LIST_NIL_STRING.get(),
                        LIST_CONS_STRING.get(),
                        &fs,
                    );
                    mk_app_b(PRERES_DECL.get().clone(), name_to_expr_aux(n.clone()), l).into_obj()
                }
                _ => unreachable!("Syntax.Preresolved has two constructors"),
            }
        }
    }
}

/// `instToExprListOfToLevel` and `instToExprOptionOfToLevel` (Lean/ToExpr.lean), as the compiled
/// code builds them.
pub mod list_option_insts {
    use super::super::expr::{mk_app, mk_app_b, mk_const};
    use lean_obj::closure::Closure;
    use lean_obj::{LeanLazy, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::Level;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    use lean_types::lean::to_level::{ToLevel, ToLevelApi};
    use lean_types::{List, ListApi};

    lean_obj::import! {
        pap fn list_private_1_pap(ty: Obj, inst: Obj, nil: Obj, cons: Obj) -> Closure = "l_Lean_instToExprListOfToLevel___private__1___boxed" / 5;
        pap fn option_lam_0_pap(u: Obj, ty: Obj, to_expr: Obj) -> Closure = "l_Lean_instToExprOptionOfToLevel___redArg___lam__0" / 4;
    }

    fn name(s: &str) -> Name {
        super::super::closed::mk_name(s)
    }
    static N_LIST: LeanLazy<Name> = LeanLazy::new(|| name("List"));
    static N_LIST_NIL: LeanLazy<Name> = LeanLazy::new(|| name("List.nil"));
    static N_LIST_CONS: LeanLazy<Name> = LeanLazy::new(|| name("List.cons"));
    static N_OPTION: LeanLazy<Name> = LeanLazy::new(|| name("Option"));
    static N_OPTION_NONE: LeanLazy<Name> = LeanLazy::new(|| name("Option.none"));
    static N_OPTION_SOME: LeanLazy<Name> = LeanLazy::new(|| name("Option.some"));

    fn us(u: &Level) -> List<Level> {
        List::cons(u.clone(), List::nil())
    }

    /// `instToExprListOfToLevel`: `List.toExprAux` over `List.nil.{u} α` and `List.cons.{u} α`.
    #[lean_obj::lean_export("Lean.instToExprListOfToLevel", erased = [0], red_arg(x1, x2))]
    pub fn inst_to_expr_list_of_to_level(u: ToLevel, inst: ToExpr<Obj>) -> ToExpr<List<Obj>> {
        let u = u.to_level().clone();
        let ty = inst.to_type_expr().clone();
        let nil = mk_app(mk_const(N_LIST_NIL.get().clone(), us(&u)), ty.clone());
        let cons = mk_app(mk_const(N_LIST_CONS.get().clone(), us(&u)), ty.clone());
        let to_expr = list_private_1_pap(
            Obj::boxed(0),
            inst.into_obj(),
            nil.into_obj(),
            cons.into_obj(),
        );
        let type_expr = mk_app(mk_const(N_LIST.get().clone(), us(&u)), ty);
        ToExpr::from_obj(ToExpr::<Obj>::mk(to_expr.into_obj(), type_expr).into_obj())
    }

    /// `instToExprListOfToLevel`'s `toExpr` (`_private_1`): `List.toExprAux nil cons xs`.
    #[lean_obj::lean_export("Lean.instToExprListOfToLevel._private_1", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4), red_arg_boxed)]
    pub fn list_private_1(inst: ToExpr<Obj>, nil: &Expr, cons: Expr, xs: List<Obj>) -> Expr {
        super::instances::list_to_expr_aux(&inst, nil, &cons, &xs)
    }

    /// `instToExprOptionOfToLevel`: `none`/`some` at `toLevel.{u}`, the instance object updated
    /// in place when unshared, as the compiled code does.
    #[lean_obj::lean_export("Lean.instToExprOptionOfToLevel", erased = [0], red_arg(x1, x2))]
    pub fn inst_to_expr_option_of_to_level(
        u: ToLevel,
        inst: ToExpr<Obj>,
    ) -> ToExpr<lean_types::Option<Obj>> {
        let u = u.to_level().clone();
        let to_expr_fn = inst.to_expr().clone();
        let ty = inst.to_type_expr().clone();
        let to_expr = option_lam_0_pap(u.clone().into_obj(), ty.clone().into_obj(), to_expr_fn);
        let type_expr = mk_app(mk_const(N_OPTION.get().clone(), us(&u)), ty);
        let mut o = inst.into_obj();
        {
            let mut c = o.make_mut().expect("ToExpr.mk");
            c.set(0, to_expr.into_obj());
            c.set(1, type_expr.into_obj());
        }
        ToExpr::from_obj(o)
    }

    /// `instToExprOptionOfToLevel`'s `toExpr`.
    #[lean_obj::lean_export("Lean.instToExprOptionOfToLevel._redArg._lam_0")]
    pub fn option_lam_0(u: Obj, ty: Obj, to_expr: Obj, o: Obj) -> Obj {
        let u = Level::from_obj(u);
        let ty = Expr::from_obj(ty);
        use lean_types::OptionApi;
        match lean_types::Option::<Obj>::cast_ref(&o).get() {
            None => mk_app(mk_const(N_OPTION_NONE.get().clone(), us(&u)), ty).into_obj(),
            Some(x) => {
                let v = Expr::from_obj(Closure::cast_ref(&to_expr).apply1(x.clone()));
                mk_app_b(mk_const(N_OPTION_SOME.get().clone(), us(&u)), ty, v).into_obj()
            }
        }
    }
}

/// `instToExprRat` (Lean/ToExpr.lean): a closed term (spec 002 FR16), `ToExpr.mk` of the closure
/// of its lambda and `Rat`.
pub mod rat_inst {
    use super::super::expr::{mk_app_b, mk_const};
    use lean_obj::{Int, LeanLazy, Nat, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::Level;
    use lean_types::lean::level::LevelApi;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    use lean_types::{List, ListApi};

    lean_obj::import! {
        pap fn lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_instToExprRat___lam__0" / 1;
    }

    fn name(s: &str) -> Name {
        super::super::closed::mk_name(s)
    }
    fn zeros(n: usize) -> List<Level> {
        (0..n).fold(List::nil(), |acc, _| List::cons(Level::zero(), acc))
    }
    /// `.const Rat []`, `.const HDiv.hDiv [0, 0, 0]` and `instHDiv.{0} Rat Rat.instDiv`.
    static C_RAT: LeanLazy<Expr> = LeanLazy::new(|| mk_const(name("Rat"), List::nil()));
    static H_DIV: LeanLazy<Expr> = LeanLazy::new(|| mk_const(name("HDiv.hDiv"), zeros(3)));
    static INST_H_DIV: LeanLazy<Expr> = LeanLazy::new(|| {
        mk_app_b(
            mk_const(name("instHDiv"), zeros(1)),
            C_RAT.get().clone(),
            mk_const(name("Rat.instDiv"), List::nil()),
        )
    });
    static INST: LeanLazy<ToExpr<Obj>> =
        LeanLazy::new(|| ToExpr::<Obj>::mk(lam_0_pap().into_obj(), C_RAT.get().clone()));

    /// `instToExprRat`.
    #[lean_obj::lean_export("Lean.instToExprRat", module = "Lean.ToExpr")]
    pub fn inst_to_expr_rat() -> ToExpr<Obj> {
        INST.get().clone()
    }

    /// `instToExprRat`'s `toExpr`: `mkInt num`, or `mkInt num / mkInt den` (`HDiv.hDiv`).
    #[lean_obj::lean_export("Lean.instToExprRat._lam_0")]
    pub fn lam_0(r: Obj) -> Obj {
        let c = r.ctor().expect("Rat.mk");
        let num = Int::cast_ref(c.field(0)).clone();
        let den = Nat::cast_ref(c.field(1)).clone();
        if den == Nat::small(1) {
            return super::instances::rat_mk_int(&num).into_obj();
        }
        let rat = C_RAT.get().clone();
        let e = super::super::expr::mk_app6(
            H_DIV.get().clone(),
            rat.clone(),
            rat.clone(),
            rat,
            INST_H_DIV.get().clone(),
            super::instances::rat_mk_int(&num),
            super::instances::rat_mk_int(&Int::of_nat(&den)),
        );
        e.into_obj()
    }
}
/// `Lean.instToExprByteArray._lam_0 bs`: `.lit (.byteArrayVal bs)`.
#[lean_obj::lean_export("Lean.instToExprByteArray._lam_0")]
pub fn inst_to_expr_byte_array_lam_0(bs: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::expr::{Expr, ExprApi as _, Literal, LiteralApi as _};
    Expr::lit(Literal::byte_array_val(lean_types::ByteArray::from_obj(bs))).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkconst(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkConst";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_insttoexprbytearray_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToExprByteArray___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToExprByteArray", module = "Lean.ToExpr")] pub c_l_lean_insttoexprbytearray "Lean.instToExprByteArray" = {
        let x_1 = c_l_lean_insttoexprbytearray_closed_4();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprbytearray_closed_0 "Lean.instToExprByteArray._closed_0" = {
        let x_1 = obj(p_l_lean_insttoexprbytearray_lam_0_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprbytearray_closed_1 "Lean.instToExprByteArray._closed_1" = {
        let x_1 = s("ByteArray");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprbytearray_closed_2 "Lean.instToExprByteArray._closed_2" = {
        let x_1 = c_l_lean_insttoexprbytearray_closed_1();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprbytearray_closed_3 "Lean.instToExprByteArray._closed_3" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_insttoexprbytearray_closed_2();
        let x_3 = f_l_lean_mkconst(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttoexprbytearray_closed_4 "Lean.instToExprByteArray._closed_4" = {
        let x_1 = c_l_lean_insttoexprbytearray_closed_3();
        let x_2 = c_l_lean_insttoexprbytearray_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
