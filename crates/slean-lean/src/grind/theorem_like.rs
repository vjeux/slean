//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Extension.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the `TheoremLike` instances of `EMatchTheorem` and
//! `InjectiveTheorem`, built as Lean builds them (paps over their field lambdas, ported here).

use lean_obj::{LArray, LeanLazy, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, InjectiveTheorem, InjectiveTheoremApi,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, TheoremLike, TheoremLikeApi};

lean_obj::import! {
    pap fn ematch_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__0___boxed" / 1;
    pap fn ematch_lam_1() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__1" / 2;
    pap fn ematch_lam_2() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__2___boxed" / 1;
    pap fn ematch_lam_3() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__3___boxed" / 1;
    pap fn ematch_lam_4() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem___lam__4___boxed" / 1;
    pap fn inj_lam_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem___lam__0___boxed" / 1;
    pap fn inj_lam_1() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem___lam__1" / 2;
    pap fn inj_lam_2() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem___lam__2___boxed" / 1;
    pap fn inj_lam_3() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem___lam__3___boxed" / 1;
    pap fn inj_lam_4() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem___lam__4___boxed" / 1;
}

/// `getSymbols thm := thm.symbols`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeEMatchTheorem._lam_0", boxed)]
pub fn ematch_get_symbols(thm: &lean_obj::Obj) -> List<HeadIndex> {
    EMatchTheorem::cast_ref(thm).symbols().clone()
}
/// `setSymbols thm symbols := { thm with symbols }`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeEMatchTheorem._lam_1")]
pub fn ematch_set_symbols(thm: lean_obj::Obj, symbols: lean_obj::Obj) -> EMatchTheorem {
    EMatchTheorem::from_obj(thm).with_symbols(List::from_obj(symbols))
}
/// `getOrigin thm := thm.origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeEMatchTheorem._lam_2", boxed)]
pub fn ematch_get_origin(thm: &lean_obj::Obj) -> Origin {
    EMatchTheorem::cast_ref(thm).origin().clone()
}
/// `getProof thm := thm.proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeEMatchTheorem._lam_3", boxed)]
pub fn ematch_get_proof(thm: &lean_obj::Obj) -> Expr {
    EMatchTheorem::cast_ref(thm).proof().clone()
}
/// `getLevelParams thm := thm.levelParams`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeEMatchTheorem._lam_4", boxed)]
pub fn ematch_get_level_params(thm: &lean_obj::Obj) -> LArray<Name> {
    EMatchTheorem::cast_ref(thm).level_params().clone()
}

/// `instTheoremLikeEMatchTheorem`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instTheoremLikeEMatchTheorem",
    module = "Lean.Meta.Tactic.Grind.Extension"
)]
pub fn inst_theorem_like_ematch_theorem() -> TheoremLike<EMatchTheorem> {
    static V: LeanLazy<TheoremLike<EMatchTheorem>> = LeanLazy::new(|| {
        TheoremLike::mk(
            ematch_lam_0().into_obj(),
            ematch_lam_1().into_obj(),
            ematch_lam_2().into_obj(),
            ematch_lam_3().into_obj(),
            ematch_lam_4().into_obj(),
        )
    });
    V.get().clone()
}

/// `getSymbols thm := thm.symbols`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeInjectiveTheorem._lam_0", boxed)]
pub fn inj_get_symbols(thm: &lean_obj::Obj) -> List<HeadIndex> {
    InjectiveTheorem::cast_ref(thm).symbols().clone()
}
/// `setSymbols thm symbols := { thm with symbols }`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeInjectiveTheorem._lam_1")]
pub fn inj_set_symbols(thm: lean_obj::Obj, symbols: lean_obj::Obj) -> InjectiveTheorem {
    InjectiveTheorem::from_obj(thm).with_symbols(List::from_obj(symbols))
}
/// `getOrigin thm := thm.origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeInjectiveTheorem._lam_2", boxed)]
pub fn inj_get_origin(thm: &lean_obj::Obj) -> Origin {
    InjectiveTheorem::cast_ref(thm).origin().clone()
}
/// `getProof thm := thm.proof`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeInjectiveTheorem._lam_3", boxed)]
pub fn inj_get_proof(thm: &lean_obj::Obj) -> Expr {
    InjectiveTheorem::cast_ref(thm).proof().clone()
}
/// `getLevelParams thm := thm.levelParams`.
#[lean_obj::lean_export("Lean.Meta.Grind.instTheoremLikeInjectiveTheorem._lam_4", boxed)]
pub fn inj_get_level_params(thm: &lean_obj::Obj) -> LArray<Name> {
    InjectiveTheorem::cast_ref(thm).level_params().clone()
}

/// `instTheoremLikeInjectiveTheorem`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instTheoremLikeInjectiveTheorem",
    module = "Lean.Meta.Tactic.Grind.Extension"
)]
pub fn inst_theorem_like_injective_theorem() -> TheoremLike<InjectiveTheorem> {
    static V: LeanLazy<TheoremLike<InjectiveTheorem>> = LeanLazy::new(|| {
        TheoremLike::mk(
            inj_lam_0().into_obj(),
            inj_lam_1().into_obj(),
            inj_lam_2().into_obj(),
            inj_lam_3().into_obj(),
            inj_lam_4().into_obj(),
        )
    });
    V.get().clone()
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.mkExtension._auto_1", module = "Lean.Meta.Tactic.Grind.Extension")] pub c_l_lean_meta_grind_mkextension_auto_1 "Lean.Meta.Grind.mkExtension._auto_1" = {
        let v962_x_1 = s("decl_name%");
        let v963_x_1 = f_l_lean_mkatom(v962_x_1.clone());
        let v963_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_5();
        let v964_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v963_x_2.clone()).push(v963_x_1.clone()));
        let v960_x_1 = s("declName");
        let v960_x_2 = s("Term");
        let v960_x_3 = c_l_lean_meta_grind_mkextension_auto_1_closed_1();
        let v960_x_4 = c_l_lean_meta_grind_mkextension_auto_1_closed_0();
        let v964_x_2 = f_l_lean_name_mkstr4(v960_x_4.clone(), v960_x_3.clone(), v960_x_2.clone(), v960_x_1.clone());
        let v964_x_3 = boxed(2);
        let v965_x_1 = ctor(1, [v964_x_3.clone(), v964_x_2.clone(), v964_x_1.clone()], 0).finish();
        let v956_x_1 = c_l_lean_meta_grind_mkextension_auto_1_closed_10();
        let v957_x_1 = f_l_lean_mkatom(v956_x_1.clone());
        let v957_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_5();
        let v965_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v957_x_2.clone()).push(v957_x_1.clone()));
        let v966_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v965_x_2.clone()).push(v965_x_1.clone()));
        let v955_x_1 = c_l_lean_meta_grind_mkextension_auto_1_closed_10();
        let v955_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_2();
        let v955_x_3 = c_l_lean_meta_grind_mkextension_auto_1_closed_1();
        let v955_x_4 = c_l_lean_meta_grind_mkextension_auto_1_closed_0();
        let v966_x_2 = f_l_lean_name_mkstr4(v955_x_4.clone(), v955_x_3.clone(), v955_x_2.clone(), v955_x_1.clone());
        let v966_x_3 = boxed(2);
        let v967_x_1 = ctor(1, [v966_x_3.clone(), v966_x_2.clone(), v966_x_1.clone()], 0).finish();
        let v967_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_5();
        let v968_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v967_x_2.clone()).push(v967_x_1.clone()));
        let v978_x_1 = s("null");
        let v968_x_2 = f_l_lean_name_mkstr1(v978_x_1.clone());
        let v968_x_3 = boxed(2);
        let v969_x_1 = ctor(1, [v968_x_3.clone(), v968_x_2.clone(), v968_x_1.clone()], 0).finish();
        let v969_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_5();
        let v970_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v969_x_2.clone()).push(v969_x_1.clone()));
        let v976_x_1 = s("tacticSeq1Indented");
        let v976_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_2();
        let v976_x_3 = c_l_lean_meta_grind_mkextension_auto_1_closed_1();
        let v976_x_4 = c_l_lean_meta_grind_mkextension_auto_1_closed_0();
        let v970_x_2 = f_l_lean_name_mkstr4(v976_x_4.clone(), v976_x_3.clone(), v976_x_2.clone(), v976_x_1.clone());
        let v970_x_3 = boxed(2);
        let v971_x_1 = ctor(1, [v970_x_3.clone(), v970_x_2.clone(), v970_x_1.clone()], 0).finish();
        let v971_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_5();
        let v972_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v971_x_2.clone()).push(v971_x_1.clone()));
        let v974_x_1 = s("tacticSeq");
        let v974_x_2 = c_l_lean_meta_grind_mkextension_auto_1_closed_2();
        let v974_x_3 = c_l_lean_meta_grind_mkextension_auto_1_closed_1();
        let v974_x_4 = c_l_lean_meta_grind_mkextension_auto_1_closed_0();
        let v972_x_2 = f_l_lean_name_mkstr4(v974_x_4.clone(), v974_x_3.clone(), v974_x_2.clone(), v974_x_1.clone());
        let v972_x_3 = boxed(2);
        ctor(1, [v972_x_3.clone(), v972_x_2.clone(), v972_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_mkextension_auto_1_closed_0 "Lean.Meta.Grind.mkExtension._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_mkextension_auto_1_closed_1 "Lean.Meta.Grind.mkExtension._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_mkextension_auto_1_closed_10 "Lean.Meta.Grind.mkExtension._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_mkextension_auto_1_closed_2 "Lean.Meta.Grind.mkExtension._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_mkextension_auto_1_closed_5 "Lean.Meta.Grind.mkExtension._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
}
