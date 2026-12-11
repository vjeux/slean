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
pub fn ematch_get_symbols(thm: &lean_obj::Obj) -> List<HeadIndex> {
    EMatchTheorem::cast_ref(thm).symbols().clone()
}
/// `setSymbols thm symbols := { thm with symbols }`.
pub fn ematch_set_symbols(thm: lean_obj::Obj, symbols: lean_obj::Obj) -> EMatchTheorem {
    EMatchTheorem::from_obj(thm).with_symbols(List::from_obj(symbols))
}
/// `getOrigin thm := thm.origin`.
pub fn ematch_get_origin(thm: &lean_obj::Obj) -> Origin {
    EMatchTheorem::cast_ref(thm).origin().clone()
}
/// `getProof thm := thm.proof`.
pub fn ematch_get_proof(thm: &lean_obj::Obj) -> Expr {
    EMatchTheorem::cast_ref(thm).proof().clone()
}
/// `getLevelParams thm := thm.levelParams`.
pub fn ematch_get_level_params(thm: &lean_obj::Obj) -> LArray<Name> {
    EMatchTheorem::cast_ref(thm).level_params().clone()
}

/// `instTheoremLikeEMatchTheorem`.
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
pub fn inj_get_symbols(thm: &lean_obj::Obj) -> List<HeadIndex> {
    InjectiveTheorem::cast_ref(thm).symbols().clone()
}
/// `setSymbols thm symbols := { thm with symbols }`.
pub fn inj_set_symbols(thm: lean_obj::Obj, symbols: lean_obj::Obj) -> InjectiveTheorem {
    InjectiveTheorem::from_obj(thm).with_symbols(List::from_obj(symbols))
}
/// `getOrigin thm := thm.origin`.
pub fn inj_get_origin(thm: &lean_obj::Obj) -> Origin {
    InjectiveTheorem::cast_ref(thm).origin().clone()
}
/// `getProof thm := thm.proof`.
pub fn inj_get_proof(thm: &lean_obj::Obj) -> Expr {
    InjectiveTheorem::cast_ref(thm).proof().clone()
}
/// `getLevelParams thm := thm.levelParams`.
pub fn inj_get_level_params(thm: &lean_obj::Obj) -> LArray<Name> {
    InjectiveTheorem::cast_ref(thm).level_params().clone()
}

/// `instTheoremLikeInjectiveTheorem`.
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
