//! Port of the first-order parts of Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Enums.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the enum translation's name scheme (`getBitVecSize`, `mkRealizedName`,
//! `isRealizedName?`, `enumToBitVecType?`) and its simprocs (`enumToBitVecCtor`,
//! `enumEqToBitVecEq`). The realizers (`realizeConst` continuations), `mkCondChain` and
//! `enumCases` (closure arguments) and `enumsPass` stay Lean's.

use lean_containers::HashMapExt;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_core::rt::trace::MetaStack;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ = "Eq",
    BITVEC_OF_NAT = "BitVec.ofNat",
}

const ENUM_TO_BIT_VEC_SUFFIX: &str = "enumToBitVec";
const EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX: &str = "eq_iff_enumToBitVec_eq";
const ENUM_TO_BIT_VEC_LE_SUFFIX: &str = "enumToBitVec_le";
const MATCH_EQ_COND_SUFFIX: &str = "eq_cond_enumToBitVec";

/// `getBitVecSize domainSize`: the bits that index `domainSize` constructors.
pub fn get_bit_vec_size(domain_size: &Nat) -> Nat {
    let bv_size = lean_calls::init::data::nat::log2::log2(domain_size);
    if lean_calls::init::prelude::pow(&Nat::small(2), &bv_size) == *domain_size {
        bv_size
    } else {
        bv_size.add(&Nat::small(1))
    }
}

/// `mkRealizedName env declName suffix`: `declName.suffix`, private.
pub fn mk_realized_name(env: &LeanEnvironment, decl_name: &Name, suffix: &str) -> Name {
    lean_calls::lean::modifiers::mk_private_name(
        env,
        Name::str(decl_name.clone(), LString::new(suffix)),
    )
}

/// `isRealizedName?.isSupportedSuffix s`.
pub fn is_supported_suffix(s: &str) -> bool {
    s == ENUM_TO_BIT_VEC_SUFFIX
        || s == EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX
        || s == ENUM_TO_BIT_VEC_LE_SUFFIX
        || s == MATCH_EQ_COND_SUFFIX
}

/// `isRealizedName? env name`: the declaration and suffix a realized name was made from.
pub fn is_realized_name_q(env: &LeanEnvironment, name: &Name) -> Option<(Name, LString)> {
    let NameView::Str { pre: p, str: s } = name.view() else {
        return None;
    };
    if !is_supported_suffix(s.as_str()) {
        return None;
    }
    let unexported = lean_calls::lean::environment::set_exporting(env.clone(), false);
    let cands = [
        p.clone(),
        lean_calls::lean::private_name::private_to_user_name(p.clone()),
    ];
    let decl_name = cands
        .into_iter()
        .find(|c| lean_calls::lean::environment::contains(unexported.clone(), c.clone(), true))?;
    if !lean_calls::init::prelude::name_beq(name, &mk_realized_name(env, &decl_name, s.as_str())) {
        return None;
    }
    Some((decl_name, s.clone()))
}

/// `enumToBitVecType? env fn`: the enum an `enumToBitVec` function translates.
pub fn enum_to_bit_vec_type_q(env: &LeanEnvironment, f: &Name) -> Option<Name> {
    let NameView::Str { str: s, .. } = f.view() else {
        return None;
    };
    if s.as_str() != ENUM_TO_BIT_VEC_SUFFIX {
        return None;
    }
    let unexported = lean_calls::lean::environment::set_exporting(env.clone(), false);
    let found = lean_calls::lean::environment::environment_find_q_(unexported, f.clone(), false);
    let decl = found.get()?;
    let ty = lean_calls::lean::declaration::r_type(decl);
    let ExprView::ForallE { binder_type, .. } = ty.view() else {
        return None;
    };
    let ExprView::Const {
        decl_name: enum_type,
        ..
    } = binder_type.view()
    else {
        return None;
    };
    if !lean_calls::init::prelude::name_beq(
        f,
        &mk_realized_name(env, enum_type, ENUM_TO_BIT_VEC_SUFFIX),
    ) {
        return None;
    }
    Some(enum_type.clone())
}

/// `enumToBitVecCtor e`: `T.enumToBitVec T.ctor` as the constructor's index.
pub fn enum_to_bit_vec_ctor(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let ExprView::App { r#fn, arg } = e.view() else {
        return Ok(rfl());
    };
    let ExprView::Const { decl_name: f, .. } = r#fn.view() else {
        return Ok(rfl());
    };
    let ExprView::Const { decl_name: a, .. } = arg.view() else {
        return Ok(rfl());
    };
    let env = {
        use slean_core::rt::core_m::CoreOps;
        d.meta_m().inner().env()
    };
    let Some(p) = enum_to_bit_vec_type_q(&env, f) else {
        return Ok(rfl());
    };
    if !super::procs::is_enum_type(d.meta_m_mut(), &p)? {
        return Ok(rfl());
    }
    let info = super::procs::get_const_info(d.meta_m_mut(), p.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        // `unreachable!` at `SimpM`: the panic, then `SimpM`'s `default` (`throwError "<default>"`).
        return crate::simp::simp_m::panic_default(
            d,
            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecCtor Lean.Meta.Tactic.BVDecide.Normalize.Enums:423:51: unreachable code has been reached",
        );
    };
    let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
    let Some(idx) = ctors
        .iter()
        .position(|c| lean_calls::init::prelude::name_beq(c, a))
    else {
        return Ok(rfl());
    };
    let bv_size = get_bit_vec_size(&Nat::from_u64(ctors.len() as u64));
    let v =
        Nat::from_u64(idx as u64).modulo(&lean_calls::init::prelude::pow(&Nat::small(2), &bv_size));
    let lit = Expr::app(
        Expr::app(
            Expr::r#const(BITVEC_OF_NAT.get().clone(), lean_types::List::nil()),
            lean_calls::lean::expr::mk_nat_lit(bv_size),
        ),
        lean_calls::lean::expr::mk_nat_lit(v),
    );
    let ground = crate::sym_m::share(d.inner_mut().inner_mut(), lit)?;
    let proof = lean_calls::lean::meta::app_builder::mk_eq_refl(d.meta_m_mut(), ground.clone())?;
    Ok(R::step(ground, proof, true, false))
}

/// `enumEqToBitVecEq index e`: an equation of enums as one of their translations.
pub fn enum_eq_to_bit_vec_eq(
    d: &mut SimpM<'_>,
    index: &HashMap<Name, lean_types::lean::meta::tactic::bv_decide::normalize::enums::EnumInfo>,
    e: &Expr,
) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let (h, args) = crate::expr_match::safe::spine(e);
    let Some(a) = crate::expr_match::safe::app_of(&h, &args, EQ.get(), 3) else {
        return Ok(rfl());
    };
    let (alpha, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone());
    let head = lean_calls::lean::expr::get_app_fn_prime(&alpha);
    let ExprView::Const { decl_name: ty, .. } = head.view() else {
        return Ok(rfl());
    };
    let Some(info) = index.get(ty) else {
        return Ok(rfl());
    };
    let info = info.clone();
    let m = d.meta_m_mut();
    let lhs_bv = lean_calls::lean::meta::app_builder::mk_app_m(
        m,
        info.to_bit_vec().clone(),
        LArray::from_vec(vec![lhs.clone()]),
    )?;
    let rhs_bv = lean_calls::lean::meta::app_builder::mk_app_m(
        m,
        info.to_bit_vec().clone(),
        LArray::from_vec(vec![rhs.clone()]),
    )?;
    let expr2 = lean_calls::lean::meta::app_builder::mk_eq(m, lhs_bv, rhs_bv)?;
    let lemma = lean_calls::lean::meta::app_builder::mk_app_m(
        m,
        info.to_bit_vec_lemma().clone(),
        LArray::from_vec(vec![lhs, rhs]),
    )?;
    let proof = lean_calls::lean::meta::app_builder::mk_prop_ext(m, lemma)?;
    let expr2 = crate::sym_m::share(d.inner_mut().inner_mut(), expr2)?;
    Ok(R::step(expr2, proof, false, false))
}

// ----- C entries (the compiled signatures' argument forms)

/// `getBitVecSize domainSize`.
pub fn entry_get_bit_vec_size(domain_size: &Nat) -> Nat {
    get_bit_vec_size(domain_size)
}

/// `mkRealizedName env declName suffix`.
pub fn entry_mk_realized_name(env: &LeanEnvironment, decl_name: Name, suffix: LString) -> Name {
    mk_realized_name(env, &decl_name, suffix.as_str())
}

/// `isRealizedName?.isSupportedSuffix s`.
pub fn entry_is_supported_suffix(s: &LString) -> bool {
    is_supported_suffix(s.as_str())
}

/// `isRealizedName? env name`.
pub fn entry_is_realized_name_q(
    env: LeanEnvironment,
    name: Name,
) -> lean_types::Option<lean_types::Prod<Name, LString>> {
    match is_realized_name_q(&env, &name) {
        Some((d, s)) => lean_types::Option::some(lean_types::Prod::new(d, s)),
        None => lean_types::Option::none(),
    }
}

/// `enumToBitVecType? env fn`.
pub fn entry_enum_to_bit_vec_type_q(env: LeanEnvironment, f: Name) -> lean_types::Option<Name> {
    match enum_to_bit_vec_type_q(&env, &f) {
        Some(n) => lean_types::Option::some(n),
        None => lean_types::Option::none(),
    }
}

/// `enumToBitVecCtor e`.
pub fn entry_enum_to_bit_vec_ctor(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    enum_to_bit_vec_ctor(d, &e)
}

/// `enumEqToBitVecEq index e`.
pub fn entry_enum_eq_to_bit_vec_eq(
    d: &mut SimpM<'_>,
    index: &HashMap<Name, lean_types::lean::meta::tactic::bv_decide::normalize::enums::EnumInfo>,
    e: Expr,
) -> Res<R> {
    enum_eq_to_bit_vec_eq(d, index, &e)
}
