//! slean-meta's ports called directly, with lean-calls' signatures (perf: no round trip through
//! the exported C entries: slot dispatch, port checks, argument marshalling, `EST.Out` result).
//! (Nothing switches a module back to its original: spec 004 FR27.)

use crate::meta::basic::MetaOps as _;
use lean_types::OptionApi as _;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

/// `inferType e`.
pub fn infer_type(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    m.infer_type(e)
}

/// `whnf e`.
pub fn whnf(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    m.whnf(e)
}

/// `isDefEq a b`.
pub fn is_def_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    crate::meta::basic_misc::exports::is_def_eq(m, a, b)
}

/// `isDefEqD a b`.
pub fn is_def_eq_d(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    crate::meta::meta_basic::exports::is_def_eq_d(m, a, b)
}

/// `getLevel type`.
pub fn get_level(m: &mut MetaM<'_>, ty: Expr) -> Res<Level> {
    crate::meta::infer_type::get_level(m, &ty)
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    crate::meta::infer_type::is_prop(m, &e)
}

/// `isProof e`.
pub fn is_proof(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    crate::meta::infer_type::is_proof(m, &e)
}

/// `typeFormerTypeLevel type`.
pub fn type_former_type_level(m: &mut MetaM<'_>, ty: Expr) -> Res<lean_types::Option<Level>> {
    Ok(lean_types::Option::from_option(
        crate::meta::infer_type::type_former_type_level(m, &ty)?,
    ))
}

/// `mkEq a b`.
pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    crate::meta::app_builder::mk_eq(m, a, b)
}

/// `mkEqRefl a`.
pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> Res<Expr> {
    crate::meta::app_builder::mk_eq_refl(m, a)
}

/// `mkExpectedPropHint proof expectedProp`.
pub fn mk_expected_prop_hint(proof: Expr, expected_prop: Expr) -> Expr {
    crate::meta::app_builder::mk_expected_prop_hint(proof, expected_prop)
}
