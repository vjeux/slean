//! slean-meta's ports called directly, with lean-calls' signatures (perf: no round trip through
//! the exported C entries: slot dispatch, port checks, argument marshalling, `EST.Out` result).
//! When `SLEAN_RUST` switches a module off, the call goes through lean-calls to the original, as
//! slean_meta's `MetaOps` does.

use lean_types::OptionApi as _;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use slean_leanobj::port::enabled;
use slean_meta::basic::MetaOps as _;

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
    if enabled("Lean.Meta.Basic") {
        slean_meta::basic_misc::exports::is_def_eq(m, a, b)
    } else {
        slean_meta::basic_misc::exports::is_def_eq(m, a, b)
    }
}

/// `isDefEqD a b`.
pub fn is_def_eq_d(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    if enabled("Lean.Meta.Basic") {
        slean_meta::meta_basic::exports::is_def_eq_d(m, a, b)
    } else {
        slean_meta::meta_basic::exports::is_def_eq_d(m, a, b)
    }
}

/// `getLevel type`.
pub fn get_level(m: &mut MetaM<'_>, ty: Expr) -> Res<Level> {
    if enabled("Lean.Meta.InferType") {
        slean_meta::infer_type::get_level(m, &ty)
    } else {
        slean_meta::infer_type::exports::get_level(m, ty)
    }
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    if enabled("Lean.Meta.InferType") {
        slean_meta::infer_type::is_prop(m, &e)
    } else {
        slean_meta::infer_type::exports::is_prop(m, e)
    }
}

/// `isProof e`.
pub fn is_proof(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    if enabled("Lean.Meta.InferType") {
        slean_meta::infer_type::is_proof(m, &e)
    } else {
        slean_meta::infer_type::exports::is_proof(m, e)
    }
}

/// `typeFormerTypeLevel type`.
pub fn type_former_type_level(m: &mut MetaM<'_>, ty: Expr) -> Res<lean_types::Option<Level>> {
    if enabled("Lean.Meta.InferType") {
        Ok(lean_types::Option::from_option(
            slean_meta::infer_type::type_former_type_level(m, &ty)?,
        ))
    } else {
        slean_meta::infer_type::exports::type_former_type_level(m, ty)
    }
}

/// `mkEq a b`.
pub fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    if enabled("Lean.Meta.AppBuilder") {
        slean_meta::app_builder::mk_eq(m, a, b)
    } else {
        slean_meta::app_builder::exports::mk_eq(m, a, b)
    }
}

/// `mkEqRefl a`.
pub fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> Res<Expr> {
    if enabled("Lean.Meta.AppBuilder") {
        slean_meta::app_builder::mk_eq_refl(m, a)
    } else {
        slean_meta::app_builder::exports::mk_eq_refl(m, a)
    }
}

/// `mkExpectedPropHint proof expectedProp`.
pub fn mk_expected_prop_hint(proof: Expr, expected_prop: Expr) -> Expr {
    if enabled("Lean.Meta.AppBuilder") {
        slean_meta::app_builder::mk_expected_prop_hint(proof, expected_prop)
    } else {
        slean_meta::app_builder::exports::mk_expected_prop_hint_e(proof, expected_prop)
    }
}
