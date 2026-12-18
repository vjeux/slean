//! Startup code of this crate's Lean.Meta.* modules (Lean v4.37.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.BVDecide.Attr

#[allow(unused_imports)]
use crate::meta::startup::*;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "BVDecide", "Attr"];
    namespace ["Lean", "Meta", "Tactic", "BVDecide"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.1687302974._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_bv_epr_inst_sets = 1687302974: "Meta.Tactic.bv.epr.instSets", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.3389790427._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_bv_epr = 3389790427: "Meta.Tactic.bv.epr", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.1024257597._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_bv_uf = 1024257597: "Meta.Tactic.bv.uf", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.3575118154._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_bv = 3575118154: "Meta.Tactic.bv", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_sat = 921759773: "Meta.Tactic.sat", false;
}

/// `builtin_initialize … ← registerSimpAttr `int_toBitVec_meta` (Lean.Meta.Tactic.BVDecide.Attr): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.2280756816._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_int_to_bit_vec_meta_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["int_toBitVec_meta"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "meta simp theorems used to convert UIntX/IntX statements into BitVec ones",
        ))
        .into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "Tactic",
            "BVDecide",
            "metaIntToBitVecExt",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

const MATCH_EQ_COND_SUFFIX: &str = "eq_cond_enumToBitVec";

/// Normalize.Enums' candidate filter, `isRealizedName?.isSupportedSuffix s` (v4.37): one of the
/// suffixes a realized name of the module carries.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.isRealizedName?.isSupportedSuffix",
    boxed
)]
pub fn bv_enums_is_supported_suffix(s: &lean_obj::LString) -> bool {
    crate::sym::bv_decide::normalize::enums::is_supported_suffix(s.as_str())
}

/// Normalize.Enums' predicate (`_lam_0`): a realized name of a supported suffix, a match
/// condition only for a matcher.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._lam_0._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.3376340694._hygCtx._hyg.2",
    boxed
)]
pub fn bv_enums_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    bv_enums_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    ) as u8
}

/// [`bv_enums_reserved_name_predicate`] over borrowed arguments.
fn bv_enums_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    let Some((decl, suffix)) = crate::sym::bv_decide::normalize::enums::is_realized_name_q(env, n)
    else {
        return false;
    };
    if suffix.as_str() == MATCH_EQ_COND_SUFFIX {
        crate::meta_match::match_::matcher_info::exports::is_matcher_core(env.clone(), decl)
    } else {
        true
    }
}

/// `isEnumType declName` at `CoreM` (Lean/MonadEnv.lean): an inductive type, not a
/// proposition, one type former, no indices or parameters, constructors without fields, neither
/// recursive nor unsafe.
fn is_enum_type_core(
    c: &mut lean_types::monad::CoreM<'_>,
    n: &lean_types::init::prelude::Name,
) -> CoreR<bool> {
    use lean_types::ListApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let ci = crate::core::rt::monad_env::get_const_info(c, n.clone())?;
    let ConstantInfoView::InductInfo { val: info } = ci.view() else {
        return Ok(false);
    };
    let info = info.clone();
    let ty = info.to_constant_val().r#type().clone();
    let is_prop = matches!(
        ty.view(),
        lean_types::lean::expr::ExprView::Sort { u }
            if matches!(u.view(), lean_types::lean::level::LevelView::Zero)
    );
    let small = |x: &lean_obj::Nat| x.to_small();
    let type_formers = info.all().iter().count() + small(info.num_nested()).unwrap_or(usize::MAX);
    if is_prop
        || type_formers != 1
        || small(info.num_indices()) != Some(0)
        || small(info.num_params()) != Some(0)
        || info.ctors().iter().next().is_none()
        || info.is_rec()
        || info.is_unsafe()
    {
        return Ok(false);
    }
    for ctor in info.ctors().iter() {
        let ci = crate::core::rt::monad_env::get_const_info(c, ctor.clone())?;
        let ConstantInfoView::CtorInfo { val } = ci.view() else {
            return Ok(false);
        };
        if small(val.num_fields()) != Some(0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Normalize.Enums' `builtin_initialize registerReservedNamePredicate
/// isRealizedName?.isSupportedSuffix …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.3376340694._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_bv_enums_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::meta::startup::register_builtin_reserved_name_predicate(
        bv_enums_is_supported_suffix_pap(),
        bv_enums_predicate_pap(),
    )
}

/// Normalize.Enums' action: a matcher's `eq_cond_enumToBitVec` lemma, or an enum type's
/// `enumToBitVec`, `eq_iff_enumToBitVec_eq` or `enumToBitVec_le`, realized.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.initFn._@.Lean.Meta.Tactic.BVDecide.Normalize.Enums.253798575._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_bv_enums_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use crate::sym::bv_decide::normalize::enums as en;
    register_reserved_name_action(|c, name| {
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let Some((p, s)) = en::is_realized_name_q(&env, &name) else {
            return Ok(false);
        };
        let s = s.as_str().to_string();
        if s == MATCH_EQ_COND_SUFFIX {
            if crate::meta_match::match_::matcher_info::exports::is_matcher_core(env, p.clone()) {
                run_meta(c, |m| en::get_match_eq_cond_for(m, &p))?;
                return Ok(true);
            }
            return Ok(false);
        }
        if !is_enum_type_core(c, &p)? {
            return Ok(false);
        }
        match s.as_str() {
            "enumToBitVec" => run_meta(c, |m| en::get_enum_to_bit_vec_for(m, &p))?,
            "eq_iff_enumToBitVec_eq" => {
                run_meta(c, |m| en::get_eq_iff_enum_to_bit_vec_eq_for(m, &p))?
            }
            "enumToBitVec_le" => run_meta(c, |m| en::get_enum_to_bit_vec_le_for(m, &p))?,
            _ => return Ok(false),
        };
        Ok(true)
    })
}

lean_obj::import! {
    pap fn bv_enums_is_supported_suffix_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Normalize_Enums_0__Lean_Meta_Tactic_BVDecide_Normalize_isRealizedName_x3f_isSupportedSuffix___boxed" / 1;
    pap fn bv_enums_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Normalize_Enums_0__Lean_Meta_Tactic_BVDecide_Normalize_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Normalize_Enums_3376340694____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize … : Sym.Simp.SymSimpExtension ← Sym.Simp.registerSymSimpAttr attr descr`
/// (`ref := decl_name%`).
fn register_sym_simp_attr(
    attr: &[&str],
    descr: &str,
    r: &[&str],
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::sym::simp::attr::entry_register_sym_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(attr)).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(r)).into_inner(),
    )
}

/// BVDecide.Attr's `bvNormalizeExt ← Sym.Simp.registerSymSimpAttr `bv_normalize …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.1523930783._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_bv_normalize_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    register_sym_simp_attr(
        &["bv_normalize"],
        "simp theorems used by bv_normalize",
        &["Lean", "Meta", "Tactic", "BVDecide", "bvNormalizeExt"],
    )
}

/// BVDecide.Attr's `symIntToBitVecExt ← Sym.Simp.registerSymSimpAttr `int_toBitVec_sym …`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.980589113._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_int_to_bit_vec_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_sym_simp_attr(
        &["int_toBitVec_sym"],
        "sym simp theorems used to convert UIntX/IntX statements into BitVec ones",
        &["Lean", "Meta", "Tactic", "BVDecide", "symIntToBitVecExt"],
    )
}

/// BVDecide.Attr's `int_toBitVec` attribute's `add` (`_lam_0`): the declaration added by the
/// `int_toBitVec_meta` attribute and then by `int_toBitVec_sym` (`getAttributeImpl` and
/// `IO.ofExcept`; their `add` called at `AttrM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_0._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn int_to_bit_vec_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    stx: lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::AttributeImplApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    for attr in ["int_toBitVec_meta", "int_toBitVec_sym"] {
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let imp = match crate::env::attributes::get_attribute_impl(
            env,
            crate::core::rt::names::name(&[attr]),
        )
        .view()
        {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0: msg } => {
                let r = crate::core::rt::core_m::CoreOps::ref_(c);
                return Err(lean_types::lean::exception::Exception::error(
                    r,
                    crate::core::rt::message::of_text(msg.as_str()),
                ));
            }
        };
        lean_obj::closure::Closure::from_obj(imp.add().clone())
            .call(
                c,
                vec![
                    decl.clone(),
                    stx.clone(),
                    lean_obj::Obj::boxed(kind as usize),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
    }
    Ok(lean_obj::Obj::boxed(0))
}

/// BVDecide.Attr's `int_toBitVec` attribute's `erase` (`_lam_1`; the attribute's name captured):
/// the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._lam_1._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn int_to_bit_vec_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// BVDecide.Attr's `builtin_initialize registerBuiltinAttribute { name := `int_toBitVec, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.846454893._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_int_to_bit_vec_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "BVDecide", "Attr"],
        &["Lean", "Meta", "Tactic", "BVDecide", "initFn"],
        846454893,
        2,
    );
    let name = crate::core::rt::names::name(&["int_toBitVec"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "simp theorems used to convert UIntX/IntX statements into BitVec ones",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        int_to_bit_vec_attr_add_pap(),
        int_to_bit_vec_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn int_to_bit_vec_attr_add_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed" / 6;
    pap fn int_to_bit_vec_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed" / 5;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___boxed" / 8;
    }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_10._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("BVDecide")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_1._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("Tactic")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._closed_6._@.Lean.Meta.Tactic.BVDecide.Attr.921759773._hygCtx._hyg.2" = {
        s("Lean")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprBVDecideConfig", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprBVDecideConfig" = {
        let v2140_x_1 = boxed(0);
        let v2144_x_1 = s("BVDecideConfig");
        let v2144_x_2 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2144_x_3 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2144_x_4 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0();
        let v2144_x_5 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2140_x_2 = f_l_lean_name_mkstr5(v2144_x_5.clone(), v2144_x_4.clone(), v2144_x_3.clone(), v2144_x_2.clone(), v2144_x_1.clone());
        let v2141_x_1 = f_l_lean_expr_const_override(v2140_x_2.clone(), v2140_x_1.clone());
        let v2142_x_1 = ctor(1, [v2141_x_1.clone()], 0).finish();
        let v2142_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprbvdecideconfig_evalexpr_boxed_0());
        ctor(0, [v2142_x_2.clone(), v2142_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprSolverMode", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprSolverMode" = {
        let v2146_x_1 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1();
        let v2147_x_1 = ctor(1, [v2146_x_1.clone()], 0).finish();
        let v2147_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevalexprsolvermode_evalexpr_boxed_0());
        ctor(0, [v2147_x_2.clone(), v2147_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode" = {
        let v2149_x_1 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1();
        let v2149_x_2 = obj(p_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_boxed_0());
        ctor(0, [v2149_x_2.clone(), v2149_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_closed_1 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode._closed_1" = {
        let x_1 = boxed(0);
        let v2151_x_1 = s("SolverMode");
        let v2151_x_2 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_10_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2151_x_3 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_1_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let v2151_x_4 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0();
        let v2151_x_5 = c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_initfn_closed_6_00_x40_lean_meta_tactic_bvdecide_attr_921759773_hygctx_hyg_2();
        let x_2 = f_l_lean_name_mkstr5(v2151_x_5.clone(), v2151_x_4.clone(), v2151_x_3.clone(), v2151_x_2.clone(), v2151_x_1.clone());
        f_l_lean_expr_const_override(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_attr_0_lean_meta_tactic_bvdecide_instevaltermsolvermode_evalterm_closed_0 "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode.evalTerm._closed_0" = {
        s("Elab")
    } }
}
