//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Attr.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): which types the structure and enum analysis may be restricted to, and the
//! `types [T₁, …, Tₙ]` clause of the `bv_decide` family of tactics.
//!
//! `elabBVDecideConfig` is `declare_config_elab`'s generated code, run by slean-elab's shared
//! configuration engine through slean-core's hook (spec 002 DEC-12); the trace classes, the option
//! and the attributes are initializers.

use crate::core::rt::message::{MessageData, of_str};
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean_std::tactic::bv_decide::syntax::{BVDecideConfig, BVDecideConfigApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_base::names::NameLit;

type Res<T> = Result<T, Exception>;

names! {
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes";
    SYM_INT_TO_BIT_VEC = "int_toBitVec_sym";
    META_INT_TO_BIT_VEC = "int_toBitVec_meta";
}

/// `getConstInfo declName` at `CoreM`.
fn get_const_info(
    m: &mut CoreM<'_>,
    n: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, n)
}

/// `isEnumType declName` (src/Lean/MonadEnv.lean) at `CoreM`: a non-`Prop`, non-recursive, safe
/// inductive with one type former, no parameters or indices, and constructors all without fields.
fn is_enum_type(m: &mut CoreM<'_>, n: Name) -> Result<bool, Exception> {
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let ci = get_const_info(m, n)?;
    let ConstantInfoView::InductInfo { val: info } = ci.view() else {
        return Ok(false);
    };
    let info = info.clone();
    if !(!crate::data::vocab::expr::is_prop(info.to_constant_val().r#type())
        // `numTypeFormers` = `all.length + numNested`
        && info.num_nested().to_u64().map(|k| info.all().iter().count() as u64 + k) == Some(1)
        && info.num_indices() == &lean_obj::Nat::small(0)
        && info.num_params() == &lean_obj::Nat::small(0)
        && info.ctors().iter().next().is_some()
        && !info.is_rec()
        && !info.is_unsafe())
    {
        return Ok(false);
    }
    for ctor in info.ctors().iter() {
        let cc = get_const_info(m, ctor.clone())?;
        let ConstantInfoView::CtorInfo { val: c } = cc.view() else {
            return Ok(false);
        };
        if c.num_fields() != &lean_obj::Nat::small(0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `symIntToBitVecName`.
pub fn sym_int_to_bit_vec_name() -> Name {
    SYM_INT_TO_BIT_VEC.get().clone()
}

/// `metaIntToBitVecName`.
pub fn meta_int_to_bit_vec_name() -> Name {
    META_INT_TO_BIT_VEC.get().clone()
}

/// `throwErrorAt ref msg` in `CoreM`.
fn throw_error_at<T>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = slean_init::core_data::init::prelude::replace_ref(r, &m.ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `isPotentialTypeAnalysisType cfg declName`: an enum inductive (when enums are analyzed) or a
/// non-recursive structure (when structures are).
pub fn is_potential_type_analysis_type(
    m: &mut CoreM<'_>,
    cfg: &BVDecideConfig,
    decl_name: &Name,
) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    if cfg.enums() && is_enum_type(m, decl_name.clone())? {
        return Ok(true);
    }
    let env = m.env();
    if !cfg.structures() || !crate::env::structure::is_structure(env, decl_name.clone()) {
        return Ok(false);
    }
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(false);
    };
    Ok(!val.is_rec())
}

/// `elabBVDecideTypes stx? cfg`: the types of the `types` clause, each once and in order; `none`
/// without one.
pub fn elab_bv_decide_types(
    m: &mut CoreM<'_>,
    stx: Option<&Syntax>,
    cfg: &BVDecideConfig,
) -> Res<Option<Vec<Name>>> {
    let Some(stx) = stx else {
        return Ok(None);
    };
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_BV_TYPES.get()) {
        return throw_error_at(m, stx, of_str("unexpected `types` clause"));
    }
    let sep = slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(2));
    let args = slean_init::core_data::init::prelude::syntax_get_args(&sep);
    // `ids.getElems`: the identifiers between the separators.
    let ids: Vec<Syntax> = args.iter().step_by(2).cloned().collect();
    let mut types: Vec<Name> = Vec::new();
    for id in &ids {
        let decl_name =
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                m,
                id.clone(),
                lean_types::Option::none(),
            )?;
        if !is_potential_type_analysis_type(m, cfg, &decl_name)? {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("`"),
                    crate::data::vocab::message::message_of_name(decl_name),
                ),
                of_str(
                    "` cannot be used in a `types` clause, only non-recursive structures and enum inductives are supported",
                ),
            );
            return throw_error_at(m, id, msg);
        }
        if !types
            .iter()
            .any(|t| lean_types::externs::init::prelude::name_beq(t, &decl_name))
        {
            types.push(decl_name);
        }
    }
    Ok(Some(types))
}

/// `elabBVDecideConfig cfg init logExceptions` (`declare_config_elab elabBVDecideConfig
/// BVDecideConfig`, Attr.lean:42): the configuration syntax over `init` through the shared
/// engine, its exceptions logged when `logExceptions` and the tactic context's `recover` are set.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.elabBVDecideConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_bv_decide_config(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: Syntax,
    init: BVDecideConfig,
    log: bool,
) -> Res<BVDecideConfig> {
    use lean_types::derive_config::LeanConfigTy;
    use lean_types::lean::elab::tactic::basic::ContextApi as _;
    let log = log && t.ctx().recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::core::config_elab::elab_config(
        c,
        &<BVDecideConfig as LeanConfigTy>::TY,
        cfg,
        lean_obj::Value::into_obj(init),
        log,
    )
    .map(lean_obj::Value::from_obj)
}

/// `elabEprConfig cfg init logExceptions` (`declare_config_elab elabEprConfig EprConfig`, new in
/// v4.37): the `epr` tactic's configuration, as [`elab_bv_decide_config`] elaborates bv_decide's.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.elabEprConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_epr_config(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: Syntax,
    init: lean_types::lean_std::tactic::bv_decide::syntax::EprConfig,
    log: bool,
) -> Res<lean_types::lean_std::tactic::bv_decide::syntax::EprConfig> {
    use lean_types::derive_config::LeanConfigTy;
    use lean_types::lean::elab::tactic::basic::ContextApi as _;
    let log = log && t.ctx().recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::core::config_elab::elab_config(
        c,
        &<lean_types::lean_std::tactic::bv_decide::syntax::EprConfig as LeanConfigTy>::TY,
        cfg,
        lean_obj::Value::into_obj(init),
        log,
    )
    .map(lean_obj::Value::from_obj)
}

lean_obj::import! {
    /// `instEvalExprEprConfig.evalExpr`, as its instance holds it.
    pap fn eval_expr_epr_config_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___boxed" / 6;
    /// `instEvalExprEprSymBreak.evalExpr`, as its instance holds it.
    pap fn eval_expr_epr_sym_break_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___boxed" / 6;
    /// `instEvalTermEprSymBreak.evalTerm`, as its instance holds it.
    pap fn eval_term_epr_sym_break_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___boxed" / 8;
}

/// The type `n` as an expression (`Expr.const n []`).
fn type_const(n: NameLit) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::ExprApi as _;
    lean_types::lean::expr::Expr::r#const(crate::data::names::of(n), lean_types::List::nil())
}

/// The derived `EvalExpr`/`EvalTerm` instances of v4.37's `EprConfig` and `EprSymBreak`
/// (`declare_config_elab elabEprConfig`): constants, built on first use and kept persistent.
pub mod epr_config_instances {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprConfig", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_bvdecide_attr_instevalexpreprconfig "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprConfig" = {
        let ty = <lean_types::Option<lean_types::lean::expr::Expr> as lean_types::OptionApi<_>>::some(super::type_const(name!("Lean.Elab.Tactic.BVDecide.EprConfig")));
        lean_obj::Obj::new_ctor(0, [lean_obj::Value::into_obj(super::eval_expr_epr_config_pap()), lean_obj::Value::into_obj(ty)], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprSymBreak", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_bvdecide_attr_instevalexpreprsymbreak "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprSymBreak" = {
        let ty = <lean_types::Option<lean_types::lean::expr::Expr> as lean_types::OptionApi<_>>::some(super::type_const(name!("Lean.Elab.Tactic.BVDecide.EprSymBreak")));
        lean_obj::Obj::new_ctor(0, [lean_obj::Value::into_obj(super::eval_expr_epr_sym_break_pap()), lean_obj::Value::into_obj(ty)], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermEprSymBreak", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_private_bvdecide_attr_instevaltermeprsymbreak "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermEprSymBreak" = {
        let ty = super::type_const(name!("Lean.Elab.Tactic.BVDecide.EprSymBreak"));
        lean_obj::Obj::new_ctor(0, [lean_obj::Value::into_obj(super::eval_term_epr_sym_break_pap()), lean_obj::Value::into_obj(ty)], 0).finish()
    } }
}

/// `isPotentialTypeAnalysisType cfg declName`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.isPotentialTypeAnalysisType", boxed)]
pub fn entry_is_potential_type_analysis_type(
    m: &mut CoreM<'_>,
    cfg: &BVDecideConfig,
    decl_name: Name,
) -> Res<bool> {
    is_potential_type_analysis_type(m, cfg, &decl_name)
}

/// `elabBVDecideTypes stx? cfg`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.elabBVDecideTypes", boxed)]
pub fn entry_elab_bv_decide_types(
    m: &mut CoreM<'_>,
    stx: lean_types::Option<TSyntax>,
    cfg: &BVDecideConfig,
) -> Res<lean_types::Option<LArray<Name>>> {
    let stx: Option<Syntax> = stx
        .get()
        .map(|s| lean_obj::Value::from_obj(lean_obj::Value::into_obj(s.clone())));
    Ok(match elab_bv_decide_types(m, stx.as_ref(), cfg)? {
        Some(t) => lean_types::Option::some(LArray::from_vec(t)),
        None => lean_types::Option::none(),
    })
}

/// `symIntToBitVecName`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.symIntToBitVecName",
    module = "Lean.Meta.Tactic.BVDecide.Attr"
)]
pub fn entry_sym_int_to_bit_vec_name() -> Name {
    sym_int_to_bit_vec_name()
}

/// `metaIntToBitVecName`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.metaIntToBitVecName",
    module = "Lean.Meta.Tactic.BVDecide.Attr"
)]
pub fn entry_meta_int_to_bit_vec_name() -> Name {
    meta_int_to_bit_vec_name()
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.elabBVDecideConfig.evalConfigItem", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_bvdecide_evalconfigitem "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.elabBVDecideConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.elabEprConfig.evalConfigItem", module = "Lean.Meta.Tactic.BVDecide.Attr")] pub c_l_epr_evalconfigitem "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.elabEprConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::lean_std::tactic::bv_decide::syntax::EprConfig as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
