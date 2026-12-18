//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/BVDecide/Attr.lean` (Copyright (c) 2024 Lean FRO,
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
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes",
    SYM_INT_TO_BIT_VEC = "int_toBitVec_sym",
    META_INT_TO_BIT_VEC = "int_toBitVec_meta",
    SIMPROC = "Lean.Meta.Simp.Simproc",
    SUM_INL = "Sum.inl",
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

/// `addBuiltin declName stx addDeclName` (private, `AttrM`; Lean v4.33): a `bv_normalize`
/// simproc's registration `addDeclName declName post (Sum.inl declName)`, declared as a builtin
/// initializer of a fresh `declName.declare` name (`post` unless the syntax says `↓`). A
/// declaration whose type is not `Simproc` is refused.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.addBuiltin",
    boxed
)]
pub fn add_builtin(
    m: &mut CoreM<'_>,
    decl_name: Name,
    stx: &Syntax,
    add_decl_name: Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::expr::ExprView;
    let post = crate::simp::simproc::builtin_simproc_post(stx);
    let info = get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    if !matches!(ty.view(), ExprView::Const { decl_name: n, .. } if n == SIMPROC.get()) {
        let r = m.ref_();
        let msg = m.add_message_context(of_str("unexpected type at bv_normalize simproc"))?;
        return Err(Exception::error(r, msg));
    }
    crate::simp::simproc::declare_simproc_builtin(m, decl_name, post, SUM_INL.get(), add_decl_name)
}

/// `Lean.Elab.Tactic.BVDecide.Frontend.addBVNormalizeProcBuiltinAttr declName post proc` (Lean
/// v4.33): `addSimprocBuiltinAttrCore builtinBVNormalizeSimprocsRef declName post proc`, what a
/// `builtin_simproc [bv_normalize]` declaration's initializer runs.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.BVDecide.Frontend.addBVNormalizeProcBuiltinAttr",
    io,
    boxed
)]
pub fn add_bv_normalize_proc_builtin_attr(
    decl_name: Name,
    post: bool,
    proc: crate::simp::simproc::Proc,
) -> crate::simp::simproc::IoRes<()> {
    crate::simp::simproc::add_simproc_builtin_attr_core(
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::BUILTIN_BV_NORMALIZE_SIMPROCS_REF
            .get(),
        decl_name,
        post,
        proc,
    )
}

/// `throwErrorAt ref msg` in `CoreM`.
fn throw_error_at<T>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = slean_init::core_data::init::prelude::replace_ref(r, &m.ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `isPotentialTypeAnalysisType declName`: an enum inductive or a non-recursive structure.
pub fn is_potential_type_analysis_type(m: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    if is_enum_type(m, decl_name.clone())? {
        return Ok(true);
    }
    let env = m.env();
    if !crate::env::structure::is_structure(env, decl_name.clone()) {
        return Ok(false);
    }
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(false);
    };
    Ok(!val.is_rec())
}

/// `elabBVDecideTypes stx?`: the types of the `types` clause, each once and in order; `none`
/// without one.
pub fn elab_bv_decide_types(m: &mut CoreM<'_>, stx: Option<&Syntax>) -> Res<Option<Vec<Name>>> {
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
        if !is_potential_type_analysis_type(m, &decl_name)? {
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

/// `isPotentialTypeAnalysisType declName`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.isPotentialTypeAnalysisType", boxed)]
pub fn entry_is_potential_type_analysis_type(m: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
    is_potential_type_analysis_type(m, &decl_name)
}

/// `elabBVDecideTypes stx?`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.elabBVDecideTypes", boxed)]
pub fn entry_elab_bv_decide_types(
    m: &mut CoreM<'_>,
    stx: lean_types::Option<TSyntax>,
) -> Res<lean_types::Option<LArray<Name>>> {
    let stx: Option<Syntax> = stx
        .get()
        .map(|s| lean_obj::Value::from_obj(lean_obj::Value::into_obj(s.clone())));
    Ok(match elab_bv_decide_types(m, stx.as_ref())? {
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
