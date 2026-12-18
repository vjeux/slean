//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Attr.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): the `bv_normalize` simp set and its simprocs (`builtin_simproc
//! [bv_normalize]`), and the `bv_decide` family's configuration.
//!
//! `elabBVDecideConfig` is `declare_config_elab`'s generated code, run by slean-elab's shared
//! configuration engine through slean-core's hook (spec 002 DEC-12); the trace classes, the option
//! and the attributes are initializers.

use crate::core::rt::message::of_str;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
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
