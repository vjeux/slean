//! `Lean.Meta.Constructions.*` (`Lean/Meta/Constructions/`): the auxiliary constructions of
//! inductive types (`casesOn`, `recOn`, `brecOn`, `noConfusion`, `ctorIdx`, constructor
//! eliminators, sparse `casesOn`s), and the `MonadEnv` helpers they share, at `MetaM`.

pub mod b_rec_on;
pub mod cases_on;
pub mod cases_on_same_ctor;
pub mod ctor_elim;
pub mod ctor_idx;
pub mod no_confusion;
pub mod rec_on;
pub mod sparse_cases_on;
pub mod sparse_cases_on_eq;

use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::util::*;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantVal, ConstantValApi, ConstructorVal, Declaration, DefinitionSafety,
    DefinitionVal, DefinitionValApi, InductiveVal, RecursorVal, ReducibilityHints,
};
use lean_types::lean::environment::Exception as KernelException;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `getConstInfoInduct constName` (`Lean/MonadEnv.lean`) at `MetaM`.
pub fn get_const_info_induct(m: &mut MetaM<'_>, n: &Name) -> R<InductiveVal> {
    match env_find(m, n).map(|c| c.view_owned()) {
        Some(ConstantInfoOwned::Induct(v)) => Ok(v),
        _ => throw_error(m, m!("`", of_const_name(n), "` is not an inductive type")),
    }
}

/// `getConstInfoCtor constName` at `MetaM`.
pub fn get_const_info_ctor(m: &mut MetaM<'_>, n: &Name) -> R<ConstructorVal> {
    match env_find(m, n).map(|c| c.view_owned()) {
        Some(ConstantInfoOwned::Ctor(v)) => Ok(v),
        _ => throw_error(m, m!("`", of_const_name(n), "` is not a constructor")),
    }
}

/// `getConstInfoRec constName` at `MetaM`.
pub fn get_const_info_rec(m: &mut MetaM<'_>, n: &Name) -> R<RecursorVal> {
    match env_find(m, n).map(|c| c.view_owned()) {
        Some(ConstantInfoOwned::Rec(v)) => Ok(v),
        _ => throw_error(m, m!("`", of_const_name(n), "` is not a recursor")),
    }
}

/// The variants of a `ConstantInfo` these constructions read.
pub enum ConstantInfoOwned {
    Induct(InductiveVal),
    Ctor(ConstructorVal),
    Rec(RecursorVal),
    Other,
}

/// Owned views of a `ConstantInfo`.
pub trait ConstantInfoOwnedExt {
    fn view_owned(&self) -> ConstantInfoOwned;
}

impl ConstantInfoOwnedExt for lean_types::lean::declaration::ConstantInfo {
    fn view_owned(&self) -> ConstantInfoOwned {
        match self.view() {
            ConstantInfoView::InductInfo { val } => ConstantInfoOwned::Induct(val.clone()),
            ConstantInfoView::CtorInfo { val } => ConstantInfoOwned::Ctor(val.clone()),
            ConstantInfoView::RecInfo { val } => ConstantInfoOwned::Rec(val.clone()),
            _ => ConstantInfoOwned::Other,
        }
    }
}

/// `getConstVal constName` at `MetaM`.
pub fn get_const_val(m: &mut MetaM<'_>, n: &Name) -> R<ConstantVal> {
    let c = crate::core::rt::monad_env::get_const_info(m, (n).clone())?;
    Ok(crate::data::vocab::declaration::to_constant_val(&c))
}

/// `hasConst constName` at `MetaM`.
pub fn has_const(m: &MetaM<'_>, n: &Name) -> bool {
    crate::env::environment::contains(m.env().clone(), n.clone(), false)
}

/// `mkDefinitionValInferringUnsafe name levelParams type value hints` (`Lean/Environment.lean`).
pub fn mk_definition_val_inferring_unsafe(
    m: &MetaM<'_>,
    name: Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
    hints: ReducibilityHints,
) -> DefinitionVal {
    let env = m.env().clone();
    let safety = if crate::env::environment::has_unsafe(env.clone(), &ty)
        || crate::env::environment::has_unsafe(env, &value)
    {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    DefinitionVal::mk(
        ConstantVal::mk(name.clone(), level_params, ty),
        value,
        hints,
        safety,
        List::cons(name, List::nil()),
    )
}

/// `addDecl decl` (`Lean/AddDecl.lean`).
pub fn add_decl(m: &mut MetaM<'_>, decl: Declaration) -> R<()> {
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false).map(drop)
}

/// `modifyEnv f` at `MetaM`.
pub fn modify_env(
    m: &mut MetaM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    crate::meta::imports::meta_modify_env(m, f)
}

/// `setReducibilityStatus declName s` (`Lean/ReducibilityAttrs.lean`).
pub fn set_reducibility_status(m: &mut MetaM<'_>, decl_name: &Name, s: u8) {
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::env::reducibility_attrs::set_reducibility_status_core(
            env,
            n,
            lean_types::lean::reducibility_attrs::ReducibilityStatus::from_repr(s),
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            crate::meta_match::names::anonymous(),
        )
    })
}

/// `setReducibleAttribute declName`.
pub fn set_reducible_attribute(m: &mut MetaM<'_>, decl_name: &Name) {
    set_reducibility_status(m, decl_name, 0)
}

/// `modifyEnv fun env => markAuxRecursor env declName`.
pub fn mark_aux_recursor(m: &mut MetaM<'_>, decl_name: &Name) {
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::core::aux_recursor::mark_aux_recursor(env, n)
    })
}

/// `modifyEnv fun env => addProtected env declName`.
pub fn add_protected(m: &mut MetaM<'_>, decl_name: &Name) {
    let n = decl_name.clone();
    modify_env(m, |env| crate::core::modifiers::add_protected(env, n))
}

/// `enableRealizationsForConst n` (`Lean/CoreM.lean`).
pub fn enable_realizations_for_const(m: &mut MetaM<'_>, n: &Name) -> R<()> {
    crate::env::core_m_ops::core_enable_realizations_for_const(m.inner_mut(), n.clone()).map(drop)
}

/// `throwKernelException ex` (`Lean/Exception.lean`) at `MetaM`.
pub fn throw_kernel_exception<T>(m: &mut MetaM<'_>, ex: KernelException) -> R<T> {
    use lean_types::lean::environment::ExceptionView;
    if matches!(ex.view(), ExceptionView::Interrupted) {
        use lean_types::lean::exception::{Exception, ExceptionApi};
        let id = crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
            .get()
            .clone();
        return Err(Exception::internal(
            id,
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)),
        ));
    }
    let opts = m.options().clone();
    let msg = crate::data::vocab::message_format::kernel_exception_to_message_data(ex, opts);
    throw_error(m, msg)
}

/// `ofExceptKernelException x` at `MetaM`.
pub fn of_except_kernel_exception<T: lean_obj::Value + Clone>(
    m: &mut MetaM<'_>,
    x: lean_types::init::prelude::Except<KernelException, T>,
) -> R<T> {
    use lean_types::init::prelude::ExceptView;
    match x.view() {
        ExceptView::Ok { a0: a } => Ok(a.clone()),
        ExceptView::Error { a0: e } => throw_kernel_exception(m, e.clone()),
    }
}

/// `withLCtx {} {} x`: `x` in the empty local context.
pub fn with_empty_lctx<T>(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    let lctx = crate::data::vocab::local_context::mk_empty(lean_obj::Obj::boxed(0));
    m.with_local_context(lctx, lean_obj::LArray::new(), x)
}

/// `mkCtorIdxName indName` (`Lean/Meta/Constructions/CtorIdx.lean`).
pub fn ctor_idx_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), lean_obj::LString::new("ctorIdx"))
}

/// `mkCtorElimName indName` (`Lean/Meta/Constructions/CtorElim.lean`).
pub fn ctor_elim_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), lean_obj::LString::new("ctorElim"))
}

/// `asPrivateAs n1 n2` (`Lean/Meta/Constructions/CtorElim.lean`): `n1`'s user name, made private
/// like `n2`.
pub fn as_private_as(n1: &Name, n2: &Name) -> Name {
    let user = crate::core::private_name::private_to_user_name(n1.clone());
    match crate::core::private_name::private_prefix_q(n2).get() {
        Some(p) => slean_init::core_data::init::prelude::name_append_core(p, user),
        None => user,
    }
}

/// `mkConstructorElimName indName conName` (`Lean/Meta/Constructions/CtorElim.lean`).
pub fn constructor_elim_name(ind_name: &Name, con_name: &Name) -> Name {
    as_private_as(
        &Name::str(con_name.clone(), lean_obj::LString::new("elim")),
        ind_name,
    )
}
