//! Ports of Lean v4.36.0's `src/Lean/Meta/TransparencyMode.lean`, `src/Lean/Meta/Inductive.lean`
//! and `src/Lean/Meta/CheckTactic.lean` (Copyright Microsoft Corporation and Lean FRO, Apache
//! 2.0) on SAFETY.md's safe API: the transparency modes' hash, name and order;
//! `compatibleCtors`; and the `CheckGoalType` goals of `#check_tactic`.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::init::meta_types::TransparencyMode as T;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi as _, ConstructorValApi as _,
};
use lean_types::lean::exception::{Exception, ExceptionApi as _};
use lean_types::lean::message::{MessageDataContext, MessageDataContextApi as _};
use lean_types::lean::metavar_context::MetavarKind;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_CHECK_GOAL_TYPE = "Lean.Meta.CheckTactic.CheckGoalType";
}

/// `TransparencyMode.hash`.
pub fn transparency_hash(t: T) -> u64 {
    match t {
        T::All => 7,
        T::Default => 11,
        T::Reducible => 13,
        T::Instances => 17,
        T::Implicit => 23,
        T::None => 19,
    }
}

/// `TransparencyMode.toString`.
pub fn transparency_to_string(t: T) -> &'static str {
    match t {
        T::All => "all",
        T::Default => "default",
        T::Reducible => "reducible",
        T::Instances => "instances",
        T::Implicit => "implicit",
        T::None => "none",
    }
}

/// `compatibleCtors ctorName₁ ctorName₂`.
pub fn compatible_ctors(m: &mut MetaM<'_>, c1: &Name, c2: &Name) -> R<bool> {
    let ctor = |m: &mut MetaM<'_>, n: &Name| -> R<lean_types::lean::declaration::ConstructorVal> {
        match crate::meta::imports::environment_find_q(&m.env(), n)
            .as_ref()
            .map(|c| c.view())
        {
            Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
            Some(_) => crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                    "` is not a constructor"
                ),
            ),
            None => crate::meta::imports::throw_unknown_constant(m, n.clone()),
        }
    };
    let i1 = ctor(m, c1)?;
    let i2 = ctor(m, c2)?;
    if i1.induct() != i2.induct() {
        return Ok(false);
    }
    let r1 = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m,
        i1.to_constant_val().r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let r2 = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m,
        i2.to_constant_val().r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    m.is_def_eq(r1.snd().snd().clone(), r2.snd().snd().clone())
}

/// `CheckTactic.mkCheckGoalType val type`.
pub fn mk_check_goal_type(m: &mut MetaM<'_>, val: &Expr, ty: &Expr) -> R<Expr> {
    let lvl = m.mk_fresh_level_mvar()?;
    let c = Expr::r#const(
        N_CHECK_GOAL_TYPE.get().clone(),
        List::cons(lvl, List::nil()),
    );
    Ok(Expr::app(Expr::app(c, ty.clone()), val.clone()))
}

/// `throwErrorAt stx msg` in `MetaM`.
fn throw_error_at<X>(m: &mut MetaM<'_>, stx: &Syntax, msg: MessageData) -> R<X> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = MessageDataContext::mk(
        crate::env::environment::set_recording_deps(m.env(), false),
        m.mctx().clone(),
        m.lctx().clone(),
        m.inner().ctx().to_cold().options().clone(),
    );
    let msg = MessageData::with_context(ctx, msg);
    Err(Exception::error(
        slean_init::core_data::init::prelude::replace_ref(stx, m.inner().ctx().r#ref()),
        msg,
    ))
}

/// `CheckTactic.matchCheckGoalType stx goalType`.
pub fn match_check_goal_type(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    goal_type: &Expr,
) -> R<(Expr, Expr, Level)> {
    let u = m.mk_fresh_level_mvar()?;
    let ty = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(Expr::sort(u.clone())),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let val = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(ty.clone()),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let ext = Expr::app(
        Expr::app(
            Expr::r#const(
                N_CHECK_GOAL_TYPE.get().clone(),
                List::cons(u.clone(), List::nil()),
            ),
            ty.clone(),
        ),
        val.clone(),
    );
    if !m.is_def_eq(goal_type.clone(), ext.clone())? {
        let msg = m!(
            "Goal",
            crate::core::rt::message::indent_expr(goal_type),
            "\nis expected to match ",
            crate::core::rt::message::indent_expr(&ext)
        );
        return throw_error_at(m, stx, msg);
    }
    Ok((val, ty, u))
}

/// The compiled entries.
pub mod exports {
    use super::*;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.Meta.TransparencyMode.hash", boxed, repr(x0 = u8))]
    pub fn transparency_hash(t: T) -> u64 {
        super::transparency_hash(t)
    }
    #[lean_obj::lean_export("Lean.Meta.TransparencyMode.toString", boxed, repr(x0 = u8))]
    pub fn transparency_to_string(t: T) -> lean_obj::LString {
        lean_obj::LString::new(super::transparency_to_string(t))
    }
    #[lean_obj::lean_export("Lean.Meta.TransparencyMode.lt", boxed, repr(x0 = u8, x1 = u8))]
    pub fn transparency_lt(a: T, b: T) -> bool {
        crate::meta::imports::transparency_lt(a, b)
    }
    #[lean_obj::lean_export("Lean.Meta.compatibleCtors", boxed)]
    pub fn compatible_ctors(m: &mut MetaM<'_>, c1: Name, c2: Name) -> R<bool> {
        super::compatible_ctors(m, &c1, &c2)
    }
    #[lean_obj::lean_export("Lean.Meta.CheckTactic.mkCheckGoalType", boxed)]
    pub fn mk_check_goal_type(m: &mut MetaM<'_>, val: Expr, ty: Expr) -> R<Expr> {
        super::mk_check_goal_type(m, &val, &ty)
    }
    #[lean_obj::lean_export("Lean.Meta.CheckTactic.matchCheckGoalType", boxed)]
    pub fn match_check_goal_type(
        m: &mut MetaM<'_>,
        stx: &Syntax,
        goal_type: Expr,
    ) -> R<Prod<Expr, Prod<Expr, Level>>> {
        let (v, t, u) = super::match_check_goal_type(m, stx, &goal_type)?;
        Ok(Prod::new(v, Prod::new(t, u)))
    }
}

#[allow(dead_code)]
fn _unused(_: LArray<Expr>) {}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_meta_transparencymode_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_TransparencyMode_hash___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.TransparencyMode.instHashable_lean", module = "Lean.Meta.TransparencyMode")] pub c_l_lean_meta_transparencymode_insthashable_lean "Lean.Meta.TransparencyMode.instHashable_lean" = { obj(p_l_lean_meta_transparencymode_hash_boxed_0()) } }
}
