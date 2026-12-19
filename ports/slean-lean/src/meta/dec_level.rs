//! Port of Lean v4.36.0's `src/Lean/Meta/DecLevel.lean` and `src/Lean/Meta/CtorRecognizer.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API: `decLevel?` (the
//! predecessor of a universe level, assigning `?u := succ ?v` when needed), `getDecLevel`, and the
//! constructor-application recognizers (`isConstructorApp?`, `constructorApp?`, their primed
//! variants that see through `Nat` offsets and `whnf`).

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;

use crate::core::rt::message::of_level;
use crate::core::rt::views::*;
use crate::m;
use lean_obj::Nat;
use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal, ConstructorValApi as _};

crate::static_name! {
    N_NAT_SUCC = "Nat.succ";
    C_LEVEL_STEP = "Meta.isLevelDefEq.step";
}

/// `decAux? u` under `canAssignMVars`.
fn dec_aux(m: &mut MetaM<'_>, u: &Level, can_assign: bool) -> MetaResult<Option<Level>> {
    match u.view() {
        LevelView::Zero | LevelView::Param { .. } => Ok(None),
        LevelView::Mvar { a0 } => {
            let mvar_id = a0.clone();
            let mctx = m.mctx().clone();
            if let Some(v) = crate::data::vocab::metavar_context::get_level_mvar_assignment_exp(
                mctx,
                mvar_id.clone(),
            )
            .get()
            .cloned()
            {
                return dec_aux(m, &v, can_assign);
            }
            if crate::meta::meta_basic::lmvar_id_is_read_only(m, &mvar_id)? || !can_assign {
                return Ok(None);
            }
            let v = m.mk_fresh_level_mvar()?;
            let succ = Level::succ(v.clone());
            if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_LEVEL_STEP.get()) {
                let msg = m!(
                    "decAux?, ",
                    of_level(&Level::mvar(mvar_id.clone())),
                    " := ",
                    of_level(&succ)
                );
                crate::core::rt::trace::add_trace(m, C_LEVEL_STEP.get(), msg)?;
            }
            crate::meta::imports::assign_level_mvar(m, mvar_id, succ);
            Ok(Some(v))
        }
        LevelView::Succ { a0 } => Ok(Some(a0.clone())),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            let (a, b) = (a0.clone(), a1.clone());
            let Some(a) = dec_aux(m, &a, false)? else {
                return Ok(None);
            };
            let Some(b) = dec_aux(m, &b, false)? else {
                return Ok(None);
            };
            Ok(Some(crate::data::vocab::level::mk_level_max_prime(a, b)))
        }
    }
}

/// `decLevel? u`: the metavariable context is restored when `u` has no predecessor.
pub fn dec_level_q(m: &mut MetaM<'_>, u: &Level) -> MetaResult<Option<Level>> {
    let mctx = m.mctx().clone();
    match dec_aux(m, u, true)? {
        Some(v) => Ok(Some(v)),
        None => {
            m.modify_mctx(|_| mctx);
            Ok(None)
        }
    }
}

/// `decLevel u`.
pub fn dec_level(m: &mut MetaM<'_>, u: &Level) -> MetaResult<Level> {
    match dec_level_q(m, u)? {
        Some(v) => Ok(v),
        None => crate::meta::imports::throw_error_meta(
            m,
            m!(
                "invalid universe level, ",
                of_level(u),
                " is not greater than 0"
            ),
        ),
    }
}

/// `getDecLevel type`.
pub fn get_dec_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Level> {
    let l = crate::meta::infer_type::get_level(m, ty)?;
    let l = crate::meta::meta_basic::exports::normalize_level(m, l)?;
    dec_level(m, &l)
}

/// `getDecLevel? type`.
pub fn get_dec_level_q(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<Level>> {
    let l = crate::meta::infer_type::get_level(m, ty)?;
    let l = crate::meta::meta_basic::exports::normalize_level(m, l)?;
    dec_level_q(m, &l)
}

/// `getConstructorVal? env ctorName`.
fn get_constructor_val_q(m: &mut MetaM<'_>, ctor_name: &Name) -> Option<ConstructorVal> {
    let info =
        m.with_env_ref(|env| crate::env::environment::find_non_thm(env, ctor_name, false))?;
    match info.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    }
}

fn arity_ok(v: &ConstructorVal, e: &Expr) -> bool {
    let n = v.num_params().add(v.num_fields());
    n == Nat::small(e.get_app_num_args())
}

/// `isConstructorAppCore? e`.
pub fn is_constructor_app_core_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<ConstructorVal>> {
    let Some(n) = e.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    let Some(v) = get_constructor_val_q(m, &n) else {
        return Ok(None);
    };
    Ok(if arity_ok(&v, e) { Some(v) } else { None })
}

/// `isConstructorApp? e`.
pub fn is_constructor_app_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<ConstructorVal>> {
    let e = crate::meta::lit_values::exports::lit_to_ctor(m, e.clone())?;
    is_constructor_app_core_q(m, &e)
}

fn nat_succ_val(m: &mut MetaM<'_>) -> MetaResult<Option<ConstructorVal>> {
    let info = crate::core::rt::monad_env::get_const_info(m, N_NAT_SUCC.get().clone())?;
    Ok(match info.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    })
}

/// `try x catch _ => return none` (interrupts and runtime exceptions propagate).
fn try_or_none<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Option<T>>,
) -> MetaResult<Option<T>> {
    lean_obj::except::try_catch(m, x, |_, _| Ok(None))
}

/// `isConstructorApp'? e`.
pub fn is_constructor_app_prime_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<ConstructorVal>> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        if let Some((_, k)) = crate::meta::offset::is_offset_q(m, e)? {
            if k.is_zero() {
                return Ok(None);
            }
            return nat_succ_val(m);
        }
        if let Some(r) = is_constructor_app_q(m, e)? {
            return Ok(Some(r));
        }
        try_or_none(m, |m| {
            let e2 = m.whnf(e.clone())?;
            is_constructor_app_q(m, &e2)
        })
    }
}

/// `isConstructorApp e`.
pub fn is_constructor_app(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    Ok(is_constructor_app_q(m, e)?.is_some())
}

/// `isConstructorApp' e`.
pub fn is_constructor_app_prime(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    if is_constructor_app(m, e)? {
        return Ok(true);
    }
    let e2 = m.whnf(e.clone())?;
    is_constructor_app(m, &e2)
}

/// `constructorApp? e`.
pub fn constructor_app_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<(ConstructorVal, Vec<Expr>)>> {
    let e = crate::meta::lit_values::exports::lit_to_ctor(m, e.clone())?;
    let Some(n) = e.get_app_fn().const_name().cloned() else {
        return Ok(None);
    };
    let Some(v) = get_constructor_val_q(m, &n) else {
        return Ok(None);
    };
    if arity_ok(&v, &e) {
        Ok(Some((v, e.get_app_args().to_vec())))
    } else {
        Ok(None)
    }
}

/// `constructorApp'? e`.
pub fn constructor_app_prime_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<(ConstructorVal, Vec<Expr>)>> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        if let Some((e2, k)) = crate::meta::offset::is_offset_q(m, e)? {
            if k.is_zero() {
                return Ok(None);
            }
            let Some(val) = nat_succ_val(m)? else {
                return Ok(None);
            };
            if k == Nat::small(1) {
                return Ok(Some((val, vec![e2])));
            }
            let arg = crate::data::vocab::expr3::mk_nat_add(
                e2,
                crate::data::vocab::expr::mk_nat_lit(k.sub(&Nat::small(1))),
            );
            return Ok(Some((val, vec![arg])));
        }
        if let Some(r) = constructor_app_q(m, e)? {
            return Ok(Some(r));
        }
        try_or_none(m, |m| {
            let e2 = m.whnf(e.clone())?;
            constructor_app_q(m, &e2)
        })
    }
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    type R<T> = MetaResult<T>;
    fn opt<T: lean_obj::Value>(v: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(v)
    }
    fn pair(
        v: Option<(ConstructorVal, Vec<Expr>)>,
    ) -> lean_types::Option<lean_types::Prod<ConstructorVal, LArray<Expr>>> {
        opt(v.map(|(c, a)| lean_types::Prod::new(c, LArray::from_vec(a))))
    }

    #[lean_obj::lean_export("Lean.Meta.decLevel?", boxed)]
    pub fn dec_level_q(m: &mut MetaM<'_>, u: Level) -> R<lean_types::Option<Level>> {
        Ok(opt(super::dec_level_q(m, &u)?))
    }
    #[lean_obj::lean_export("Lean.Meta.decLevel", boxed)]
    pub fn dec_level(m: &mut MetaM<'_>, u: Level) -> R<Level> {
        super::dec_level(m, &u)
    }
    #[lean_obj::lean_export("Lean.Meta.getDecLevel", boxed)]
    pub fn get_dec_level(m: &mut MetaM<'_>, t: Expr) -> R<Level> {
        super::get_dec_level(m, &t)
    }
    #[lean_obj::lean_export("Lean.Meta.getDecLevel?", boxed)]
    pub fn get_dec_level_q(m: &mut MetaM<'_>, t: Expr) -> R<lean_types::Option<Level>> {
        Ok(opt(super::get_dec_level_q(m, &t)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isConstructorAppCore?", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_constructor_app_core_q(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> R<lean_types::Option<ConstructorVal>> {
        Ok(opt(super::is_constructor_app_core_q(m, e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isConstructorApp?", boxed)]
    pub fn is_constructor_app_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<ConstructorVal>> {
        Ok(opt(super::is_constructor_app_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isConstructorApp'?", boxed)]
    pub fn is_constructor_app_prime_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<ConstructorVal>> {
        Ok(opt(super::is_constructor_app_prime_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isConstructorApp", boxed)]
    pub fn is_constructor_app(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_constructor_app(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.isConstructorApp'", boxed)]
    pub fn is_constructor_app_prime(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_constructor_app_prime(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.constructorApp?", boxed)]
    pub fn constructor_app_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<ConstructorVal, LArray<Expr>>>> {
        Ok(pair(super::constructor_app_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.constructorApp'?", boxed)]
    pub fn constructor_app_prime_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<ConstructorVal, LArray<Expr>>>> {
        Ok(pair(super::constructor_app_prime_q(m, &e)?))
    }
}
