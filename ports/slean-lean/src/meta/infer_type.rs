//! Port of Lean v4.33.1's `src/Lean/Meta/InferType.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `inferType` (`@[export lean_infer_type]`), with its configuration and `Meta`'s cache of
//! types, and what is asked of it. How a type is worked out, and `getLevel`, `isProp`, `isProof`, `isType` and
//! `typeFormerTypeLevel`, are `slean_meta_arena::typing`'s, for both forms of a term (spec 027 FR41, FR66): here they are asked
//! of Lean's objects, and only what reduces a term (`whnf`) asks the engine.

use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::form::MetaObjects;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_meta_arena::Throw;
use slean_meta_arena::defeq::LB;
use slean_meta_arena::typing;
use slean_term::form::instantiate::instantiate_beta_rev;

pub use lean_types::lean::data::l_bool::LBool;

/// `e.instantiateBetaRevRange start stop args`: `instantiateRevRange`, beta-reducing the
/// applications whose head becomes a lambda.
pub fn instantiate_beta_rev_range(
    e: &Expr,
    start: usize,
    stop: usize,
    args: &LArray<Expr>,
) -> Expr {
    if !(e.loose_bvar_range() > 0 && stop > start) {
        return e.clone();
    }
    assert!(
        stop <= args.len(),
        "instantiateBetaRevRange: stop out of range"
    );
    let args = args.as_slice()[start..stop].iter().map(Term);
    let args: smallvec::SmallVec<[Term<'_>; 8]> = args.collect();
    let mut kept = Kept::default();
    let r = instantiate_beta_rev(&mut Objects::new(&mut kept), Term(e), &args);
    r.0.clone()
}

fn throw<T>(m: &mut MetaM<'_>, msg: crate::core::rt::message::MessageData) -> MetaResult<T> {
    lean::throw_error_meta(m, msg)
}

/// `throwFunctionExpected f`.
pub fn throw_function_expected<T>(m: &mut MetaM<'_>, f: &Expr) -> MetaResult<T> {
    throw(m, m!("function expected", indent_expr(f)))
}

/// `throwIncorrectNumberOfLevels constName us`.
fn throw_incorrect_number_of_levels<T>(
    m: &mut MetaM<'_>,
    c: &Name,
    us: &List<Level>,
) -> MetaResult<T> {
    let e = Expr::r#const(c.clone(), us.clone());
    throw(m, m!("incorrect number of universe levels ", e))
}

/// `inferConstType c us`.
pub fn infer_const_type(m: &mut MetaM<'_>, c: &Name, us: &List<Level>) -> MetaResult<Expr> {
    // `getConstVal c` lent (slean-env's lending lookup): the arity check and
    // `instantiateTypeLevelParams`'s cache hit read the constant in place; only a miss clones it.
    enum Found {
        Unknown,
        BadLevels,
        Hit(Expr),
        Miss(lean_types::lean::declaration::ConstantVal),
    }
    let found = m.with_env_ref(|env| {
        crate::env::environment::find_const_val_with(env, c, false, |cv| match cv {
            None => Found::Unknown,
            Some(cv) if cv.level_params().len() != us.len() => Found::BadLevels,
            Some(cv) => match crate::env::core_m_ops::inst_level_type_cached(m.inner(), c, us) {
                Some(r) => Found::Hit(r),
                None => Found::Miss(cv.clone()),
            },
        })
    });
    match found {
        Found::Hit(r) => Ok(r),
        Found::Miss(cinfo) => lean::instantiate_type_level_params(m, cinfo, us.clone()),
        Found::BadLevels => throw_incorrect_number_of_levels(m, c, us),
        Found::Unknown => crate::core::rt::monad_env::throw_unknown_constant(m, c.clone()),
    }
}

/// `throwTypeExpected type`.
pub fn throw_type_expected<T>(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<T> {
    throw(m, m!("type expected", indent_expr(ty)))
}

/// `getLevel type`: `u` when `type : Sort u`; an assignable metavariable type becomes `Sort ?u`.
pub fn get_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Level> {
    let mut kept = Kept::default();
    let u = typing::get_level(&mut MetaObjects::new(&mut kept, m), Term(ty))?;
    Ok(u.clone())
}

/// `withInferTypeConfig x`.
pub fn with_infer_type_config<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
    fn flags_set(cfg: &lean_types::lean::meta::basic::Config) -> bool {
        cfg.beta()
            && cfg.iota()
            && cfg.zeta()
            && cfg.zeta_have()
            && cfg.zeta_delta()
            && cfg.proj() == lean::PROJ_YES_WITH_DELTA
            && cfg.eta_struct() == lean::ETA_STRUCT_ALL
    }
    let raise = lean::transparency_lt(m.transparency(), TransparencyMode::Default);
    if !raise && flags_set(m.config_ref()) {
        return k(m);
    }
    // `withAtLeastTransparency .default`, then `withConfig` of the flags when they are not all
    // set: one derived context, memoized by the context's identity.
    crate::meta::derived_ctx::with_derived_ctx(
        m,
        crate::meta::derived_ctx::Site::InferTypeConfig,
        |ctx| {
            let mut keyed = ctx.keyed_config().clone();
            if lean::transparency_lt(keyed.config().transparency(), TransparencyMode::Default) {
                keyed = crate::meta::basic_state::config_with_key_set_transparency(
                    TransparencyMode::Default,
                    &keyed,
                );
            }
            if !flags_set(keyed.config()) {
                let cfg = crate::core::rt::core_m::copy_of(keyed.config())
                    .with_beta(true)
                    .with_iota(true)
                    .with_zeta(true)
                    .with_zeta_have(true)
                    .with_zeta_delta(true)
                    .with_proj(lean::PROJ_YES_WITH_DELTA)
                    .with_eta_struct(lean::ETA_STRUCT_ALL);
                keyed = lean::config_to_config_with_key(cfg);
            }
            crate::core::rt::core_m::copy_of(ctx).with_keyed_config(keyed)
        },
        k,
    )
}

/// `inferTypeImp e` (`@[export lean_infer_type]`): `withIncRecDepth <| withInferTypeConfig (infer e)`.
pub fn infer_type_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    m.with_inc_rec_depth(|m| infer(m, consume_mdata(&e)))
}

/// `inferTypeImp.infer e`, its configuration set where something can ask for it.
fn infer(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    match e.view() {
        ExprView::Const { us, .. } if !us.is_nil() => {}
        ExprView::Const { .. } | ExprView::Fvar { .. } | ExprView::Mvar { .. } => {
            return declared_type(m, e);
        }
        ExprView::Sort { u } => return Ok(Expr::sort(Level::succ(u.clone()))),
        ExprView::Lit { a0 } => return Ok(crate::data::vocab::expr::literal_type(a0)),
        ExprView::Bvar { .. } => {
            return crate::meta::arena::throw_meta(m, Throw::LooseBVar(e.clone()));
        }
        _ => {}
    }
    with_infer_type_config(m, |m| check_infer_type_cache(m, e))
}

/// `checkInferTypeCache e k`, `k` what `inferTypeImp.infer` has for `e` there.
fn check_infer_type_cache(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::basic::{
        CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, ExprConfigCacheKey, StateApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    let ctx = m.context();
    let key = (ctx.cache_infer_type() && !e.has_mvar())
        .then(|| ExprConfigCacheKey::mk(e.clone(), ctx.keyed_config().key()));
    if let Some(key) = &key
        && let Some(ty) = m.with_state(|s| s.cache().infer_type().find(key).cloned())
    {
        return Ok(ty);
    }
    m.inner_mut().check_interrupted()?;
    let ty = match e.view() {
        ExprView::Const { .. } => declared_type(m, e)?,
        _ => {
            let before = crate::meta::arena::Before::of(m);
            let mut kept = Kept::default();
            let ty = typing::infer(&mut MetaObjects::new(&mut kept, m), Term(e))?;
            let ty = ty.0.clone();
            if let Some(before) = before {
                crate::meta::arena::recheck_type(m, e, &ty, before);
            }
            ty
        }
    };
    if let Some(key) = key
        && !ty.has_mvar()
    {
        let entry = ty.clone();
        let add = |c: PersistentHashMap<ExprConfigCacheKey, Expr>| c.insert(key, entry);
        lean::modify_meta_cache_field(m, lean::CACHE_INFER_TYPE, add);
    }
    Ok(ty)
}

// ---------------------------------------------------------------------------------------------
// `isProp`, `isProof`, `isType`: `slean_meta_arena::typing`'s, asked of Lean's objects.

/// The type that `e`, a constant or a variable, is declared with (`inferConstType`, `inferFVarType`, `inferMVarType`).
pub fn declared_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    match e.view() {
        ExprView::Const { decl_name, us } => infer_const_type(m, decl_name, us),
        ExprView::Fvar { fvar_id } => match crate::meta::meta_basic::lctx_find(m.lctx(), fvar_id) {
            Some(d) => {
                use crate::meta::basic::LocalDeclExt as _;
                Ok(d.type_().clone())
            }
            None => lean::fvar_id_throw_unknown(m, fvar_id.clone()),
        },
        ExprView::Mvar { mvar_id } => match lean::metavar_context_find_decl_q(&m.mctx(), mvar_id) {
            Some(d) => Ok(d.r#type().clone()),
            None => crate::meta::arena::throw_meta(m, Throw::UnknownMVar(e.clone())),
        },
        _ => unreachable!("a constant or a variable"),
    }
}

/// `f`, asked of the term `e`.
macro_rules! of_a_term {
    ($(#[$doc:meta])* $vis:vis fn $f:ident -> $t:ty) => {
        $(#[$doc])*
        $vis fn $f(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<$t> {
            typing::$f(&mut MetaObjects::new(&mut Kept::default(), m), Term(e))
        }
    };
}

of_a_term! {
    /// `isPropQuick e`
    pub fn is_prop_quick -> LB
}
of_a_term! {
    /// `isProofQuick e`
    pub fn is_proof_quick -> LB
}
of_a_term! {
    /// `isProp e`
    pub fn is_prop -> bool
}
of_a_term! {
    /// `isProof e`
    pub fn is_proof -> bool
}
of_a_term! {
    /// `isType e`
    pub fn is_type -> bool
}

/// `savingCache x`: Meta's caches are as before when it's done.
fn saving_cache<R>(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::meta::basic::StateApi as _;
    let saved = m.with_state(|s| s.cache().clone());
    let r = x(m);
    m.state().update(|s| s.with_cache(saved));
    r
}

/// `typeFormerTypeLevel type`: `u` when `type` is `Sort u` or `As → Sort u`.
pub fn type_former_type_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<Level>> {
    let mut kept = Kept::default();
    if let Some(u) = typing::type_former_type_level_quick(&Objects::new(&mut kept), Term(ty)) {
        return Ok(Some(u.clone()));
    }
    saving_cache(m, |m| {
        let u = typing::type_former_type_level(&mut MetaObjects::new(&mut kept, m), Term(ty))?;
        Ok(u.cloned())
    })
}

/// `isTypeFormerType type`.
pub fn is_type_former_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<bool> {
    Ok(type_former_type_level(m, ty)?.is_some())
}

/// `isPropFormerType type`.
pub fn is_prop_former_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<bool> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    Ok(type_former_type_level(m, ty)? == Some(Level::zero()))
}

/// `isTypeFormer e`: two questions, as Lean asks them.
pub fn is_type_former(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    let ty = infer_type_imp(m, e.clone())?;
    is_type_former_type(m, &ty)
}

/// Whether `t` mentions one of the free variables `xs`.
fn has_any_fvar_of(t: &Expr, xs: &[Expr]) -> bool {
    if !t.has_fvar() {
        return false;
    }
    match t.view() {
        ExprView::Fvar { .. } => xs.iter().any(|x| x == t),
        ExprView::App { r#fn, arg } => has_any_fvar_of(r#fn, xs) || has_any_fvar_of(arg, xs),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => has_any_fvar_of(binder_type, xs) || has_any_fvar_of(body, xs),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => has_any_fvar_of(r#type, xs) || has_any_fvar_of(value, xs) || has_any_fvar_of(body, xs),
        ExprView::Mdata { expr, .. } => has_any_fvar_of(expr, xs),
        ExprView::Proj { r#struct, .. } => has_any_fvar_of(r#struct, xs),
        _ => false,
    }
}

/// `arrowDomainsN n type`.
pub fn arrow_domains_n(m: &mut MetaM<'_>, n: usize, ty: &Expr) -> MetaResult<LArray<Expr>> {
    let ty0 = ty.clone();
    m.forall_telescope_reducing_aux(ty.clone(), Some(n), false, false, |m, xs, _| {
        if xs.len() != n {
            return throw(
                m,
                m!(
                    "type ",
                    ty0.clone(),
                    " does not have ",
                    n.to_string(),
                    " parameters"
                ),
            );
        }
        let mut types = Vec::with_capacity(xs.len());
        for x in xs {
            types.push(m.infer_type(x.clone())?);
        }
        for t in &types {
            if has_any_fvar_of(t, xs) {
                return throw(
                    m,
                    m!("unexpected dependent type ", t.clone(), " in ", ty0.clone()),
                );
            }
        }
        Ok(LArray::from_vec(types))
    })
}

/// `inferArgumentTypesN n e`.
pub fn infer_argument_types_n(m: &mut MetaM<'_>, n: usize, e: &Expr) -> MetaResult<LArray<Expr>> {
    let t = m.infer_type(e.clone())?;
    arrow_domains_n(m, n, &t)
}

/// `e.consumeMData`.
pub(crate) fn consume_mdata(e: &Expr) -> &Expr {
    let mut e = e;
    while expr_tag(e) == expr_tag::MDATA {
        let ExprView::Mdata { expr, .. } = e.view() else {
            unreachable!("Expr: an mdata")
        };
        e = expr;
    }
    e
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    // The helpers' own entries (the module's sweep).

    pub fn throw_function_expected_obj(m: &mut MetaM<'_>, f: Expr) -> MetaResult<lean_obj::Obj> {
        super::throw_function_expected(m, &f)
    }
    #[lean_obj::lean_export("Lean.Meta.isProofQuick", boxed, ret_repr = u8)]
    pub fn is_proof_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LBool> {
        Ok(match super::is_proof_quick(m, &e)? {
            LB::True => LBool::True,
            LB::False => LBool::False,
            LB::Undef => LBool::Undef,
        })
    }
    use super::*;

    /// `inferTypeImp e` (`@[export lean_infer_type]`).
    #[lean_obj::lean_export("Lean.Meta.inferTypeImp", symbol = "lean_infer_type", owned_slots = [0, 1, 2, 3], boxed, slot)]
    pub fn infer_type_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::infer_type_imp(m, e)
    }

    /// `isProp e`.
    #[lean_obj::lean_export("Lean.Meta.isProp", boxed)]
    pub fn is_prop(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_prop(m, &e)
    }

    /// `isProof e`.
    #[lean_obj::lean_export("Lean.Meta.isProof", boxed)]
    pub fn is_proof(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_proof(m, &e)
    }

    /// `isType e`.
    #[lean_obj::lean_export("Lean.Meta.isType", boxed)]
    pub fn is_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_type(m, &e)
    }

    /// `getLevel type`.
    #[lean_obj::lean_export("Lean.Meta.getLevel", boxed)]
    pub fn get_level(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Level> {
        super::get_level(m, &ty)
    }

    /// `typeFormerTypeLevel type`.
    pub fn type_former_type_level(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<lean_types::Option<Level>> {
        super::type_former_type_level(m, &ty).map(lean_types::Option::from_option)
    }

    /// `isTypeFormerType type`.
    pub fn is_type_former_type(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<bool> {
        super::is_type_former_type(m, &ty)
    }

    /// `isPropFormerType type`.
    pub fn is_prop_former_type(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<bool> {
        super::is_prop_former_type(m, &ty)
    }

    /// `isTypeFormer e`.
    #[lean_obj::lean_export("Lean.Meta.isTypeFormer", boxed)]
    pub fn is_type_former(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_type_former(m, &e)
    }

    /// `arrowDomainsN n type`.
    pub fn arrow_domains_n(m: &mut MetaM<'_>, n: Nat, ty: Expr) -> MetaResult<LArray<Expr>> {
        super::arrow_domains_n(m, n.to_small().unwrap_or(usize::MAX), &ty)
    }

    /// `inferArgumentTypesN n e`.
    pub fn infer_argument_types_n(m: &mut MetaM<'_>, n: Nat, e: Expr) -> MetaResult<LArray<Expr>> {
        super::infer_argument_types_n(m, n.to_small().unwrap_or(usize::MAX), &e)
    }

    /// `Expr.instantiateBetaRevRange e start stop args`.
    pub fn instantiate_beta_rev_range(
        e: Expr,
        start: &Nat,
        stop: &Nat,
        args: &LArray<Expr>,
    ) -> Expr {
        if e.loose_bvar_range() == 0 || stop <= start {
            return e;
        }
        match (start.to_small(), stop.to_small()) {
            (Some(start), Some(stop)) if stop <= args.len() => {
                super::instantiate_beta_rev_range(&e, start, stop, args)
            }
            _ => crate::data::panic::panic_with_pos(
                crate::data::vocab::expr_consts::inst_inhabited_expr(),
                "Lean.Meta.InferType",
                "Lean.Expr.instantiateBetaRevRange",
                39,
                4,
                "assertion violation: stop ≤ args.size\n    ",
            ),
        }
    }

    /// `Expr.instantiateBetaRevRange e start stop args` (the compiled signature's forms).
    #[lean_obj::lean_export("Lean.Expr.instantiateBetaRevRange", boxed)]
    pub fn entry_instantiate_beta_rev_range(
        e: Expr,
        start: &Nat,
        stop: Nat,
        args: &LArray<Expr>,
    ) -> Expr {
        instantiate_beta_rev_range(e, start, &stop, args)
    }
}
