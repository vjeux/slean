//! Port of Lean v4.37.0's `src/Lean/Meta/InferType.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `inferType` (`@[export lean_infer_type]`), its cache, `getLevel`,
//! the quick and full `isProp`, `isProof`, `isType`, and `Expr.instantiateBetaRevRange`.

use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::*;
use crate::m;
use std::collections::HashMap;
use std::hash::BuildHasherDefault;

/// A multiplicative hasher for `StructKey` (an expression hash and an offset).
#[derive(Default)]
struct KeyHasher(u64);

impl std::hash::Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(*b as u64);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

pub use lean_types::lean::data::l_bool::LBool;

// ---------------------------------------------------------------------------------------------
// `Expr.instantiateBetaRevRange`.

/// A cache key of `instantiateBetaRevRange`'s visitor: an expression up to `Expr.equal`
/// (`ExprStructEq`) and an offset.
struct StructKey(Expr, usize);

impl PartialEq for StructKey {
    fn eq(&self, o: &Self) -> bool {
        self.1 == o.1
            && (self.0.as_obj().addr() == o.0.as_obj().addr()
                || slean_leanobj::expr_eq::expr_equal(&self.0, &o.0))
    }
}
impl Eq for StructKey {}
impl std::hash::Hash for StructKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
        h.write_usize(self.1);
    }
}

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
    if args
        .iter()
        .skip(start)
        .take(stop - start)
        .any(|a| matches!(consume_mdata(a).view(), ExprView::Lam { .. }))
    {
        let mut v = BetaRev {
            start,
            stop,
            args,
            cache: HashMap::default(),
        };
        v.visit(e, 0)
    } else {
        lean::expr_instantiate_rev_range(e, start, stop, args)
    }
}

struct BetaRev<'a> {
    start: usize,
    stop: usize,
    args: &'a LArray<Expr>,
    cache: HashMap<StructKey, Expr, BuildHasherDefault<KeyHasher>>,
}

impl BetaRev<'_> {
    fn visit_bvar(&self, vidx: usize, offset: usize) -> Expr {
        let n = self.stop - self.start;
        if vidx < offset + n {
            let a = self
                .args
                .get(self.stop - (vidx - offset) - 1)
                .expect("index in range");
            slean_leanobj::loose_bvars::lift(a, &Nat::small(0), &Nat::small(offset))
        } else {
            Expr::bvar(Nat::small(vidx - n))
        }
    }

    fn cached(&mut self, e: &Expr, offset: usize, f: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let key = StructKey(e.clone(), offset);
        if let Some(r) = self.cache.get(&key) {
            return r.clone();
        }
        let r = f(self);
        self.cache.insert(key, r.clone());
        r
    }

    fn visit_without_beta(&mut self, e: &Expr, offset: usize) -> Expr {
        if offset >= e.loose_bvar_range() as usize {
            return e.clone();
        }
        match e.view() {
            ExprView::App { r#fn, arg } => {
                let (f, a) = (r#fn.clone(), arg.clone());
                self.cached(e, offset, |s| s.visit_app(e, &f, &a, offset))
            }
            _ => self.visit(e, offset),
        }
    }

    fn visit_app(&mut self, e: &Expr, f: &Expr, a: &Expr, offset: usize) -> Expr {
        let f2 = self.visit_without_beta(f, offset);
        let a2 = self.visit(a, offset);
        e.update_app(f2, a2)
    }

    fn visit(&mut self, e: &Expr, offset: usize) -> Expr {
        if offset >= e.loose_bvar_range() as usize {
            return e.clone();
        }
        self.cached(e, offset, |s| match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = s.visit(binder_type, offset);
                let b = s.visit(body, offset + 1);
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = s.visit(binder_type, offset);
                let b = s.visit(body, offset + 1);
                e.update_lambda(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = s.visit(r#type, offset);
                let v = s.visit(value, offset);
                let b = s.visit(body, offset + 1);
                e.update_let(t, v, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = s.visit(expr, offset);
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = s.visit(r#struct, offset);
                e.update_proj(b)
            }
            ExprView::Bvar { de_bruijn_index } => {
                s.visit_bvar(de_bruijn_index.to_small().expect("small index"), offset)
            }
            ExprView::App { r#fn, arg } => {
                let head = e.get_app_fn();
                if matches!(head.view(), ExprView::Bvar { .. }) {
                    let head = s.visit(head, offset);
                    let mut rev = e.get_app_args();
                    rev.reverse();
                    let rev: Vec<Expr> = rev.iter().map(|a| s.visit(a, offset)).collect();
                    crate::data::vocab::expr2::beta_rev(head, &LArray::from_vec(rev), false, false)
                } else {
                    let (f, a) = (r#fn.clone(), arg.clone());
                    s.visit_app(e, &f, &a, offset)
                }
            }
            _ => unreachable!("instantiateBetaRevRange: a closed node with loose bound variables"),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// `inferType`.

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
<<<<<<< branch
    let type_type = m.infer_type(ty.clone())?;
    let type_type = m.whnf_d(type_type)?;
    match type_type.view() {
        ExprView::Sort { u } => Ok(u.clone()),
        ExprView::Mvar { mvar_id } => {
            if crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
                m,
                mvar_id.clone(),
            )? {
                throw_type_expected(m, ty)
            } else {
                let lvl = m.mk_fresh_level_mvar()?;
                lean::mvar_id_assign(m, mvar_id.clone(), Expr::sort(lvl.clone()))?;
                Ok(lvl)
            }
        }
        _ => throw_type_expected(m, ty),
    }
}

/// `inferForallType e`.
fn infer_forall_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    m.forall_telescope(e.clone(), false, |m, xs, body| {
        let mut lvl = get_level(m, &body)?;
        for x in xs.iter().rev() {
            let x_type = m.infer_type(x.clone())?;
            let x_type_lvl = get_level(m, &x_type)?;
            lvl = crate::data::vocab::level::mk_level_imax_prime(x_type_lvl, lvl);
        }
        Ok(Expr::sort(crate::data::vocab::level::normalize(&lvl)))
    })
}

/// `inferLambdaType e`: for lambdas and lets.
fn infer_lambda_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    lean::lambda_let_telescope(m, e.clone(), |m, xs, body| {
        let ty = m.infer_type(body)?;
        lean::mk_forall_fvars(
            m,
            &expr_array(xs),
            ty,
            false,
            true,
            false,
            BinderInfo::Implicit,
        )
    })
}

/// `throwUnknownMVar mvarId`.
fn throw_unknown_mvar<T>(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<T> {
    throw(m, m!("unknown metavariable '?", id.name().clone(), "'"))
}

/// `inferMVarType mvarId`.
fn infer_mvar_type(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<Expr> {
    match lean::metavar_context_find_decl_q(&m.mctx(), id) {
        Some(d) => Ok(d.r#type().clone()),
        None => throw_unknown_mvar(m, id),
    }
}

/// `inferFVarType fvarId`.
fn infer_fvar_type(m: &mut MetaM<'_>, id: &FVarId) -> MetaResult<Expr> {
    match crate::meta::meta_basic::lctx_find(m.lctx(), id) {
        Some(d) => Ok(d.type_().clone()),
        None => lean::fvar_id_throw_unknown(m, id.clone()),
    }
}

/// `LevelSubst`: a universe level substitution `paramNames := lvls` still to be applied to the type
/// of a constant. The quick predicates (`isPropQuick`, `isProofQuick`, `isTypeQuick`) walk the
/// uninstantiated type and substitute only the levels they inspect, with the same results as on
/// the instantiated type.
#[derive(Clone, Default)]
struct LevelSubst {
    subst: Option<(List<Name>, List<Level>)>,
}

impl LevelSubst {
    /// `σ.apply u`: `u.instantiateParams paramNames lvls`, unless there are no parameters.
    fn apply(&self, u: &Level) -> Level {
        use lean_types::ListApi as _;
        match &self.subst {
            Some((ps, vs)) if !ps.is_nil() => {
                crate::data::vocab::level::instantiate_params(u.clone(), ps.clone(), vs.clone())
            }
            _ => u.clone(),
        }
    }
    /// `σ.applyList us`.
    fn apply_list(&self, us: &List<Level>) -> List<Level> {
        use lean_types::ListApi as _;
        match &self.subst {
            Some((ps, _)) if !ps.is_nil() => {
                List::from_vec(us.iter().map(|u| self.apply(u)).collect::<Vec<_>>())
            }
            _ => us.clone(),
        }
    }
}

/// `inferConstTypeLazy c us`: `inferConstType c us` as the uninstantiated type and the
/// substitution still to apply to it.
fn infer_const_type_lazy(
    m: &mut MetaM<'_>,
    c: &Name,
    us: &List<Level>,
) -> MetaResult<(Expr, LevelSubst)> {
    enum Found {
        Unknown,
        BadLevels,
        Ok(Expr, List<Name>),
    }
    let found = m.with_env_ref(|env| {
        crate::env::environment::find_const_val_with(env, c, false, |cv| match cv {
            None => Found::Unknown,
            Some(cv) if cv.level_params().len() != us.len() => Found::BadLevels,
            Some(cv) => Found::Ok(cv.r#type().clone(), cv.level_params().clone()),
        })
    });
    match found {
        Found::Ok(t, ps) => Ok((
            t,
            LevelSubst {
                subst: Some((ps, us.clone())),
            },
        )),
        Found::BadLevels => throw_incorrect_number_of_levels(m, c, us),
        Found::Unknown => crate::core::rt::monad_env::throw_unknown_constant(m, c.clone()),
    }
}

/// `checkInferTypeCache e inferType`: through `Meta.Cache.inferType`, a `BudgetedCache` (one
/// candidate per hash, verified by a budgeted comparison and evicted when the budget runs out),
/// for a term without metavariables; a type with metavariables is not stored.
fn check_infer_type_cache(
    m: &mut MetaM<'_>,
    e: &Expr,
    infer: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    use crate::data::data::budgeted_cache::{self as bc, Found};
    if !m.context().cache_infer_type() || e.has_mvar() {
        lean::core_check_interrupted(m.inner_mut())?;
        return infer(m);
    }
    let key = lean_types::lean::meta::basic::ExprConfigCacheKey::mk(
        e.clone(),
        m.context().keyed_config().key(),
    );
    let cache = m.with_state(|s| s.cache().infer_type().clone());
    let found = match bc::find(&cache, &key, bc::DEFAULT_BUDGET) {
        Found::Hit(t) => Some(t),
        Found::Miss => None,
        Found::Evicted(c) => {
            // `onEvict`: `modifyInferTypeCache fun _ => c`.
            lean::modify_meta_cache_field(m, lean::CACHE_INFER_TYPE, |_: InferTypeCache| c);
            None
        }
    };
    drop(cache);
    if let Some(t) = found {
        return Ok(t);
    }
    lean::core_check_interrupted(m.inner_mut())?;
    let ty = infer(m)?;
    if !ty.has_mvar() {
        let t = ty.clone();
        lean::modify_meta_cache_field(m, lean::CACHE_INFER_TYPE, |c: InferTypeCache| {
            bc::insert(c, key, t)
        });
    }
    Ok(ty)
||||||| base
    let type_type = m.infer_type(ty.clone())?;
    let type_type = m.whnf_d(type_type)?;
    match type_type.view() {
        ExprView::Sort { u } => Ok(u.clone()),
        ExprView::Mvar { mvar_id } => {
            if crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
                m,
                mvar_id.clone(),
            )? {
                throw_type_expected(m, ty)
            } else {
                let lvl = m.mk_fresh_level_mvar()?;
                lean::mvar_id_assign(m, mvar_id.clone(), Expr::sort(lvl.clone()))?;
                Ok(lvl)
            }
        }
        _ => throw_type_expected(m, ty),
    }
}

/// `inferForallType e`.
fn infer_forall_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    m.forall_telescope(e.clone(), false, |m, xs, body| {
        let mut lvl = get_level(m, &body)?;
        for x in xs.iter().rev() {
            let x_type = m.infer_type(x.clone())?;
            let x_type_lvl = get_level(m, &x_type)?;
            lvl = crate::data::vocab::level::mk_level_imax_prime(x_type_lvl, lvl);
        }
        Ok(Expr::sort(crate::data::vocab::level::normalize(&lvl)))
    })
}

/// `inferLambdaType e`: for lambdas and lets.
fn infer_lambda_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    lean::lambda_let_telescope(m, e.clone(), |m, xs, body| {
        let ty = m.infer_type(body)?;
        lean::mk_forall_fvars(
            m,
            &expr_array(xs),
            ty,
            false,
            true,
            false,
            BinderInfo::Implicit,
        )
    })
}

/// `throwUnknownMVar mvarId`.
fn throw_unknown_mvar<T>(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<T> {
    throw(m, m!("unknown metavariable '?", id.name().clone(), "'"))
}

/// `inferMVarType mvarId`.
fn infer_mvar_type(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<Expr> {
    match lean::metavar_context_find_decl_q(&m.mctx(), id) {
        Some(d) => Ok(d.r#type().clone()),
        None => throw_unknown_mvar(m, id),
    }
}

/// `inferFVarType fvarId`.
fn infer_fvar_type(m: &mut MetaM<'_>, id: &FVarId) -> MetaResult<Expr> {
    match crate::meta::meta_basic::lctx_find(m.lctx(), id) {
        Some(d) => Ok(d.type_().clone()),
        None => lean::fvar_id_throw_unknown(m, id.clone()),
    }
}

/// `checkInferTypeCache e inferType`.
fn check_infer_type_cache(
    m: &mut MetaM<'_>,
    e: &Expr,
    infer: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    // v4.37's cache is a `BudgetedCache` (lookups by hash, verified by a budgeted comparison) this
    // port does not read: `inferTypeImp` and `inferTypeImp.infer` are held there (ports-compat.txt),
    // so this runs only up to v4.36.

    check_infer_type_cache_v436(m, e, infer)
}

/// `checkInferTypeCache e inferType` up to v4.36 (a `PersistentHashMap` keyed by expression and
/// configuration).
fn check_infer_type_cache_v436(
    m: &mut MetaM<'_>,
    e: &Expr,
    infer: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    if !m.context().cache_infer_type() || e.has_mvar() {
        lean::core_check_interrupted(m.inner_mut())?;
        return infer(m);
    }
    let key = lean_types::lean::meta::basic::ExprConfigCacheKey::mk(
        e.clone(),
        m.context().keyed_config().key(),
    );
    let found = m.with_state(|s| s.cache().infer_type().find(&key).cloned());
    if let Some(t) = found {
        return Ok(t);
    }
    lean::core_check_interrupted(m.inner_mut())?;
    let ty = infer(m)?;
    if !ty.has_mvar() {
        let t = ty.clone();
        lean::modify_meta_cache_field(
            m,
            lean::CACHE_INFER_TYPE,
            |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                lean_types::lean::meta::basic::ExprConfigCacheKey,
                Expr,
            >| c.insert(key, t),
        );
    }
    Ok(ty)
=======
    crate::meta::arena::get_level_native(m, ty)
>>>>>>> main
}

/// `InferTypeCache`: `BudgetedCache ExprConfigCacheKey Expr`.
pub type InferTypeCache = lean_types::lean::data::budgeted_cache::BudgetedCache<
    lean_types::lean::meta::basic::ExprConfigCacheKey,
    Expr,
>;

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

/// `inferTypeImp e` (`@[export lean_infer_type]`).
pub fn infer_type_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
<<<<<<< branch
    m.with_inc_rec_depth(|m| with_infer_type_config(m, |m| infer(m, &e)))
}

/// `inferTypeImp.infer e`.
fn infer(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    match e.view() {
        ExprView::Const { decl_name, us } if us.is_nil() => infer_const_type(m, decl_name, us),
        ExprView::Const { decl_name, us } => {
            let (c, us) = (decl_name.clone(), us.clone());
            check_infer_type_cache(m, e, |m| infer_const_type(m, &c, &us))
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (n, i, s) = (type_name.clone(), idx.clone(), r#struct.clone());
            check_infer_type_cache(m, e, |m| infer_proj_type(m, &n, &i, &s))
        }
        ExprView::App { .. } => check_infer_type_cache(m, e, |m| {
            infer_app_type(m, e.get_app_fn(), &LArray::from_vec(e.get_app_args()))
        }),
        ExprView::Mvar { mvar_id } => infer_mvar_type(m, mvar_id),
        ExprView::Fvar { fvar_id } => infer_fvar_type(m, fvar_id),
        ExprView::Bvar { de_bruijn_index } => {
            let b = Expr::bvar(de_bruijn_index.clone());
            throw(m, m!("unexpected bound variable ", b))
        }
        ExprView::Mdata { expr, .. } => infer(m, expr),
        ExprView::Lit { a0 } => Ok(crate::data::vocab::expr::literal_type(a0)),
        ExprView::Sort { u } => Ok(Expr::sort(Level::succ(u.clone()))),
        ExprView::ForallE { .. } => check_infer_type_cache(m, e, |m| infer_forall_type(m, e)),
        ExprView::Lam { .. } | ExprView::LetE { .. } => {
            check_infer_type_cache(m, e, |m| infer_lambda_type(m, e))
        }
        _ => unreachable!("Expr: a constructor"),
    }
||||||| base
    // Held on v4.37 (its inference cache changed, see `check_infer_type_cache`): Rust callers reach
    // the compiled original there.

    m.with_inc_rec_depth(|m| with_infer_type_config(m, |m| infer(m, &e)))
}

/// `inferTypeImp.infer e`.
fn infer(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    match e.view() {
        ExprView::Const { decl_name, us } if us.is_nil() => infer_const_type(m, decl_name, us),
        ExprView::Const { decl_name, us } => {
            let (c, us) = (decl_name.clone(), us.clone());
            check_infer_type_cache(m, e, |m| infer_const_type(m, &c, &us))
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (n, i, s) = (type_name.clone(), idx.clone(), r#struct.clone());
            check_infer_type_cache(m, e, |m| infer_proj_type(m, &n, &i, &s))
        }
        ExprView::App { .. } => check_infer_type_cache(m, e, |m| {
            infer_app_type(m, e.get_app_fn(), &LArray::from_vec(e.get_app_args()))
        }),
        ExprView::Mvar { mvar_id } => infer_mvar_type(m, mvar_id),
        ExprView::Fvar { fvar_id } => infer_fvar_type(m, fvar_id),
        ExprView::Bvar { de_bruijn_index } => {
            let b = Expr::bvar(de_bruijn_index.clone());
            throw(m, m!("unexpected bound variable ", b))
        }
        ExprView::Mdata { expr, .. } => infer(m, expr),
        ExprView::Lit { a0 } => Ok(crate::data::vocab::expr::literal_type(a0)),
        ExprView::Sort { u } => Ok(Expr::sort(Level::succ(u.clone()))),
        ExprView::ForallE { .. } => check_infer_type_cache(m, e, |m| infer_forall_type(m, e)),
        ExprView::Lam { .. } | ExprView::LetE { .. } => {
            check_infer_type_cache(m, e, |m| infer_lambda_type(m, e))
        }
        _ => unreachable!("Expr: a constructor"),
    }
=======
    // Held on v4.37 (its inference cache changed, see `check_infer_type_cache`): Rust callers reach
    // the compiled original there.

    m.with_inc_rec_depth(|m| crate::meta::arena::infer_type_native(m, &e))
>>>>>>> main
}

// ---------------------------------------------------------------------------------------------
// `isProp`, `isProof`, `isType`.

// ---------------------------------------------------------------------------------------------
// The quick approximations (Lean v4.36.0 `src/Lean/Meta/InferType.lean`): `isPropQuick`,
// `isProofQuick` and `isTypeQuick` answer from a head's declared type, without inference; `isProp`,
// `isProof` and `isType` ask the native engine only where they are `undef` (spec 027 FR41).

/// The declared type of a constant at its levels (`inferConstType`), a free variable
/// (`inferFVarType`) or a metavariable (`inferMVarType`); `None` for any other term.
fn head_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    Ok(Some(match e.view() {
        ExprView::Const { decl_name, us } => infer_const_type(m, decl_name, us)?,
        ExprView::Fvar { fvar_id } => match crate::meta::meta_basic::lctx_find(m.lctx(), fvar_id) {
            Some(d) => {
                use crate::meta::basic::LocalDeclExt as _;
                d.type_().clone()
            }
            None => return lean::fvar_id_throw_unknown::<Expr>(m, fvar_id.clone()).map(Some),
        },
        ExprView::Mvar { mvar_id } => match lean::metavar_context_find_decl_q(&m.mctx(), mvar_id) {
            Some(d) => d.r#type().clone(),
            None => {
                return throw(
                    m,
                    m!("unknown metavariable '?", mvar_id.name().clone(), "'"),
                );
            }
        },
        _ => return Ok(None),
    }))
}

/// `isAlwaysZero u`.
fn is_always_zero(u: &Level) -> bool {
    match u.view() {
        LevelView::Zero => true,
        LevelView::Max { a0, a1 } => is_always_zero(a0) && is_always_zero(a1),
        LevelView::Imax { a1, .. } => is_always_zero(a1),
        _ => false,
    }
}

<<<<<<< branch
fn instantiate_level_mvars(m: &mut MetaM<'_>, u: &Level) -> Level {
    lean::instantiate_level_mvars(m, u.clone())
}

/// `isArrowProp σ type n`.
fn is_arrow_prop(m: &mut MetaM<'_>, s: &LevelSubst, e: &Expr, n: usize) -> MetaResult<LBool> {
||||||| base
fn instantiate_level_mvars(m: &mut MetaM<'_>, u: &Level) -> Level {
    lean::instantiate_level_mvars(m, u.clone())
}

/// `isArrowProp type n`.
fn is_arrow_prop(m: &mut MetaM<'_>, e: &Expr, n: usize) -> MetaResult<LBool> {
=======
/// `isArrowProp type n`.
fn is_arrow_prop(m: &mut MetaM<'_>, e: &Expr, n: usize) -> MetaResult<LBool> {
>>>>>>> main
    match (e.view(), n) {
<<<<<<< branch
        (ExprView::Sort { u }, 0) => Ok(LBool::of_bool(is_always_zero(&instantiate_level_mvars(
            m,
            &s.apply(u),
        )))),
||||||| base
        (ExprView::Sort { u }, 0) => Ok(LBool::of_bool(is_always_zero(&instantiate_level_mvars(
            m, u,
        )))),
=======
        (ExprView::Sort { u }, 0) => Ok(
            match is_always_zero(&lean::instantiate_level_mvars(m, u.clone())) {
                true => LBool::True,
                false => LBool::False,
            },
        ),
>>>>>>> main
        (ExprView::ForallE { .. }, 0) => Ok(LBool::False),
        (ExprView::ForallE { body, .. }, n) => is_arrow_prop(m, s, body, n - 1),
        (ExprView::LetE { body, .. }, n) => is_arrow_prop(m, s, body, n),
        (ExprView::Mdata { expr, .. }, n) => is_arrow_prop(m, s, expr, n),
        _ => Ok(LBool::Undef),
    }
}

<<<<<<< branch
/// `isPropQuickApp σ f n`: whether `f` applied to `n` arguments is a proposition, `f` a subterm of
/// a constant's type still to be instantiated with `σ`.
fn is_prop_quick_app(
    m: &mut MetaM<'_>,
    s: &LevelSubst,
    e: &Expr,
    arity: usize,
) -> MetaResult<LBool> {
||||||| base
/// `isPropQuickApp f n`.
fn is_prop_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
=======
/// `isPropQuickApp f n`.
fn is_prop_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
    if let Some(t) = head_type(m, e)? {
        return is_arrow_prop(m, &t, arity);
    }
>>>>>>> main
    match e.view() {
<<<<<<< branch
        ExprView::Const { decl_name, us } => {
            let (t, s2) = infer_const_type_lazy(m, decl_name, &s.apply_list(us))?;
            is_arrow_prop(m, &s2, &t, arity)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_prop(m, &LevelSubst::default(), &t, arity)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_prop(m, &LevelSubst::default(), &t, arity)
        }
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, s, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_prop_quick_app(m, s, expr, arity),
        ExprView::LetE { body, .. } => is_prop_quick_app(m, s, body, arity),
||||||| base
        ExprView::Const { decl_name, us } => {
            let t = infer_const_type(m, decl_name, us)?;
            is_arrow_prop(m, &t, arity)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_prop(m, &t, arity)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_prop(m, &t, arity)
        }
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_prop_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_prop_quick_app(m, body, arity),
=======
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_prop_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_prop_quick_app(m, body, arity),
>>>>>>> main
        ExprView::Lam { .. } if arity == 0 => Ok(LBool::False),
        ExprView::Lam { body, .. } => is_prop_quick_app(m, s, body, arity - 1),
        _ => Ok(LBool::Undef),
    }
}

<<<<<<< branch
/// `isPropQuickCore σ e`: `isPropQuick` for a subterm of a constant's type still to be
/// instantiated with `σ`.
fn is_prop_quick_core(m: &mut MetaM<'_>, s: &LevelSubst, e: &Expr) -> MetaResult<LBool> {
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::Lam { .. } => Ok(LBool::False),
        ExprView::LetE { body, .. } | ExprView::ForallE { body, .. } => {
            is_prop_quick_core(m, s, body)
        }
        ExprView::Mdata { expr, .. } => is_prop_quick_core(m, s, expr),
        ExprView::Const { decl_name, us } => {
            let (t, s2) = infer_const_type_lazy(m, decl_name, &s.apply_list(us))?;
            is_arrow_prop(m, &s2, &t, 0)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_prop(m, &LevelSubst::default(), &t, 0)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_prop(m, &LevelSubst::default(), &t, 0)
        }
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, s, r#fn, 1),
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `isPropQuick e`: an approximate test that `e` is a proposition.
pub fn is_prop_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    is_prop_quick_core(m, &LevelSubst::default(), e)
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match is_prop_quick(m, e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            let t = m.infer_type(e.clone())?;
            let t = m.whnf_d(t)?;
            match t.view() {
                ExprView::Sort { u } => Ok(is_always_zero(&instantiate_level_mvars(m, u))),
                _ => Ok(false),
            }
        }
    }
}

||||||| base
/// `isPropQuick e`.
pub fn is_prop_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        match e.view() {
            ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
            ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::Lam { .. } => Ok(LBool::False),
            ExprView::LetE { body, .. } | ExprView::ForallE { body, .. } => is_prop_quick(m, body),
            ExprView::Mdata { expr, .. } => is_prop_quick(m, expr),
            ExprView::Const { decl_name, us } => {
                let t = infer_const_type(m, decl_name, us)?;
                is_arrow_prop(m, &t, 0)
            }
            ExprView::Fvar { fvar_id } => {
                let t = infer_fvar_type(m, fvar_id)?;
                is_arrow_prop(m, &t, 0)
            }
            ExprView::Mvar { mvar_id } => {
                let t = infer_mvar_type(m, mvar_id)?;
                is_arrow_prop(m, &t, 0)
            }
            ExprView::App { r#fn, .. } => is_prop_quick_app(m, r#fn, 1),
            _ => unreachable!("Expr: a constructor"),
        }
    }
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match is_prop_quick(m, e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            let t = m.infer_type(e.clone())?;
            let t = m.whnf_d(t)?;
            match t.view() {
                ExprView::Sort { u } => Ok(is_always_zero(&instantiate_level_mvars(m, u))),
                _ => Ok(false),
            }
        }
    }
}

=======
>>>>>>> main
/// `ArrowPropResult`.
#[derive(Clone, Copy)]
enum ArrowProp {
    False,
    True,
    Undef,
    Bvar(usize, usize),
}

impl ArrowProp {
    fn of_lbool(b: LBool) -> ArrowProp {
        match b {
            LBool::False => ArrowProp::False,
            LBool::True => ArrowProp::True,
            LBool::Undef => ArrowProp::Undef,
        }
    }
    fn to_lbool(self) -> LBool {
        match self {
            ArrowProp::False => LBool::False,
            ArrowProp::True => LBool::True,
            _ => LBool::Undef,
        }
    }
}

<<<<<<< branch
/// `isArrowProposition'.checkProp σ e numArgs`.
fn check_prop(s: &LevelSubst, e: &Expr, num_args: usize) -> ArrowProp {
||||||| base
/// `isArrowProposition'.checkProp e numArgs`.
fn check_prop(e: &Expr, num_args: usize) -> ArrowProp {
=======
crate::static_name! {
    N_OUT_PARAM = "outParam";
}

/// `isArrowProposition'.checkProp e numArgs`.
fn check_prop(e: &Expr, num_args: usize) -> ArrowProp {
>>>>>>> main
    match e.view() {
        ExprView::Sort { u } if num_args == 0 => {
            let u = s.apply(u);
            if crate::data::vocab::level::is_never_zero(&u) {
                ArrowProp::False
            } else if matches!(u.view(), LevelView::Zero) {
                ArrowProp::True
            } else {
                ArrowProp::Undef
            }
        }
        ExprView::ForallE { body, .. } if num_args > 0 => check_prop(s, body, num_args - 1),
        ExprView::Mdata { expr, .. } => check_prop(s, expr, num_args),
        ExprView::App { r#fn, arg } if r#fn.const_name() == Some(N_OUT_PARAM.get()) => {
            check_prop(s, arg, num_args)
        }
        _ => ArrowProp::Undef,
    }
}

<<<<<<< branch
crate::static_name! {
    N_OUT_PARAM = "outParam";
}

/// `isArrowProposition'.processResult σ r binderType`.
fn process_result(s: &LevelSubst, r: ArrowProp, binder_type: &Expr) -> ArrowProp {
||||||| base
crate::static_name! {
    N_OUT_PARAM = "outParam";
}

/// `isArrowProposition'.processResult r binderType`.
fn process_result(r: ArrowProp, binder_type: &Expr) -> ArrowProp {
=======
/// `isArrowProposition'.processResult r binderType`.
fn process_result(r: ArrowProp, binder_type: &Expr) -> ArrowProp {
>>>>>>> main
    match r {
        ArrowProp::Bvar(0, num_args) => check_prop(s, binder_type, num_args),
        ArrowProp::Bvar(idx, num_args) => ArrowProp::Bvar(idx - 1, num_args),
        r => r,
    }
}

/// `isArrowProposition' σ type n`.
fn is_arrow_proposition_prime(
    m: &mut MetaM<'_>,
    s: &LevelSubst,
    e: &Expr,
    n: usize,
) -> MetaResult<ArrowProp> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } if n > 0 => {
            let r = is_arrow_proposition_prime(m, s, body, n - 1)?;
            Ok(process_result(s, r, binder_type))
        }
        ExprView::LetE { r#type, body, .. } => {
            let r = is_arrow_proposition_prime(m, s, body, n)?;
            Ok(process_result(s, r, r#type))
        }
<<<<<<< branch
        ExprView::Mdata { expr, .. } => is_arrow_proposition_prime(m, s, expr, n),
        ExprView::Bvar { de_bruijn_index } if n == 0 => Ok(ArrowProp::Bvar(
            de_bruijn_index.to_small().unwrap_or(usize::MAX),
            0,
        )),
        _ if n == 0 => {
            // spec 036 FR4: v4.36 added applied `.bvar idx numArgs` (`f α` / `motive t`) to
            // `isArrowProposition'`. On <= v4.35 stock falls through to `isPropQuick` (and then
            // `inferType`), consuming +1 `ngen.idx` per monadic bind / polymorphic return type.

            match e.get_app_fn().view() {
                ExprView::Bvar { de_bruijn_index } => Ok(ArrowProp::Bvar(
                    de_bruijn_index.to_small().unwrap_or(usize::MAX),
                    e.get_app_num_args(),
                )),
                _ => Ok(ArrowProp::of_lbool(is_prop_quick_core(m, s, e)?)),
            }
        }
||||||| base
        ExprView::Mdata { expr, .. } => is_arrow_proposition_prime(m, expr, n),
        ExprView::Bvar { de_bruijn_index } if n == 0 => Ok(ArrowProp::Bvar(
            de_bruijn_index.to_small().unwrap_or(usize::MAX),
            0,
        )),
        _ if n == 0 => {
            // spec 036 FR4: v4.36 added applied `.bvar idx numArgs` (`f α` / `motive t`) to
            // `isArrowProposition'`. On <= v4.35 stock falls through to `isPropQuick` (and then
            // `inferType`), consuming +1 `ngen.idx` per monadic bind / polymorphic return type.

            match e.get_app_fn().view() {
                ExprView::Bvar { de_bruijn_index } => Ok(ArrowProp::Bvar(
                    de_bruijn_index.to_small().unwrap_or(usize::MAX),
                    e.get_app_num_args(),
                )),
                _ => Ok(ArrowProp::of_lbool(is_prop_quick(m, e)?)),
            }
        }
=======
        ExprView::Mdata { expr, .. } => is_arrow_proposition_prime(m, expr, n),
        _ if n == 0 => match e.get_app_fn().view() {
            ExprView::Bvar { de_bruijn_index } => Ok(ArrowProp::Bvar(
                de_bruijn_index.to_small().unwrap_or(usize::MAX),
                e.get_app_num_args(),
            )),
            _ => Ok(ArrowProp::of_lbool(is_prop_quick(m, e)?)),
        },
>>>>>>> main
        _ => Ok(ArrowProp::Undef),
    }
}

/// `isArrowProposition σ type n`.
fn is_arrow_proposition(
    m: &mut MetaM<'_>,
    s: &LevelSubst,
    e: &Expr,
    n: usize,
) -> MetaResult<LBool> {
    Ok(is_arrow_proposition_prime(m, s, e, n)?.to_lbool())
}

/// `isProofQuickApp f n`.
fn is_proof_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
    if let Some(t) = head_type(m, e)? {
        return is_arrow_proposition(m, &t, arity);
    }
    match e.view() {
<<<<<<< branch
        ExprView::Const { decl_name, us } => {
            let (t, s) = infer_const_type_lazy(m, decl_name, us)?;
            is_arrow_proposition(m, &s, &t, arity)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_proposition(m, &LevelSubst::default(), &t, arity)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_proposition(m, &LevelSubst::default(), &t, arity)
        }
||||||| base
        ExprView::Const { decl_name, us } => {
            let t = infer_const_type(m, decl_name, us)?;
            is_arrow_proposition(m, &t, arity)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_proposition(m, &t, arity)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_proposition(m, &t, arity)
        }
=======
>>>>>>> main
        ExprView::App { r#fn, .. } => is_proof_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_proof_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_proof_quick_app(m, body, arity),
        ExprView::Lam { body, .. } if arity == 0 => is_proof_quick(m, body),
        ExprView::Lam { body, .. } => is_proof_quick_app(m, body, arity - 1),
        _ => Ok(LBool::Undef),
    }
}

/// `isPropQuick e`.
pub fn is_prop_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::Lam { .. } => Ok(LBool::False),
        ExprView::LetE { body, .. } | ExprView::ForallE { body, .. } => is_prop_quick(m, body),
        ExprView::Mdata { expr, .. } => is_prop_quick(m, expr),
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, r#fn, 1),
        _ => {
            let t = head_type(m, e)?.expect("a constant, a free variable or a metavariable");
            is_arrow_prop(m, &t, 0)
        }
    }
}

/// `isProp e`.
pub fn is_prop(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match is_prop_quick(m, e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => crate::meta::arena::is_prop_native(m, e),
    }
}

/// `isProofQuick e`.
pub fn is_proof_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
<<<<<<< branch
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::False),
        ExprView::Lam { body, .. } | ExprView::LetE { body, .. } => is_proof_quick(m, body),
        ExprView::Mdata { expr, .. } => is_proof_quick(m, expr),
        ExprView::Const { decl_name, us } => {
            let (t, s) = infer_const_type_lazy(m, decl_name, us)?;
            is_arrow_proposition(m, &s, &t, 0)
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            is_arrow_proposition(m, &LevelSubst::default(), &t, 0)
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            is_arrow_proposition(m, &LevelSubst::default(), &t, 0)
||||||| base
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        match e.view() {
            ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
            ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::ForallE { .. } => {
                Ok(LBool::False)
            }
            ExprView::Lam { body, .. } | ExprView::LetE { body, .. } => is_proof_quick(m, body),
            ExprView::Mdata { expr, .. } => is_proof_quick(m, expr),
            ExprView::Const { decl_name, us } => {
                let t = infer_const_type(m, decl_name, us)?;
                is_arrow_proposition(m, &t, 0)
            }
            ExprView::Fvar { fvar_id } => {
                let t = infer_fvar_type(m, fvar_id)?;
                is_arrow_proposition(m, &t, 0)
            }
            ExprView::Mvar { mvar_id } => {
                let t = infer_mvar_type(m, mvar_id)?;
                is_arrow_proposition(m, &t, 0)
            }
            ExprView::App { r#fn, .. } => is_proof_quick_app(m, r#fn, 1),
            _ => unreachable!("Expr: a constructor"),
=======
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::False),
        ExprView::Lam { body, .. } | ExprView::LetE { body, .. } => is_proof_quick(m, body),
        ExprView::Mdata { expr, .. } => is_proof_quick(m, expr),
        ExprView::App { r#fn, .. } => is_proof_quick_app(m, r#fn, 1),
        _ => {
            let t = head_type(m, e)?.expect("a constant, a free variable or a metavariable");
            is_arrow_proposition(m, &t, 0)
>>>>>>> main
        }
        ExprView::App { r#fn, .. } => is_proof_quick_app(m, r#fn, 1),
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `isProof e`.
pub fn is_proof(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match is_proof_quick(m, e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => crate::meta::arena::is_proof_native(m, e),
    }
}

/// `isArrowType type n`.
fn is_arrow_type(e: &Expr, n: usize) -> LBool {
    match (e.view(), n) {
        (ExprView::Sort { .. }, 0) => LBool::True,
        (ExprView::ForallE { .. }, 0) => LBool::False,
        (ExprView::ForallE { body, .. }, n) => is_arrow_type(body, n - 1),
        (ExprView::LetE { body, .. }, n) => is_arrow_type(body, n),
        (ExprView::Mdata { expr, .. }, n) => is_arrow_type(expr, n),
        _ => LBool::Undef,
    }
}

/// `isTypeQuickApp f n`.
fn is_type_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
    if let Some(t) = head_type(m, e)? {
        return Ok(is_arrow_type(&t, arity));
    }
    match e.view() {
<<<<<<< branch
        // `isArrowType` inspects no levels.
        ExprView::Const { decl_name, us } => {
            let (t, _) = infer_const_type_lazy(m, decl_name, us)?;
            Ok(is_arrow_type(&t, arity))
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            Ok(is_arrow_type(&t, arity))
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            Ok(is_arrow_type(&t, arity))
        }
||||||| base
        ExprView::Const { decl_name, us } => {
            let t = infer_const_type(m, decl_name, us)?;
            Ok(is_arrow_type(&t, arity))
        }
        ExprView::Fvar { fvar_id } => {
            let t = infer_fvar_type(m, fvar_id)?;
            Ok(is_arrow_type(&t, arity))
        }
        ExprView::Mvar { mvar_id } => {
            let t = infer_mvar_type(m, mvar_id)?;
            Ok(is_arrow_type(&t, arity))
        }
=======
>>>>>>> main
        ExprView::App { r#fn, .. } => is_type_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_type_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_type_quick_app(m, body, arity),
        ExprView::Lam { .. } if arity == 0 => Ok(LBool::False),
        ExprView::Lam { body, .. } => is_type_quick_app(m, body, arity - 1),
        _ => Ok(LBool::Undef),
    }
}

/// `isTypeQuick e`.
<<<<<<< branch
pub fn is_type_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    {
        match e.view() {
            ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
            ExprView::Lit { .. } | ExprView::Lam { .. } => Ok(LBool::False),
            ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::True),
            ExprView::LetE { body, .. } => is_type_quick(m, body),
            ExprView::Mdata { expr, .. } => is_type_quick(m, expr),
            ExprView::Const { decl_name, us } => {
                let (t, _) = infer_const_type_lazy(m, decl_name, us)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::Fvar { fvar_id } => {
                let t = infer_fvar_type(m, fvar_id)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::Mvar { mvar_id } => {
                let t = infer_mvar_type(m, mvar_id)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::App { r#fn, .. } => is_type_quick_app(m, r#fn, 1),
            _ => unreachable!("Expr: a constructor"),
||||||| base
pub fn is_type_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        match e.view() {
            ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
            ExprView::Lit { .. } | ExprView::Lam { .. } => Ok(LBool::False),
            ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::True),
            ExprView::LetE { body, .. } => is_type_quick(m, body),
            ExprView::Mdata { expr, .. } => is_type_quick(m, expr),
            ExprView::Const { decl_name, us } => {
                let t = infer_const_type(m, decl_name, us)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::Fvar { fvar_id } => {
                let t = infer_fvar_type(m, fvar_id)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::Mvar { mvar_id } => {
                let t = infer_mvar_type(m, mvar_id)?;
                Ok(is_arrow_type(&t, 0))
            }
            ExprView::App { r#fn, .. } => is_type_quick_app(m, r#fn, 1),
            _ => unreachable!("Expr: a constructor"),
=======
fn is_type_quick(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<LBool> {
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Lam { .. } => Ok(LBool::False),
        ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::True),
        ExprView::LetE { body, .. } => is_type_quick(m, body),
        ExprView::Mdata { expr, .. } => is_type_quick(m, expr),
        ExprView::App { r#fn, .. } => is_type_quick_app(m, r#fn, 1),
        _ => {
            let t = head_type(m, e)?.expect("a constant, a free variable or a metavariable");
            Ok(is_arrow_type(&t, 0))
>>>>>>> main
        }
    }
}

/// `isType e`.
pub fn is_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match is_type_quick(m, e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => crate::meta::arena::is_type_native(m, e),
    }
}

/// `typeFormerTypeLevelQuick type`.
fn type_former_type_level_quick(mut ty: &Expr) -> Option<&Level> {
    loop {
        match ty.view() {
            ExprView::ForallE { body, .. } => ty = body,
            ExprView::Sort { u } => return Some(u),
            _ => return None,
        }
    }
}

/// `typeFormerTypeLevel type`: `u` when `type` is `Sort u` or `As → Sort u`.
pub fn type_former_type_level(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<Level>> {
    match type_former_type_level_quick(ty) {
        Some(u) => Ok(Some(u.clone())),
        None => crate::meta::arena::type_former_type_level_native(m, ty),
    }
}

/// `isTypeFormerType type`.
pub fn is_type_former_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<bool> {
    Ok(type_former_type_level(m, ty)?.is_some())
}

/// `isPropFormerType type`.
pub fn is_prop_former_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<bool> {
<<<<<<< branch
    let Some(l) = type_former_type_level(m, ty)? else {
        return Ok(false);
    };
    Ok(is_always_zero(&l))
||||||| base
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    { Ok(type_former_type_level(m, ty)? == Some(Level::zero())) }
=======
    Ok(type_former_type_level(m, ty)? == Some(Level::zero()))
>>>>>>> main
}

/// `isTypeFormer e`.
pub fn is_type_former(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    crate::meta::arena::is_type_former_native(m, e)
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
    pub fn throw_incorrect_number_of_levels_obj(
        m: &mut MetaM<'_>,
        c: Name,
        us: List<Level>,
    ) -> MetaResult<lean_obj::Obj> {
        super::throw_incorrect_number_of_levels(m, &c, &us)
    }
    pub fn throw_type_expected_obj(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<lean_obj::Obj> {
        super::throw_type_expected(m, &ty)
    }
    pub fn throw_unknown_mvar_obj(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<lean_obj::Obj> {
        throw(m, m!("unknown metavariable '?", id.name().clone(), "'"))
    }
<<<<<<< branch
    #[lean_obj::lean_export("Lean.Meta.isPropQuick", boxed, ret_repr = u8)]
    pub fn is_prop_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LeanLBool> {
        super::is_prop_quick(m, &e).map(lean_lbool)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.toArrowPropResult", boxed, repr(x0 = u8))]
    pub fn to_arrow_prop_result(b: LeanLBool) -> ArrowPropResult {
        to_lean_arrow(ArrowProp::of_lbool(rust_lbool(b)))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.ArrowPropResult.toLBool", boxed, ret_repr = u8)]
    pub fn arrow_prop_result_to_lbool(r: &ArrowPropResult) -> LeanLBool {
        lean_lbool(of_lean_arrow(r).to_lbool())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", boxed, ret_repr = u8)]
    pub fn is_proof_quick_app(m: &mut MetaM<'_>, e: Expr, arity: Nat) -> MetaResult<LeanLBool> {
        super::is_proof_quick_app(m, &e, usize_of(&arity)).map(lean_lbool)
||||||| base
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProp", boxed, ret_repr = u8)]
    pub fn is_arrow_prop(m: &mut MetaM<'_>, e: Expr, n: Nat) -> MetaResult<LeanLBool> {
        super::is_arrow_prop(m, &e, usize_of(&n)).map(lean_lbool)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isPropQuickApp", boxed, ret_repr = u8)]
    pub fn is_prop_quick_app(m: &mut MetaM<'_>, e: Expr, arity: Nat) -> MetaResult<LeanLBool> {
        super::is_prop_quick_app(m, &e, usize_of(&arity)).map(lean_lbool)
    }
    #[lean_obj::lean_export("Lean.Meta.isPropQuick", boxed, ret_repr = u8)]
    pub fn is_prop_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LeanLBool> {
        super::is_prop_quick(m, &e).map(lean_lbool)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.toArrowPropResult", boxed, repr(x0 = u8))]
    pub fn to_arrow_prop_result(b: LeanLBool) -> ArrowPropResult {
        to_lean_arrow(ArrowProp::of_lbool(rust_lbool(b)))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.ArrowPropResult.toLBool", boxed, ret_repr = u8)]
    pub fn arrow_prop_result_to_lbool(r: &ArrowPropResult) -> LeanLBool {
        lean_lbool(of_lean_arrow(r).to_lbool())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition'", boxed)]
    pub fn is_arrow_proposition_prime(
        m: &mut MetaM<'_>,
        e: Expr,
        n: &Nat,
    ) -> MetaResult<ArrowPropResult> {
        super::is_arrow_proposition_prime(m, &e, usize_of(n)).map(to_lean_arrow)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition'.checkProp",
        boxed
    )]
    pub fn check_prop(e: &Expr, num_args: Nat) -> ArrowPropResult {
        to_lean_arrow(super::check_prop(e, usize_of(&num_args)))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition'.processResult",
        boxed
    )]
    pub fn process_result(r: ArrowPropResult, binder_type: &Expr) -> ArrowPropResult {
        to_lean_arrow(super::process_result(of_lean_arrow(&r), binder_type))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition", boxed, ret_repr = u8)]
    pub fn is_arrow_proposition(m: &mut MetaM<'_>, e: Expr, n: &Nat) -> MetaResult<LeanLBool> {
        super::is_arrow_proposition(m, &e, usize_of(n)).map(lean_lbool)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", boxed, ret_repr = u8)]
    pub fn is_proof_quick_app(m: &mut MetaM<'_>, e: Expr, arity: Nat) -> MetaResult<LeanLBool> {
        super::is_proof_quick_app(m, &e, usize_of(&arity)).map(lean_lbool)
=======
    pub fn is_prop_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LBool> {
        super::is_prop_quick(m, &e)
>>>>>>> main
    }
    #[lean_obj::lean_export("Lean.Meta.isProofQuick", boxed, ret_repr = u8)]
    pub fn is_proof_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LBool> {
        super::is_proof_quick(m, &e)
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
        let n = |x: &Nat| x.to_small().unwrap_or(usize::MAX);
        super::instantiate_beta_rev_range(&e, n(start), n(stop), args)
    }
}
