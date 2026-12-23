//! Port of Lean v4.36.0's `src/Lean/Meta/InferType.lean` (Copyright Microsoft Corporation, Apache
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
    crate::meta::arena::get_level_native(m, ty)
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

/// `inferTypeImp e` (`@[export lean_infer_type]`).
pub fn infer_type_imp(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    // Held on v4.37 (its inference cache changed, see `check_infer_type_cache`): Rust callers reach
    // the compiled original there.

    m.with_inc_rec_depth(|m| crate::meta::arena::infer_type_native(m, &e))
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

/// `isArrowProp type n`.
fn is_arrow_prop(m: &mut MetaM<'_>, e: &Expr, n: usize) -> MetaResult<LBool> {
    match (e.view(), n) {
        (ExprView::Sort { u }, 0) => Ok(
            match is_always_zero(&lean::instantiate_level_mvars(m, u.clone())) {
                true => LBool::True,
                false => LBool::False,
            },
        ),
        (ExprView::ForallE { .. }, 0) => Ok(LBool::False),
        (ExprView::ForallE { body, .. }, n) => is_arrow_prop(m, body, n - 1),
        (ExprView::LetE { body, .. }, n) => is_arrow_prop(m, body, n),
        (ExprView::Mdata { expr, .. }, n) => is_arrow_prop(m, expr, n),
        _ => Ok(LBool::Undef),
    }
}

/// `isPropQuickApp f n`.
fn is_prop_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
    if let Some(t) = head_type(m, e)? {
        return is_arrow_prop(m, &t, arity);
    }
    match e.view() {
        ExprView::App { r#fn, .. } => is_prop_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_prop_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_prop_quick_app(m, body, arity),
        ExprView::Lam { .. } if arity == 0 => Ok(LBool::False),
        ExprView::Lam { body, .. } => is_prop_quick_app(m, body, arity - 1),
        _ => Ok(LBool::Undef),
    }
}

/// `ArrowPropResult`.
#[derive(Clone, Copy)]
enum ArrowProp {
    False,
    True,
    Undef,
    Bvar(usize),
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

crate::static_name! {
    N_OUT_PARAM = "outParam";
}

/// `isArrowProposition'.checkProp e`: `.true` for `Prop`, `.false` for `Type _`.
fn check_prop(e: &Expr) -> ArrowProp {
    match e.view() {
        ExprView::Sort { u } => {
            if crate::data::vocab::level::is_never_zero(u) {
                ArrowProp::False
            } else if matches!(u.view(), LevelView::Zero) {
                ArrowProp::True
            } else {
                ArrowProp::Undef
            }
        }
        ExprView::App { r#fn, arg } if r#fn.const_name() == Some(N_OUT_PARAM.get()) => {
            check_prop(arg)
        }
        _ => ArrowProp::Undef,
    }
}

/// `isArrowProposition'.processResult r binderType`.
fn process_result(r: ArrowProp, binder_type: &Expr) -> ArrowProp {
    match r {
        ArrowProp::Bvar(0) => check_prop(binder_type),
        ArrowProp::Bvar(idx) => ArrowProp::Bvar(idx - 1),
        r => r,
    }
}

/// `isArrowProposition' type n`.
fn is_arrow_proposition_prime(m: &mut MetaM<'_>, e: &Expr, n: usize) -> MetaResult<ArrowProp> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } if n > 0 => {
            let r = is_arrow_proposition_prime(m, body, n - 1)?;
            Ok(process_result(r, binder_type))
        }
        ExprView::LetE { r#type, body, .. } => {
            let r = is_arrow_proposition_prime(m, body, n)?;
            Ok(process_result(r, r#type))
        }
        ExprView::Mdata { expr, .. } => is_arrow_proposition_prime(m, expr, n),
        ExprView::Bvar { de_bruijn_index } if n == 0 => Ok(ArrowProp::Bvar(
            de_bruijn_index.to_small().unwrap_or(usize::MAX),
        )),
        // An applied bound variable (`f α`, `motive t`) falls through to `isPropQuick` (and then
        // `inferType`), which takes a fresh name per monadic bind or polymorphic return type.
        _ if n == 0 => Ok(ArrowProp::of_lbool(is_prop_quick(m, e)?)),
        _ => Ok(ArrowProp::Undef),
    }
}

/// `isArrowProposition type n`.
fn is_arrow_proposition(m: &mut MetaM<'_>, e: &Expr, n: usize) -> MetaResult<LBool> {
    Ok(is_arrow_proposition_prime(m, e, n)?.to_lbool())
}

/// `isProofQuickApp f n`.
fn is_proof_quick_app(m: &mut MetaM<'_>, e: &Expr, arity: usize) -> MetaResult<LBool> {
    if let Some(t) = head_type(m, e)? {
        return is_arrow_proposition(m, &t, arity);
    }
    match e.view() {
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
    match e.view() {
        ExprView::Bvar { .. } | ExprView::Proj { .. } => Ok(LBool::Undef),
        ExprView::Lit { .. } | ExprView::Sort { .. } | ExprView::ForallE { .. } => Ok(LBool::False),
        ExprView::Lam { body, .. } | ExprView::LetE { body, .. } => is_proof_quick(m, body),
        ExprView::Mdata { expr, .. } => is_proof_quick(m, expr),
        ExprView::App { r#fn, .. } => is_proof_quick_app(m, r#fn, 1),
        _ => {
            let t = head_type(m, e)?.expect("a constant, a free variable or a metavariable");
            is_arrow_proposition(m, &t, 0)
        }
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
        ExprView::App { r#fn, .. } => is_type_quick_app(m, r#fn, arity + 1),
        ExprView::Mdata { expr, .. } => is_type_quick_app(m, expr, arity),
        ExprView::LetE { body, .. } => is_type_quick_app(m, body, arity),
        ExprView::Lam { .. } if arity == 0 => Ok(LBool::False),
        ExprView::Lam { body, .. } => is_type_quick_app(m, body, arity - 1),
        _ => Ok(LBool::Undef),
    }
}

/// `isTypeQuick e`.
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
    pub fn is_prop_quick_l(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LBool> {
        super::is_prop_quick(m, &e)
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
