//! Port of part of Lean v4.37.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: fresh metavariables, metavariable and free variable
//! declarations, the transparency-specific `whnf`s and `useEtaStruct`.

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::level::LevelMVarId;

/// `MetavarKind` constructor indices.
const KIND_NATURAL: u8 = 0;
const KIND_SYNTHETIC: u8 = 1;
const KIND_SYNTHETIC_OPAQUE: u8 = 2;

/// `mkFreshLMVarId`.
fn mk_fresh_lmvar_id(m: &mut MetaM<'_>) -> LevelMVarId {
    LevelMVarId::mk(m.mk_fresh_id())
}

/// `mkFreshMVarId`.
fn mk_fresh_mvar_id(m: &mut MetaM<'_>) -> MVarId {
    MVarId::mk(m.mk_fresh_id())
}

/// `mkFreshLevelMVar`.
pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> Level {
    let id = mk_fresh_lmvar_id(m);
    let id2 = id.clone();
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id2));
    Level::mvar(id)
}

/// `mkFreshExprMVarAtCore mvarId lctx localInsts type kind userName numScopeArgs`.
#[allow(clippy::too_many_arguments)]
fn mk_fresh_expr_mvar_at_core(
    m: &mut MetaM<'_>,
    id: MVarId,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    kind: u8,
    user_name: Name,
    num_scope_args: Nat,
) -> Expr {
    let id2 = id.clone();
    m.modify_mctx(|mctx| {
        // slean-data's port, called directly (its C entry stays compiled for compiled callers)
        crate::data::vocab::metavar_context::add_expr_mvar_decl(
            mctx,
            id2,
            user_name,
            lctx,
            local_insts,
            ty,
            lean_types::lean::metavar_context::MetavarKind::from_repr(kind),
            num_scope_args,
        )
    });
    Expr::mvar(id)
}

/// `mkFreshExprMVarAt lctx localInsts type kind userName numScopeArgs`.
pub fn mk_fresh_expr_mvar_at(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    kind: u8,
    user_name: Name,
    num_scope_args: Nat,
) -> Expr {
    let id = mk_fresh_mvar_id(m);
    mk_fresh_expr_mvar_at_core(
        m,
        id,
        lctx,
        local_insts,
        ty,
        kind,
        user_name,
        num_scope_args,
    )
}

/// `mkFreshExprMVarCore type kind userName`.
fn mk_fresh_expr_mvar_core(m: &mut MetaM<'_>, ty: Expr, kind: u8, user_name: Name) -> Expr {
    let lctx = m.lctx().clone();
    let insts = m.local_instances().clone();
    mk_fresh_expr_mvar_at(m, lctx, insts, ty, kind, user_name, Nat::small(0))
}

/// `mkFreshExprMVar type? kind userName`.
pub fn mk_fresh_expr_mvar(m: &mut MetaM<'_>, ty: Option<Expr>, kind: u8, user_name: Name) -> Expr {
    match ty {
        Some(ty) => mk_fresh_expr_mvar_core(m, ty, kind, user_name),
        None => {
            let u = mk_fresh_level_mvar(m);
            let ty = mk_fresh_expr_mvar_core(m, Expr::sort(u), KIND_NATURAL, Name::anonymous());
            mk_fresh_expr_mvar_core(m, ty, kind, user_name)
        }
    }
}

/// `mkFreshTypeMVar kind userName`.
pub fn mk_fresh_type_mvar(m: &mut MetaM<'_>, kind: u8, user_name: Name) -> Expr {
    let u = mk_fresh_level_mvar(m);
    mk_fresh_expr_mvar(m, Some(Expr::sort(u)), kind, user_name)
}

/// `mkFreshExprMVarWithIdCore mvarId type kind userName`.
fn mk_fresh_expr_mvar_with_id_core(
    m: &mut MetaM<'_>,
    id: MVarId,
    ty: Expr,
    kind: u8,
    user_name: Name,
) -> Expr {
    let lctx = m.lctx().clone();
    let insts = m.local_instances().clone();
    mk_fresh_expr_mvar_at_core(m, id, lctx, insts, ty, kind, user_name, Nat::small(0))
}

/// `mkFreshExprMVarWithId mvarId type? kind userName`.
pub fn mk_fresh_expr_mvar_with_id(
    m: &mut MetaM<'_>,
    id: MVarId,
    ty: Option<Expr>,
    kind: u8,
    user_name: Name,
) -> Expr {
    match ty {
        Some(ty) => mk_fresh_expr_mvar_with_id_core(m, id, ty, kind, user_name),
        None => {
            let u = mk_fresh_level_mvar(m);
            let ty = mk_fresh_expr_mvar(m, Some(Expr::sort(u)), KIND_NATURAL, Name::anonymous());
            mk_fresh_expr_mvar_with_id_core(m, id, ty, kind, user_name)
        }
    }
}

/// `mkFreshLevelMVars num`.
pub fn mk_fresh_level_mvars(m: &mut MetaM<'_>, num: usize) -> List<Level> {
    let mut us = List::nil();
    for _ in 0..num {
        us = List::cons(mk_fresh_level_mvar(m), us);
    }
    us
}

fn num_level_params(info: &ConstantInfo) -> usize {
    use lean_types::lean::declaration::ConstantInfoView as V;
    let cv = match info.view() {
        V::AxiomInfo { val } => val.to_constant_val(),
        V::DefnInfo { val } => val.to_constant_val(),
        V::ThmInfo { val } => val.to_constant_val(),
        V::OpaqueInfo { val } => val.to_constant_val(),
        V::QuotInfo { val } => val.to_constant_val(),
        V::InductInfo { val } => val.to_constant_val(),
        V::CtorInfo { val } => val.to_constant_val(),
        V::RecInfo { val } => val.to_constant_val(),
    };
    cv.level_params().iter().count()
}

/// `mkFreshLevelMVarsFor info`.
pub fn mk_fresh_level_mvars_for(m: &mut MetaM<'_>, info: &ConstantInfo) -> List<Level> {
    let n = num_level_params(info);
    mk_fresh_level_mvars(m, n)
}

/// `mkConstWithFreshMVarLevels declName`.
pub fn mk_const_with_fresh_mvar_levels(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Expr> {
    let Some(info) = lean::environment_find_q(&m.env(), decl_name) else {
        return lean::throw_unknown_constant::<lean_obj::Obj>(m, decl_name.clone())
            .map(|_| Expr::sort(Level::zero()));
    };
    let us = mk_fresh_level_mvars_for(m, &info);
    Ok(Expr::r#const(decl_name.clone(), us))
}

/// `MVarId.findDecl? mvarId`.
pub fn mvar_id_find_decl_q(m: &MetaM<'_>, id: &MVarId) -> Option<MetavarDecl> {
    m.with_mctx_ref(|mctx| lean::metavar_context_find_decl_q(mctx, id))
}

/// `MVarId.getDecl mvarId`.
pub fn mvar_id_get_decl(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<MetavarDecl> {
    match mvar_id_find_decl_q(m, id) {
        Some(d) => Ok(d),
        None => lean::throw_error_meta(m, m!("unknown metavariable `?", id.name().clone(), "`")),
    }
}

/// `MVarId.getKind mvarId`.
pub fn mvar_id_get_kind(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<u8> {
    Ok(mvar_id_get_decl(m, id)?.kind() as u8)
}

/// `isSyntheticMVar e`.
pub fn is_synthetic_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match e.view() {
        ExprView::Mvar { mvar_id } => {
            let k = mvar_id_get_kind(m, mvar_id)?;
            Ok(k == KIND_SYNTHETIC || k == KIND_SYNTHETIC_OPAQUE)
        }
        _ => Ok(false),
    }
}

/// `MVarId.isReadOnly mvarId`.
pub fn mvar_id_is_read_only(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<bool> {
    let d = mvar_id_get_decl(m, id)?;
    Ok(m.with_mctx_ref(|mctx| d.depth() != mctx.depth()))
}

/// `MVarId.isReadOnlyOrSyntheticOpaque mvarId`.
pub fn mvar_id_is_read_only_or_synthetic_opaque(
    m: &mut MetaM<'_>,
    id: &MVarId,
) -> MetaResult<bool> {
    let d = mvar_id_get_decl(m, id)?;
    if m.with_mctx_ref(|mctx| d.depth() != mctx.depth()) {
        return Ok(true);
    }
    Ok(d.kind() as u8 == KIND_SYNTHETIC_OPAQUE && !m.config_ref().assign_synthetic_opaque())
}

/// `LMVarId.getLevel mvarId`.
pub fn lmvar_id_get_level(m: &mut MetaM<'_>, id: &LevelMVarId) -> MetaResult<Nat> {
    match m.with_mctx_ref(|mctx| {
        crate::data::vocab::metavar_context::find_level_depth_q(mctx, id)
            .get()
            .cloned()
    }) {
        Some(d) => Ok(d),
        None => lean::throw_error_meta(
            m,
            m!("unknown universe metavariable `?", id.name().clone(), "`"),
        ),
    }
}

/// `LMVarId.isReadOnly mvarId`.
pub fn lmvar_id_is_read_only(m: &mut MetaM<'_>, id: &LevelMVarId) -> MetaResult<bool> {
    let d = lmvar_id_get_level(m, id)?;
    Ok(m.with_mctx_ref(|mctx| d < *mctx.level_assign_depth()))
}

/// `mctx.getExprAssignmentCore? mvarId`, read in place (the port's entry builds an `Option`).
pub fn mctx_expr_assignment<'m>(
    mctx: &'m lean_types::lean::metavar_context::MetavarContext,
    id: &MVarId,
) -> Option<&'m Expr> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    mctx.e_assignment().find(id)
}

/// `mctx.getDelayedMVarAssignmentCore? mvarId`, read in place.
pub fn mctx_delayed_assignment<'m>(
    mctx: &'m lean_types::lean::metavar_context::MetavarContext,
    id: &MVarId,
) -> Option<&'m lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    mctx.d_assignment().find(id)
}

/// `mctx.findDecl? mvarId`, read in place.
pub fn mctx_find_decl<'m>(
    mctx: &'m lean_types::lean::metavar_context::MetavarContext,
    id: &MVarId,
) -> Option<&'m lean_types::lean::metavar_context::MetavarDecl> {
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    mctx.decls().find(id)
}

/// `lctx.find? fvarId`, read in place: the declaration borrowed from the context (the compiled
/// accessor takes both owned and builds an `Option`).
pub fn lctx_find<'l>(
    lctx: &'l lean_types::lean::local_context::LocalContext,
    id: &FVarId,
) -> Option<&'l LocalDecl> {
    use lean_types::lean::local_context::LocalContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    lctx.fvar_id_to_decl().find(id)
}

/// `lctx.contains fvarId`, read in place.
pub fn lctx_contains(lctx: &lean_types::lean::local_context::LocalContext, id: &FVarId) -> bool {
    lctx_find(lctx, id).is_some()
}

/// `lctx.containsFVar e`, read in place (a non-variable `e` keeps the compiled `fvarId!` panic).
pub fn lctx_contains_fvar(lctx: &lean_types::lean::local_context::LocalContext, e: &Expr) -> bool {
    match e.view() {
        ExprView::Fvar { fvar_id } => lctx_contains(lctx, fvar_id),
        _ => crate::data::vocab::local_context::contains_fvar(lctx, e),
    }
}

/// `FVarId.findDecl? fvarId`: `(← getLCtx).find? fvarId`, read in place (the compiled accessor
/// takes the context and the id owned and builds an `Option`).
pub fn fvar_id_find_decl_q(m: &MetaM<'_>, id: &FVarId) -> Option<LocalDecl> {
    lctx_find(m.lctx(), id).cloned()
}

/// `FVarId.getDecl fvarId`.
pub fn fvar_id_get_decl(m: &mut MetaM<'_>, id: &FVarId) -> MetaResult<LocalDecl> {
    match fvar_id_find_decl_q(m, id) {
        Some(d) => Ok(d),
        None => lean::fvar_id_throw_unknown(m, id.clone()),
    }
}

/// `whnfAtMostI e`.
pub fn whnf_at_most_i(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    match m.transparency() {
        TransparencyMode::All | TransparencyMode::Default | TransparencyMode::Implicit => {
            m.with_transparency(TransparencyMode::Instances, |m| m.whnf(e))
        }
        _ => m.whnf(e),
    }
}

/// `useEtaStruct inductName`.
pub fn use_eta_struct(m: &MetaM<'_>, induct_name: &Name) -> bool {
    use lean_types::init::meta_types::EtaStructMode;
    match m.config_ref().eta_struct() {
        EtaStructMode::None => false,
        EtaStructMode::All => true,
        EtaStructMode::NotClasses => !crate::env::class::is_class(m.env(), induct_name),
    }
}

// ---------------------------------------------------------------------------------------------
// `isDefEq` entry points and postponed universe constraints.

crate::static_name! {
    C_POSTPONED = "Meta.isLevelDefEq.postponed";
}

type Postponed = lean_types::lean::data::persistent_array::PersistentArray<
    lean_types::lean::meta::basic::PostponedEntry,
>;

/// `getPostponed`.
fn get_postponed(m: &MetaM<'_>) -> Postponed {
    m.with_state(|s| s.postponed().clone())
}

/// `setPostponed ps`.
fn set_postponed(m: &mut MetaM<'_>, ps: Postponed) {
    m.state().update(|s| s.with_postponed(ps));
}

/// `getNumPostponed`.
fn num_postponed(m: &MetaM<'_>) -> usize {
    use slean_rt::containers::PersistentArrayExt;
    m.with_state(|s| PersistentArrayExt::size(s.postponed()))
}

/// `getResetPostponed`.
fn get_reset_postponed(m: &mut MetaM<'_>) -> Postponed {
    use slean_rt::containers::PersistentArrayExt;
    let ps = get_postponed(m);
    set_postponed(m, Postponed::empty());
    ps
}

/// Whether `try … catch` handlers see `ex` (`Core.tryCatch` rethrows interrupts and runtime
/// exceptions untouched).
pub(crate) fn caught(ex: &lean_types::lean::exception::Exception) -> bool {
    use lean_obj::except::LeanException;
    !(ex.is_interrupt() || ex.is_runtime())
}

/// `processPostponedStep exceptionOnFailure`.
fn process_postponed_step(m: &mut MetaM<'_>, exception_on_failure: bool) -> MetaResult<bool> {
    use slean_rt::containers::PersistentArrayExt;
    let ps = get_reset_postponed(m);
    for i in 0..PersistentArrayExt::size(&ps) {
        let p = PersistentArrayExt::get(&ps, i)
            .expect("index in range")
            .clone();
        let ctx =
            crate::core::rt::core_m::copy_of(m.context()).with_def_eq_ctx_q(p.ctx_q().clone());
        let ok = m.with_meta_ctx(&ctx, |m| {
            crate::meta::level_def_eq::is_level_def_eq_aux_impl(m, p.lhs().clone(), p.rhs().clone())
        })?;
        if !ok {
            if exception_on_failure {
                use crate::core::rt::core_m::CoreOps;
                let r = crate::core::rt::imports::replace_ref(p.r#ref(), &m.inner().ref_());
                let msg = mk_level_error_message(m, &p)?;
                let msg = {
                    use crate::core::rt::trace::TraceM;
                    m.add_message_context(msg)?
                };
                return Err(lean_types::lean::exception::Exception::error(r, msg));
            }
            return Ok(false);
        }
    }
    Ok(true)
}

/// `processPostponed mayPostpone exceptionOnFailure`.
pub fn process_postponed(
    m: &mut MetaM<'_>,
    may_postpone: bool,
    exception_on_failure: bool,
) -> MetaResult<bool> {
    if num_postponed(m) == 0 {
        return Ok(true);
    }
    let begin = num_postponed(m);
    crate::core::rt::trace::with_trace_node(
        m,
        C_POSTPONED.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(m!(
                "processing #",
                begin.to_string(),
                " postponed is-def-eq level constraints"
            ))
        },
        |m| process_postponed_loop(m, may_postpone, exception_on_failure),
        true,
        "",
    )
}

fn process_postponed_loop(
    m: &mut MetaM<'_>,
    may_postpone: bool,
    exception_on_failure: bool,
) -> MetaResult<bool> {
    loop {
        let n = num_postponed(m);
        if n == 0 {
            return Ok(true);
        }
        if !process_postponed_step(m, exception_on_failure)? {
            return Ok(false);
        }
        let n2 = num_postponed(m);
        if n2 == 0 {
            return Ok(true);
        }
        if n2 < n {
            continue;
        }
        if !may_postpone && m.config_ref().univ_approx() && !m.context().univ_approx() {
            let ctx = crate::core::rt::core_m::copy_of(m.context()).with_univ_approx(true);
            return m.with_meta_ctx(&ctx, |m| {
                process_postponed_loop(m, may_postpone, exception_on_failure)
            });
        }
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_POSTPONED.get()) {
            crate::core::rt::trace::add_trace(
                m,
                C_POSTPONED.get(),
                m!("no progress solving pending is-def-eq level constraints"),
            )?;
        }
        return Ok(may_postpone);
    }
}

/// `checkpointDefEq x mayPostpone`.
pub fn checkpoint_def_eq(
    m: &mut MetaM<'_>,
    may_postpone: bool,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    let s = m.save_state()?;
    crate::meta::whnf_memo::log_reset(lean::CACHE_DEF_EQ_TRANS);
    lean::modify_meta_cache_field(
        m,
        lean::CACHE_DEF_EQ_TRANS,
        |_: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            lean_types::lean::meta::basic::DefEqCacheKey,
            lean_types::Boxed<bool>,
        >| { slean_rt::containers::PersistentHashMapExt::empty() },
    );
    let postponed = get_reset_postponed(m);
    let r = (|| -> MetaResult<bool> {
        if x(m)? {
            if process_postponed(m, may_postpone, false)? {
                let new = get_postponed(m);
                let all = crate::data::data::persistent_array::append(postponed, &new);
                set_postponed(m, all);
                return Ok(true);
            }
        }
        Ok(false)
    })();
    match r {
        Ok(true) => Ok(true),
        Ok(false) => {
            m.restore(&s)?;
            Ok(false)
        }
        Err(ex) if caught(&ex) => {
            m.restore(&s)?;
            Err(ex)
        }
        Err(ex) => Err(ex),
    }
}

/// `isLevelDefEq u v`.
pub fn is_level_def_eq(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
    checkpoint_def_eq(m, true, |m| {
        crate::meta::level_def_eq::is_level_def_eq_aux_impl(m, u, v)
    })
}

/// `isExprDefEq t s`.
pub fn is_expr_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    crate::meta::whnf_shadow::is_def_eq(m, t, s, is_expr_def_eq_go)
}

fn is_expr_def_eq_go(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    let dctx = lean_types::lean::meta::basic::DefEqContext::mk(
        t.clone(),
        s.clone(),
        m.lctx().clone(),
        m.local_instances().clone(),
    );
    let ctx = crate::core::rt::core_m::copy_of(m.context())
        .with_def_eq_ctx_q(lean_types::Option::some(dctx));
    m.with_meta_ctx(&ctx, |m| {
        crate::meta::whnf_memo::log_reset(lean::CACHE_DEF_EQ_PERM);
        lean::modify_meta_cache_field(
            m,
            lean::CACHE_DEF_EQ_PERM,
            |_: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                lean_types::lean::meta::basic::DefEqCacheKey,
                lean_types::Boxed<bool>,
            >| { slean_rt::containers::PersistentHashMapExt::empty() },
        );
        checkpoint_def_eq(m, true, |m| {
            crate::meta::expr_def_eq::is_expr_def_eq_aux_impl(m, t, s)
        })
    })
}

/// `isExprDefEqGuarded a b`.
pub fn is_expr_def_eq_guarded(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
    match is_expr_def_eq(m, a, b) {
        Err(ex) if caught(&ex) => Ok(false),
        r => r,
    }
}

/// `Level.collectMVars u s` (Lean/Level.lean), into a Rust set (only membership is read).
fn level_collect_mvars(u: &Level, s: &mut Vec<LevelMVarId>) {
    match u.view() {
        LevelView::Succ { a0 } => level_collect_mvars(a0, s),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            level_collect_mvars(a1, s);
            level_collect_mvars(a0, s);
        }
        LevelView::Mvar { a0 } => {
            if !s.contains(a0) {
                s.push(a0.clone());
            }
        }
        _ => {}
    }
}

/// `Level.any u p` (Lean/Level.lean): `p u`, then the sub-levels.
fn level_any(u: &Level, p: &dyn Fn(&Level) -> bool) -> bool {
    p(u) || match u.view() {
        LevelView::Succ { a0 } => level_any(a0, p),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            level_any(a0, p) || level_any(a1, p)
        }
        _ => false,
    }
}

/// `exposeRelevantUniverses e p` (private): `e.replace` marking each constant whose levels, or
/// sort whose level, satisfy `p` with `pp.universes true` (shared nodes cached by address,
/// nodes rebuilt through the `update*!` functions, as `lean_replace_expr`).
fn expose_relevant_universes(e: &Expr, p: &dyn Fn(&Level) -> bool) -> Expr {
    struct V<'a> {
        p: &'a dyn Fn(&Level) -> bool,
        cache: lean_obj::PtrMap<Expr, Expr>,
    }
    impl V<'_> {
        fn visit(&mut self, e: &Expr) -> Expr {
            let shared = !e.as_obj().is_exclusive();
            if shared && let Some(r) = self.cache.get(e) {
                return r.clone();
            }
            let r = self.visit_core(e);
            if shared {
                self.cache.insert(e.clone(), r.clone());
            }
            r
        }
        fn visit_core(&mut self, e: &Expr) -> Expr {
            match e.view() {
                ExprView::Const { us, .. } => {
                    if us.iter().any(|u| (self.p)(u)) {
                        crate::data::vocab::expr3::set_pp_universes(e.clone(), true)
                    } else {
                        e.clone()
                    }
                }
                ExprView::Sort { u } => {
                    if (self.p)(u) {
                        crate::data::vocab::expr3::set_pp_universes(e.clone(), true)
                    } else {
                        e.clone()
                    }
                }
                ExprView::Mdata { expr, .. } => {
                    let b = self.visit(expr);
                    e.update_mdata(b)
                }
                ExprView::Proj { r#struct, .. } => {
                    let b = self.visit(r#struct);
                    e.update_proj(b)
                }
                ExprView::App { r#fn, arg } => {
                    let f = self.visit(r#fn);
                    let a = self.visit(arg);
                    e.update_app(f, a)
                }
                ExprView::Lam {
                    binder_type, body, ..
                } => {
                    let d = self.visit(binder_type);
                    let b = self.visit(body);
                    e.update_lambda(d, b)
                }
                ExprView::ForallE {
                    binder_type, body, ..
                } => {
                    let d = self.visit(binder_type);
                    let b = self.visit(body);
                    e.update_forall(d, b)
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    let t = self.visit(r#type);
                    let v = self.visit(value);
                    let b = self.visit(body);
                    e.update_let(t, v, b)
                }
                _ => e.clone(),
            }
        }
    }
    V {
        p,
        cache: lean_obj::PtrMap::default(),
    }
    .visit(e)
}

/// `mkLevelErrorMessageCore header entry` (private): the constraint, and with its unification
/// context the two sides (constants and sorts mentioning its universe metavariables shown with
/// `pp.universes`), with their types when `inferType` succeeds.
fn mk_level_error_message_core(
    m: &mut MetaM<'_>,
    header: &str,
    entry: &lean_types::lean::meta::basic::PostponedEntry,
) -> MetaResult<MessageData> {
    use crate::core::rt::message::{indent_d, of_level};
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::meta::basic::{DefEqContextApi as _, PostponedEntryApi as _};
    let constraint = || m!(of_level(entry.lhs()), " =?= ", of_level(entry.rhs()));
    let Some(ctx) = entry.ctx_q().get().cloned() else {
        return Ok(m!(header, indent_d(constraint())));
    };
    m.with_local_context(ctx.lctx().clone(), ctx.local_instances().clone(), |m| {
        let mut s = Vec::new();
        level_collect_mvars(entry.rhs(), &mut s);
        level_collect_mvars(entry.lhs(), &mut s);
        let p = |u: &Level| {
            level_any(u, &|l: &Level| match l.view() {
                LevelView::Mvar { a0 } => s.contains(a0),
                _ => false,
            })
        };
        let lhs = m.instantiate_mvars(ctx.lhs().clone());
        let lhs = expose_relevant_universes(&lhs, &p);
        let rhs = m.instantiate_mvars(ctx.rhs().clone());
        let rhs = expose_relevant_universes(&rhs, &p);
        lean_obj::except::try_catch(
            m,
            |m| {
                let lt = m.infer_type(lhs.clone())?;
                let rt = m.infer_type(rhs.clone())?;
                let msg = m!(
                    header,
                    indent_d(constraint()),
                    "\nwhile trying to unify",
                    indent_d(m!(lhs.clone(), " : ", lt)),
                    "\nwith",
                    indent_d(m!(rhs.clone(), " : ", rt))
                );
                m.add_message_context(msg)
            },
            |m, _| {
                let msg = m!(
                    header,
                    indent_d(constraint()),
                    "\nwhile trying to unify",
                    indent_d(m!(lhs.clone())),
                    "\nwith",
                    indent_d(m!(rhs.clone()))
                );
                m.add_message_context(msg)
            },
        )
    })
}

/// `mkLevelStuckErrorMessage entry`.
pub fn mk_level_stuck_error_message(
    m: &mut MetaM<'_>,
    entry: &lean_types::lean::meta::basic::PostponedEntry,
) -> MetaResult<MessageData> {
    mk_level_error_message_core(m, "stuck at solving universe constraint", entry)
}

/// `mkLevelErrorMessage entry`.
pub fn mk_level_error_message(
    m: &mut MetaM<'_>,
    entry: &lean_types::lean::meta::basic::PostponedEntry,
) -> MetaResult<MessageData> {
    mk_level_error_message_core(m, "failed to solve universe constraint", entry)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `checkpointDefEq x mayPostpone` with `x` a Lean `MetaM Bool` action.
    #[lean_obj::lean_export("Lean.Meta.checkpointDefEq", boxed)]
    pub fn checkpoint_def_eq_e(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
        may_postpone: bool,
    ) -> MetaResult<bool> {
        super::checkpoint_def_eq(m, may_postpone, |m| {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
                .call(m, Vec::new())
                .map(|b| b.unbox() == Some(1))
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    /// `withNewLocalInstancesImp fvars i k` (private): the Rust `with_new_local_instances`, `k` a
    /// Lean action.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withNewLocalInstancesImp", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_new_local_instances_imp(
        m: &mut MetaM<'_>,
        fvars: lean_obj::LArray<Expr>,
        i: lean_obj::Nat,
        k: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        // `i < fvars.size` fails for an index past the array (or not a machine word): `k` alone.
        let i = i.to_small().unwrap_or(usize::MAX).min(fvars.len());
        m.with_new_local_instances(&fvars, i, |m| run_action(m, k))
    }
    /// `withNewLocalInstanceImp className fvar k` (private): the Rust `with_new_local_instance`,
    /// `k` a Lean action.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withNewLocalInstanceImp", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_new_local_instance_imp(
        m: &mut MetaM<'_>,
        class_name: Name,
        fvar: Expr,
        k: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        m.with_new_local_instance(class_name, &fvar, |m| run_action(m, k))
    }
    /// Runs the Lean action `k : MetaM α`.
    fn run_action(m: &mut MetaM<'_>, k: lean_obj::Obj) -> MetaResult<lean_obj::Obj> {
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }

    /// `mkLevelStuckErrorMessage entry`.
    #[lean_obj::lean_export("Lean.Meta.mkLevelStuckErrorMessage", boxed)]
    pub fn mk_level_stuck_error_message(
        m: &mut MetaM<'_>,
        entry: lean_types::lean::meta::basic::PostponedEntry,
    ) -> MetaResult<crate::core::rt::message::MessageData> {
        super::mk_level_stuck_error_message(m, &entry)
    }
    /// `mkLevelErrorMessage entry`.
    #[lean_obj::lean_export("Lean.Meta.mkLevelErrorMessage", boxed)]
    pub fn mk_level_error_message(
        m: &mut MetaM<'_>,
        entry: lean_types::lean::meta::basic::PostponedEntry,
    ) -> MetaResult<crate::core::rt::message::MessageData> {
        super::mk_level_error_message(m, &entry)
    }
    use super::*;

    fn opt<T: Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }

    /// `whnfForall e`.
    #[lean_obj::lean_export("Lean.Meta.whnfForall", boxed)]
    pub fn whnf_forall(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        let e2 = m.whnf(e.clone())?;
        Ok(if e2.is_forall() { e2 } else { e })
    }

    // The private entries the module's compiled code calls.

    /// `mkFreshExprMVarAtCore mvarId lctx localInsts type kind userName numScopeArgs`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.mkFreshExprMVarAtCore", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x8 borrowed, void), red_arg_boxed, repr(x4 = u8))]
    pub fn mk_fresh_expr_mvar_at_core_e(
        m: &mut MetaM<'_>,
        id: MVarId,
        lctx: LocalContext,
        local_insts: LArray<LocalInstance>,
        ty: Expr,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
        num_scope_args: Nat,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar_at_core(
            m,
            id,
            lctx,
            local_insts,
            ty,
            kind as u8,
            user_name,
            num_scope_args,
        ))
    }

    /// `mkFreshExprMVarCore type kind userName`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.mkFreshExprMVarCore", boxed, repr(x1 = u8))]
    pub fn mk_fresh_expr_mvar_core_e(
        m: &mut MetaM<'_>,
        ty: Expr,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar_core(m, ty, kind as u8, user_name))
    }

    /// `mkFreshExprMVarImpl type? kind userName`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.mkFreshExprMVarImpl", boxed, repr(x1 = u8))]
    pub fn mk_fresh_expr_mvar_impl_e(
        m: &mut MetaM<'_>,
        ty: lean_types::Option<Expr>,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar(
            m,
            ty.get().cloned(),
            kind as u8,
            user_name,
        ))
    }

    /// `mkFreshExprMVarWithIdCore mvarId type kind userName numScopeArgs`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.mkFreshExprMVarWithIdCore", boxed, red_arg(x0, x1, x2, x3, x4, x5 borrowed, x6 borrowed, void), red_arg_boxed, repr(x2 = u8))]
    pub fn mk_fresh_expr_mvar_with_id_core_e(
        m: &mut MetaM<'_>,
        id: MVarId,
        ty: Expr,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
        num_scope_args: Nat,
    ) -> MetaResult<Expr> {
        let lctx = m.lctx().clone();
        let insts = m.local_instances().clone();
        Ok(super::mk_fresh_expr_mvar_at_core(
            m,
            id,
            lctx,
            insts,
            ty,
            kind as u8,
            user_name,
            num_scope_args,
        ))
    }

    /// `mkFreshExprMVarAt lctx localInsts type kind userName numScopeArgs`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshExprMVarAt", boxed, repr(x3 = u8))]
    pub fn mk_fresh_expr_mvar_at(
        m: &mut MetaM<'_>,
        lctx: LocalContext,
        local_insts: LArray<LocalInstance>,
        ty: Expr,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
        num_scope_args: Nat,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar_at(
            m,
            lctx,
            local_insts,
            ty,
            kind as u8,
            user_name,
            num_scope_args,
        ))
    }

    /// `mkFreshLevelMVar`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshLevelMVar", boxed)]
    pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> MetaResult<Level> {
        Ok(super::mk_fresh_level_mvar(m))
    }

    /// `mkFreshExprMVar type? kind userName`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshExprMVar", boxed, repr(x1 = u8))]
    pub fn mk_fresh_expr_mvar(
        m: &mut MetaM<'_>,
        ty: lean_types::Option<Expr>,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar(
            m,
            ty.get().cloned(),
            kind as u8,
            user_name,
        ))
    }

    /// `mkFreshTypeMVar kind userName`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshTypeMVar", boxed, repr(x0 = u8))]
    pub fn mk_fresh_type_mvar(
        m: &mut MetaM<'_>,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_type_mvar(m, kind as u8, user_name))
    }

    /// `mkFreshExprMVarWithId mvarId type? kind userName`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshExprMVarWithId", boxed, repr(x2 = u8))]
    pub fn mk_fresh_expr_mvar_with_id(
        m: &mut MetaM<'_>,
        id: MVarId,
        ty: lean_types::Option<Expr>,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar_with_id(
            m,
            id,
            ty.get().cloned(),
            kind as u8,
            user_name,
        ))
    }

    /// `mkFreshLevelMVars num`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshLevelMVars", boxed)]
    pub fn mk_fresh_level_mvars(m: &mut MetaM<'_>, num: Nat) -> MetaResult<List<Level>> {
        Ok(super::mk_fresh_level_mvars(
            m,
            num.to_small().unwrap_or(usize::MAX),
        ))
    }

    /// `mkFreshLevelMVarsFor info`.
    #[lean_obj::lean_export("Lean.Meta.mkFreshLevelMVarsFor", boxed)]
    pub fn mk_fresh_level_mvars_for(
        m: &mut MetaM<'_>,
        info: &ConstantInfo,
    ) -> MetaResult<List<Level>> {
        Ok(super::mk_fresh_level_mvars_for(m, info))
    }

    /// `mkConstWithFreshMVarLevels declName`.
    #[lean_obj::lean_export("Lean.Meta.mkConstWithFreshMVarLevels", boxed)]
    pub fn mk_const_with_fresh_mvar_levels(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<Expr> {
        super::mk_const_with_fresh_mvar_levels(m, &decl_name)
    }

    /// `getTransparency`.
    #[lean_obj::lean_export("Lean.Meta.getTransparency", boxed, red_arg(x0 borrowed, void), red_arg_boxed, ret_repr = u8)]
    pub fn get_transparency(m: &mut MetaM<'_>) -> MetaResult<u8> {
        Ok(m.transparency() as u8)
    }

    /// `shouldReduceAll`.
    #[lean_obj::lean_export("Lean.Meta.shouldReduceAll", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn should_reduce_all(m: &mut MetaM<'_>) -> MetaResult<bool> {
        Ok(m.transparency() == TransparencyMode::All)
    }

    /// `shouldReduceReducibleOnly`.
    #[lean_obj::lean_export("Lean.Meta.shouldReduceReducibleOnly", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn should_reduce_reducible_only(m: &mut MetaM<'_>) -> MetaResult<bool> {
        Ok(m.transparency() == TransparencyMode::Reducible)
    }

    /// `MVarId.findDecl? mvarId`.
    #[lean_obj::lean_export("Lean.MVarId.findDecl?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn mvar_id_find_decl_q(
        m: &mut MetaM<'_>,
        id: &MVarId,
    ) -> MetaResult<lean_types::Option<MetavarDecl>> {
        Ok(opt(super::mvar_id_find_decl_q(m, id)))
    }

    /// `MVarId.getDecl mvarId`.
    #[lean_obj::lean_export("Lean.MVarId.getDecl", boxed)]
    pub fn mvar_id_get_decl(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<MetavarDecl> {
        super::mvar_id_get_decl(m, &id)
    }

    /// `MVarId.getKind mvarId`.
    #[lean_obj::lean_export("Lean.MVarId.getKind", boxed, ret_repr = u8)]
    pub fn mvar_id_get_kind(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<u8> {
        super::mvar_id_get_kind(m, &id)
    }

    /// `isSyntheticMVar e`.
    #[lean_obj::lean_export("Lean.Meta.isSyntheticMVar", boxed)]
    pub fn is_synthetic_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
        super::is_synthetic_mvar(m, e)
    }

    /// `MVarId.setKind mvarId kind`.
    #[lean_obj::lean_export("Lean.MVarId.setKind", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, repr(x1 = u8), types(ret = "()"))]
    pub fn mvar_id_set_kind(
        m: &mut MetaM<'_>,
        id: MVarId,
        kind: lean_types::lean::metavar_context::MetavarKind,
    ) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::set_mvar_kind(
                mctx,
                id,
                lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
            )
        });
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `MVarId.setType mvarId type`.
    #[lean_obj::lean_export("Lean.MVarId.setType", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn mvar_id_set_type(m: &mut MetaM<'_>, id: MVarId, ty: Expr) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| crate::data::vocab::metavar_context::set_mvar_type(mctx, id, ty));
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `MVarId.isReadOnly mvarId`.
    #[lean_obj::lean_export("Lean.MVarId.isReadOnly", boxed)]
    pub fn mvar_id_is_read_only(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<bool> {
        super::mvar_id_is_read_only(m, &id)
    }

    /// `MVarId.isReadOnlyOrSyntheticOpaque mvarId`.
    #[lean_obj::lean_export("Lean.MVarId.isReadOnlyOrSyntheticOpaque", boxed)]
    pub fn mvar_id_is_read_only_or_synthetic_opaque(
        m: &mut MetaM<'_>,
        id: MVarId,
    ) -> MetaResult<bool> {
        super::mvar_id_is_read_only_or_synthetic_opaque(m, &id)
    }

    /// `LMVarId.getLevel mvarId`.
    #[lean_obj::lean_export("Lean.LMVarId.getLevel", boxed)]
    pub fn lmvar_id_get_level(m: &mut MetaM<'_>, id: LevelMVarId) -> MetaResult<Nat> {
        super::lmvar_id_get_level(m, &id)
    }

    /// `LMVarId.isReadOnly mvarId`.
    #[lean_obj::lean_export("Lean.LMVarId.isReadOnly", boxed)]
    pub fn lmvar_id_is_read_only(m: &mut MetaM<'_>, id: LevelMVarId) -> MetaResult<bool> {
        super::lmvar_id_is_read_only(m, &id)
    }

    /// `MVarId.setUserName mvarId newUserName`.
    #[lean_obj::lean_export("Lean.MVarId.setUserName", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn mvar_id_set_user_name(
        m: &mut MetaM<'_>,
        id: MVarId,
        user_name: Name,
    ) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::set_mvar_user_name(mctx, id, user_name)
        });
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `FVarId.findDecl? fvarId`.
    pub fn fvar_id_find_decl_q(
        m: &mut MetaM<'_>,
        id: FVarId,
    ) -> MetaResult<lean_types::Option<LocalDecl>> {
        Ok(opt(super::fvar_id_find_decl_q(m, &id)))
    }

    #[lean_obj::lean_export("Lean.FVarId.findDecl?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_find_decl_q_export(
        m: &mut MetaM<'_>,
        id: &FVarId,
    ) -> MetaResult<lean_types::Option<LocalDecl>> {
        Ok(opt(super::fvar_id_find_decl_q(m, id)))
    }

    /// `FVarId.getDecl fvarId`.
    #[lean_obj::lean_export("Lean.FVarId.getDecl", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_get_decl(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<LocalDecl> {
        super::fvar_id_get_decl(m, &id)
    }

    /// `FVarId.getType fvarId`.
    #[lean_obj::lean_export("Lean.FVarId.getType", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_get_type(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<Expr> {
        Ok(super::fvar_id_get_decl(m, &id)?.type_().clone())
    }

    /// `FVarId.getBinderInfo fvarId`.
    #[lean_obj::lean_export("Lean.FVarId.getBinderInfo", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, ret_repr = u8)]
    pub fn fvar_id_get_binder_info(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<u8> {
        Ok(super::fvar_id_get_decl(m, &id)?.binder_info() as u8)
    }

    /// `FVarId.getValue? fvarId allowNondep`.
    #[lean_obj::lean_export("Lean.FVarId.getValue?", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_get_value_q(
        m: &mut MetaM<'_>,
        id: FVarId,
        allow_nondep: bool,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(crate::data::vocab::local_context::value_q(&d, allow_nondep))
    }

    /// `FVarId.getUserName fvarId`.
    #[lean_obj::lean_export("Lean.FVarId.getUserName", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_get_user_name(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<Name> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(crate::data::vocab::local_context::user_name(&d))
    }

    /// `FVarId.isLetVar fvarId allowNondep`.
    #[lean_obj::lean_export("Lean.FVarId.isLetVar", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_is_let_var(
        m: &mut MetaM<'_>,
        id: FVarId,
        allow_nondep: bool,
    ) -> MetaResult<bool> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(crate::data::vocab::local_context::is_let(&d, allow_nondep))
    }

    /// `getFVarLocalDecl fvar`.
    #[lean_obj::lean_export("Lean.Meta.getFVarLocalDecl", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn get_fvar_local_decl(m: &mut MetaM<'_>, fvar: &Expr) -> MetaResult<LocalDecl> {
        let id = fvar.fvar_id().clone();
        super::fvar_id_get_decl(m, &id)
    }

    /// `whnfR e`.
    #[lean_obj::lean_export("Lean.Meta.whnfR", boxed)]
    pub fn whnf_r(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Reducible, |m| m.whnf(e))
    }

    /// `whnfD e`.
    #[lean_obj::lean_export("Lean.Meta.whnfD", boxed)]
    pub fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Default, |m| m.whnf(e))
    }

    /// `whnfI e`.
    #[lean_obj::lean_export("Lean.Meta.whnfI", boxed)]
    pub fn whnf_i(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Instances, |m| m.whnf(e))
    }

    /// `whnfAtMostI e`.
    #[lean_obj::lean_export("Lean.Meta.whnfAtMostI", boxed)]
    pub fn whnf_at_most_i(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_at_most_i(m, e)
    }

    /// `useEtaStruct inductName`.
    #[lean_obj::lean_export("Lean.Meta.useEtaStruct", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn use_eta_struct(m: &mut MetaM<'_>, induct_name: &Name) -> MetaResult<bool> {
        Ok(super::use_eta_struct(m, induct_name))
    }

    /// `getLocalInstances`.
    #[lean_obj::lean_export("Lean.Meta.getLocalInstances", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_local_instances(m: &mut MetaM<'_>) -> MetaResult<LArray<LocalInstance>> {
        Ok(m.local_instances().clone())
    }

    /// `getConfig`.
    #[lean_obj::lean_export("Lean.Meta.getConfig", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_config(m: &mut MetaM<'_>) -> MetaResult<lean_types::lean::meta::basic::Config> {
        Ok(m.config())
    }

    /// `normalizeLevel u`.
    #[lean_obj::lean_export("Lean.Meta.normalizeLevel", boxed)]
    pub fn normalize_level(m: &mut MetaM<'_>, u: Level) -> MetaResult<Level> {
        let u = lean::instantiate_level_mvars(m, u);
        Ok(crate::data::vocab::level::normalize(&u))
    }

    /// `isExprDefEq t s`.
    #[lean_obj::lean_export("Lean.Meta.isExprDefEq", boxed)]
    pub fn is_expr_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq(m, t, s)
    }

    /// `isExprDefEqGuarded a b`.
    #[lean_obj::lean_export("Lean.Meta.isExprDefEqGuarded", boxed)]
    pub fn is_expr_def_eq_guarded(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq_guarded(m, a, b)
    }

    /// `isLevelDefEq u v`.
    #[lean_obj::lean_export("Lean.Meta.isLevelDefEq", boxed)]
    pub fn is_level_def_eq(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
        super::is_level_def_eq(m, u, v)
    }

    /// `isDefEqD t s`.
    #[lean_obj::lean_export("Lean.Meta.isDefEqD", boxed)]
    pub fn is_def_eq_d(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        m.with_transparency(TransparencyMode::Default, |m| {
            super::is_expr_def_eq(m, t, s)
        })
    }

    /// `isDefEqI t s`: `withImplicit <| isDefEq t s` from v4.36, `withReducibleAndInstances` on
    /// <= v4.35 (spec 036 FR5).
    #[lean_obj::lean_export("Lean.Meta.isDefEqI", boxed)]
    pub fn is_def_eq_i(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        m.with_transparency(crate::meta::inst_testers::is_def_eq_i_transparency(), |m| {
            super::is_expr_def_eq(m, t, s)
        })
    }

    /// `processPostponed mayPostpone exceptionOnFailure`.
    #[lean_obj::lean_export("Lean.Meta.processPostponed", boxed)]
    pub fn process_postponed(
        m: &mut MetaM<'_>,
        may_postpone: bool,
        exception_on_failure: bool,
    ) -> MetaResult<bool> {
        super::process_postponed(m, may_postpone, exception_on_failure)
    }

    /// `getNumPostponed`.
    #[lean_obj::lean_export("Lean.Meta.getNumPostponed", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_num_postponed(m: &mut MetaM<'_>) -> MetaResult<Nat> {
        Ok(Nat::small(super::num_postponed(m)))
    }

    /// `getResetPostponed`.
    #[lean_obj::lean_export("Lean.Meta.getResetPostponed", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_reset_postponed(m: &mut MetaM<'_>) -> MetaResult<super::Postponed> {
        Ok(super::get_reset_postponed(m))
    }
}
