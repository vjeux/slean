//! Port of part of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: fresh metavariables, metavariable and free variable
//! declarations, the transparency-specific `whnf`s and `useEtaStruct`.

use crate::basic::{LocalDeclExt, MetaM, MetaOps, TransparencyMode};
use crate::imports::{self as lean, MetaResult};
use lean_calls::lean as lc;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::level::LevelMVarId;
use slean_core::m;
use slean_core::rt::views::*;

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
    m.modify_mctx(|mctx| lc::metavar_context::add_level_m_var_decl(mctx, id2));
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
        lc::metavar_context::add_expr_m_var_decl(
            mctx,
            id2,
            user_name,
            lctx,
            local_insts,
            ty,
            kind,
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
        lc::metavar_context::find_level_depth_q(mctx, id)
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

/// `FVarId.findDecl? fvarId`.
pub fn fvar_id_find_decl_q(m: &MetaM<'_>, id: &FVarId) -> Option<LocalDecl> {
    lc::local_context::find_q(m.lctx().clone(), id.clone())
        .get()
        .cloned()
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
        EtaStructMode::NotClasses => !lc::class::is_class(m.env(), induct_name),
    }
}

// ---------------------------------------------------------------------------------------------
// `isDefEq` entry points and postponed universe constraints.

slean_core::static_name! {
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
    use lean_containers::PersistentArrayExt;
    m.with_state(|s| PersistentArrayExt::size(s.postponed()))
}

/// `getResetPostponed`.
fn get_reset_postponed(m: &mut MetaM<'_>) -> Postponed {
    use lean_containers::PersistentArrayExt;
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
    use lean_containers::PersistentArrayExt;
    let ps = get_reset_postponed(m);
    for i in 0..PersistentArrayExt::size(&ps) {
        let p = PersistentArrayExt::get(&ps, i)
            .expect("index in range")
            .clone();
        let ctx = slean_core::rt::core_m::copy_of(m.context()).with_def_eq_ctx_q(p.ctx_q().clone());
        let ok = m.with_meta_ctx(&ctx, |m| {
            crate::level_def_eq::is_level_def_eq_aux_impl(m, p.lhs().clone(), p.rhs().clone())
        })?;
        if !ok {
            if exception_on_failure {
                use slean_core::rt::core_m::CoreOps;
                let r = slean_core::rt::imports::replace_ref(p.r#ref(), &m.inner().ref_());
                let msg = lc::meta::basic::mk_level_error_message(m, p.clone())?;
                let msg = {
                    use slean_core::rt::trace::TraceM;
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
    slean_core::rt::trace::with_trace_node(
        m,
        C_POSTPONED.get(),
        slean_core::rt::trace::default_trace_result,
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
            let ctx = slean_core::rt::core_m::copy_of(m.context()).with_univ_approx(true);
            return m.with_meta_ctx(&ctx, |m| {
                process_postponed_loop(m, may_postpone, exception_on_failure)
            });
        }
        if slean_core::rt::trace::is_tracing_enabled_for(m.inner(), C_POSTPONED.get()) {
            slean_core::rt::trace::add_trace(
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
    lean::modify_meta_cache_field(
        m,
        lean::CACHE_DEF_EQ_TRANS,
        |_: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
            lean_types::lean::meta::basic::DefEqCacheKey,
            lean_types::Boxed<bool>,
        >| { lean_containers::PersistentHashMapExt::empty() },
    );
    let postponed = get_reset_postponed(m);
    let r = (|| -> MetaResult<bool> {
        if x(m)? {
            if process_postponed(m, may_postpone, false)? {
                let new = get_postponed(m);
                let all = lean_calls::lean::data::persistent_array::append(postponed, &new);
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
        crate::level_def_eq::is_level_def_eq_aux_impl(m, u, v)
    })
}

/// `isExprDefEq t s`.
pub fn is_expr_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    let dctx = lean_types::lean::meta::basic::DefEqContext::mk(
        t.clone(),
        s.clone(),
        m.lctx().clone(),
        m.local_instances().clone(),
    );
    let ctx = slean_core::rt::core_m::copy_of(m.context())
        .with_def_eq_ctx_q(lean_types::Option::some(dctx));
    m.with_meta_ctx(&ctx, |m| {
        lean::modify_meta_cache_field(
            m,
            lean::CACHE_DEF_EQ_PERM,
            |_: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                lean_types::lean::meta::basic::DefEqCacheKey,
                lean_types::Boxed<bool>,
            >| { lean_containers::PersistentHashMapExt::empty() },
        );
        checkpoint_def_eq(m, true, |m| {
            crate::expr_def_eq::is_expr_def_eq_aux_impl(m, t, s)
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

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    fn opt<T: Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }

    /// `whnfForall e`.
    pub fn whnf_forall(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        let e2 = m.whnf(e.clone())?;
        Ok(if e2.is_forall() { e2 } else { e })
    }

    // The private entries the module's compiled code calls.

    /// `mkFreshExprMVarAtCore mvarId lctx localInsts type kind userName numScopeArgs`.
    #[allow(clippy::too_many_arguments)]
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
    pub fn mk_fresh_expr_mvar_core_e(
        m: &mut MetaM<'_>,
        ty: Expr,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_expr_mvar_core(m, ty, kind as u8, user_name))
    }

    /// `mkFreshExprMVarImpl type? kind userName`.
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
    pub fn mk_fresh_level_mvar(m: &mut MetaM<'_>) -> MetaResult<Level> {
        Ok(super::mk_fresh_level_mvar(m))
    }

    /// `mkFreshExprMVar type? kind userName`.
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
    pub fn mk_fresh_type_mvar(
        m: &mut MetaM<'_>,
        kind: lean_types::lean::metavar_context::MetavarKind,
        user_name: Name,
    ) -> MetaResult<Expr> {
        Ok(super::mk_fresh_type_mvar(m, kind as u8, user_name))
    }

    /// `mkFreshExprMVarWithId mvarId type? kind userName`.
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
    pub fn mk_fresh_level_mvars(m: &mut MetaM<'_>, num: Nat) -> MetaResult<List<Level>> {
        Ok(super::mk_fresh_level_mvars(
            m,
            num.to_small().unwrap_or(usize::MAX),
        ))
    }

    /// `mkFreshLevelMVarsFor info`.
    pub fn mk_fresh_level_mvars_for(
        m: &mut MetaM<'_>,
        info: &ConstantInfo,
    ) -> MetaResult<List<Level>> {
        Ok(super::mk_fresh_level_mvars_for(m, info))
    }

    /// `mkConstWithFreshMVarLevels declName`.
    pub fn mk_const_with_fresh_mvar_levels(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<Expr> {
        super::mk_const_with_fresh_mvar_levels(m, &decl_name)
    }

    /// `getTransparency`.
    pub fn get_transparency(m: &mut MetaM<'_>) -> MetaResult<u8> {
        Ok(m.transparency() as u8)
    }

    /// `shouldReduceAll`.
    pub fn should_reduce_all(m: &mut MetaM<'_>) -> MetaResult<bool> {
        Ok(m.transparency() == TransparencyMode::All)
    }

    /// `shouldReduceReducibleOnly`.
    pub fn should_reduce_reducible_only(m: &mut MetaM<'_>) -> MetaResult<bool> {
        Ok(m.transparency() == TransparencyMode::Reducible)
    }

    /// `MVarId.findDecl? mvarId`.
    pub fn mvar_id_find_decl_q(
        m: &mut MetaM<'_>,
        id: &MVarId,
    ) -> MetaResult<lean_types::Option<MetavarDecl>> {
        Ok(opt(super::mvar_id_find_decl_q(m, id)))
    }

    /// `MVarId.getDecl mvarId`.
    pub fn mvar_id_get_decl(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<MetavarDecl> {
        super::mvar_id_get_decl(m, &id)
    }

    /// `MVarId.getKind mvarId`.
    pub fn mvar_id_get_kind(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<u8> {
        super::mvar_id_get_kind(m, &id)
    }

    /// `isSyntheticMVar e`.
    pub fn is_synthetic_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
        super::is_synthetic_mvar(m, e)
    }

    /// `MVarId.setKind mvarId kind`.
    pub fn mvar_id_set_kind(
        m: &mut MetaM<'_>,
        id: MVarId,
        kind: lean_types::lean::metavar_context::MetavarKind,
    ) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| lc::metavar_context::set_m_var_kind(mctx, id, kind as u8));
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `MVarId.setType mvarId type`.
    pub fn mvar_id_set_type(m: &mut MetaM<'_>, id: MVarId, ty: Expr) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| lc::metavar_context::set_m_var_type(mctx, id, ty));
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `MVarId.isReadOnly mvarId`.
    pub fn mvar_id_is_read_only(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<bool> {
        super::mvar_id_is_read_only(m, &id)
    }

    /// `MVarId.isReadOnlyOrSyntheticOpaque mvarId`.
    pub fn mvar_id_is_read_only_or_synthetic_opaque(
        m: &mut MetaM<'_>,
        id: MVarId,
    ) -> MetaResult<bool> {
        super::mvar_id_is_read_only_or_synthetic_opaque(m, &id)
    }

    /// `LMVarId.getLevel mvarId`.
    pub fn lmvar_id_get_level(m: &mut MetaM<'_>, id: LevelMVarId) -> MetaResult<Nat> {
        super::lmvar_id_get_level(m, &id)
    }

    /// `LMVarId.isReadOnly mvarId`.
    pub fn lmvar_id_is_read_only(m: &mut MetaM<'_>, id: LevelMVarId) -> MetaResult<bool> {
        super::lmvar_id_is_read_only(m, &id)
    }

    /// `MVarId.setUserName mvarId newUserName`.
    pub fn mvar_id_set_user_name(
        m: &mut MetaM<'_>,
        id: MVarId,
        user_name: Name,
    ) -> MetaResult<lean_obj::Obj> {
        m.modify_mctx(|mctx| lc::metavar_context::set_m_var_user_name(mctx, id, user_name));
        Ok(lean_obj::Obj::boxed(0))
    }

    /// `FVarId.findDecl? fvarId`.
    pub fn fvar_id_find_decl_q(
        m: &mut MetaM<'_>,
        id: FVarId,
    ) -> MetaResult<lean_types::Option<LocalDecl>> {
        Ok(opt(super::fvar_id_find_decl_q(m, &id)))
    }

    /// `FVarId.getDecl fvarId`.
    pub fn fvar_id_get_decl(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<LocalDecl> {
        super::fvar_id_get_decl(m, &id)
    }

    /// `FVarId.getType fvarId`.
    pub fn fvar_id_get_type(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<Expr> {
        Ok(super::fvar_id_get_decl(m, &id)?.type_().clone())
    }

    /// `FVarId.getBinderInfo fvarId`.
    pub fn fvar_id_get_binder_info(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<u8> {
        Ok(super::fvar_id_get_decl(m, &id)?.binder_info() as u8)
    }

    /// `FVarId.getValue? fvarId allowNondep`.
    pub fn fvar_id_get_value_q(
        m: &mut MetaM<'_>,
        id: FVarId,
        allow_nondep: bool,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(lc::local_context::value_q(&d, allow_nondep))
    }

    /// `FVarId.getUserName fvarId`.
    pub fn fvar_id_get_user_name(m: &mut MetaM<'_>, id: FVarId) -> MetaResult<Name> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(lc::local_context::user_name(&d))
    }

    /// `FVarId.isLetVar fvarId allowNondep`.
    pub fn fvar_id_is_let_var(
        m: &mut MetaM<'_>,
        id: FVarId,
        allow_nondep: bool,
    ) -> MetaResult<bool> {
        let d = super::fvar_id_get_decl(m, &id)?;
        Ok(lc::local_context::is_let(&d, allow_nondep))
    }

    /// `getFVarLocalDecl fvar`.
    pub fn get_fvar_local_decl(m: &mut MetaM<'_>, fvar: &Expr) -> MetaResult<LocalDecl> {
        let id = fvar.fvar_id().clone();
        super::fvar_id_get_decl(m, &id)
    }

    /// `whnfR e`.
    pub fn whnf_r(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Reducible, |m| m.whnf(e))
    }

    /// `whnfD e`.
    pub fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Default, |m| m.whnf(e))
    }

    /// `whnfI e`.
    pub fn whnf_i(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        m.with_transparency(TransparencyMode::Instances, |m| m.whnf(e))
    }

    /// `whnfAtMostI e`.
    pub fn whnf_at_most_i(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_at_most_i(m, e)
    }

    /// `useEtaStruct inductName`.
    pub fn use_eta_struct(m: &mut MetaM<'_>, induct_name: &Name) -> MetaResult<bool> {
        Ok(super::use_eta_struct(m, induct_name))
    }

    /// `getLocalInstances`.
    pub fn get_local_instances(m: &mut MetaM<'_>) -> MetaResult<LArray<LocalInstance>> {
        Ok(m.local_instances().clone())
    }

    /// `getConfig`.
    pub fn get_config(m: &mut MetaM<'_>) -> MetaResult<lean_types::lean::meta::basic::Config> {
        Ok(m.config())
    }

    /// `normalizeLevel u`.
    pub fn normalize_level(m: &mut MetaM<'_>, u: Level) -> MetaResult<Level> {
        let u = lean::instantiate_level_mvars(m, u);
        Ok(lc::level::normalize(&u))
    }

    /// `isExprDefEq t s`.
    pub fn is_expr_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq(m, t, s)
    }

    /// `isExprDefEqGuarded a b`.
    pub fn is_expr_def_eq_guarded(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq_guarded(m, a, b)
    }

    /// `isLevelDefEq u v`.
    pub fn is_level_def_eq(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
        super::is_level_def_eq(m, u, v)
    }

    /// `isDefEqD t s`.
    pub fn is_def_eq_d(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        m.with_transparency(TransparencyMode::Default, |m| {
            super::is_expr_def_eq(m, t, s)
        })
    }

    /// `isDefEqI t s`.
    pub fn is_def_eq_i(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        m.with_transparency(TransparencyMode::Implicit, |m| {
            super::is_expr_def_eq(m, t, s)
        })
    }

    /// `processPostponed mayPostpone exceptionOnFailure`.
    pub fn process_postponed(
        m: &mut MetaM<'_>,
        may_postpone: bool,
        exception_on_failure: bool,
    ) -> MetaResult<bool> {
        super::process_postponed(m, may_postpone, exception_on_failure)
    }

    /// `getNumPostponed`.
    pub fn get_num_postponed(m: &mut MetaM<'_>) -> MetaResult<Nat> {
        Ok(Nat::small(super::num_postponed(m)))
    }

    /// `getResetPostponed`.
    pub fn get_reset_postponed(m: &mut MetaM<'_>) -> MetaResult<super::Postponed> {
        Ok(super::get_reset_postponed(m))
    }
}
