//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Main.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `simp`'s entries (`Simp.main`, `mainCore`, `dsimpMain`,
//! `@[export lean_simp]` `simpImpl`), which the native engine answers (spec 027 FR27), the goal
//! drivers (`simpGoal`, `simpTarget`, `simpLocalDecl`, `dsimpGoal`, `applySimpResult*`) and the
//! context's combinators (`withSimpIndexConfig`, `withNewLemmas`, `withFreshCache`, ...).

use crate::core::rt::views::*;
use crate::m;
use crate::simp::runtime::*;
use crate::simp::types::{self as st, R};
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::s_map::SMap;

crate::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
    N_OF_NAT = "OfNat.ofNat";
    N_OF_SCIENTIFIC = "OfScientific.ofScientific";
    N_CHAR_OF_NAT = "Char.ofNat";
    C_SIMP_CONGR = "Meta.Tactic.simp.congr";
    N_S = "s";
    N_X = "x";
    N_IFF = "Iff";
    N_PROPEXT = "propext";
}

/// `Simp.State` field indices.
const STATE_CACHE: usize = 0;

type Cache = SMap<Expr, SimpResult>;

/// `e.getArg! i`: the `i`-th argument of the application spine (`getArg!` defaults `n` to
/// `e.getAppNumArgs`).
/// `e.getArg! i`, read in place (an index past the arguments keeps the compiled panic).
fn get_arg(e: &Expr, i: usize) -> Expr {
    let n = e.get_app_num_args();
    if i < n {
        let mut f = e;
        for _ in 0..(n - i - 1) {
            if let ExprView::App { r#fn, .. } = f.view() {
                f = r#fn;
            }
        }
        if let ExprView::App { arg, .. } = f.view() {
            return arg.clone();
        }
    }
    crate::data::vocab::expr_odb::more_entries::get_arg_bang(e, &Nat::small(i), &Nat::small(n))
}

/// `isOfNatNatLit e`.
pub fn is_of_nat_nat_lit(e: &Expr) -> bool {
    use crate::meta::app_builder::{is_app_of, is_raw_nat_lit};
    is_app_of(e, N_OF_NAT.get()) && e.get_app_num_args() >= 3 && is_raw_nat_lit(&get_arg(e, 1))
}

/// `isOfScientificLit e`.
pub fn is_of_scientific_lit(e: &Expr) -> bool {
    use crate::meta::app_builder::{is_app_of_arity, is_raw_nat_lit};
    is_app_of_arity(e, N_OF_SCIENTIFIC.get(), 5)
        && is_raw_nat_lit(&get_arg(e, 4))
        && is_raw_nat_lit(&get_arg(e, 2))
}

/// `isCharLit e`.
pub fn is_char_lit(e: &Expr) -> bool {
    crate::data::vocab::expr::is_app_of_arity(e, N_CHAR_OF_NAT.get(), Nat::small(1))
        && crate::data::vocab::expr::is_raw_nat_lit(&crate::data::vocab::expr::app_arg_bang(e))
}

/// `withSimpIndexConfig x`: `withConfigWithKey (← readThe Simp.Context).indexConfig x`.
pub(crate) fn with_simp_index_config<T>(
    m: &mut SimpM<'_>,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    let keyed = m.simp_ctx().index_config().clone();
    with_config_with_key(m, keyed, f)
}

pub(crate) fn with_simp_meta_config<T>(
    m: &mut SimpM<'_>,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    // `withSimpMetaConfig x`: `withConfigWithKey (← readThe Simp.Context).metaConfig x`.
    let keyed = m.simp_ctx().meta_config().clone();
    with_config_with_key(m, keyed, f)
}

fn with_config_with_key<T>(
    m: &mut SimpM<'_>,
    keyed: lean_types::lean::meta::basic::ConfigWithKey,
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_keyed_config(keyed);
    let methods = m.ctx();
    let mut m2 = lean_obj::monad::ReaderLayer::new(
        methods,
        m.inner_mut().map_inner(|meta| meta.rebind(&ctx)),
    );
    f(&mut m2)
}

/// `withMetaCtx ctx x` seen from `SimpM`: `x` with the `MetaM` layer's context replaced.
pub(crate) fn with_meta_ctx<T>(
    m: &mut SimpM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    f: impl FnOnce(&mut SimpM<'_>) -> T,
) -> T {
    let methods = m.ctx();
    let mut m2 = lean_obj::monad::ReaderLayer::new(
        methods,
        m.inner_mut().map_inner(|meta| meta.rebind(ctx)),
    );
    f(&mut m2)
}

/// `withLocalDecl n bi type k` seen from `SimpM` (`withLocalDeclImp`, then `withNewFVar`).
pub(crate) fn with_local_decl<T>(
    m: &mut SimpM<'_>,
    n: Name,
    bi: BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let fvar_id = m.meta_m().mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        m.meta_m().lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi,
        0,
    );
    let fvar = Expr::fvar(fvar_id);
    let ctx1 = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_lctx(lctx);
    with_meta_ctx(m, &ctx1, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withNewFVar fvar fvarType k` seen from `SimpM`: a class-typed variable that is not an
/// implementation detail becomes a local instance for `k`.
fn with_new_fvar<T>(
    m: &mut SimpM<'_>,
    fvar: Expr,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as _;
    match m.meta_m().is_class(ty)? {
        Some(c) => {
            let decl = m.meta_m().get_fvar_local_decl(&fvar)?;
            if crate::data::vocab::local_context::is_implementation_detail(&decl) {
                return k(m, fvar);
            }
            let insts = m.meta_m().local_instances().clone().push({
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                lean_types::lean::metavar_context::LocalInstance::mk(c, fvar.clone())
            });
            let ctx2 =
                crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_local_instances(insts);
            with_meta_ctx(m, &ctx2, |m| k(m, fvar.clone()))
        }
        None => k(m, fvar),
    }
}

/// `withFreshCache x`: `x` with an empty cache, the old one put back afterwards.
pub fn with_fresh_cache<T>(m: &mut SimpM<'_>, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    use slean_rt::containers::SMapExt;
    let saved = m.with_simp_state(|s| s.cache().clone());
    m.modify_simp_state(|s| set_state_cache(s, Cache::empty().into_obj()));
    let r = f(m);
    m.modify_simp_state(|s| set_state_cache(s, saved));
    r
}

fn set_state_cache(s: State, c: lean_obj::Obj) -> State {
    let mut o = s.into_obj();
    {
        let mut sm = o.make_mut().expect("Simp.State: a constructor");
        drop(sm.take(STATE_CACHE));
        sm.set(STATE_CACHE, c);
    }
    State::from_obj(o)
}

/// `withNewLemmas xs f`.
pub fn with_new_lemmas<T>(
    m: &mut SimpM<'_>,
    xs: &[Expr],
    f: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    if m.simp_ctx().config().contextual() {
        with_fresh_cache(m, |m| {
            let mut s = m.simp_ctx().simp_theorems().clone();
            let mut updated = false;
            let ctx = m.simp_ctx().clone();
            for x in xs {
                if crate::meta::infer_type::is_proof(m.meta_m(), x)? {
                    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
                    let origin = lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                        x.fvar_id().clone(),
                    );
                    s = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                        m.meta_m(),
                        s,
                        origin,
                        x.clone(),
                        ctx.index_config().clone(),
                    )?;
                    updated = true;
                }
            }
            if updated {
                let ctx2 = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_simp_theorems(s);
                m.with_simp_ctx(&ctx2, f)
            } else {
                f(m)
            }
        })
    } else if m.methods().well_behaved_discharge() {
        f(m)
    } else {
        with_fresh_cache(m, f)
    }
}

/// `withParent e x`.
fn with_parent<T>(m: &mut SimpM<'_>, e: &Expr, f: impl FnOnce(&mut SimpM<'_>) -> R<T>) -> R<T> {
    let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx())
        .with_parent_q(lean_types::Option::from_option(Some(e.clone())));
    m.with_simp_ctx(&ctx, f)
}

/// `simpImpl e` (`@[export lean_simp]`): a call Lean's code makes (a simproc's or a tactic's
/// methods' `Simp.simp` on a subterm, from a closure the native simp runs or not), answered by the
/// native engine as `Simp.main`'s are (spec 027 FR27).
pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
    use crate::meta::whnf_shadow::simp_native;
    let p = simp_native::promote(m, &e)?;
    simp_native::apply(m, p)
}

// -------------------------------------------------------------------------------------------------
// Applying a result to a goal (Main.lean's `applySimpResult*`, Types.lean's `applySimpResultToTarget`)

crate::static_name! {
    N_EQ_MP_APPLY = "Eq.mp";
}

fn mvar_type(m: &mut MetaM<'_>, id: &MVarId) -> R<Expr> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    Ok(m.get_mvar_decl(id)?.r#type().clone())
}

/// `e.isFalse`: `False` up to annotations (`cleanupAnnotations`).
fn is_false(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_false(e.clone())
}

/// `applySimpResultToTarget mvarId target r`: the goal with its target replaced by `r.expr`,
/// through `r.proof?` or definitionally, or the goal itself when nothing changed.
pub fn apply_simp_result_to_target(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    target: &Expr,
    r: &SimpResult,
) -> R<MVarId> {
    match r.proof_q().get() {
        Some(proof) => crate::meta::meta_tactic::replace::exports::replace_target_eq(
            m,
            mvar_id,
            r.expr().clone(),
            proof.clone(),
        ),
        None => {
            if target != r.expr() {
                crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                    m,
                    mvar_id,
                    r.expr().clone(),
                )
            } else {
                Ok(mvar_id)
            }
        }
    }
}

/// `applySimpResult mvarId val type r mayCloseGoal`: `none` when the goal was closed from a
/// `False` result, else the new value and type (`Eq.mp` through the proof, or a type hint for a
/// definitional change).
pub fn apply_simp_result(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    val: Expr,
    ty: Expr,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(Expr, Expr)>> {
    if may_close_goal && is_false(r.expr()) {
        let goal_ty = mvar_type(m, mvar_id)?;
        let h = match r.proof_q().get() {
            Some(eq_proof) => {
                let c = Expr::r#const(
                    N_EQ_MP_APPLY.get().clone(),
                    lean_types::List::cons(Level::zero(), lean_types::List::nil()),
                );
                Expr::app(
                    Expr::app(
                        Expr::app(Expr::app(c, ty), r.expr().clone()),
                        eq_proof.clone(),
                    ),
                    val,
                )
            }
            None => val,
        };
        let pf = crate::meta::app_builder::mk_false_elim(m, goal_ty, h)?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        return Ok(None);
    }
    match r.proof_q().get() {
        Some(eq_proof) => {
            let u = crate::meta::infer_type::get_level(m, &ty)?;
            let c = Expr::r#const(
                N_EQ_MP_APPLY.get().clone(),
                lean_types::List::cons(u, lean_types::List::nil()),
            );
            let v = Expr::app(
                Expr::app(
                    Expr::app(Expr::app(c, ty), r.expr().clone()),
                    eq_proof.clone(),
                ),
                val,
            );
            Ok(Some((v, r.expr().clone())))
        }
        None => {
            if *r.expr() != ty {
                let v = crate::meta::app_builder::mk_expected_type_hint(m, val, r.expr().clone())?;
                Ok(Some((v, r.expr().clone())))
            } else {
                Ok(Some((val, r.expr().clone())))
            }
        }
    }
}

/// `applySimpResultToFVarId mvarId fvarId r mayCloseGoal`.
pub fn apply_simp_result_to_fvar_id(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(Expr, Expr)>> {
    use crate::meta::basic::LocalDeclExt as _;
    let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
    apply_simp_result(
        m,
        mvar_id,
        Expr::fvar(fvar_id.clone()),
        decl.type_().clone(),
        r,
        may_close_goal,
    )
}

/// `applySimpResultToLocalDeclCore mvarId fvarId r`: the hypothesis asserted with its new type
/// (the old one cleared if possible, the new one introduced) when its type changed.
pub fn apply_simp_result_to_local_decl_core(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    r: Option<(Expr, Expr)>,
) -> R<Option<(FVarId, MVarId)>> {
    use crate::meta::basic::LocalDeclExt as _;
    let Some((value, type_new)) = r else {
        return Ok(None);
    };
    let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
    if *decl.type_() != type_new {
        let user_name = crate::data::vocab::local_context::user_name(&decl);
        let mvar_id = crate::meta::meta_tactic::assert::exports::assert(
            m, mvar_id, user_name, type_new, value,
        )?;
        let mvar_id = crate::meta::meta_tactic::clear::exports::try_clear(
            m,
            mvar_id,
            decl.fvar_id().clone(),
        )?;
        let p = crate::meta::meta_tactic::intro::exports::intro1p(m, mvar_id)?;
        use lean_types::ProdApi as _;
        Ok(Some((p.fst().clone(), p.snd().clone())))
    } else {
        Ok(Some((fvar_id, mvar_id)))
    }
}

/// `applySimpResultToLocalDecl mvarId fvarId r mayCloseGoal`: a definitional result replaces
/// the hypothesis' type in place (closing the goal from `False`); a proof goes through
/// applySimpResultToFVarId and the core.
pub fn apply_simp_result_to_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    r: &SimpResult,
    may_close_goal: bool,
) -> R<Option<(FVarId, MVarId)>> {
    if r.proof_q().get().is_none() {
        let mvar_id = crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
            m,
            mvar_id,
            fvar_id.clone(),
            r.expr().clone(),
        )?;
        if may_close_goal && is_false(r.expr()) {
            let goal_ty = mvar_type(m, &mvar_id)?;
            let pf = crate::meta::app_builder::mk_false_elim(m, goal_ty, Expr::fvar(fvar_id))?;
            crate::meta::imports::mvar_id_assign(m, mvar_id, pf)?;
            Ok(None)
        } else {
            Ok(Some((fvar_id, mvar_id)))
        }
    } else {
        let res = apply_simp_result_to_fvar_id(m, &mvar_id, &fvar_id, r, may_close_goal)?;
        apply_simp_result_to_local_decl_core(m, mvar_id, fvar_id, res)
    }
}

crate::static_name! {
    N_SIMP_TACTIC = "simp";
}

/// `withCatchingRuntimeEx x`: with `catchRuntime` on, a runtime exception reports the
/// diagnostics and is rethrown as a nested `simp` failure (other exceptions after the report too).
pub fn with_catching_runtime_ex<T>(
    m: &mut SimpM<'_>,
    x: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::{ContextApi as _, StateApi as _};
    if !m.simp_ctx().config().catch_runtime() {
        return x(m);
    }
    lean_obj::except::try_catch_runtime(m, x, |m, ex| {
        let diag = m.with_simp_state(|s| s.diag().clone());
        crate::simp::diagnostics::report_diag(m.meta_m(), &diag)?;
        if lean_obj::except::LeanException::is_runtime(&ex) {
            crate::meta::tactic_util::exports::throw_nested_tactic_ex(
                m.meta_m(),
                N_SIMP_TACTIC.get().clone(),
                ex,
            )?;
            unreachable!("throwNestedTacticEx returned")
        } else {
            Err(ex)
        }
    })
}

/// `recordSimpUses s` (private): every used non-builtin declaration recorded as an extra module
/// use (not meta), in the used-theorems map's order.
pub fn record_simp_uses(
    m: &mut MetaM<'_>,
    s: &lean_types::lean::meta::tactic::simp::types::State,
) -> R<()> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginView;
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, UsedSimpsApi as _};
    let decls: Vec<Name> = slean_rt::containers::phash_map::raw::foldl(
        s.used_theorems().map(),
        Vec::new(),
        |mut acc, k, _| {
            if let OriginView::Decl { decl_name, .. } =
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::cast_ref(k).view()
            {
                acc.push(decl_name.clone());
            }
            acc
        },
    );
    for decl_name in decls {
        if !crate::simp::simproc::exports::is_builtin_simproc(m.inner_mut(), &decl_name)? {
            crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &decl_name, false)?;
        }
    }
    Ok(())
}

/// `{ stats with }` as a `Simp.State`: empty caches, no steps.
pub fn state_of_stats(
    stats: &lean_types::lean::meta::tactic::simp::types::Stats,
) -> lean_types::lean::meta::tactic::simp::types::State {
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, StatsApi as _};
    use slean_rt::containers::smap::SMapExt as _;
    lean_types::lean::meta::tactic::simp::types::State::mk(
        Cache::empty().into_obj(),
        slean_rt::containers::hash_map::raw::empty(8),
        slean_rt::containers::hash_map::raw::empty(8),
        stats.used_theorems().clone(),
        Nat::small(0),
        stats.diag().clone(),
    )
}

/// `{ s with }` as `Simp.Stats`.
fn stats_of_state(
    s: &lean_types::lean::meta::tactic::simp::types::State,
) -> lean_types::lean::meta::tactic::simp::types::Stats {
    use lean_types::lean::meta::tactic::simp::types::{StateApi as _, StatsApi as _};
    lean_types::lean::meta::tactic::simp::types::Stats::mk(
        s.used_theorems().clone(),
        s.diag().clone(),
    )
}

/// `mainCore e ctx s methods`: `simp e` (runtime exceptions caught as configured) run by
/// `SimpM.run`, then the uses recorded.
pub fn main_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::State,
)> {
    let (r, s) = st::simp_m_run_with(m, ctx, s, methods, |sm| {
        with_catching_runtime_ex(sm, |sm| {
            // The native engine answers (spec 027 FR27).
            use crate::meta::whnf_shadow::simp_native;
            let p = simp_native::promote(sm, &e)?;
            simp_native::apply(sm, p)
        })
    })?;
    record_simp_uses(m, &s)?;
    Ok((r, s))
}

/// `main e ctx stats methods`: `mainCore` from the statistics.
pub fn main(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    stats: lean_types::lean::meta::tactic::simp::types::Stats,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::Stats,
)> {
    let (r, s) = main_core(m, e, ctx, state_of_stats(&stats), methods)?;
    Ok((r, stats_of_state(&s)))
}

/// `dsimpMainCore e ctx s methods`: `dsimp e` run by `SimpM.run`, then the uses recorded.
pub fn dsimp_main_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    s: lean_types::lean::meta::tactic::simp::types::State,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(Expr, lean_types::lean::meta::tactic::simp::types::State)> {
    let (r, s) = st::simp_m_run_with(m, ctx, s, methods, |sm| {
        with_catching_runtime_ex(sm, |sm| {
            // The native engine answers (spec 027 FR27).
            use crate::meta::whnf_shadow::simp_native;
            let p = simp_native::promote_dsimp(sm, &e)?;
            simp_native::apply_dsimp(sm, p)
        })
    })?;
    record_simp_uses(m, &s)?;
    Ok((r, s))
}

/// `dsimpMain e ctx stats methods`: `dsimpMainCore` from the statistics.
pub fn dsimp_main(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    stats: lean_types::lean::meta::tactic::simp::types::Stats,
    methods: lean_types::lean::meta::tactic::simp::types::Methods,
) -> R<(Expr, lean_types::lean::meta::tactic::simp::types::Stats)> {
    let (r, s) = dsimp_main_core(m, e, ctx, state_of_stats(&stats), methods)?;
    Ok((r, stats_of_state(&s)))
}

crate::static_name! {
    N_TRUE_INTRO = "True.intro";
}

/// `e.isTrue`: the constant `True`.
/// `e.isTrue`: `True` up to annotations (`cleanupAnnotations`), as a simplified target wrapped in
/// metadata still closes the goal.
fn is_true(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_true(e.clone())
}

type Stats = lean_types::lean::meta::tactic::simp::types::Stats;

/// `Lean.Meta.simpCore e ctx simprocs discharge? s`: `Simp.mainCore` under `profileitM "simp"`,
/// with the default methods, or with `discharge?` (not well behaved) when one is given.
pub fn meta_simp_core(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    s: lean_types::lean::meta::tactic::simp::types::State,
) -> R<(
    SimpResult,
    lean_types::lean::meta::tactic::simp::types::State,
)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let r = crate::meta::imports::profileit_meta(m, "simp", &opts, Name::anonymous(), move |m| {
        let methods = match discharge_q.get() {
            None => crate::simp::rewrite::mk_default_methods_core(simprocs.clone()),
            Some(d) => crate::simp::rewrite::mk_methods(simprocs.clone(), d.clone(), false),
        };
        let (r, s) = main_core(m, e.clone(), ctx.clone(), s.clone(), methods)?;
        Ok(Some(lean_types::Prod::new(r, s)))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `Lean.Meta.simp e ctx simprocs discharge? stats`: `simpCore` from the statistics, under
/// `profileitM "simp"`.
fn meta_simp(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    stats: &Stats,
) -> R<(SimpResult, Stats)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let stats = stats.clone();
    let r = crate::meta::imports::profileit_meta(m, "simp", &opts, Name::anonymous(), move |m| {
        let (r, s) = meta_simp_core(
            m,
            e.clone(),
            ctx.clone(),
            simprocs.clone(),
            discharge_q.clone(),
            state_of_stats(&stats),
        )?;
        Ok(Some(lean_types::Prod::new(r, stats_of_state(&s))))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `Lean.Meta.dsimp e ctx simprocs stats`: `Simp.dsimpMain` with the default methods, under
/// `profileitM "dsimp"`.
fn meta_dsimp(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    stats: Stats,
) -> R<(Expr, Stats)> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let r = crate::meta::imports::profileit_meta(m, "dsimp", &opts, Name::anonymous(), move |m| {
        let methods = crate::simp::rewrite::mk_default_methods_core(simprocs.clone());
        let (r, s) = dsimp_main(m, e.clone(), ctx.clone(), stats.clone(), methods)?;
        Ok(Some(lean_types::Prod::new(r, s)))
    })?;
    let p = r.expect("profileitM: the action's result");
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `simpTargetCore mvarId ctx simprocs discharge? mayCloseGoal stats`: the instantiated target
/// simplified; a `True` result closes the goal (`of_eq_true` or `True.intro`), otherwise the
/// result is applied to the target.
pub fn simp_target_core(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: &Stats,
) -> R<(Option<MVarId>, Stats)> {
    let target = mvar_type(m, &mvar_id)?;
    let target = m.instantiate_mvars(target);
    let (r, stats) = meta_simp(m, target.clone(), ctx, simprocs, discharge_q, stats)?;
    if may_close_goal && is_true(r.expr()) {
        match r.proof_q().get() {
            Some(proof) => {
                let p = crate::meta::app_builder::mk_of_eq_true(m, proof.clone())?;
                crate::meta::imports::mvar_id_assign(m, mvar_id, p)?;
            }
            None => {
                crate::meta::imports::mvar_id_assign(
                    m,
                    mvar_id,
                    Expr::r#const(N_TRUE_INTRO.get().clone(), lean_types::List::nil()),
                )?;
            }
        }
        return Ok((None, stats));
    }
    let g = apply_simp_result_to_target(m, mvar_id, &target, &r)?;
    Ok((Some(g), stats))
}

/// `simpTarget …`: `simpTargetCore` in the goal's context, the goal checked unassigned.
pub fn simp_target(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: Stats,
) -> R<(Option<MVarId>, Stats)> {
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        simp_target_core(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            &stats,
        )
    })
}

/// `Lean.Meta.simpStep mvarId proof prop …`: `prop` simplified and the result applied to
/// `proof`.
pub fn meta_simp_step(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    proof: Expr,
    prop: Expr,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: &Stats,
) -> R<(Option<(Expr, Expr)>, Stats)> {
    let (r, stats) = meta_simp(m, prop.clone(), ctx, simprocs, discharge_q, stats)?;
    let res = apply_simp_result(m, &mvar_id, proof, prop, &r, may_close_goal)?;
    Ok((res, stats))
}

/// `simpLocalDecl mvarId fvarId …`: the hypothesis' instantiated type simplified, in the goal's
/// context, the result applied to the local declaration.
pub fn simp_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    fvar_id: FVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    may_close_goal: bool,
    stats: Stats,
) -> R<(Option<(FVarId, MVarId)>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
        let ty = m.instantiate_mvars(decl.type_().clone());
        let (r, stats) = meta_simp_step(
            m,
            mvar_id.clone(),
            Expr::fvar(fvar_id.clone()),
            ty,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            &stats,
        )?;
        let res = apply_simp_result_to_local_decl_core(m, mvar_id, fvar_id, r)?;
        Ok((res, stats))
    })
}

/// `simpGoal mvarId ctx simprocs discharge? simplifyTarget fvarIdsToSimp stats`: each listed
/// hypothesis simplified (without itself as a theorem) and asserted anew, or replaced
/// definitionally; then the target; the old hypotheses cleared. `none` once the goal is closed.
pub fn simp_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    simplify_target: bool,
    fvar_ids_to_simp: LArray<FVarId>,
    stats: Stats,
) -> R<(Option<(LArray<FVarId>, MVarId)>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::assert::HypothesisApi as _;
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let mut mvar_id_new = mvar_id.clone();
        let mut to_assert: Vec<lean_types::lean::meta::tactic::assert::Hypothesis> = Vec::new();
        let mut replaced: Vec<FVarId> = Vec::new();
        let mut stats = stats;
        for fvar_id in fvar_ids_to_simp.iter() {
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
            let ty = m.instantiate_mvars(decl.type_().clone());
            let thms = crate::simp::simp_theorems::simp_theorems_array_erase_theorem(
                ctx.simp_theorems(),
                &lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(
                    decl.fvar_id().clone(),
                ),
            );
            let ctx_h = ctx.clone().with_simp_theorems(thms);
            let (r, stats2) = meta_simp(
                m,
                ty.clone(),
                ctx_h,
                simprocs.clone(),
                discharge_q.clone(),
                &stats,
            )?;
            stats = stats2;
            match r.proof_q().get() {
                Some(_) => {
                    match apply_simp_result(
                        m,
                        &mvar_id_new,
                        Expr::fvar(fvar_id.clone()),
                        ty,
                        &r,
                        true,
                    )? {
                        None => return Ok((None, stats)),
                        Some((value, ty)) => {
                            to_assert.push(lean_types::lean::meta::tactic::assert::Hypothesis::mk(
                                crate::data::vocab::local_context::user_name(&decl),
                                ty,
                                value,
                                lean_types::lean::expr::BinderInfo::Default,
                                lean_types::lean::local_context::LocalDeclKind::Default,
                            ));
                        }
                    }
                }
                None => {
                    if is_false(r.expr()) {
                        let goal_ty = mvar_type(m, &mvar_id_new)?;
                        let pf = crate::meta::app_builder::mk_false_elim(
                            m,
                            goal_ty,
                            Expr::fvar(fvar_id.clone()),
                        )?;
                        crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                        return Ok((None, stats));
                    }
                    mvar_id_new =
                        crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
                            m,
                            mvar_id_new,
                            fvar_id.clone(),
                            r.expr().clone(),
                        )?;
                    replaced.push(fvar_id.clone());
                }
            }
        }
        if simplify_target {
            match simp_target(
                m,
                mvar_id_new.clone(),
                ctx.clone(),
                simprocs.clone(),
                discharge_q.clone(),
                true,
                stats.clone(),
            )? {
                (None, stats2) => return Ok((None, stats2)),
                (Some(g), stats2) => {
                    mvar_id_new = g;
                    stats = stats2;
                }
            }
        }
        let p = crate::meta::meta_tactic::assert::exports::assert_hypotheses(
            m,
            mvar_id_new,
            LArray::from_vec(to_assert),
        )?;
        let (fvar_ids_new, g) = (p.fst().clone(), p.snd().clone());
        let to_clear: LArray<FVarId> = fvar_ids_to_simp
            .iter()
            .filter(|f| !replaced.contains(f))
            .cloned()
            .collect();
        let mvar_id_new =
            crate::meta::meta_tactic::clear::exports::try_clear_many(m, g, &to_clear)?;
        if ctx.config().fail_if_unchanged() && mvar_id == mvar_id_new {
            return crate::meta::imports::throw_error_meta(m, m!("`simp` made no progress"));
        }
        Ok((Some((fvar_ids_new, mvar_id_new)), stats))
    })
}

/// `simpTargetStar mvarId ctx simprocs discharge? stats`: the target simplified with every
/// propositional hypothesis as a theorem; closed, unchanged (the incoming statistics) or modified.
pub fn simp_target_star(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    discharge_q: lean_types::Option<lean_obj::Obj>,
    stats: Stats,
) -> R<(lean_types::lean::meta::tactic::util::TacticResultCNM, Stats)> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    use lean_types::lean::meta::tactic::util::TacticResultCNMApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        let mut ctx = ctx;
        for h in crate::meta::tactic_util::exports::get_prop_hyps(m)?.iter() {
            let _decl = crate::meta::imports::fvar_id_get_decl(m, h.clone())?;
            let proof = Expr::fvar(h.clone());
            let thms = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                m,
                ctx.simp_theorems().clone(),
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::fvar(h.clone()),
                proof,
                ctx.index_config().clone(),
            )?;
            ctx = ctx.with_simp_theorems(thms);
        }
        match simp_target(
            m,
            mvar_id.clone(),
            ctx,
            simprocs,
            discharge_q,
            true,
            stats.clone(),
        )? {
            (None, stats) => Ok((
                lean_types::lean::meta::tactic::util::TacticResultCNM::closed(),
                stats,
            )),
            (Some(g), stats2) => {
                let t1 = mvar_type(m, &mvar_id)?;
                let t2 = mvar_type(m, &g)?;
                if t1 == t2 {
                    Ok((
                        lean_types::lean::meta::tactic::util::TacticResultCNM::no_change(),
                        stats,
                    ))
                } else {
                    Ok((
                        lean_types::lean::meta::tactic::util::TacticResultCNM::modified(g),
                        stats2,
                    ))
                }
            }
        }
    })
}

/// `dsimpGoal mvarId ctx simprocs simplifyTarget fvarIdsToSimp stats`: each listed hypothesis'
/// type `dsimp`ed (a `False` closes the goal), then the target (`True` or a reducibly-defeq
/// equation closes it). `none` once the goal is closed.
pub fn dsimp_goal(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    ctx: Context,
    simprocs: crate::simp::simproc::SimprocsArray,
    simplify_target: bool,
    fvar_ids_to_simp: LArray<FVarId>,
    stats: Stats,
) -> R<(Option<MVarId>, Stats)> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            N_SIMP_TACTIC.get().clone(),
        )?;
        let mut mvar_id_new = mvar_id.clone();
        let mut stats = stats;
        for fvar_id in fvar_ids_to_simp.iter() {
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
            let ty = m.instantiate_mvars(decl.type_().clone());
            let empty_stats =
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone();
            let (type_new, stats2) =
                meta_dsimp(m, ty.clone(), ctx.clone(), simprocs.clone(), empty_stats)?;
            stats = stats2;
            if is_false(&type_new) {
                let goal_ty = mvar_type(m, &mvar_id_new)?;
                let pf = crate::meta::app_builder::mk_false_elim(
                    m,
                    goal_ty,
                    Expr::fvar(fvar_id.clone()),
                )?;
                crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                return Ok((None, stats));
            }
            if type_new != ty {
                mvar_id_new =
                    crate::meta::meta_tactic::replace::exports::replace_local_decl_def_eq(
                        m,
                        mvar_id_new,
                        fvar_id.clone(),
                        type_new,
                    )?;
            }
        }
        if simplify_target {
            let target = mvar_type(m, &mvar_id_new)?;
            let (target_new, stats2) = meta_dsimp(
                m,
                target.clone(),
                ctx.clone(),
                simprocs.clone(),
                stats.clone(),
            )?;
            stats = stats2;
            if is_true(&target_new) {
                crate::meta::imports::mvar_id_assign(
                    m,
                    mvar_id_new,
                    Expr::r#const(N_TRUE_INTRO.get().clone(), lean_types::List::nil()),
                )?;
                return Ok((None, stats));
            }
            if let Some((_, lhs, rhs)) = crate::data::util::recognizers::eq_q(
                &crate::data::vocab::expr::consume_mdata(&target_new),
            )
            .get()
            .map(|t| {
                (
                    t.fst().clone(),
                    t.snd().fst().clone(),
                    t.snd().snd().clone(),
                )
            }) {
                if m.with_reducible(|m| m.is_def_eq(lhs.clone(), rhs.clone()))? {
                    let pf = crate::meta::app_builder::mk_eq_refl(m, lhs)?;
                    crate::meta::imports::mvar_id_assign(m, mvar_id_new, pf)?;
                    return Ok((None, stats));
                }
            }
            if target != target_new {
                mvar_id_new = crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                    m,
                    mvar_id_new,
                    target_new,
                )?;
            }
        }
        if ctx.config().fail_if_unchanged() && mvar_id == mvar_id_new {
            return crate::meta::imports::throw_error_meta(m, m!("`dsimp` made no progress"));
        }
        Ok((Some(mvar_id_new), stats))
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// Runs the Lean action `x : SimpM α`.
    fn run_simp_action(m: &mut SimpM<'_>, x: &lean_obj::Obj) -> R<lean_obj::Obj> {
        lean_obj::closure::Closure::cast_ref(x)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    /// `withSimpIndexConfig x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpIndexConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_simp_index_config_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_simp_index_config(m, |m| run_simp_action(m, &x))
    }
    /// `withSimpMetaConfig x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpMetaConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_simp_meta_config_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_simp_meta_config(m, |m| run_simp_action(m, &x))
    }
    /// `withFreshCache x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withFreshCache", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_fresh_cache_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_fresh_cache(m, |m| run_simp_action(m, &x))
    }
    /// `withParent parent f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withParent", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_parent_e(m: &mut SimpM<'_>, parent: Expr, f: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_parent(m, &parent, |m| run_simp_action(m, &f))
    }
    /// `withIncDischargeDepth x`: `dischargeDepth + 1` (UInt32, wrapping).
    #[lean_obj::lean_export("Lean.Meta.Simp.withIncDischargeDepth", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_inc_discharge_depth_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx());
        let d = ctx.discharge_depth().wrapping_add(1);
        let ctx = ctx.with_discharge_depth(d);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withSimpTheorems s x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withSimpTheorems", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_simp_theorems_e(
        m: &mut SimpM<'_>,
        s: lean_obj::LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_simp_theorems(s);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withInDSimp x`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withInDSimp", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_in_dsimp_e(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx()).with_in_d_simp(true);
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withUserConfig f x`: the context's user options mapped by the Lean function `f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.withUserConfig", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_user_config_e(
        m: &mut SimpM<'_>,
        f: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let ctx = crate::core::rt::core_m::copy_of(m.simp_ctx());
        let opts = lean_obj::closure::Closure::from_obj(f)
            .apply1(lean_obj::Value::into_obj(ctx.user_config().clone()));
        let ctx = ctx.with_user_config(
            <lean_types::lean::data::options::Options as lean_obj::Value>::from_obj(opts),
        );
        m.with_simp_ctx(&ctx, |m| run_simp_action(m, &x))
    }
    /// `withDischarger discharge? wellBehavedDischarge x`: in a fresh cache, the methods with
    /// the Lean discharger and its flag.
    #[lean_obj::lean_export("Lean.Meta.Simp.withDischarger", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_discharger_e(
        m: &mut SimpM<'_>,
        discharge_q: lean_obj::Obj,
        well_behaved_discharge: bool,
        x: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
        super::with_fresh_cache(m, |m| {
            let methods = m
                .methods()
                .clone()
                .with_discharge_q(discharge_q)
                .with_well_behaved_discharge(well_behaved_discharge);
            m.with_methods(&methods, |m| run_simp_action(m, &x))
        })
    }
    /// `getMethods`: the methods of the reader (`MethodsRef.toMethods`).
    #[lean_obj::lean_export("Lean.Meta.Simp.getMethods", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_methods_e(
        m: &mut SimpM<'_>,
    ) -> R<lean_types::lean::meta::tactic::simp::types::Methods> {
        Ok(m.methods().clone())
    }
    /// `modifyDiag f`: with diagnostics enabled, the state's diagnostics mapped by the Lean
    /// function `f`.
    #[lean_obj::lean_export("Lean.Meta.Simp.modifyDiag", monad = MetaSimpM, boxed, red_arg(x0, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn modify_diag_e(m: &mut SimpM<'_>, f: lean_obj::Obj) -> R<()> {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        if crate::simp::types::diag_enabled(m) {
            m.modify_simp_state(|s| {
                let d = s.diag().clone();
                let d =
                    lean_obj::closure::Closure::from_obj(f).apply1(lean_obj::Value::into_obj(d));
                s.with_diag(lean_obj::Value::from_obj(d))
            });
        }
        Ok(())
    }
    /// `getUserConfigOption opt` (with its `KVMap.Value` instance): the option's value in the
    /// context's user options, else in the options (`getOptions`, checked: it panics inside a
    /// computation recording its dependencies) with its default.
    #[lean_obj::lean_export("Lean.Meta.Simp.getUserConfigOption", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x4 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn get_user_config_option_e(
        m: &mut SimpM<'_>,
        inst: lean_types::lean::data::kv_map::Value<lean_obj::Obj>,
        opt: &lean_types::lean::data::options::Option<lean_obj::Obj>,
    ) -> R<lean_obj::Obj> {
        use lean_types::lean::data::options::OptionApi as _;
        let uc = m.simp_ctx().user_config().clone();
        if let Some(v) = crate::data::data::options::options_get_q(inst.clone(), &uc, opt.name())
            .get()
            .cloned()
        {
            return Ok(v);
        }
        let opts = crate::env::core_m_ops::checked_options(m.meta_m().inner().ctx());
        Ok(crate::data::data::options::option_get(inst, &opts, &opt))
    }
    /// `getUserConfig`: the context's user options.
    #[lean_obj::lean_export("Lean.Meta.Simp.getUserConfig", monad = MetaSimpM, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_user_config_e(m: &mut SimpM<'_>) -> R<lean_types::lean::data::options::Options> {
        Ok(m.simp_ctx().user_config().clone())
    }

    #[lean_obj::lean_export("Lean.Meta.simpCore", boxed)]
    pub fn meta_simp_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        discharge_q: lean_types::Option<lean_obj::Obj>,
        s: lean_types::lean::meta::tactic::simp::types::State,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::meta_simp_core(m, e, ctx, simprocs, discharge_q, s)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.simp", boxed)]
    pub fn meta_simp(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        discharge_q: lean_types::Option<lean_obj::Obj>,
        stats: &lean_types::lean::meta::tactic::simp::types::Stats,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::meta_simp(m, e, ctx, simprocs, discharge_q, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.dsimp", boxed)]
    pub fn meta_dsimp(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        simprocs: crate::simp::simproc::SimprocsArray,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::meta_dsimp(m, e, ctx, simprocs, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }

    type SimprocsArray = crate::simp::simproc::SimprocsArray;
    type StatsT = lean_types::lean::meta::tactic::simp::types::Stats;
    type Discharge = lean_types::Option<lean_obj::Obj>;
    fn opt<T: lean_obj::Value>(o: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(o)
    }
    #[lean_obj::lean_export("Lean.Meta.simpTargetCore", boxed)]
    pub fn simp_target_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: &StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::simp_target_core(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }
    #[lean_obj::lean_export("Lean.Meta.simpTarget", boxed)]
    pub fn simp_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::simp_target(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }
    #[lean_obj::lean_export("Lean.Meta.simpStep", boxed)]
    pub fn meta_simp_step(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        proof: Expr,
        prop: Expr,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: &StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<Expr, Expr>>, StatsT>> {
        let (r, s) = super::meta_simp_step(
            m,
            mvar_id,
            proof,
            prop,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpLocalDecl", boxed)]
    pub fn simp_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        may_close_goal: bool,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<FVarId, MVarId>>, StatsT>> {
        let (r, s) = super::simp_local_decl(
            m,
            mvar_id,
            fvar_id,
            ctx,
            simprocs,
            discharge_q,
            may_close_goal,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpGoal", boxed)]
    pub fn simp_goal(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        simplify_target: bool,
        fvar_ids_to_simp: LArray<FVarId>,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<lean_types::Prod<LArray<FVarId>, MVarId>>, StatsT>>
    {
        let (r, s) = super::simp_goal(
            m,
            mvar_id,
            ctx,
            simprocs,
            discharge_q,
            simplify_target,
            fvar_ids_to_simp,
            stats,
        )?;
        Ok(lean_types::Prod::new(
            opt(r.map(|(a, b)| lean_types::Prod::new(a, b))),
            s,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.simpTargetStar", boxed)]
    pub fn simp_target_star(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        discharge_q: Discharge,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::lean::meta::tactic::util::TacticResultCNM, StatsT>> {
        let (r, s) = super::simp_target_star(m, mvar_id, ctx, simprocs, discharge_q, stats)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.dsimpGoal", boxed)]
    pub fn dsimp_goal(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        ctx: Context,
        simprocs: SimprocsArray,
        simplify_target: bool,
        fvar_ids_to_simp: LArray<FVarId>,
        stats: StatsT,
    ) -> R<lean_types::Prod<lean_types::Option<MVarId>, StatsT>> {
        let (g, s) = super::dsimp_goal(
            m,
            mvar_id,
            ctx,
            simprocs,
            simplify_target,
            fvar_ids_to_simp,
            stats,
        )?;
        Ok(lean_types::Prod::new(opt(g), s))
    }

    #[lean_obj::lean_export("Lean.Meta.Simp.withCatchingRuntimeEx", erased = [0], monad = MetaSimpM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_catching_runtime_ex(m: &mut SimpM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
        super::with_catching_runtime_ex(m, |m| {
            lean_obj::closure::Closure::cast_ref(&x)
                .call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.recordSimpUses",
        boxed
    )]
    pub fn record_simp_uses(
        m: &mut MetaM<'_>,
        s: &lean_types::lean::meta::tactic::simp::types::State,
    ) -> R<()> {
        super::record_simp_uses(m, s)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mainCore", boxed)]
    pub fn main_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        s: lean_types::lean::meta::tactic::simp::types::State,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::main_core(m, e, ctx, s, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.main", boxed)]
    pub fn main(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<SimpResult, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::main(m, e, ctx, stats, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimpMainCore", boxed)]
    pub fn dsimp_main_core(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        s: lean_types::lean::meta::tactic::simp::types::State,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::State>> {
        let (r, s) = super::dsimp_main_core(m, e, ctx, s, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimpMain", boxed)]
    pub fn dsimp_main(
        m: &mut MetaM<'_>,
        e: Expr,
        ctx: Context,
        stats: lean_types::lean::meta::tactic::simp::types::Stats,
        methods: lean_types::lean::meta::tactic::simp::types::Methods,
    ) -> R<lean_types::Prod<Expr, lean_types::lean::meta::tactic::simp::types::Stats>> {
        let (r, s) = super::dsimp_main(m, e, ctx, stats, methods)?;
        Ok(lean_types::Prod::new(r, s))
    }

    fn opt_pair(o: Option<(Expr, Expr)>) -> lean_types::Option<lean_types::Prod<Expr, Expr>> {
        lean_types::Option::from_option(o.map(|(a, b)| lean_types::Prod::new(a, b)))
    }
    fn opt_pair_fm(
        o: Option<(FVarId, MVarId)>,
    ) -> lean_types::Option<lean_types::Prod<FVarId, MVarId>> {
        lean_types::Option::from_option(o.map(|(a, b)| lean_types::Prod::new(a, b)))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToTarget", boxed)]
    pub fn apply_simp_result_to_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        target: &Expr,
        r: SimpResult,
    ) -> R<MVarId> {
        super::apply_simp_result_to_target(m, mvar_id, target, &r)
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResult", boxed)]
    pub fn apply_simp_result(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        val: Expr,
        ty: Expr,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        Ok(opt_pair(super::apply_simp_result(
            m,
            &mvar_id,
            val,
            ty,
            &r,
            may_close_goal,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToFVarId", boxed)]
    pub fn apply_simp_result_to_fvar_id(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        Ok(opt_pair(super::apply_simp_result_to_fvar_id(
            m,
            &mvar_id,
            &fvar_id,
            &r,
            may_close_goal,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToLocalDeclCore", boxed)]
    pub fn apply_simp_result_to_local_decl_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: lean_types::Option<lean_types::Prod<Expr, Expr>>,
    ) -> R<lean_types::Option<lean_types::Prod<FVarId, MVarId>>> {
        use lean_types::ProdApi as _;
        let r = r.get().map(|p| (p.fst().clone(), p.snd().clone()));
        Ok(opt_pair_fm(super::apply_simp_result_to_local_decl_core(
            m, mvar_id, fvar_id, r,
        )?))
    }
    #[lean_obj::lean_export("Lean.Meta.applySimpResultToLocalDecl", boxed)]
    pub fn apply_simp_result_to_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        r: SimpResult,
        may_close_goal: bool,
    ) -> R<lean_types::Option<lean_types::Prod<FVarId, MVarId>>> {
        Ok(opt_pair_fm(super::apply_simp_result_to_local_decl(
            m,
            mvar_id,
            fvar_id,
            &r,
            may_close_goal,
        )?))
    }

    // The helpers' own entries (the module's sweep).

    /// `withNewLemmas xs f` (`f` a `SimpM α`).
    #[lean_obj::lean_export("Lean.Meta.Simp.withNewLemmas", erased = [0], monad = MetaSimpM, boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_lemmas_obj(
        m: &mut SimpM<'_>,
        xs: &lean_obj::LArray<Expr>,
        f: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        let c = lean_obj::closure::Closure::from_obj(f);
        super::with_new_lemmas(m, &xs, |m| {
            c.call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    use super::*;
    type Res = R<SimpResult>;

    #[lean_obj::lean_export("Lean.Meta.Simp.simpImpl", symbol = "lean_simp", monad = MetaSimpM, owned_slots = [0, 1, 2, 3, 4, 5, 6], boxed)]
    pub fn simp_impl(m: &mut SimpM<'_>, e: Expr) -> Res {
        super::simp_impl(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isOfNatNatLit", boxed)]
    pub fn is_of_nat_nat_lit(e: &Expr) -> bool {
        super::is_of_nat_nat_lit(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isOfScientificLit", boxed)]
    pub fn is_of_scientific_lit(e: &Expr) -> bool {
        super::is_of_scientific_lit(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isCharLit", boxed)]
    pub fn is_char_lit(e: &Expr) -> bool {
        super::is_char_lit(e)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_simp_dsimp_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_dsimp___boxed" / 9;
        pap fn p_l_lean_meta_simp_instmonadsimpsimpm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_instMonadSimpSimpM___lam__0___boxed" / 9;
        pap fn p_l_lean_meta_simp_withnewlemmas_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_withNewLemmas___boxed" / 11;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.instMonadSimpSimpM", module = "Lean.Meta.Tactic.Simp.Main")] pub c_l_lean_meta_simp_instmonadsimpsimpm "Lean.Meta.Simp.instMonadSimpSimpM" = {
        let v1069_x_1 = obj(p_l_lean_meta_simp_instmonadsimpsimpm_lam_0_boxed_0());
        let v1069_x_2 = obj(p_l_lean_meta_simp_dsimp_boxed_0());
        let v1069_x_3 = obj(p_l_lean_meta_simp_withnewlemmas_boxed_0());
        ctor(0, [v1069_x_3.clone(), v1069_x_2.clone(), v1069_x_1.clone()], 0).finish()
    } }
}
