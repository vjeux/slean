//! Derived Meta contexts, memoized by the identity of the context they derive from.
//!
//! `withConfig`-style combinators (`whnfCoreAtDefEq`'s projection mode, `withInferTypeConfig`,
//! `isDefEq`'s β/ι/ζ/projection configuration, `tryUnificationHints`' configuration,
//! `withTransparency`, `withIncRecDepth`) copy the Meta or Core context on every call to change
//! one field. Lean compiles the same `withReader` to an allocation per call. Simp's rewriting runs
//! these combinators millions of times under a handful of contexts: on core/simp, Meta.Context
//! copies were half of the constructor copies, which were 7–9% of its instructions, and their
//! frees were in `lean_dec_ref_cold` besides.
//!
//! Each site's derivation is a pure function of the context it starts from. The context is an
//! immutable object, and the memo holds a reference to it, so it is neither freed nor updated in
//! place while its entry lives: a context met again by identity gets back the context derived
//! from it before, with the same fields. The memo is [`lean_containers::id_memo`]'s, keyed by the
//! starting context and the site, released when a task manager worker goes idle and at the end of
//! the thread's Lean code (spec 010 FR24), and forgotten if regions were unmapped (spec 003 FR17).
//! Heartbeats charge allocations (spec 001 FR5): a hit charges the heartbeats the derivation
//! counted when it ran, as the copy it skips would (tests/lean/simp/heartbeat_simp.lean).

use crate::basic::MetaOps;
use lean_containers::id_memo::{IdMemo, id_memoized};
use lean_obj::Obj;
use lean_types::lean::core_m::Context as CoreContext;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::monad::MetaM;
use std::cell::RefCell;

thread_local! {
    /// The derived context, with the heartbeats its derivation counted.
    static DERIVED: RefCell<IdMemo<(MetaContext, u64)>> = const { RefCell::new(IdMemo::new()) };
    static DERIVED_CORE: RefCell<IdMemo<(CoreContext, u64)>> =
        const { RefCell::new(IdMemo::new()) };
}

/// `derive()` with the heartbeats it counted.
fn counted<T>(derive: impl FnOnce() -> T) -> (T, u64) {
    let h0 = slean_leanobj::abi::heartbeats();
    let v = derive();
    (v, slean_leanobj::abi::heartbeats().saturating_sub(h0))
}

/// The derivations memoized, one key each.
#[derive(Clone, Copy)]
pub(crate) enum Site {
    /// `whnfCoreAtDefEq`'s `proj := .yesWithDeltaI`.
    WhnfCoreAtDefEq = 1,
    /// `isDefEq`'s `withBetaIotaZetaProj` configuration (expr_def_eq.rs).
    BetaIotaZetaProj = 2,
    /// `withInferTypeConfig`: at least default transparency, then its configuration.
    InferTypeConfig = 3,
    /// `tryUnificationHints`' `withConfig (fun _ => config)`.
    UnificationHints = 4,
    /// `withIncRecDepth`'s Core context (`currRecDepth + 1`), in its own memo.
    IncRecDepth = 5,
}

/// The key of `withTransparency mode`'s derivation, one per mode (after [`Site`]'s keys).
pub(crate) fn transparency_key(mode: lean_types::init::meta_types::TransparencyMode) -> usize {
    16 + mode as usize
}

/// Runs `k` under `derive(ctx)`, for the current context `ctx`: `derive` must be a pure function
/// of `ctx`, the same for every call at `site`.
pub(crate) fn with_derived_ctx<R>(
    m: &mut MetaM<'_>,
    site: Site,
    derive: impl FnOnce(&MetaContext) -> MetaContext,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    with_derived_ctx_key(m, site as usize, derive, k)
}

/// [`with_derived_ctx`] under a raw key (see [`transparency_key`]).
pub(crate) fn with_derived_ctx_key<R>(
    m: &mut MetaM<'_>,
    key: usize,
    derive: impl FnOnce(&MetaContext) -> MetaContext,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    let ctx = m.context();
    let mut ran = false;
    let (derived, cost) = id_memoized(&DERIVED, ctx.obj(), &Obj::boxed(key), || {
        ran = true;
        counted(|| derive(ctx))
    });
    if !ran {
        slean_leanobj::abi::add_heartbeats(cost);
    }
    m.with_meta_ctx(&derived, k)
}

/// The Core context `derive(ctx)`, memoized by the identity of `ctx` and `site`: `derive` must be
/// a pure function of `ctx`, the same for every call at `site`.
pub(crate) fn derived_core_ctx(
    ctx: &CoreContext,
    site: Site,
    derive: impl FnOnce(&CoreContext) -> CoreContext,
) -> CoreContext {
    let mut ran = false;
    let (derived, cost) = id_memoized(&DERIVED_CORE, ctx.obj(), &Obj::boxed(site as usize), || {
        ran = true;
        counted(|| derive(ctx))
    });
    if !ran {
        slean_leanobj::abi::add_heartbeats(cost);
    }
    derived
}
