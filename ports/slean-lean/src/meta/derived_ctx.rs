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
//! from it before, with the same fields. The memos are [`slean_rt::containers::id_memo`]'s, one per
//! site keyed by the starting context, released when a task manager worker goes idle and at the end of
//! the thread's Lean code (spec 010 FR24), and forgotten if regions were unmapped (spec 003 FR17).
//! Heartbeats charge allocations (spec 001 FR5): a hit charges the heartbeats the derivation
//! counted when it ran, as the copy it skips would (tests/lean/simp/heartbeat_simp.lean).

use crate::meta::basic::MetaOps;
use lean_obj::Obj;
use lean_types::lean::core_m::Context as CoreContext;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::monad::MetaM;
use slean_rt::containers::id_memo::{IdMemo, id_memoized};
use std::cell::RefCell;

/// A memo of one derivation site's results, with the heartbeats each derivation counted: keyed by
/// the starting context's identity under a constant map, so that its 256 slots hold that many
/// starting contexts. Keyed the other way (the context as the map), a memo held only the two most
/// recent starting contexts, and 40% of `withIncRecDepth`'s derivations missed on Aesop and
/// MathlibTactics.
type SiteMemo<C> = RefCell<IdMemo<(C, u64)>>;

macro_rules! site_memos {
    ($($name:ident),* $(,)?) => {
        thread_local! {
            $(static $name: SiteMemo<MetaContext> = const { RefCell::new(IdMemo::new()) };)*
        }
    };
}

site_memos!(
    DERIVED_1, DERIVED_2, DERIVED_3, DERIVED_4, DERIVED_T0, DERIVED_T1, DERIVED_T2, DERIVED_T3,
    DERIVED_T4, DERIVED_T5,
);

thread_local! {
    /// Any other key's derived Meta context, keyed by the starting context as the map.
    static DERIVED: SiteMemo<MetaContext> = const { RefCell::new(IdMemo::new()) };
    /// `withIncRecDepth`'s derived Core context (the only Core site).
    static DERIVED_CORE: SiteMemo<CoreContext> = const { RefCell::new(IdMemo::new()) };
}

/// The memo of the Meta derivation `key` (see [`Site`] and [`transparency_key`]).
fn site_memo(key: usize) -> Option<&'static std::thread::LocalKey<SiteMemo<MetaContext>>> {
    Some(match key {
        1 => &DERIVED_1,
        2 => &DERIVED_2,
        3 => &DERIVED_3,
        4 => &DERIVED_4,
        16 => &DERIVED_T0,
        17 => &DERIVED_T1,
        18 => &DERIVED_T2,
        19 => &DERIVED_T3,
        20 => &DERIVED_T4,
        21 => &DERIVED_T5,
        _ => return None,
    })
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
    let derive = || {
        ran = true;
        counted(|| derive(ctx))
    };
    let (derived, cost) = match site_memo(key) {
        Some(memo) => id_memoized(memo, &Obj::boxed(key), ctx.obj(), derive),
        None => id_memoized(&DERIVED, ctx.obj(), &Obj::boxed(key), derive),
    };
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
    let (derived, cost) = id_memoized(&DERIVED_CORE, &Obj::boxed(site as usize), ctx.obj(), || {
        ran = true;
        counted(|| derive(ctx))
    });
    if !ran {
        slean_leanobj::abi::add_heartbeats(cost);
    }
    derived
}
