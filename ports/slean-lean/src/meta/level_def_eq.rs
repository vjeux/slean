//! Native-arena bridge for `Lean.Meta.isLevelDefEqAuxImpl` (`@[export lean_is_level_def_eq]`),
//! delegating universe level unification to `slean_meta_arena::level::run_level_def_eq` (superseding
//! the old Obj port of Lean v4.36.0's `src/Lean/Meta/LevelDefEq.lean`; Copyright Microsoft
//! Corporation, Apache 2.0).

use crate::core::rt::views::*;
use crate::data::vocab::level;
use crate::data::vocab::metavar_context::{find_level_depth_q, get_level_depth};
use crate::m;
use crate::meta::arena::{throw_meta, traced};
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::level::LevelMVarId;
use slean_meta_arena::level::{LevelOnlyCtx, is_level_def_eq};
use slean_meta_arena::{Checker, FxHashMap, LMVarDecl, MCtx, NameGen, Stop, Throw};
use slean_term::{
    Frozen, LevelId, LevelView as TLevelView, Local, Natural, Store, Terms as _, TermsMut as _,
};

/// The level questions' empty store and environment: the process's, made once (one per thread
/// leaked a store each time a thread asked a level question).
static EMPTY_STORE: crate::sync::LazyLock<(Frozen, slean_kernel::Env)> =
    crate::sync::LazyLock::new(|| (Store::new().freeze(), slean_kernel::Env::new()));

thread_local! {
    /// The overlay the last level question's checker left, with the ids it interned there (its
    /// names and well-known terms): the next question's checker starts from them instead of
    /// interning them again.
    static LEVEL_OVERLAY: std::cell::RefCell<Option<Box<slean_meta_arena::Overlay>>> =
        const { std::cell::RefCell::new(None) };
}

/// Fewer universe levels than this a kept overlay may hold: past it the next question starts afresh.
const LEVEL_OVERLAY_ROOM: usize = 1 << 16;

use slean_kernel_lean::names::{name_id, name_obj};

struct LevelBridge {
    ldecls: Vec<LMVarDecl>,
    lassigned: Vec<(LevelId, LevelId)>,
    seen: FxHashMap<LevelId, LevelMVarId>,
}

impl LevelBridge {
    fn dec_level(
        &mut self,
        st: &mut Local<'_>,
        mctx: &lean_types::lean::metavar_context::MetavarContext,
        u: &Level,
    ) -> Option<LevelId> {
        use slean_rt::containers::PersistentHashMapExt as _;
        Some(match u.view() {
            LevelView::Zero => LevelId::ZERO,
            LevelView::Succ { a0 } => {
                let a = self.dec_level(st, mctx, a0)?;
                st.mk_succ(a)
            }
            LevelView::Max { a0, a1 } => {
                let a = self.dec_level(st, mctx, a0)?;
                let b = self.dec_level(st, mctx, a1)?;
                st.mk_max(a, b)
            }
            LevelView::Imax { a0, a1 } => {
                let a = self.dec_level(st, mctx, a0)?;
                let b = self.dec_level(st, mctx, a1)?;
                st.mk_imax(a, b)
            }
            LevelView::Param { a0 } => {
                let n = name_id(st, a0, &mut ()).ok()?;
                st.intern_level(TLevelView::Param(n))
            }
            LevelView::Mvar { a0 } => {
                let n = name_id(st, a0.name(), &mut ()).ok()?;
                let lid = st.intern_level(TLevelView::MVar(n));
                if !self.seen.contains_key(&lid) {
                    self.seen.insert(lid, a0.clone());
                    let depth = find_level_depth_q(mctx, a0);
                    self.ldecls.push(LMVarDecl {
                        level: lid,
                        depth: depth.get().map(Natural::from),
                    });
                    if let Some(val) = mctx.l_assignment().find(a0) {
                        let v_id = self.dec_level(st, mctx, val)?;
                        self.lassigned.push((lid, v_id));
                    }
                }
                lid
            }
        })
    }

    fn enc_level(&self, st: &Local<'_>, l: LevelId) -> Level {
        match st.level_view(l) {
            TLevelView::Zero => Level::zero(),
            TLevelView::Succ(a) => Level::succ(self.enc_level(st, a)),
            TLevelView::Max(a, b) => Level::max(self.enc_level(st, a), self.enc_level(st, b)),
            TLevelView::IMax(a, b) => Level::imax(self.enc_level(st, a), self.enc_level(st, b)),
            TLevelView::Param(n) => Level::param(name_obj(st, n, &mut ())),
            TLevelView::MVar(n) => {
                if let Some(orig) = self.seen.get(&l) {
                    Level::mvar(orig.clone())
                } else {
                    Level::mvar(LevelMVarId::mk(name_obj(st, n, &mut ())))
                }
            }
        }
    }
}

/// `isLevelDefEqAuxImpl lhs rhs` (`@[export lean_is_level_def_eq]`).
pub fn is_level_def_eq_aux_impl(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<bool> {
    let traced = traced::asked(m);
    if !traced.any() && level::get_level_offset(&lhs) == level::get_level_offset(&rhs) {
        return Ok(level::get_offset(&lhs) == level::get_offset(&rhs));
    }
    let (store, env) = (&EMPTY_STORE.0, &EMPTY_STORE.1);
    let univ_approx = m.context().univ_approx();
    let is_def_eq_stuck_ex = m.config_ref().is_def_eq_stuck_ex();
    let ctx = Box::new(LevelOnlyCtx::new(univ_approx, is_def_eq_stuck_ex));
    let mut overlay = LEVEL_OVERLAY.take().unwrap_or_default();
    let (res, small) = Checker::on_overlay(store, &mut overlay, env, ctx, |chk| {
        let res = is_level_def_eq_on(m, chk, &lhs, &rhs, traced);
        (res, chk.st.num_local_levels() < LEVEL_OVERLAY_ROOM)
    });
    if small {
        LEVEL_OVERLAY.set(Some(overlay));
    }
    res
}

/// [`is_level_def_eq_aux_impl`] on `chk`, with what it assigns, postpones and declares written to Meta's state.
fn is_level_def_eq_on(
    m: &mut MetaM<'_>,
    chk: &mut Checker<'_, LevelOnlyCtx>,
    lhs: &Level,
    rhs: &Level,
    traced: slean_meta_arena::trace::Asked,
) -> MetaResult<bool> {
    let mctx_obj = m.mctx();
    let mut bridge = LevelBridge {
        ldecls: Vec::new(),
        lassigned: Vec::new(),
        seen: FxHashMap::default(),
    };
    let ngen_before = m.inner().with_state(|s| s.ngen().clone());
    // A name that is none of the checker's store's, which only unsafe code makes, is refused, as
    // slean's kernel refuses it (spec 014 FR20, DIFFERENCES.md).
    let (Some(lhs_id), Some(rhs_id), Some(prefix)) = (
        bridge.dec_level(&mut chk.st, &mctx_obj, lhs),
        bridge.dec_level(&mut chk.st, &mctx_obj, rhs),
        name_id(&mut chk.st, ngen_before.name_prefix(), &mut ()).ok(),
    ) else {
        return crate::meta::synth_instance::throw_error(
            m,
            m!("slean: unsupported: a universe level's name with a negative number"),
        );
    };
    let ngen_start = Natural::from(ngen_before.idx());
    chk.ctx.mctx = MCtx::new(
        mctx_obj.depth().into(),
        mctx_obj.level_assign_depth().into(),
        Vec::new(),
        bridge.ldecls.clone(),
        std::iter::empty(),
        bridge.lassigned.iter().copied(),
    );
    chk.ctx.mctx.ngen = NameGen {
        prefix,
        idx: ngen_start.clone(),
    };
    chk.ctx.traced = (traced, Vec::new());
    let res = is_level_def_eq(chk, lhs_id, rhs_id);
    // Write back newly created LMVar decls, level assignments, postponed constraints, and ngen.
    if chk.ctx.mctx.ngen.idx > ngen_start {
        let next_idx = Nat::from(&chk.ctx.mctx.ngen.idx);
        m.inner_mut().state().update(|s| {
            let ngen = s.ngen().clone().with_idx(next_idx);
            s.with_ngen(ngen)
        });
    }
    for d in chk.ctx.mctx.created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            continue;
        };
        let id = LevelMVarId::mk(name_obj(&chk.st, n, &mut ()));
        m.modify_mctx(|mctx| crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id));
    }
    // The messages come after the new metavariables' declarations and before the assignments: a step shows the metavariable that
    // it assigns.
    let trace = std::mem::take(&mut chk.ctx.traced.1);
    let trace = traced::Traced::of_levels(trace, |l| bridge.enc_level(&chk.st, l));
    if !trace.is_empty() {
        trace.into_trace(m)?;
    }
    for &lid in chk.ctx.mctx.engine_assigned_levels() {
        let Some(val_id) = chk.ctx.mctx.level_value(lid) else {
            continue;
        };
        let id = if let Some(orig) = bridge.seen.get(&lid) {
            orig.clone()
        } else {
            let TLevelView::MVar(n) = chk.st.level_view(lid) else {
                continue;
            };
            LevelMVarId::mk(name_obj(&chk.st, n, &mut ()))
        };
        let val = bridge.enc_level(&chk.st, val_id);
        lean::assign_level_mvar(m, id, val);
    }
    if !chk.ctx.mctx.engine_postponed().is_empty() {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::basic::{
            PostponedEntry, PostponedEntryApi as _, StateApi as _,
        };
        use slean_rt::containers::PersistentArrayExt as _;
        let r = m.inner().ref_();
        let ctx_q = m.context().def_eq_ctx_q().clone();
        let entries: Vec<_> = chk
            .ctx
            .mctx
            .engine_postponed()
            .iter()
            .map(|p| {
                let (l, s) = (
                    bridge.enc_level(&chk.st, p.lhs),
                    bridge.enc_level(&chk.st, p.rhs),
                );
                PostponedEntry::mk(r.clone(), l, s, ctx_q.clone())
            })
            .collect();
        m.state().update(|s| {
            let mut ps = s.postponed().clone();
            let s = s.with_postponed(slean_rt::containers::PersistentArrayExt::empty());
            for entry in entries {
                ps = ps.push(entry);
            }
            s.with_postponed(ps)
        });
    }
    for l in &chk.ctx.undeclared {
        // It reports the panic of Lean's.
        get_level_depth(&mctx_obj, bridge.seen[l].clone());
    }
    let thrown = |what: Throw<_, _>, st: &Local<'_>| {
        // A level question's exceptions show no term.
        what.map(&mut (), |_, _| None, |_, n| name_obj(st, n, &mut ()))
    };
    let res = res.map_err(|stop| match *stop {
        Stop::Throws(t) => Ok(thrown(t.what, &chk.st)),
        stop => Err(stop),
    });
    match res {
        Ok(b) => Ok(b),
        Err(Ok(Some(what))) => throw_meta(m, what),
        Err(Err(Stop::Stuck)) => {
            crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m).map(|_| false)
        }
        Err(why) => unreachable!("a level question that ends with {why:?}"),
    }
}

/// The compiled entry (`@[export lean_is_level_def_eq]`).
pub mod exports {
    use super::*;

    /// `isLevelDefEqAuxImpl lhs rhs` (`@[export lean_is_level_def_eq]`).
    #[lean_obj::lean_export("Lean.Meta.isLevelDefEqAuxImpl", symbol = "lean_is_level_def_eq", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn is_level_def_eq_aux_impl(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<bool> {
        super::is_level_def_eq_aux_impl(m, lhs, rhs)
    }
}
