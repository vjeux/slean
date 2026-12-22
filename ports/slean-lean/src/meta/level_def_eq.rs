//! Native-arena bridge for `Lean.Meta.isLevelDefEqAuxImpl` (`@[export lean_is_level_def_eq]`),
//! delegating universe level unification to `slean_meta_arena::level::run_level_def_eq` (superseding
//! the old Obj port of Lean v4.36.0's `src/Lean/Meta/LevelDefEq.lean`; Copyright Microsoft
//! Corporation, Apache 2.0).

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::level::LevelMVarId;
use slean_meta_arena::level::{is_level_def_eq, new_level_checker};
use slean_meta_arena::{FxHashMap, LMVarDecl, MCtx, NameGen};
use slean_term::{
    Frozen, LevelId, LevelView as TLevelView, Local, Store, Terms as _, TermsMut as _,
};

/// The level questions' empty store and environment: the process's, made once (one per thread
/// leaked a store each time a thread asked a level question).
static EMPTY_STORE: crate::sync::LazyLock<(Frozen, slean_kernel::Env)> =
    crate::sync::LazyLock::new(|| (Store::new().freeze(), slean_kernel::Env::new()));

thread_local! {
    /// The overlay the last level question's checker left, with the ids it interned there (its
    /// names and well-known terms): the next question's checker starts from them instead of
    /// interning them again.
    static LEVEL_OVERLAY: std::cell::RefCell<Option<(Local<'static>, slean_meta_arena::CheckerSeed)>> =
        const { std::cell::RefCell::new(None) };
}

/// The most universe levels a kept overlay may hold: past it the next question starts afresh.
const LEVEL_OVERLAY_ROOM: usize = 1 << 16;

use slean_kernel_lean::nbe_bridge::{dec_name_into as dec_name, enc_name_from as enc_name};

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
                let n = dec_name(st, a0)?;
                st.intern_level(TLevelView::Param(n))
            }
            LevelView::Mvar { a0 } => {
                let n = dec_name(st, a0.name())?;
                let lid = st.intern_level(TLevelView::MVar(n));
                if !self.seen.contains_key(&lid) {
                    self.seen.insert(lid, a0.clone());
                    let decl = mctx
                        .l_decls()
                        .find(a0)
                        .expect("getLevelDecl: unknown level metavariable");
                    self.ldecls.push(LMVarDecl {
                        level: lid,
                        depth: decl.depth().to_u64().unwrap_or(0) as u32,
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
            TLevelView::Param(n) => Level::param(enc_name(st, n)),
            TLevelView::MVar(n) => {
                if let Some(orig) = self.seen.get(&l) {
                    Level::mvar(orig.clone())
                } else {
                    Level::mvar(LevelMVarId::mk(enc_name(st, n)))
                }
            }
        }
    }
}

/// The question's levels and names as Lean's.
struct OfLevels<'a> {
    bridge: &'a LevelBridge,
    st: &'a Local<'a>,
}

impl crate::meta::arena::arena_trace::Encode for OfLevels<'_> {
    fn expr(&mut self, _: slean_term::ExprId) -> lean_types::lean::expr::Expr {
        unreachable!("a universe question prints no term")
    }
    fn level(&mut self, l: LevelId) -> Level {
        self.bridge.enc_level(self.st, l)
    }
    fn name(&mut self, n: slean_term::NameId) -> Name {
        enc_name(self.st, n)
    }
}

/// `isLevelDefEqAuxImpl lhs rhs` (`@[export lean_is_level_def_eq]`).
pub fn is_level_def_eq_aux_impl(m: &mut MetaM<'_>, lhs: Level, rhs: Level) -> MetaResult<bool> {
    let recorder = crate::meta::arena::arena_trace::recorder(m);
    if recorder.is_none() && !lhs.has_mvar() && !rhs.has_mvar() {
        if crate::data::vocab::level::get_level_offset(&lhs)
            == crate::data::vocab::level::get_level_offset(&rhs)
        {
            return Ok(crate::data::vocab::level::get_offset(&lhs)
                == crate::data::vocab::level::get_offset(&rhs));
        }
    }
    let (store, env) = (&EMPTY_STORE.0, &EMPTY_STORE.1);
    let univ_approx = m.context().univ_approx();
    let is_def_eq_stuck_ex = m.config_ref().is_def_eq_stuck_ex();
    let (st, seed) = match LEVEL_OVERLAY.with(|k| k.borrow_mut().take()) {
        Some((st, seed)) if st.num_local_levels() < LEVEL_OVERLAY_ROOM => (st, Some(seed)),
        _ => (store.local(), None),
    };
    let mut chk = new_level_checker(st, seed, env, univ_approx, is_def_eq_stuck_ex);
    let mctx_obj = m.mctx();
    let depth = mctx_obj.depth().to_u64().unwrap_or(0) as u32;
    let level_assign_depth = mctx_obj.level_assign_depth().to_u64().unwrap_or(0) as u32;
    let mut bridge = LevelBridge {
        ldecls: Vec::new(),
        lassigned: Vec::new(),
        seen: FxHashMap::default(),
    };
    let ngen_before = m.inner().with_state(|s| s.ngen().clone());
    // A name with a number past 2^64 is no name of the checker's store (two such names would be
    // one, spec 014 FR78): refused, as slean's kernel refuses it (DIFFERENCES.md).
    let (Some(lhs_id), Some(rhs_id), Some(prefix)) = (
        bridge.dec_level(&mut chk.st, &mctx_obj, &lhs),
        bridge.dec_level(&mut chk.st, &mctx_obj, &rhs),
        dec_name(&mut chk.st, ngen_before.name_prefix()),
    ) else {
        return crate::meta::synth_instance::throw_error(
            m,
            m!("slean: unsupported: a universe level's name has a number past 2^64"),
        );
    };
    let ngen_start = ngen_before.idx().to_u64().unwrap_or(0);
    chk.ctx.mctx = MCtx::new(
        depth,
        level_assign_depth,
        Vec::new(),
        bridge.ldecls.clone(),
        std::iter::empty(),
        bridge.lassigned.iter().copied(),
    );
    chk.ctx.mctx.ngen = NameGen {
        prefix,
        idx: ngen_start,
    };
    chk.ctx.recorder = recorder.map(|r| *r);
    let res = is_level_def_eq(&mut chk, lhs_id, rhs_id);
    // Write back newly created LMVar decls, level assignments, postponed constraints, and ngen.
    if chk.ctx.mctx.ngen.idx > ngen_start {
        let next_idx = lean_obj::Nat::from_u64(chk.ctx.mctx.ngen.idx);
        m.inner_mut().state().update(|s| {
            let ngen = s.ngen().clone().with_idx(next_idx);
            s.with_ngen(ngen)
        });
    }
    for d in chk.ctx.mctx.created_lmvars() {
        let TLevelView::MVar(n) = chk.st.level_view(d.level) else {
            continue;
        };
        let id = LevelMVarId::mk(enc_name(&chk.st, n));
        m.modify_mctx(|mctx| crate::data::vocab::metavar_context::add_level_mvar_decl(mctx, id));
    }
    // Replay traces after declaring any newly created level metavariables (e.g. `solveSelfMax`)
    // and before applying this call's assignments so `trace[Meta.isLevelDefEq.step]` formats the
    // assigned metavariable as `?u.N := rhs` (exact parity with Lean's `LevelDefEq.lean`).
    if let Some(r) = chk.ctx.recorder.take() {
        use crate::meta::arena::arena_trace::{of_levels, print};
        let (bridge, st) = (&bridge, &chk.st);
        let p = of_levels(r, &mut OfLevels { bridge, st });
        print(m, p)?;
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
            LevelMVarId::mk(enc_name(&chk.st, n))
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
    let kept = chk.into_local();
    LEVEL_OVERLAY.with(|k| *k.borrow_mut() = Some(kept));
    match res {
        Ok(b) => Ok(b),
        Err(e) if slean_meta_arena::is_stuck(&e) => {
            crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m).map(|_| false)
        }
        Err(_) => Ok(false),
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
