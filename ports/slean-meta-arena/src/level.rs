//! Meta's universe level unifier (`isLevelDefEqAux`, Lean v4.36.0's `src/Lean/Meta/LevelDefEq.lean`
//! and `decLevel?` of `src/Lean/Meta/DecLevel.lean`; Copyright (c) 2019 Microsoft Corporation,
//! Apache 2.0) over the native metavariable context. What would make a fresh universe
//! metavariable (`solveSelfMax`, `decLevel?` of one) or postpone a constraint declines.

use crate::error::{R, Throw, throw};
use crate::trace::{self, Asked, Class, Event, Piece};
use crate::{
    ArenaCtx, Config, Cut, Flags, MCtx, ProjInfo, ProjMode, ReduceCtx, Transparency, inst_level,
};
use crate::{Checker, FxHashMap};
use slean_kernel::level::LevelOps as _;
use slean_term::form::{level_never_zero, level_norm_lt};
use slean_term::{ExprId, LevelId, LevelView, MDataId, NameId, Natural, Terms as _, TermsMut as _};

/// `trace[Meta.isLevelDefEq.step] "{why}{l} := {r}"`
fn trace_step<C: ArenaCtx>(chk: &mut Checker<'_, C>, why: &'static str, l: LevelId, r: LevelId) {
    trace::line(chk, Class::LevelStep, || {
        let assigned = Piece::Text(" := ");
        [Piece::Text(why), Piece::Level(l), assigned, Piece::Level(r)]
    });
}

/// `trace[Meta.isLevelDefEq.stuck] "{l} =?= {r}"`
fn trace_stuck<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId, r: LevelId) {
    trace::line(chk, Class::LevelStuck, || says_pair(l, r));
}

/// What a line says of `l =?= r`.
fn says_pair(l: LevelId, r: LevelId) -> [Piece; 3] {
    [Piece::Level(l), Piece::Text(" =?= "), Piece::Level(r)]
}

/// `Level.occurs u v`: `u` is a subterm of `v`.
pub(crate) fn occurs<C: ArenaCtx>(chk: &Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    if u == v {
        return true;
    }
    match chk.st.level_view(v) {
        LevelView::Succ(a) => occurs(chk, u, a),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => occurs(chk, u, a) || occurs(chk, u, b),
        _ => false,
    }
}

/// `strictOccursMax lvl v`: `lvl` occurs in `max u₁ … uₙ` but is none of the `uᵢ`.
fn strict_occurs_max<C: ArenaCtx>(chk: &Checker<'_, C>, lvl: LevelId, v: LevelId) -> bool {
    fn visit<C: ArenaCtx>(chk: &Checker<'_, C>, lvl: LevelId, v: LevelId) -> bool {
        match chk.st.level_view(v) {
            LevelView::Max(a, b) => visit(chk, lvl, a) || visit(chk, lvl, b),
            _ => v != lvl && occurs(chk, lvl, v),
        }
    }
    match chk.st.level_view(v) {
        LevelView::Max(a, b) => visit(chk, lvl, a) || visit(chk, lvl, b),
        _ => false,
    }
}

fn is_mvar<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    matches!(chk.st.level_view(l), LevelView::MVar(_))
}

/// `LMVarId.getLevel l`: its depth. It throws for one that the metavariable context doesn't declare.
fn depth<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> R<Natural> {
    crate::ensure_level_mvar(chk, l);
    match (chk.ctx.mctx().level_depth(l), chk.st.level_view(l)) {
        (Some(depth), _) => Ok(depth.clone()),
        (None, LevelView::MVar(n)) => throw(chk, Throw::UndeclaredLevel(n)),
        _ => unreachable!("a universe metavariable"),
    }
}

/// `LMVarId.isReadOnly l`.
fn is_read_only<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> R<bool> {
    Ok(depth(chk, l)? < chk.ctx.mctx().level_assign_depth)
}

/// What a walk over a level knows of its parts, and what Lean's function takes for each in heartbeats (spec 001 FR5). Lean's goes through a
/// part as often as it occurs, which can be twice as often with each step of a proof that doesn't end (`x = F 3` as a `simp` lemma): here
/// what's asked of a part is worked out once, and counts as often.
struct Parts<T> {
    known: FxHashMap<LevelId, (T, u64)>,
    beats: u64,
    /// How often the walk met a metavariable that nobody declares: Lean's says so in a panic each time that it comes there. So a part with one
    /// isn't kept.
    undeclared: u32,
}

impl<T: Copy> Parts<T> {
    fn new() -> Self {
        Parts {
            known: FxHashMap::default(),
            beats: 0,
            undeclared: 0,
        }
    }

    fn count(&mut self, n: u64) {
        self.beats = self.beats.saturating_add(n);
    }

    /// `anew`'s answer for the part `l`, or the one from before.
    fn part(&mut self, l: LevelId, anew: impl FnOnce(&mut Self) -> T) -> T {
        if let Some(&(r, beats)) = self.known.get(&l) {
            self.count(beats);
            return r;
        }
        let (before, undeclared) = (std::mem::take(&mut self.beats), self.undeclared);
        let r = anew(self);
        if self.undeclared == undeclared {
            self.known.insert(l, (r, self.beats));
        }
        self.count(before);
        r
    }
}

/// `hasAssignableLevelMVar l`
pub(crate) fn has_assignable<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> bool {
    if !chk.st.level(l).has_mvar() {
        return false;
    }
    let mut parts = Parts::new();
    let r = has_assignable_in(chk, l, &mut parts);
    chk.ctx.charge_heartbeats(parts.beats);
    r
}

/// The same of a part. In heartbeats Lean's takes two for each metavariable that it comes to, and up to one where a part has none (as
/// measured on 6,000 levels at random; those aren't counted).
fn has_assignable_in<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    parts: &mut Parts<bool>,
) -> bool {
    if !chk.st.level(l).has_mvar() {
        return false;
    }
    match chk.st.level_view(l) {
        LevelView::MVar(_) => {
            crate::ensure_level_mvar(chk, l);
            // `isLevelMVarAssignable`
            let depth = match chk.ctx.mctx().level_depth(l) {
                Some(depth) => depth.clone(),
                None => {
                    parts.undeclared += 1;
                    C::undeclared_level(chk, l)
                }
            };
            parts.count(2);
            depth >= chk.ctx.mctx().level_assign_depth
        }
        LevelView::Succ(a) => has_assignable_in(chk, a, parts),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => parts.part(l, |parts| {
            has_assignable_in(chk, a, parts) || has_assignable_in(chk, b, parts)
        }),
        _ => false,
    }
}

/// `decAux? v` (Lean/Meta/DecLevel.lean): `v` minus one, when that is a level. Assigns a fresh
/// `?u` (`v := succ ?u`) only when `can_assign_mvars` is true — recursive calls under `max`/`imax`
/// pass `false` because `max ?u 1` is not equivalent to `max (?v + 1) 1`.
fn dec_level_aux<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    v: LevelId,
    can_assign_mvars: bool,
) -> R<Option<LevelId>> {
    let v = inst_level(chk, v);
    match chk.st.level_view(v) {
        LevelView::Zero | LevelView::Param(_) => Ok(None),
        LevelView::Succ(a) => Ok(Some(a)),
        LevelView::MVar(_) => {
            if is_read_only(chk, v)? || !can_assign_mvars {
                return Ok(None);
            }
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let succ_u = chk.st.intern_level(LevelView::Succ(u));
            trace_step(chk, "decAux?, ", v, succ_u);
            chk.ctx.mctx_mut().assign_level(v, succ_u);
            Ok(Some(u))
        }
        // `decAux?`: both sides decremented with `canAssignMVars := false` (`mkLevelMax'`);
        // `imax u v` is `max u v` once `v` decrements.
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let Some(a) = dec_level_aux(chk, a, false)? else {
                return Ok(None);
            };
            let Some(b) = dec_level_aux(chk, b, false)? else {
                return Ok(None);
            };
            Ok(Some(chk.st.mk_level_max_prime(a, b)))
        }
    }
}

/// `decLevel? v` (Lean/Meta/DecLevel.lean): rolls back `mctx` when `decAux?` returns `none`.
pub(crate) fn dec_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, v: LevelId) -> R<Option<LevelId>> {
    let cp = chk.ctx.mctx().checkpoint();
    match dec_level_aux(chk, v, true)? {
        Some(u) => Ok(Some(u)),
        None => {
            chk.ctx.mctx_mut().rollback(cp);
            Ok(None)
        }
    }
}

/// `getDecLevel? ty` (Lean/Meta/DecLevel.lean): [`dec_level`] of the level of `ty`'s sort, normalized.
pub(crate) fn get_dec_level<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
) -> R<Option<LevelId>> {
    let l = crate::typing::get_level(chk, ty)?;
    let l = normalize_level(chk, l);
    dec_level(chk, l)
}

/// `normalizeLevel l`: its metavariables' values in it, and normalized.
pub(crate) fn normalize_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    let l = inst_level(chk, l);
    normalize(chk, l)
}

/// The `LBool` of `solve`.
enum LB {
    True,
    False,
    Undef,
}

/// `mkMaxArgsDiff mvar (max u_1 ... mvar ... u_n) acc` => `max acc u_1 ... u_n`
/// (Lean/Meta/LevelDefEq.lean).
fn mk_max_args_diff<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mvar: LevelId,
    v: LevelId,
    acc: LevelId,
) -> LevelId {
    match chk.st.level_view(v) {
        LevelView::Max(a, b) => {
            let acc = mk_max_args_diff(chk, mvar, a, acc);
            mk_max_args_diff(chk, mvar, b, acc)
        }
        LevelView::MVar(_) if v == mvar => acc,
        _ => chk.st.mk_level_max_prime(acc, v),
    }
}

/// `solveSelfMax mvar v`: solves `?m =?= max ?m v` by assigning `?m := max ?n (v \ {?m})`
/// (Lean/Meta/LevelDefEq.lean).
fn solve_self_max<C: ArenaCtx>(chk: &mut Checker<'_, C>, mvar: LevelId, v: LevelId) {
    let n = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
    let v_prime = mk_max_args_diff(chk, mvar, v, n);
    trace_step(chk, "solveSelfMax: ", mvar, v_prime);
    chk.ctx.mctx_mut().assign_level(mvar, v_prime);
}

/// `tryApproxSelfMax u v`: solves `u =?= max u ?m` as `?m := u` (Lean/Meta/LevelDefEq.lean).
fn try_approx_self_max<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    let LevelView::Max(a, b) = chk.st.level_view(v) else {
        return false;
    };
    let (v_other, mvar) = if is_mvar(chk, b) {
        (a, b)
    } else if is_mvar(chk, a) {
        (b, a)
    } else {
        return false;
    };
    if u == v_other {
        trace_step(chk, "tryApproxSelfMax ", mvar, u);
        chk.ctx.mctx_mut().assign_level(mvar, u);
        true
    } else {
        false
    }
}

/// `tryApproxMaxMax u v`: solves `max u1 u2 =?= max u1 ?m` as `?m := u2` (Lean/Meta/LevelDefEq.lean).
fn try_approx_max_max<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> bool {
    let (LevelView::Max(u1, u2), LevelView::Max(a, b)) =
        (chk.st.level_view(u), chk.st.level_view(v))
    else {
        return false;
    };
    let (v_other, mvar) = if is_mvar(chk, b) {
        (a, b)
    } else if is_mvar(chk, a) {
        (b, a)
    } else {
        return false;
    };
    if u1 == v_other {
        trace_step(chk, "tryApproxMaxMax ", mvar, u2);
        chk.ctx.mctx_mut().assign_level(mvar, u2);
        true
    } else if u2 == v_other {
        trace_step(chk, "tryApproxMaxMax ", mvar, u1);
        chk.ctx.mctx_mut().assign_level(mvar, u1);
        true
    } else {
        false
    }
}

/// `solve u v`
fn solve<C: ArenaCtx>(chk: &mut Checker<'_, C>, u: LevelId, v: LevelId) -> R<LB> {
    match (chk.st.level_view(u), chk.st.level_view(v)) {
        (LevelView::MVar(_), _) => {
            if is_read_only(chk, u)? {
                return Ok(LB::Undef);
            }
            // `isMVarWithGreaterDepth`
            if is_mvar(chk, v) && depth(chk, v)? > depth(chk, u)? {
                trace_step(chk, "", v, u);
                chk.ctx.mctx_mut().assign_level(v, u);
                return Ok(LB::True);
            }
            if !occurs(chk, u, v) {
                trace_step(chk, "", u, v);
                chk.ctx.mctx_mut().assign_level(u, v);
                return Ok(LB::True);
            }
            if matches!(chk.st.level_view(v), LevelView::Max(..)) && !strict_occurs_max(chk, u, v) {
                solve_self_max(chk, u, v);
                return Ok(LB::True);
            }
            Ok(LB::Undef)
        }
        (_, LevelView::MVar(_)) => Ok(LB::Undef),
        (LevelView::Zero, LevelView::Max(v1, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(
                if is_level_def_eq(chk, z, v1)? && is_level_def_eq(chk, z, v2)? {
                    LB::True
                } else {
                    LB::False
                },
            )
        }
        (LevelView::Zero, LevelView::IMax(_, v2)) => {
            let z = chk.st.intern_level(LevelView::Zero);
            Ok(if is_level_def_eq(chk, z, v2)? {
                LB::True
            } else {
                LB::False
            })
        }
        (LevelView::Zero, LevelView::Succ(_)) => Ok(LB::False),
        (LevelView::Succ(u1), _) => {
            if matches!(chk.st.level_view(v), LevelView::Param(_)) {
                return Ok(LB::False);
            }
            if is_mvar(chk, u1) && occurs(chk, u1, v) {
                return Ok(LB::Undef);
            }
            match dec_level(chk, v)? {
                Some(v) => Ok(if is_level_def_eq(chk, u1, v)? {
                    LB::True
                } else {
                    LB::False
                }),
                None => Ok(LB::Undef),
            }
        }
        _ => {
            if chk.ctx.config().univ_approx.read(&*chk.ctx) {
                if try_approx_self_max(chk, u, v) || try_approx_max_max(chk, u, v) {
                    return Ok(LB::True);
                }
            }
            Ok(LB::Undef)
        }
    }
}

/// `isLevelDefEqAuxImpl lhs rhs`
pub fn is_level_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mut lhs: LevelId,
    mut rhs: LevelId,
) -> R<bool> {
    while let (LevelView::Succ(a), LevelView::Succ(b)) =
        (chk.st.level_view(lhs), chk.st.level_view(rhs))
    {
        lhs = a;
        rhs = b;
    }
    let says = || [Piece::AsTheyAre(says_pair(lhs, rhs).into())];
    trace::node(chk, Class::IsLevelDefEq, says, |chk| {
        is_level_def_eq_body(chk, lhs, rhs)
    })
}

fn is_level_def_eq_body<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lhs: LevelId,
    rhs: LevelId,
) -> R<bool> {
    let ((l, kl), (r, kr)) = (chk.st.to_offset(lhs), chk.st.to_offset(rhs));
    if l == r {
        return Ok(kl == kr);
    }
    let lhs2 = inst_level(chk, lhs);
    let lhs2 = normalize(chk, lhs2);
    let rhs2 = inst_level(chk, rhs);
    let rhs2 = normalize(chk, rhs2);
    if lhs != lhs2 || rhs != rhs2 {
        return is_level_def_eq(chk, lhs2, rhs2);
    }
    match solve(chk, lhs, rhs)? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    match solve(chk, rhs, lhs)? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    if !(has_assignable(chk, lhs) || has_assignable(chk, rhs)) {
        if chk.ctx.config().is_def_eq_stuck_ex && (is_mvar(chk, lhs) || is_mvar(chk, rhs)) {
            trace_stuck(chk, lhs, rhs);
            return crate::throw_stuck();
        }
        return Ok(false);
    }
    trace_stuck(chk, lhs, rhs);
    chk.ctx.mctx_mut().postpone_level(lhs, rhs);
    Ok(true)
}

/// Minimal `ArenaCtx` for standalone `isLevelDefEqAuxImpl` calls from `slean-lean` (universe-level
/// unification touches only `MCtx` and `Config`, never expressions or the environment).
pub struct LevelOnlyCtx {
    /// Metavariable context for the standalone level check.
    pub mctx: MCtx,
    cfg: Config,
    /// The universe metavariables at which Lean's `mctx.getLevelDecl` panics, for the caller to report.
    pub undeclared: Vec<LevelId>,
    /// What the options ask to be traced, and what was.
    pub traced: (Asked, Vec<Event>),
}

impl ReduceCtx for LevelOnlyCtx {
    const META_LEVELS: bool = true;

    fn rules(&self) -> crate::Rules {
        crate::Rules::of(&self.cfg)
    }
}

impl ArenaCtx for LevelOnlyCtx {
    fn undeclared_level(chk: &mut Checker<'_, Self>, l: LevelId) -> Natural {
        chk.ctx.undeclared.push(l);
        Natural::ZERO
    }
    fn asked(chk: &Checker<'_, Self>) -> Asked {
        chk.ctx.traced.0
    }
    fn trace_push(chk: &mut Checker<'_, Self>, ev: Event) {
        chk.ctx.traced.1.push(ev);
    }
    fn mctx(&self) -> &MCtx {
        &self.mctx
    }
    fn mctx_mut(&mut self) -> &mut MCtx {
        &mut self.mctx
    }
    fn config(&self) -> Config {
        self.cfg
    }
    fn with_config<'c, T>(
        chk: &mut Checker<'c, Self>,
        cfg: Config,
        f: impl FnOnce(&mut Checker<'c, Self>) -> T,
    ) -> T {
        let prev = chk.ctx.cfg;
        chk.ctx.cfg = cfg;
        let r = f(chk);
        chk.ctx.cfg = prev;
        r
    }
    fn charge_heartbeats(&self, _n: u64) {}
    fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
        Ok(())
    }
    fn flags(&self) -> Flags {
        Flags::default()
    }
    fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
        None
    }
    fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<Cut>> {
        None
    }
    fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
        false
    }
    fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
        Ok(None)
    }
    fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
        Ok(Vec::new())
    }
    fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: MDataId) -> bool {
        false
    }
    fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
        false
    }
    fn structure_field_projection(
        _chk: &mut Checker<'_, Self>,
        _induct: NameId,
        _i: u32,
    ) -> Option<NameId> {
        None
    }
    fn aux_parent_projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<(Cut, bool)> {
        None
    }
}

impl LevelOnlyCtx {
    /// The context of a lightweight [`Checker`] for standalone `isLevelDefEqAuxImpl`.
    pub fn new(univ_approx: bool, is_def_eq_stuck_ex: bool) -> LevelOnlyCtx {
        LevelOnlyCtx {
            mctx: MCtx::default(),
            undeclared: Vec::new(),
            traced: Default::default(),
            cfg: Config {
                transparency: Transparency::Default,
                beta: true,
                iota: true,
                zeta: true,
                zeta_have: true,
                zeta_delta: false,
                zeta_unused: true,
                proj: ProjMode::Yes,
                eta_struct: 0,
                proof_irrelevance: true,
                assign_synthetic_opaque: false,
                fo_approx: false,
                ctx_approx: false,
                const_approx: false,
                quasi_pattern_approx: false,
                is_def_eq_stuck_ex,
                unification_hints: true,
                offset_cnstrs: true,
                config_univ_approx: univ_approx,
                can_unfold_at_matcher: false,
                string_lit_to_ctor: true,
                in_type_class_resolution: false.into(),
                univ_approx: univ_approx.into(),
                synth_pending_depth: 0.into(),
                max_synth_pending_depth: 2.into(),
            },
        }
    }
}

/// `Meta.processPostponed mayPostpone (exceptionOnFailure := false)` (Lean/Meta/Basic.lean):
/// re-checks postponed universe level constraints after a `checkpointDefEq` body returns `true`.
pub(crate) fn process_postponed<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    may_postpone: bool,
) -> R<bool> {
    let begin = chk.ctx.mctx().num_postponed();
    if begin == 0 {
        return Ok(true);
    }
    let says = |_: &mut Checker<'_, C>, _: &R<bool>| {
        let (what, of) = ("processing #", " postponed is-def-eq level constraints");
        Ok([
            Piece::Text(what),
            Piece::Number(begin.into()),
            Piece::Text(of),
        ])
    };
    trace::node_after(chk, Class::Postponed, says, |chk| {
        process_postponed_loop(chk, may_postpone)
    })
}

/// `processPostponed`'s `loop`, while there are some.
fn process_postponed_loop<C: ArenaCtx>(chk: &mut Checker<'_, C>, may_postpone: bool) -> R<bool> {
    loop {
        let ps = chk.ctx.mctx_mut().take_postponed();
        let n = ps.len();
        for p in ps {
            // `withReader (fun ctx => { ctx with defEqCtx? := p.ctx? })`
            let outer = std::mem::replace(&mut chk.ctx.mctx_mut().def_eq_ctx, p.ctx);
            let r = is_level_def_eq(chk, p.lhs, p.rhs);
            chk.ctx.mctx_mut().def_eq_ctx = outer;
            if !r? {
                return Ok(false);
            }
        }
        let n2 = chk.ctx.mctx().num_postponed();
        if n2 == 0 {
            return Ok(true);
        }
        if n2 < n {
            continue;
        }
        let mut cfg = chk.ctx.config();
        if !may_postpone && cfg.config_univ_approx && !cfg.univ_approx.read(&*chk.ctx) {
            cfg.univ_approx = true.into();
            return C::with_config(chk, cfg, |chk| process_postponed_loop(chk, may_postpone));
        }
        trace::line(chk, Class::Postponed, || {
            let none = "no progress solving pending is-def-eq level constraints";
            [Piece::Text(none)]
        });
        return Ok(may_postpone);
    }
}

/// `isListLevelDefEqAux us vs`
pub(crate) fn is_list_level_def_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    us: &[LevelId],
    vs: &[LevelId],
) -> R<bool> {
    chk.ctx
        .called(crate::beats::LEVELS + crate::beats::LEVEL * us.len() as u64);
    if us.len() != vs.len() {
        return Ok(false);
    }
    for (&u, &v) in us.iter().zip(vs) {
        if !is_level_def_eq(chk, u, v)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `isAlreadyNormalizedCheap`
fn already_normalized_cheap<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> bool {
    match chk.st.level_view(l) {
        LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => true,
        LevelView::Succ(u) => already_normalized_cheap(chk, u),
        _ => false,
    }
}

/// `getMaxArgsAux normalize l alreadyNormalized lvls`
fn get_max_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    normalized: bool,
    out: &mut Vec<LevelId>,
    parts: &mut Parts<LevelId>,
) {
    match chk.st.level_view(l) {
        LevelView::Max(a, b) => {
            get_max_args(chk, a, normalized, out, parts);
            get_max_args(chk, b, normalized, out, parts);
        }
        _ if !normalized => {
            let n = normalize_in(chk, l, parts);
            get_max_args(chk, n, true, out, parts);
        }
        _ => out.push(l),
    }
}

/// `accMax result prev offset`
fn acc_max<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    result: LevelId,
    prev: LevelId,
    k: u32,
    parts: &mut Parts<LevelId>,
) -> LevelId {
    let p = add_offset(chk, prev, k, parts);
    if result == LevelId::ZERO {
        p
    } else {
        parts.count(1);
        chk.st.mk_max(result, p)
    }
}

/// `Level.addOffset l k`
fn add_offset<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    k: u32,
    parts: &mut Parts<LevelId>,
) -> LevelId {
    parts.count(k.into());
    chk.st.mk_succ_n(l, k)
}

/// `Level.normalize l` (Lean's, `src/Lean/Level.lean`: its `max` arguments sorted by `normLt`,
/// names by `Name.lt`; the kernel's normal form orders them otherwise).
pub(crate) fn normalize<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    if already_normalized_cheap(chk, l) {
        return l;
    }
    let mut parts = Parts::new();
    let r = normalize_anew(chk, l, &mut parts);
    chk.ctx.charge_heartbeats(parts.beats);
    r
}

/// The same of a part.
fn normalize_in<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    parts: &mut Parts<LevelId>,
) -> LevelId {
    match already_normalized_cheap(chk, l) {
        true => l,
        false => parts.part(l, |parts| normalize_anew(chk, l, parts)),
    }
}

/// `Level.normalize` of an `l` that isn't in its normal form at a glance. In heartbeats Lean's takes one for each level that it makes and one
/// for each partition of its sort, and nothing else (as measured: the same on 4,000 levels at random).
fn normalize_anew<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    l: LevelId,
    parts: &mut Parts<LevelId>,
) -> LevelId {
    let (u, k) = chk.st.to_offset(l);
    match chk.st.level_view(u) {
        LevelView::Max(l1, l2) => {
            let mut lvls = Vec::new();
            get_max_args(chk, l1, false, &mut lvls, parts);
            get_max_args(chk, l2, false, &mut lvls, parts);
            let lt = |&a: &LevelId, &b: &LevelId| level_norm_lt(chk, a, b);
            let partitions = slean_base::sort::qsort_partitions(&mut lvls, lt);
            parts.count(partitions as u64);
            // `skipExplicit`, `isExplicitSubsumed`
            let first = lvls
                .iter()
                .position(|&x| chk.st.to_offset(x).0 != LevelId::ZERO)
                .unwrap_or(lvls.len());
            let subsumed = first > 0 && {
                let max = chk.st.to_offset(lvls[first - 1]).1;
                lvls[first..].iter().any(|&x| chk.st.to_offset(x).1 >= max)
            };
            let i = if subsumed {
                first
            } else {
                first.saturating_sub(1)
            };
            // `mkMaxAux`
            let (mut prev, mut prev_k) = chk.st.to_offset(lvls[i]);
            let mut result = LevelId::ZERO;
            for j in i + 1..lvls.len() {
                let (curr, curr_k) = chk.st.to_offset(lvls[j]);
                if curr != prev {
                    result = acc_max(chk, result, prev, k + prev_k, parts);
                }
                prev = curr;
                prev_k = curr_k;
            }
            acc_max(chk, result, prev, k + prev_k, parts)
        }
        LevelView::IMax(l1, l2) => {
            if level_never_zero(chk, l2) {
                let m = chk.st.mk_max(l1, l2);
                parts.count(1);
                let n = normalize_in(chk, m, parts);
                add_offset(chk, n, k, parts)
            } else {
                let l1 = normalize_in(chk, l1, parts);
                let l2 = normalize_in(chk, l2, parts);
                // `mkIMaxAux`
                let one = chk.st.mk_succ(LevelId::ZERO);
                let r = if l2 == LevelId::ZERO {
                    l2
                } else if l1 == LevelId::ZERO || l1 == one {
                    l2
                } else if l1 == l2 {
                    l1
                } else {
                    parts.count(1);
                    chk.st.mk_imax(l1, l2)
                };
                add_offset(chk, r, k, parts)
            }
        }
        _ => l,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::Outcome;
    use crate::{
        Config, Cut, Flags, LMVarDecl, MCtx, NameGen, ProjInfo, ProjMode, ReduceCtx, Transparency,
    };
    use slean_kernel::Env;
    use slean_term::{ExprId, MDataId, NameId, Store};

    struct StubCtx(MCtx);

    impl ReduceCtx for StubCtx {
        const META_LEVELS: bool = true;

        fn rules(&self) -> crate::Rules {
            crate::Rules::default()
        }
    }

    impl ArenaCtx for StubCtx {
        fn mctx(&self) -> &MCtx {
            &self.0
        }
        fn mctx_mut(&mut self) -> &mut MCtx {
            &mut self.0
        }
        fn config(&self) -> Config {
            Config {
                transparency: Transparency::Default,
                beta: true,
                iota: true,
                zeta: true,
                zeta_have: true,
                zeta_delta: false,
                zeta_unused: true,
                proj: ProjMode::Yes,
                eta_struct: 0,
                proof_irrelevance: true,
                assign_synthetic_opaque: false,
                fo_approx: false,
                ctx_approx: false,
                const_approx: false,
                quasi_pattern_approx: false,
                is_def_eq_stuck_ex: false,
                unification_hints: true,
                offset_cnstrs: true,
                config_univ_approx: true,
                can_unfold_at_matcher: false,
                string_lit_to_ctor: true,
                in_type_class_resolution: false.into(),
                univ_approx: false.into(),
                synth_pending_depth: 0.into(),
                max_synth_pending_depth: 2.into(),
            }
        }
        fn with_config<'c, T>(
            chk: &mut Checker<'c, Self>,
            _cfg: Config,
            f: impl FnOnce(&mut Checker<'c, Self>) -> T,
        ) -> T {
            f(chk)
        }
        fn charge_heartbeats(&self, _n: u64) {}

        fn check_heartbeats(_chk: &mut Checker<'_, Self>) -> R<()> {
            Ok(())
        }
        fn flags(&self) -> Flags {
            Flags::default()
        }
        fn is_reducible(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn projection_info(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<ProjInfo> {
            None
        }
        fn is_class(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn out_param_positions(_chk: &mut Checker<'_, Self>, _c: NameId) -> Option<Vec<Cut>> {
            None
        }
        fn is_matcher(_chk: &mut Checker<'_, Self>, _c: NameId) -> bool {
            false
        }
        fn unfold_proj_inst(_chk: &mut Checker<'_, Self>, _e: ExprId) -> R<Option<ExprId>> {
            Ok(None)
        }
        fn unification_hint_candidates(_chk: &mut Checker<'_, Self>, _t: ExprId) -> R<Vec<NameId>> {
            Ok(Vec::new())
        }
        fn is_pattern_annotation(_chk: &mut Checker<'_, Self>, _m: MDataId) -> bool {
            false
        }
        fn let_decls_between(_chk: &mut Checker<'_, Self>, _a: ExprId, _b: ExprId) -> bool {
            false
        }
        fn structure_field_projection(
            _chk: &mut Checker<'_, Self>,
            _induct: NameId,
            _i: u32,
        ) -> Option<NameId> {
            None
        }
        fn aux_parent_projection_info(
            _chk: &mut Checker<'_, Self>,
            _c: NameId,
        ) -> Option<(Cut, bool)> {
            None
        }
    }

    /// spec 001 FR5: `Level.normalize` and `hasAssignableLevelMVar` take as many heartbeats as in stock Lean.
    #[test]
    fn a_walk_over_a_level_counts_what_leans_does() {
        let (base, env) = (Store::new().freeze(), Env::new());
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default()));
        let [n_p, n_u] = ["p", "u"].map(|n| chk.st.mk_name_from_dotted(n));
        let (p, u) = (chk.st.mk_param(n_p), chk.st.mk_level_mvar(n_u));
        let declared = LMVarDecl {
            level: u,
            depth: Some(0u64.into()),
        };
        let (zero, all) = (Natural::ZERO, vec![declared]);
        let mctx = MCtx::new(zero.clone(), zero, Vec::new(), all, [], []);
        chk.ctx.0 = mctx;
        let normal = |chk: &mut Checker<'_, StubCtx>, l| {
            let mut parts = Parts::new();
            normalize_in(chk, l, &mut parts);
            parts.beats
        };
        // What `Level.normalize` takes in stock Lean 4.36.0, by `IO.getNumHeartbeats`.
        let s = &mut chk.st;
        let ([p1, u1], one) = ([p, u].map(|l| s.mk_succ(l)), s.mk_succ(LevelId::ZERO));
        let (pu, by_u) = (s.mk_max(p, u), s.mk_imax(p, u));
        let inner = s.mk_max(p1, u1);
        let inner = s.mk_max(u, inner);
        let of_leans = [
            (pu, 2),
            (s.mk_max(u, p), 2),
            (s.mk_succ(pu), 4),
            (s.mk_max(p1, p1), 2),
            (s.mk_max(p, inner), 6),
            (s.mk_max(LevelId::ZERO, p), 1),
            (by_u, 1),
            (s.mk_imax(u, p1), 4),
            (s.mk_succ_n(by_u, 2), 3),
            (s.mk_max(by_u, p), 3),
            (s.mk_succ_n(one, 0), 0),
        ];
        for (i, (l, beats)) in of_leans.into_iter().enumerate() {
            assert_eq!(normal(&mut chk, l), beats, "level {i}");
        }
        // A level that's in the next one three times: Lean's goes through each, and here the count is all that grows so.
        let mut grown = u;
        let of_leans = [5, 23, 78, 244, 743, 2241, 6736, 20222];
        for step in 0..60 {
            let next = chk.st.mk_succ(grown);
            let by = chk.st.mk_imax(grown, next);
            grown = chk.st.mk_max(next, by);
            let beats = normal(&mut chk, grown);
            assert_eq!(beats, *of_leans.get(step).unwrap_or(&beats), "step {step}");
            assert!(step < 40 || beats > 1 << 40, "step {step}: {beats}");
            let mut parts = Parts::new();
            assert!(!has_assignable_in(&mut chk, LevelId::ZERO, &mut parts));
            assert!(has_assignable_in(&mut chk, grown, &mut parts));
            assert_eq!(parts.beats, 2, "it ends at the first that it finds");
        }
    }

    /// spec 027 FR20: `decLevel?` (Lean/Meta/DecLevel.lean) sets `canAssignMVars := false` under
    /// `max`/`imax` so `u + 1 =?= max ?u ?v` does not force `?u := ?m1 + 1` and `?v := ?m2 + 1`,
    /// while bare `decLevel? ?u` allocates a fresh `?m` and assigns `?u := ?m + 1`.
    #[test]
    fn dec_level_does_not_assign_mvars_under_max_or_imax() {
        let base = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default()));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let n_u = chk.st.mk_name_num(prefix, 1);
        let n_v = chk.st.mk_name_num(prefix, 2);
        let lu = chk.st.mk_level_mvar(n_u);
        let lv = chk.st.mk_level_mvar(n_v);
        let max_uv = chk.st.mk_max(lu, lv);
        let imax_uv = chk.st.mk_imax(lu, lv);
        let su = chk.st.mk_succ(lu);
        let sv = chk.st.mk_succ(lv);
        let max_su_sv = chk.st.mk_max(su, sv);
        let mut mctx = MCtx::new(
            0u64.into(),
            0u64.into(),
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: Some(0u64.into()),
                },
                LMVarDecl {
                    level: lv,
                    depth: Some(0u64.into()),
                },
            ],
            [],
            [],
        );
        mctx.ngen = NameGen {
            prefix,
            idx: 10u64.into(),
        };
        chk.ctx.0 = mctx;
        // Under max/imax, assignable mvars must not be assigned.
        assert_eq!(dec_level(&mut chk, max_uv).unwrap(), None);
        assert_eq!(dec_level(&mut chk, imax_uv).unwrap(), None);
        assert_eq!(chk.ctx.mctx().level_value(lu), None);
        assert_eq!(chk.ctx.mctx().level_value(lv), None);
        assert_eq!(chk.ctx.mctx().created_lmvars().count(), 0);
        // `max (succ ?u) (succ ?v)` still decrements cleanly to `max ?u ?v`.
        assert_eq!(dec_level(&mut chk, max_su_sv).unwrap(), Some(max_uv));
        // Top-level bare `?u` assigns `?u := succ ?fresh`.
        let fresh = dec_level(&mut chk, lu).unwrap().expect("decremented ?u");
        let expected = chk.st.mk_succ(fresh);
        assert_eq!(chk.ctx.mctx().level_value(lu), Some(expected));
        assert_eq!(chk.ctx.mctx().created_lmvars().count(), 1);
    }

    /// spec 027 FR20: `checkpointDefEq` runs `processPostponed` on newly postponed level
    /// constraints: resolving them clears them from `postponed`, while a contradiction rolls back
    /// `MCtx` and leaves outer postponed constraints intact.
    #[test]
    fn checkpoint_processes_and_rolls_back_postponed_level_constraints() {
        let base = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&base, &env, StubCtx(MCtx::default()));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let p_u = chk.st.mk_name_from_dotted("u");
        let lp = chk.st.mk_param(p_u);
        let lp1 = chk.st.mk_succ(lp);
        let n1 = chk.st.mk_name_num(prefix, 1);
        let n2 = chk.st.mk_name_num(prefix, 2);
        let lu = chk.st.mk_level_mvar(n1);
        let lv = chk.st.mk_level_mvar(n2);
        let max_uv = chk.st.mk_max(lu, lv);
        let mut mctx = MCtx::new(
            0u64.into(),
            0u64.into(),
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: Some(0u64.into()),
                },
                LMVarDecl {
                    level: lv,
                    depth: Some(0u64.into()),
                },
            ],
            [],
            [],
        );
        mctx.ngen = NameGen {
            prefix,
            idx: 10u64.into(),
        };
        chk.ctx.0 = mctx;
        // Contradictory postponed constraint (`max ?u ?v =?= u` then `?u := u + 1`, `?v := 0`)
        // must fail `checkpointDefEq` and roll back both assignments and `postponed`.
        let ok = crate::defeq::check_point(&mut chk, |chk| {
            assert!(is_level_def_eq(chk, lp, max_uv)?);
            assert_eq!(chk.ctx.mctx().num_postponed(), 1);
            assert!(is_level_def_eq(chk, lu, lp1)?);
            assert!(is_level_def_eq(chk, lv, LevelId::ZERO)?);
            Ok(true)
        })
        .unwrap();
        assert!(!ok);
        assert_eq!(chk.ctx.mctx().level_value(lu), None);
        assert_eq!(chk.ctx.mctx().num_postponed(), 0);
        // Satisfied postponed constraint (`max ?u ?v =?= u` then `?u := u`, `?v := 0`) resolves
        // inside `checkpointDefEq` leaving `postponed` empty.
        let ok = crate::defeq::check_point(&mut chk, |chk| {
            assert!(is_level_def_eq(chk, lp, max_uv)?);
            assert_eq!(chk.ctx.mctx().num_postponed(), 1);
            assert!(is_level_def_eq(chk, lu, lp)?);
            assert!(is_level_def_eq(chk, lv, LevelId::ZERO)?);
            Ok(true)
        })
        .unwrap();
        assert!(ok);
        assert_eq!(chk.ctx.mctx().num_postponed(), 0);
        assert_eq!(chk.ctx.mctx().level_value(lu), Some(lp));
        assert_eq!(chk.ctx.mctx().level_value(lv), Some(LevelId::ZERO));
    }

    /// spec 023 FR79: a constraint is a node, with the step that solves it in it, or that it's postponed.
    #[test]
    fn level_def_eq_traces_its_steps() {
        let store = Store::new().freeze();
        let env = Env::new();
        let mut chk = Checker::with_ctx(&store, &env, LevelOnlyCtx::new(false, false));
        let prefix = chk.st.mk_name_from_dotted("_uniq");
        let u = chk.st.mk_name_from_dotted("u");
        let v = chk.st.mk_name_from_dotted("v");
        let p = chk.st.mk_name_from_dotted("p");
        let lu = chk.st.intern_level(LevelView::MVar(u));
        let lv = chk.st.intern_level(LevelView::MVar(v));
        let lp = chk.st.intern_level(LevelView::Param(p));
        let lp1 = chk.st.mk_succ(lp);
        let max_uv = chk.st.mk_max(lu, lv);
        chk.ctx.mctx = MCtx::new(
            0u64.into(),
            0u64.into(),
            Vec::new(),
            vec![
                LMVarDecl {
                    level: lu,
                    depth: Some(0u64.into()),
                },
                LMVarDecl {
                    level: lv,
                    depth: Some(0u64.into()),
                },
            ],
            std::iter::empty(),
            std::iter::empty(),
        );
        chk.ctx.mctx.ngen = NameGen {
            prefix,
            idx: 1u64.into(),
        };
        let classes = [Class::IsLevelDefEq, Class::LevelStep, Class::LevelStuck];
        chk.ctx.traced.0 = Asked::of(classes, false);
        // `p =?= max ?u ?v` is postponed
        assert!(is_level_def_eq(&mut chk, lp, max_uv).unwrap());
        assert_eq!(chk.ctx.mctx.num_postponed(), 1);
        assert!(matches!(
            std::mem::take(&mut chk.ctx.traced.1).as_slice(),
            [
                Event::NodeBefore(Class::IsLevelDefEq, _),
                Event::Line(Class::LevelStuck, _),
                Event::End(Outcome::Success, _)
            ]
        ));
        // `p + 1 =?= ?u` is solved
        assert!(is_level_def_eq(&mut chk, lp1, lu).unwrap());
        assert_eq!(chk.ctx.mctx.level_value(lu), Some(lp1));
        assert!(matches!(
            chk.ctx.traced.1.as_slice(),
            [
                Event::NodeBefore(Class::IsLevelDefEq, _),
                Event::Line(Class::LevelStep, _),
                Event::End(Outcome::Success, _)
            ]
        ));
    }
}
