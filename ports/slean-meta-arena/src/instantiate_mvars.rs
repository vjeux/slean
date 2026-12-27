//! `instantiateMVars` with the engine's assignments (`slean_term::form::instantiate_mvars`), and what it keeps
//! from call to call (spec 027 FR25).

use crate::FxHashMap;
use crate::{ArenaCtx, Checker, ensure_level_mvar, ensure_mvar};
use slean_base::names::NameLit;
use slean_term::form::instantiate_mvars::{
    Assignments, Delayed, Pass, first, instantiate_level, second,
};
use slean_term::{
    ExprId, ExprView, LevelId, LevelView, LevelsId, NameId, Terms as _, TermsMut as _,
};
use smallvec::SmallVec;

/// [`inst`]'s memo: each term's instantiation with the generation it holds for
/// ([`crate::MCtx::assign_gen`]), an instantiation recorded as its own (no assigned metavariable is left
/// in it). Meta instantiates the same terms again and again (each `isExprDefEqAux` both sides,
/// for its cache key, nested in the comparison of their parents): within a generation each is
/// worked out once (spec 027 FR25).
#[derive(Default, Debug)]
pub(crate) struct InstMemo {
    generation: u64,
    /// The calls so far.
    call: u32,
    /// What the first pass makes of a term, and whether it leaves a delayed assignment in it for
    /// the second.
    first: FxHashMap<ExprId, Made>,
    /// What the second pass makes of a term of the first's.
    second: FxHashMap<ExprId, Made>,
    /// The terms that Lean's makes in the current call: one for each that comes out as another (spec 001 FR5). (Lean's knows nothing of
    /// the calls before. So a term that's known from one is made again, with what's in it, and counts as one.)
    terms: u64,
}

/// What a pass made of a term, with what it left for the second one.
#[derive(Clone, Copy, Debug)]
struct Made {
    term: ExprId,
    more: bool,
    generation: u64,
    /// The last call that asked.
    call: u32,
}

impl InstMemo {
    /// The most entries the memo keeps before it starts over (stale generations' included).
    const ROOM: usize = 1 << 16;

    /// A call of [`inst`] starts, in `generation`.
    fn begin(&mut self, generation: u64) {
        if self.first.len() > Self::ROOM {
            self.first.clear();
        }
        if self.second.len() > Self::ROOM {
            self.second.clear();
        }
        self.generation = generation;
        self.call = self.call.wrapping_add(1);
        self.terms = 0;
    }

    /// Lets go of everything, and of the maps where they have room for more than `most`.
    pub(crate) fn clear(&mut self, most: usize) {
        if self.first.capacity().max(self.second.capacity()) > most {
            *self = InstMemo::default();
        }
        self.first.clear();
        self.second.clear();
        self.begin(0);
    }

    /// What `pass` makes of `e` in this generation, where it's known, and whether it's from a call before.
    #[inline]
    fn made(&mut self, pass: Pass, e: ExprId) -> Option<(Made, bool)> {
        let made = match pass {
            Pass::First => self.first.get_mut(&e)?,
            Pass::Second => self.second.get_mut(&e)?,
            Pass::Inside => return None,
        };
        if made.generation != self.generation {
            return None;
        }
        let before = made.call != self.call;
        made.call = self.call;
        Some((*made, before))
    }

    /// Notes that; not what depends on arguments.
    #[inline]
    fn note(&mut self, pass: Pass, e: ExprId, r: ExprId, more: bool) -> bool {
        let made = Made {
            term: r,
            more,
            generation: self.generation,
            call: self.call,
        };
        match pass {
            Pass::First => {
                self.first.insert(e, made);
                if r != e {
                    self.first.insert(r, made);
                }
            }
            Pass::Second => {
                self.second.insert(e, made);
            }
            Pass::Inside => return false,
        }
        true
    }
}

/// A call of `instantiateMVars` on the engine's terms.
struct Run<'r, 'c, C: ArenaCtx> {
    chk: &'r mut Checker<'c, C>,
    memo: InstMemo,
    levels: FxHashMap<LevelId, Option<LevelId>>,
    /// Whether it's in the second pass, and whether that saved a value.
    second: bool,
    saved: bool,
    /// How many metavariables' values were saved.
    saves: u64,
}

impl<C: ArenaCtx> Run<'_, '_, C> {
    /// Counts the term that's made of `e`, `r`, where it's another one. (What stands for a metavariable isn't made.)
    #[inline]
    fn count(&mut self, e: ExprId, r: ExprId) {
        if r != e && !matches!(self.chk.st.expr_view(e), ExprView::MVar(_)) {
            self.memo.terms += 1;
        }
    }
}

slean_term::forward_form! {
    impl['r, 'c, C: ArenaCtx] for Run<'r, 'c, C> => chk: Checker<'c, C>;

    fn known(&mut self, name: NameLit) -> NameId {
        C::static_name(self.chk, name)
    }
}

impl<C: ArenaCtx> Assignments for Run<'_, '_, C> {
    type MVar = ExprId;

    fn mvar(&self, e: ExprId) -> ExprId {
        e
    }

    fn value(&mut self, m: ExprId) -> Option<ExprId> {
        ensure_mvar(self.chk, m);
        self.chk.ctx.mctx().value(m)
    }

    fn save(&mut self, m: ExprId, _: ExprId, v: ExprId) {
        self.chk.ctx.mctx_mut().compress(m, v);
        self.saved |= self.second;
        self.saves += 1;
    }

    fn delayed(&mut self, m: ExprId) -> Option<Delayed<Self>> {
        ensure_mvar(self.chk, m);
        let d = self.chk.ctx.mctx().delayed(m)?;
        let var = |&x: &ExprId| match self.chk.st.expr_view(x) {
            ExprView::FVar(x) => x,
            // (Only a program's own `assignDelayedMVar` can name anything else: no variable's number.)
            _ => slean_term::FVarId(u32::MAX),
        };
        Some(Delayed {
            vars: d.fvars.iter().map(var).collect(),
            pending: d.pending,
        })
    }

    fn pending(&mut self, m: ExprId) -> Option<ExprId> {
        ensure_mvar(self.chk, m);
        self.chk.ctx.mctx().delayed(m).map(|d| d.pending)
    }

    fn level_value(&mut self, l: LevelId) -> Option<LevelId> {
        self.chk.mvar_reads += 1;
        if self.chk.ctx.mctx().no_level_assigned() {
            return None;
        }
        ensure_level_mvar(self.chk, l);
        self.chk.ctx.mctx().level_value(l)
    }

    fn save_level(&mut self, l: LevelId, v: LevelId) {
        self.chk.ctx.mctx_mut().compress_level(l, v);
    }

    fn beta_rev(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        let args: SmallVec<[ExprId; 8]> = args.iter().rev().copied().collect();
        crate::beta_rev(self.chk, f, &args, true)
    }

    fn raise(&mut self, i: u32, n: u32) -> u32 {
        i.checked_add(n).expect("a bound variable below 2^32")
    }

    fn map_levels(
        &mut self,
        ls: LevelsId,
        of: fn(&mut Self, LevelId) -> Option<LevelId>,
    ) -> Option<LevelsId> {
        let mut new: Option<SmallVec<[LevelId; 4]>> = None;
        for i in (0..self.chk.st.levels(ls).len()).rev() {
            let l = self.chk.st.levels(ls)[i];
            if let Some(r) = of(self, l) {
                new.get_or_insert_with(|| self.chk.st.levels(ls).into())[i] = r;
            }
        }
        new.map(|new| self.chk.st.intern_levels(&new))
    }

    /// (A store has each term once: any can be met again, in this call or in one after it.)
    fn shared(&self, _: ExprId) -> bool {
        true
    }

    #[inline]
    fn made(&mut self, pass: Pass, e: ExprId) -> Option<(ExprId, bool)> {
        let (known, before) = self.memo.made(pass, e)?;
        if before {
            self.count(e, known.term);
        }
        Some((known.term, known.more))
    }

    #[inline]
    fn note(&mut self, pass: Pass, e: ExprId, r: ExprId, more: bool) -> bool {
        self.count(e, r);
        self.memo.note(pass, e, r, more)
    }

    #[inline]
    fn made_level(&mut self, l: LevelId) -> Option<Option<LevelId>> {
        self.levels.get(&l).copied()
    }

    /// (Only where two levels come together can one be met twice.)
    #[inline]
    fn note_level(&mut self, l: LevelId, r: Option<LevelId>) {
        if let LevelView::Max(..) | LevelView::IMax(..) = self.chk.st.level_view(l) {
            self.levels.insert(l, r);
        }
    }
}

/// `instantiateMVars e` with the context's assignments: an assigned head is beta-reduced with
/// its arguments (C++ `apply_beta` with zeta, metadata not preserved), as Meta's is, and
/// universes are instantiated as by [`inst_level`].
pub fn inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    if chk.ctx.mctx().nothing_assigned() || !chk.st.expr(e).has_mvar() {
        return e;
    }
    chk.ctx.called(crate::beats::INSTANTIATE);
    let m = chk.ctx.mctx_mut();
    let mut memo = std::mem::take(&mut m.inst_memo);
    memo.begin(m.assign_gen);
    let mut run = Run {
        chk,
        memo,
        levels: FxHashMap::default(),
        second: false,
        saved: false,
        saves: 0,
    };
    let (mut r, more) = first(&mut run, e);
    if more {
        run.second = true;
        r = second(&mut run, r);
    }
    let Run {
        chk,
        memo,
        saved,
        saves,
        ..
    } = run;
    chk.ctx.made(memo.terms);
    chk.ctx.called(crate::beats::INSTANTIATE_SAVED * saves);
    let m = chk.ctx.mctx_mut();
    // (a pending metavariable's value saved now can be all another one's lacked)
    m.assign_gen += u64::from(saved);
    m.inst_memo = memo;
    r
}

/// What a trace shows of `e`: its instantiation, no value saved (`MessageData` instantiates in a
/// metavariable context of its own).
pub fn inst_shown<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let before = chk.ctx.mctx().checkpoint();
    let r = inst(chk, e);
    chk.ctx.mctx_mut().rollback(before);
    r
}

/// `instantiateLevelMVars l` with the context's universe assignments.
pub fn inst_level<C: ArenaCtx>(chk: &mut Checker<'_, C>, l: LevelId) -> LevelId {
    if !chk.st.level(l).has_mvar() {
        return l;
    }
    chk.mvar_reads += 1;
    if chk.ctx.mctx().no_level_assigned() {
        return l;
    }
    let mut run = Run {
        chk,
        memo: InstMemo::default(),
        levels: FxHashMap::default(),
        second: false,
        saved: false,
        saves: 0,
    };
    instantiate_level(&mut run, l)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR25: what a term was instantiated to holds in its generation, and is its own instantiation; spec 001 FR5: it says
    /// whether it's from a call before, at the first question of a call.
    #[test]
    fn an_instantiation_holds_for_its_generation() {
        let (m, ty) = (ExprId(7), ExprId(9));
        let mut memo = InstMemo::default();
        memo.begin(3);
        assert!(memo.note(Pass::First, m, ty, true));
        let made = |memo: &mut InstMemo, e| {
            let (r, before) = memo.made(Pass::First, e)?;
            Some((r.term, r.more, before))
        };
        let both = |memo: &mut InstMemo| [m, ty].map(|e| made(memo, e));
        assert_eq!(both(&mut memo), [Some((ty, true, false)); 2]);
        assert!(memo.made(Pass::Second, m).is_none());
        assert!(!memo.note(Pass::Inside, m, ty, false));
        memo.begin(4);
        assert_eq!(both(&mut memo), [None; 2]);
        memo.begin(3);
        assert_eq!(both(&mut memo), [Some((ty, true, true)); 2]);
        assert_eq!(both(&mut memo), [Some((ty, true, false)); 2]);
        memo.clear(1 << 10);
        assert_eq!(both(&mut memo), [None; 2]);
    }
}
