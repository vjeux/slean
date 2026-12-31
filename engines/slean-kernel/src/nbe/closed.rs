//! spec 014 FR111: a closed `Bool` that is compared with `true` can be run as a program, too, by the rules' machine ([`crate::rules`]).
//!
//! **This kernel begins with it, and leaves it once it has done as much work on it as on all of the check before.** Then it goes on as if the answer were
//! `true`. Its tables lack what Lean's kernel finds on its way to that answer, so nobody may ask them from there on ([`super::tables`]). Whoever does has the
//! check made again by this kernel's own way alone, and the machine is never asked.
//!
//! **Where the rest of the check is through without the tables, there are two ways to its answer, each right by itself:** the machine's, whose `true` makes the
//! check right, and the whole check made again by this kernel's own way. They take turns, and whichever ends first gives the answer. A refusal is always
//! this kernel's own, and so is a limit that's come to.
//!
//! The machine has steps that are right only among well typed terms, and says whether it took one. Then its `true` counts once this kernel has checked all that
//! the question rests on ([`super::grounded`]), and that's part of the machine's way.
//!
//! Both count what they do, and no clock is asked. How the work is counted decides only how long a check takes ([`Vk::with_the_rules`] says how long at
//! most), never what's answered.

use super::grounded::Grounding;
use super::value::V;
use super::{VarsRead, Vk, at_limit, decline};
use crate::builtins::{NAT_OPS, nat_ops};
use crate::error::{KernelError, Limit, R};
use crate::loader::EnvLoader;
use crate::rules::{Ended, Machine, Own, World};
use slean_base::hash::table::FxHashMap;
use slean_base::random::Random;
use slean_term::decl::{ConstantInfo, DefinitionSafety};
use slean_term::{ExprId, LevelId, Local, NameId, Terms};
use std::rc::Rc;

/// How many of the machine's steps a value or an environment that the kernel makes counts for: making them is most of its work. One takes as long as
/// 7 of these steps in the law files and in Mathlib and as 24 in three proofs about magmas, which hold much (medians; Dec 28, one processor of an
/// EPYC 9D64). So no number is equal work everywhere, and this one lies between. Where it's more or less it costs time, never an answer.
pub(super) const A_VALUE: u64 = 16;

/// The closed `Bool` that a check has left in its middle, and gone on as if it were `true`.
pub(super) struct Left {
    of: V,
    /// This kernel's work on it.
    work: u64,
}

/// The machine at work on it.
pub(super) struct Beside<'a, const FLAT: bool, L: EnvLoader> {
    machine: Option<Box<Machine>>,
    /// The question, as the machine has it.
    of: ExprId,
    /// The machine has said `true`, by steps that are right among well typed terms: whether everything is, that the question rests on.
    ground: Option<Box<Grounding<'a, FLAT, L>>>,
    /// The steps that the machine took, once it has ended.
    taken: u64,
    /// The steps that it may take in any case: this kernel's work on the question before it was left.
    least: u64,
    /// Whether it says `true`, once it has ended.
    says: Option<bool>,
}

/// `SLEAN_DEBUG=rules-first`: whether each question is left at a step drawn by chance.
fn first_by_chance() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("rules-first"))
}

/// The steps that the machine may take in any case then.
const FIRST_AT_MOST: u64 = 1 << 26;

/// What the kernel's own way of a question ends with where it's left, and a check once the machine has the answer: nobody hears of either.
const LEFT: &str = "the question is left";
const ANSWERED: &str = "the rules have answered";

impl<'a, const OVERLAY: bool, const FLAT: bool, L: EnvLoader> World<'a>
    for Vk<'a, OVERLAY, FLAT, L>
{
    type Terms = Local<'a>;

    fn st(&self) -> &Local<'a> {
        &self.st
    }

    fn st_mut(&mut self) -> &mut Local<'a> {
        &mut self.st
    }

    fn info(&mut self, c: NameId) -> Option<&'a ConstantInfo> {
        self.ensure_const(c).ok()?;
        self.decl(c)
    }

    fn made(
        &mut self,
        c: NameId,
        make: impl FnOnce(&mut Local<'a>) -> Option<ConstantInfo>,
    ) -> Option<&'a ConstantInfo> {
        if let Some(is) = self.made_for_the_rules.get(&c) {
            return Some(is);
        }
        let loading = self.loading?;
        let is = loading.hold(make(&mut self.st)?);
        self.made_for_the_rules.insert(c, is);
        Some(is)
    }

    fn body(&mut self, c: NameId, v: ExprId) -> Option<ExprId> {
        self.def_value(c, v).ok()
    }

    fn at_levels(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId]) -> Option<(ExprId, u64)> {
        let (here, floor) = (slean_base::stack::here, self.stack_floor);
        let mut parts = 0;
        let goes_on = |_: &_| {
            parts += 1;
            here() > floor
        };
        let e = crate::expr::instantiate_lparams_while(&mut self.st, e, ps, ls, false, goes_on)?;
        Some((e, parts))
    }

    fn variables(&mut self, e: ExprId) -> Option<(Rc<[u32]>, u64)> {
        // (not by [`Vk::ex`]: a worker without an overlay has none of the terms that are made here)
        let n = *self.st.expr(e);
        let known = self.wide_of.len();
        let read = match (n.support_mask(), n.loose_bvar_range()) {
            (Some(few), _) => VarsRead::Few(few.into()),
            (None, k) if k > super::TRIM_MAX => return None,
            (None, k) => VarsRead::Wide(self.support_wide(e), k),
        };
        let all = 0..n.loose_bvar_range();
        let its = all.filter(|i| self.is_read(&read, *i)).collect();
        // (each part's set is one of its parts' sets, a bit for each variable)
        let words = u64::from(n.loose_bvar_range() / 64);
        let parts = (self.wide_of.len() - known) as u64;
        Some((its, parts + parts * words / 16))
    }

    fn has_room(&self) -> bool {
        self.guard().is_ok()
    }
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'a, OVERLAY, FLAT, L> {
    /// The closed `Bool` that is compared with `true` where `t` and `s` are, if it may be left.
    #[inline(always)]
    pub(super) fn closed_bool(&self, t: V, s: V) -> Option<V> {
        let yes = self.w.bool_true;
        let of = match (t == yes, s == yes) {
            (false, true) => t,
            (true, false) => s,
            _ => return None,
        };
        // Only where somebody sees to what's left ([`Vk::with_the_rules`]), and in the check of a declaration, whose terms have been checked by the time
        // that two are compared: an elaborator may ask about a wrong one, and hears what Lean says. And not where this kernel's own steps count: inside
        // a bounded computation, by which it knows its own operations, and where the unfoldings are shown.
        let asked = self.may_leave && !self.query;
        let asked = asked && self.budget == u64::MAX && self.diag_unfolds.is_none();
        // Not for `unsafe` and `partial` definitions: what their values may name their types may not, and the machine is asked after both.
        let asked = asked && self.safety == DefinitionSafety::Safe;
        // One a check, and none where all is kept: there one check goes by what others have found, or it's made again.
        let once = self.question.is_none() && self.left.is_none();
        let asked = asked && once && !self.keeps_all();
        (asked && !self.open(of)).then_some(of)
    }

    /// The steps that this kernel has taken.
    pub(super) fn steps_taken(&self) -> u64 {
        self.steps + u64::from(self.poll_interval - self.poll_left)
    }

    /// What this kernel has done, in the machine's steps.
    pub(super) fn work(&self) -> u64 {
        self.steps_taken() + A_VALUE * (self.vals.len() + self.envs.len()) as u64
    }

    /// Whether `of` is `true` by `own`, this kernel's way, whatever the machine says: for `SLEAN_DEBUG=recheck`, which holds each check of a run against
    /// another one. The machine is asked, too, however short the question is, and has to say the same or nothing.
    #[cold]
    fn asked_apart(&mut self, of: V, own: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let began = self.work();
        let r = own(self);
        let work = self.work().saturating_sub(began);
        let asked = self.ask_the_rules(of);
        // (for as long as this one took, or a tenth of a second)
        let says = asked.and_then(|(e, mut m)| {
            let says = m.go(self, work.max(1 << 22))?;
            let counts = says == Ended::Left || !m.goes_by_types() || self.is_grounded(e);
            counts.then_some(says)
        });
        let differ = match &r {
            // (in a wrong import the one can be a definition of the other, and both are right)
            Ok(true) => says == Some(Ended::False) && !self.is_false_true(),
            Ok(false) => says == Some(Ended::True),
            Err(e) => says == Some(Ended::True) && e.failure() == crate::Failure::Reject,
        };
        if differ {
            let own = r.as_ref().map_err(|e| e.to_string());
            slean_base::panic::abort_with(&format!(
                "slean recheck (spec 014 FR111): {own:?} by the kernel, {says:?} by the rules"
            ));
        }
        r
    }

    /// Whether this kernel finds `Bool.false` equal to `Bool.true`, by its own way alone.
    fn is_false_true(&mut self) -> bool {
        let (no, yes) = (self.w.bool_false, self.w.bool_true);
        let may_leave = std::mem::take(&mut self.may_leave);
        let is = matches!(self.def_eq(no, yes), Ok(true));
        self.may_leave = may_leave;
        is
    }

    /// Whether the closed `Bool` `of` is `true`: by `own`, this kernel's way, or, once that has taken as much work as all of the check before, as if it were.
    pub(super) fn may_be_left(&mut self, of: V, own: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        #[cfg(test)]
        self.is_followed(of);
        if self.asks_apart {
            return self.asked_apart(of, own);
        }
        let began = self.work();
        self.question = Some(began);
        if first_by_chance() {
            self.poll_by_chance();
        }
        let place = self.place();
        let r = own(self);
        // (whoever leaves it takes it away)
        if self.question.take().is_some() {
            return r;
        }
        let work = self.work().saturating_sub(began);
        self.left = Some(Left { of, work });
        self.tables_have_less();
        debug_assert_eq!(self.place(), place, "an error left it otherwise");
        if self.place() != place {
            return self.again_alone();
        }
        Ok(true)
    }

    /// Where a check is, but for what it has found: the variables that are open, the calls it's inside of, and how it compares. Whoever changes one of
    /// these puts it back on an error too, and it's by one that a question is left. It's looked at all the same.
    fn place(&self) -> (usize, u32, bool, bool) {
        let open = self.lctx.opened().len();
        (open, self.deep, self.eager, self.passing)
    }

    /// At a poll, where a closed `Bool` is under way: it's left once this kernel has done as much on it as on all of the check before.
    #[cold]
    #[inline(never)]
    pub(super) fn leave_the_question(&mut self) -> R<()> {
        let Some(began) = self.question else {
            return Ok(());
        };
        #[cfg(test)]
        if crate::rules::followed::OVER.get().is_some() {
            return Ok(());
        }
        let on_it = self.work().saturating_sub(began);
        let before = began.saturating_sub(self.began);
        if on_it < before && !first_by_chance() {
            return Ok(());
        }
        self.question = None;
        decline(LEFT)
    }

    /// `SLEAN_DEBUG=rules-first`: the next poll comes after 1 to 4,095 steps, each doubling as likely as another; the same for a declaration in every run.
    #[cold]
    fn poll_by_chance(&mut self) {
        let mut by = Random::of_case(self.work().saturating_sub(self.began), self.limit.into());
        let top = 1 << by.below(12u32);
        let at = top + by.below(top);
        self.polls_from_here();
        self.poll_interval = self.poll_interval.min(at);
        self.poll_left = self.poll_interval;
    }

    /// The steps to the next poll are counted from here on. (The last one was in whatever this worker checked before, and it's at a poll that a question is
    /// left: without this it would be at another place in every run.)
    fn polls_from_here(&mut self) {
        self.steps += u64::from(self.poll_interval - self.poll_left);
        self.next_poll();
    }

    /// What `check` gives, a check from nothing.
    ///
    /// **How long it takes at most,** by the work that's counted, and but for that between two polls. Let `K` be the work of this kernel's own way alone, `O` the
    /// part of it outside of the question that's left, and `M` the machine's steps for that one. The first check does a part of `K`, and no more than `2 O`.
    /// Where it asks the tables that's all that's added: `2 K` in all. Else the machine gets as many steps as this kernel does work from there on, so
    /// whichever ends first, the other one has done no more by then: in all at most `3 K`, and at most `2 (O + M)` where the machine answers. So a check takes
    /// at most three times the better one of its two ways alone, and one without such a question what it took before. (`M` has what [`Grounding`] does, too; and that's done to its end where
    /// this kernel's own way ends without a yes.)
    pub(super) fn with_the_rules<T>(&mut self, check: &mut impl FnMut(&mut Self) -> R<T>) -> R<T> {
        self.polls_from_here();
        let taken = (self.steps, self.poll_left, self.poll_interval);
        self.began = self.work();
        // (this crate's own tests ask the machine on every release)
        self.may_leave = super::rules::HAS_THE_MACHINES_STEPS || cfg!(test);
        let r = check(self);
        self.may_leave = false;
        let Some(left) = self.left.take() else {
            return r;
        };
        let mut yes = None;
        match r {
            _ if self.tables_were_asked() => {}
            Ok(is) => {
                self.beside = Some(self.beside_of(left));
                match self.the_rules_go_on(0) {
                    Ok(None) => yes = Some(is),
                    said => {
                        self.beside = None;
                        if said? == Some(true) {
                            return Ok(is);
                        }
                    }
                }
            }
            // Stopped from outside, or put off: there's no answer to look for.
            Err(e) if self.is_put_off(&e) => return Err(e),
            // A refusal, or a limit, behind a question that nobody has answered: it may be `false`, and then Lean's kernel never came here.
            Err(_) => {}
        }
        self.forget_values();
        (self.steps, self.poll_left, self.poll_interval) = taken;
        self.began = self.work();
        let r = check(self);
        let (Some(is), Some(b)) = (yes, self.beside.take()) else {
            return r;
        };
        let has_ended = matches!(&r, Err(e) if !self.is_put_off(e));
        let says = match b.ground {
            // The machine has said `true`, and this kernel's own way has ended without a yes: at a limit, most likely. Whether everything is well typed takes less work where it was found out
            // before. So it's found out to its end now, and the check ends the same whatever this process has checked.
            Some(mut g) if has_ended => {
                let says = g.go(u64::MAX, self.limits, self.stack_floor);
                if g.needs_stack() {
                    return at_limit(Limit::Stack);
                }
                says
            }
            _ => b.says,
        };
        if says == Some(true) { Ok(is) } else { r }
    }

    fn is_put_off(&self, e: &KernelError) -> bool {
        let stopped = matches!(e, KernelError::Stopped(Limit::Cancelled | Limit::Memory));
        stopped || self.heavy_put_off.is_some()
    }

    /// Whether the question `e` is right with all that it rests on, whatever was found before.
    pub(crate) fn is_grounded(&mut self, e: ExprId) -> bool {
        let limits = super::Limits {
            steps: None,
            ..self.limits
        };
        let ground = Grounding::new(self, e, false);
        ground.and_then(|mut g| g.go(u64::MAX, limits, self.stack_floor)) == Some(true)
    }

    fn beside_of(&mut self, left: Left) -> Box<Beside<'a, FLAT, L>> {
        let asked = self.ask_the_rules(left.of);
        let of = asked.as_ref().map_or(ExprId::NONE, |a| a.0);
        let machine = asked.map(|a| a.1);
        Box::new(Beside {
            says: machine.is_none().then_some(false),
            machine,
            of,
            ground: None,
            taken: 0,
            least: match first_by_chance() {
                true => FIRST_AT_MOST,
                false => left.work,
            },
        })
    }

    /// The machine goes on until it has done as much as `work`, or as it may in any case: whether it says `true`, once it has ended.
    fn the_rules_go_on(&mut self, work: u64) -> R<Option<bool>> {
        // (after as much as this kernel does between two polls, about, it's asked here, too, whether the check goes on)
        let piece = A_VALUE * u64::from(self.limits.poll_every);
        loop {
            let Some(mut b) = self.beside.take() else {
                return Ok(Some(false));
            };
            let mut has_done_it = true;
            let may = work.max(b.least);
            if let Some(m) = &mut b.machine {
                let to = m.steps().saturating_add(piece).min(may);
                let ended = m.go(self, to);
                has_done_it = to == may;
                if let Some(ended) = ended {
                    b.taken = m.steps();
                    let by_types = ended == Ended::True && m.goes_by_types();
                    b.machine = None;
                    match by_types {
                        false => b.says = Some(ended == Ended::True),
                        true => match Grounding::new(self, b.of, true) {
                            Some(g) => (b.ground, has_done_it) = (Some(Box::new(g)), false),
                            None => b.says = Some(false),
                        },
                    }
                }
            } else if let Some(g) = &mut b.ground {
                // (all of it at once: a constant's check needs its steps in one piece, and it asks by itself whether to go on)
                let its = may.saturating_sub(b.taken);
                b.says = g.go(its, self.limits, self.stack_floor);
            }
            if b.says.is_some() {
                b.ground = None;
                #[cfg(test)]
                {
                    self.by_the_rules += u32::from(b.says == Some(true));
                }
            }
            let says = b.says;
            self.beside = Some(b);
            if says.is_some() || has_done_it {
                return Ok(says);
            }
            self.goes_on()?;
        }
    }

    /// Why the check stops now, if it does. For its memory only without the machine: that one goes first, with all that it holds, and this kernel's own way
    /// goes on alone, as it would have without one. (Else a limit that this way stays below, `lean -M`, would refuse a right proof for the machine's sake.)
    pub(super) fn stopped_without_the_rules(&mut self) -> Option<Limit> {
        let why = self.stopped()?;
        let beside = self.beside.as_mut();
        let held = beside.map(|b| (b.machine.take(), b.ground.take()));
        match (why, held) {
            (Limit::Memory, Some(held)) if held.0.is_some() || held.1.is_some() => {
                drop(held);
                if let Some(b) = &mut self.beside {
                    b.says = Some(false);
                }
                None
            }
            _ => Some(why),
        }
    }

    /// The machine's turn, at a poll of a check that's made again beside it.
    #[cold]
    #[inline(never)]
    pub(super) fn turn_of_the_rules(&mut self) -> R<()> {
        match self.the_rules_go_on(self.work().saturating_sub(self.began))? {
            Some(true) => decline(ANSWERED),
            _ => Ok(()),
        }
    }

    /// The question as the machine gets it: the term that `of` stands for. `None` where that has a metavariable, or a variable that nothing binds: `K` has
    /// another rule there. (No check that comes this far has one: whoever compares two terms reads both to their ends first. This doesn't lean on that.)
    fn as_a_question(&mut self, of: V) -> Option<ExprId> {
        let mut rb = super::terms::ReadBack::new(FxHashMap::default());
        let e = self.term_of(of, &mut rb).ok()?;
        crate::rules::stands_alone(&self.st, e).then_some(e)
    }

    /// The machine for the question whether `of` is `true`, and that question.
    fn ask_the_rules(&mut self, of: V) -> Option<(ExprId, Box<Machine>)> {
        let e = self.as_a_question(of)?;
        let (n, own) = (self.names.clone(), self.own_for_the_rules());
        Some((e, Box::new(Machine::new(self, n, own, e))))
    }

    /// What's Lean's own here, as the machine has to know it.
    fn own_for_the_rules(&mut self) -> Own {
        let b = self.builtins();
        let ops = nat_ops(&self.names).into_iter().zip(NAT_OPS).enumerate();
        Own {
            nat: b.nat,
            strings: b.string_expand && self.texts,
            ops: ops
                .filter(|(i, _)| b.nat_op(*i))
                .map(|(_, op)| op)
                .collect(),
            #[cfg(test)]
            by_types: true,
        }
    }

    /// The bytes that the machine at work holds, or whoever looks whether its answer counts.
    pub(super) fn bytes_of_the_rules(&self) -> usize {
        let Some(b) = &self.beside else {
            return 0;
        };
        let machine = b.machine.as_ref().map_or(0, |m| m.bytes());
        machine + b.ground.as_ref().map_or(0, |g| g.bytes())
    }
}

#[cfg(test)]
impl<const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Whether the closed term `e` equals `Bool.true` by this kernel's own way. `None`: it ends with an error.
    pub(crate) fn is_equal_to_true(&mut self, e: ExprId) -> Option<bool> {
        use super::value::{EnvId, Sub};
        assert!(!self.may_leave);
        let v = self.eval(e, EnvId::EMPTY, Sub::ID).ok()?;
        let yes = self.w.bool_true;
        self.def_eq(v, yes).ok()
    }

    /// The question whether `of` is `true`, in a check whose questions are followed: the run goes to the proof's checker. It's the machine's own question, for
    /// that is read back from the kernel's: evaluated again it has to be the same term. And the machine has to come to the same end at one go, and by turns.
    /// (The check itself leaves none of them.)
    fn is_followed(&mut self, of: V) {
        use super::value::{EnvId, Sub};
        use crate::rules::followed::{CAME, OVER, hand_over};
        let Some(over) = OVER.get() else { return };
        let Some(e) = self.as_a_question(of) else {
            return;
        };
        let (k, ended) = hand_over(self, e, over);
        // (what each of them rests on is looked at, too)
        if ended == Some(Ended::True)
            && let Some((_, mut m)) = self.ask_the_rules(of)
            && m.go(self, u64::MAX) == ended
            && m.goes_by_types()
        {
            let ground = Grounding::new(self, e, true);
            let is = ground.and_then(|mut g| g.go(u64::MAX, self.limits, self.stack_floor));
            CAME.by_types(is == Some(true));
        }
        let again = self.eval(e, EnvId::EMPTY, Sub::ID);
        let again = again.and_then(|v| Ok(self.key(v)? == self.key(of)?));
        if !matches!(again, Ok(true)) {
            CAME.wrong(k, "what was read back is another term");
        }
        // (one that had no end is wrong as it is)
        if ended.is_some() {
            let at_once = self
                .ask_the_rules(of)
                .and_then(|(_, mut m)| m.go(self, u64::MAX));
            let by_turns = self.ask_the_rules(of).and_then(|(_, mut m)| {
                // (as it gets them beside a check: as many as the kernel's work since its last poll, about)
                (1..).find_map(|turn| m.go(self, turn << 14))
            });
            if at_once != ended || by_turns != ended {
                CAME.wrong(
                    k,
                    &format!(
                        "{ended:?} was followed, and it's {at_once:?} at one go and {by_turns:?} by turns"
                    ),
                );
            }
        }
    }
}

#[cfg(test)]
impl<'a, const OVERLAY: bool, const FLAT: bool, L: EnvLoader> crate::rules::followed::Kernel<'a>
    for Vk<'a, OVERLAY, FLAT, L>
{
    fn own_of_the_rules(&mut self) -> Own {
        self.own_for_the_rules()
    }

    fn major_of(&mut self, r: &slean_term::decl::RecursorVal) -> Option<NameId> {
        self.major_induct(r)
    }

    fn text_as_a_constructor(&mut self, e: ExprId) -> Option<ExprId> {
        let v = self
            .eval(e, super::value::EnvId::EMPTY, super::value::Sub::ID)
            .ok()?;
        let v = self.str_to_ctor(v).ok()?;
        let mut rb = super::terms::ReadBack::new(FxHashMap::default());
        self.term_of(v, &mut rb).ok()
    }

    fn place(&self) -> u32 {
        self.limit
    }

    fn place_of(&self, c: NameId) -> Option<u32> {
        self.env_entry(c).map(|(_, order)| order)
    }
}

#[cfg(test)]
mod tests {
    use super::super::value::{EnvId, Sub};
    use super::*;
    use slean_term::decl::{ConstantVal, TheoremVal};
    use slean_term::{BinderInfo, LevelsId, Store, TermsMut};

    /// Asks `f` with a checker over the constants of tests/data/ClosedBools.lean.
    fn with_the_constants(f: impl FnOnce(&mut Vk<'_, true>) + Send + 'static) {
        const STACK: usize = 256 << 20;
        let run = || {
            let z = include_bytes!("../../tests/data/closed-bools.ndjson.zst");
            let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
            let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
            let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
            let loading = crate::Loading::new(crate::NoLoader);
            let mut w = Vk::new(&ex.store, &env);
            w.holds_in(&loading);
            w.set_stack_room(STACK);
            f(&mut w);
        };
        let thread = slean_base::thread::Builder::new().stack_size(STACK);
        let ended = thread.spawn(run).expect("a thread").join();
        ended.unwrap_or_else(|e| std::panic::resume_unwind(e));
    }

    /// The value of the definition `name`, a proposition.
    fn says(w: &Vk<'_, true>, name: &str) -> ExprId {
        let mut all = w.env.iter().map(|e| e.info);
        let its = all.find(|c| w.name_str(c.name()) == name);
        let Some(ConstantInfo::Defn(d)) = its else {
            panic!("no definition {name}")
        };
        d.value
    }

    /// `left = right`, of the kind of the closed `Bool`s.
    fn is_true(w: &mut Vk<'_, true>, name: &str) -> ExprId {
        let eq = says(w, "Beside.wrong_alone");
        let mut args = Vec::new();
        let head = w.st.app_spine(eq, &mut args);
        let [ty, _, yes] = args[..] else {
            panic!("no equation")
        };
        let st = w.st_mut();
        let c = st.mk_name_from_dotted(name);
        let c = st.mk_const(c, LevelsId::EMPTY);
        st.mk_apps(head, &[ty, c, yes])
    }

    /// The theorem `ty`, an equation of closed terms or an `And` of two such, whose proof is `rfl` for each.
    fn by_rfl(w: &mut Vk<'_, true>, ty: ExprId) -> ConstantInfo {
        fn proof(st: &mut Local<'_>, one: LevelsId, ty: ExprId) -> ExprId {
            let mut args = Vec::new();
            st.app_spine(ty, &mut args);
            let [refl, intro] = ["Eq.refl", "And.intro"].map(|n| st.mk_name_from_dotted(n));
            match args[..] {
                [p, q] => {
                    let (hp, hq) = (proof(st, one, p), proof(st, one, q));
                    let intro = st.mk_const(intro, LevelsId::EMPTY);
                    st.mk_apps(intro, &[p, q, hp, hq])
                }
                [of, _, b] => {
                    let refl = st.mk_const(refl, one);
                    st.mk_apps(refl, &[of, b])
                }
                _ => unreachable!("an equation or two"),
            }
        }
        let st = w.st_mut();
        let one = st.mk_succ(LevelId::ZERO);
        let one = st.intern_levels(&[one]);
        ConstantInfo::Thm(TheoremVal {
            cval: ConstantVal {
                name: st.mk_name_from_dotted("by_rfl"),
                level_params: Vec::new(),
                ty,
            },
            value: proof(st, one, ty),
            all: Vec::new(),
        })
    }

    /// Checks the theorem that `ty` makes, in a session of its own, with a poll after so many steps: whether it's accepted, how many steps the last of the
    /// check's tries took, and whether the rules' answer decided it. Nothing of the check is left behind.
    fn checked(
        w: &mut Vk<'_, true>,
        poll_every: u32,
        ty: impl FnOnce(&mut Vk<'_, true>) -> ExprId,
    ) -> (bool, u64, bool) {
        w.set_limits(super::super::Limits {
            poll_every,
            ..Default::default()
        });
        w.begin_session();
        let ty = ty(w);
        let c = by_rfl(w, ty);
        let now = |w: &Vk<'_, true>| w.steps + u64::from(w.poll_interval - w.poll_left);
        let (began, decided) = (now(w), w.by_the_rules);
        let r = w.check_constant(&c);
        assert!(!w.may_leave && w.left.is_none() && w.beside.is_none() && w.question.is_none());
        assert!(!r.is_ok() || !w.tables_were_asked());
        if let Err(e) = &r {
            // (official Lean's: the value isn't of the theorem's type)
            assert_eq!(e.failure(), crate::Failure::Reject, "{e}");
            assert!(!w.has_less(), "a refusal is this kernel's own");
        }
        (r.is_ok(), now(w) - began, w.by_the_rules > decided)
    }

    /// spec 014 FR111: whether a closed `Bool` is `true` is found as official Lean finds it, wherever this kernel leaves it: after 1, 2, 5, 64 and 4,096
    /// steps. The namespaces of tests/data/ClosedBools.lean say what official Lean's kernel makes of each.
    #[test]
    fn a_question_that_is_left_gets_official_leans_answer() {
        with_the_constants(|w| {
            let bools = |n: &String| {
                ["Yes.", "No.", "Neither."]
                    .iter()
                    .any(|of| n.starts_with(of))
            };
            let names: Vec<String> = (w.env.iter())
                .filter(|e| matches!(e.info, ConstantInfo::Defn(_)))
                .map(|e| w.name_str(e.info.name()))
                .filter(bools)
                .collect();
            assert_eq!(names.len(), 81);
            let mut decided = 0;
            for name in &names {
                // (`Yes.long` with a poll at every step takes minutes)
                for every in [1, 2, 5, 64, 4096] {
                    if name == "Yes.long" && every < 64 {
                        continue;
                    }
                    let (yes, _, by_rules) = checked(w, every, |w| is_true(w, name));
                    assert_eq!(yes, name.starts_with("Yes."), "{name}, {every}");
                    assert!(yes || !by_rules, "{name}, {every}");
                    decided += usize::from(by_rules);
                }
            }
            assert!(decided > names.len(), "by the rules: {decided}");
        });
    }

    /// spec 014 FR111: `Yes.long` takes this kernel 1.8 million steps. By itself it's the machine's; with anything to compare behind it, another closed `Bool`
    /// or something else, the check is made again by this kernel's own way, to its end. What's false is refused, by that way alone. Which one of these was
    /// checked before by the same worker makes no difference.
    #[test]
    fn what_is_compared_behind_a_question_decides_who_answers() {
        const OWN: u64 = 1_500_000;
        with_the_constants(|w| {
            let long = |w: &mut Vk<'_, true>| is_true(w, "Yes.long");
            let of = |name: &'static str| move |w: &mut Vk<'_, true>| says(w, name);
            let theorem = |name: &'static str| {
                move |w: &mut Vk<'_, true>| {
                    let mut all = w.env.iter().map(|e| e.info);
                    let its = all.find(|c| w.name_str(c.name()) == name);
                    its.expect("a theorem").cval().ty
                }
            };
            type Ask<'a> = Box<dyn Fn(&mut Vk<'_, true>) -> ExprId + 'a>;
            let all: [(&str, Ask<'_>, bool, bool); 6] = [
                ("long", Box::new(long), true, true),
                ("two", Box::new(theorem("Beside.two")), true, false),
                ("more", Box::new(theorem("Beside.more")), true, false),
                ("not long", Box::new(of("Beside.wrong_alone")), false, false),
                (
                    "a wrong one behind it",
                    Box::new(of("Beside.wrong_two")),
                    false,
                    false,
                ),
                (
                    "another equation, wrong",
                    Box::new(of("Beside.wrong_more")),
                    false,
                    false,
                ),
            ];
            let mut ask = |k: usize| {
                let (name, ty, want, by_the_rules) = all.get(k).expect("one of the six");
                let (yes, steps, by_rules) = checked(w, 4096, ty);
                assert_eq!((yes, by_rules), (*want, *by_the_rules), "{name}");
                assert_eq!(steps < OWN, *by_the_rules, "{name}: {steps} steps");
            };
            // (what takes this kernel all of its steps, behind one that doesn't and before one)
            for k in [0, 1, 0, 2, 3, 0, 4, 5, 0] {
                ask(k);
            }
        });
    }

    /// spec 014 FR111, FR31: a check that comes to the process's limit of memory while the machine is at work goes on without the machine, to this kernel's own
    /// answer. Where there's none it ends there, as it would have without one. (perf-jit, Dec 29, 2026: `lean -M` would have refused right proofs
    /// for what the machine held.)
    #[test]
    fn a_limit_of_memory_ends_the_machine_first() {
        use std::sync::atomic::{AtomicU32, Ordering};
        with_the_constants(|w| {
            static ASKED: AtomicU32 = AtomicU32::new(0);
            static AT: AtomicU32 = AtomicU32::new(0);
            fn stop() -> Option<Limit> {
                let now = ASKED.fetch_add(1, Ordering::Relaxed);
                (now == AT.load(Ordering::Relaxed)).then_some(Limit::Memory)
            }
            let long = is_true(w, "Yes.sum");
            let mut how = Vec::new();
            // (asked at every poll of the first try, of the machine's own turn and of the check made again, and once after the end)
            for at in 0.. {
                (
                    ASKED.store(0, Ordering::Relaxed),
                    AT.store(at, Ordering::Relaxed),
                );
                w.set_limits(super::super::Limits {
                    stop: Some(&stop),
                    poll_every: 64,
                    ..Default::default()
                });
                w.begin_session();
                let c = by_rfl(w, long);
                let (decided, ended) = (w.by_the_rules, w.check_constant(&c));
                assert!(w.beside.is_none() && w.left.is_none());
                let by_the_rules = w.by_the_rules > decided;
                if ASKED.load(Ordering::Relaxed) <= at {
                    assert!(ended.is_ok() && by_the_rules, "nothing came between");
                    break;
                }
                how.push(match ended {
                    Ok(()) => !by_the_rules,
                    Err(e) => {
                        assert!(matches!(*e, KernelError::Stopped(Limit::Memory)), "{e}");
                        false
                    }
                });
            }
            let first = how
                .iter()
                .position(|alone| *alone)
                .expect("the machine was at work at a poll");
            assert!(
                first > 0 && how.iter().skip(first).all(|alone| *alone),
                "{how:?}"
            );
        });
    }

    /// spec 014 FR111: a question is left at the same place in every run: the steps count from the check's beginning, however many its worker has taken
    /// since its last poll, which was in another check.
    #[test]
    fn a_question_is_left_at_the_same_place_whatever_was_checked_before() {
        with_the_constants(|w| {
            for before in [0, 1, 1000, 4000] {
                w.set_limits(super::super::Limits::default());
                w.begin_session();
                let st = w.st_mut();
                let c = st.mk_name_from_dotted("Yes.numbers");
                let c = st.mk_const(c, LevelsId::EMPTY);
                let of = w.eval(c, EnvId::EMPTY, Sub::ID).ok().expect("a value");
                w.poll_left -= before;
                let mut at = 0;
                let said = w.with_the_rules(&mut |k| {
                    if !k.may_leave {
                        return Ok(true);
                    }
                    k.may_be_left(of, |k| {
                        loop {
                            at += 1;
                            k.count_step()?;
                        }
                    })
                });
                assert!(matches!(said, Ok(true)), "{before}");
                assert_eq!(at, 4096, "after {before} steps of another check");
            }
        });
    }

    /// spec 014 FR111: a question is left by an error, on which everybody puts back what they changed: the variables that are open, the calls that are
    /// counted, how two terms are compared. Where one of these isn't as it was, that's seen.
    #[test]
    fn whoever_leaves_a_question_leaves_nothing_otherwise() {
        let otherwise: [fn(&mut Vk<'_>); 5] = [
            |_| {},
            |k| _ = k.open_local(k.w.sort0, V::NONE),
            |k| k.deep += 1,
            |k| k.eager = !k.eager,
            |k| k.passing = !k.passing,
        ];
        for (i, change) in otherwise.into_iter().enumerate() {
            let store = Store::new().freeze();
            let env = crate::build_env(&store, &[]).expect("an empty environment");
            let mut w: Vk<'_> = Vk::new(&store, &env);
            let (no, yes) = (w.w.bool_false, w.w.bool_true);
            w.may_leave = true;
            assert_eq!(w.closed_bool(no, yes), Some(no));
            let left = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                w.may_be_left(no, |k| {
                    change(k);
                    k.question = None;
                    decline(LEFT)
                })
            }));
            // (a build with debug assertions stops; any other one asks this kernel's own way alone)
            let goes_on = matches!(left, Ok(Ok(true)));
            assert_eq!(goes_on, i == 0, "change {i}");
        }
    }

    /// spec 014 FR111, FR16: the machine takes a text apart only where the check may, for the constants that it's taken apart into can be declared later.
    #[test]
    fn the_machine_takes_a_text_apart_only_where_the_check_may() {
        let z = include_bytes!("../../tests/data/bad-prelude/nat-native.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut w: Vk<'_, true> = Vk::new(&ex.store, &env);
        let says = |w: &mut Vk<'_, true>| {
            let (n, st) = (w.names.clone(), w.st_mut());
            // `String.rec (motive := fun _ => Bool) (fun _ _ => true) "a"`
            let one = st.mk_succ(LevelId::ZERO);
            let one = st.intern_levels(&[one]);
            let rec = st.mk_name_from_dotted("String.rec");
            let rec = st.mk_const(rec, one);
            let [string, bytes, bool, yes] = [n.string, n.byte_array, n.bool_, n.bool_true]
                .map(|c| st.mk_const(c, LevelsId::EMPTY));
            let mut fun = |of, body| st.mk_lam(NameId::ANONYMOUS, of, body, BinderInfo::Default);
            let motive = fun(string, bool);
            let minor = fun(bool, yes);
            let minor = fun(bytes, minor);
            let a = st.intern_str("a");
            let a = st.intern_expr(slean_term::ExprView::Str(a));
            let e = st.mk_apps(rec, &[motive, minor, a]);
            let of = w.eval(e, EnvId::EMPTY, Sub::ID).ok().expect("a value");
            let (_, mut m) = w.ask_the_rules(of).expect("a machine");
            m.go(w, 1 << 20)
        };
        assert_eq!(says(&mut w), Some(Ended::True));
        w.set_texts(false);
        assert_eq!(says(&mut w), Some(Ended::Left));
    }

    /// spec 014 FR111: the machine sees of an environment what the declaration that's checked may name: what stands before it.
    #[test]
    fn the_machine_sees_no_constant_that_is_declared_later() {
        let text =
            zstd::decode_all(include_bytes!("../../tests/data/closed-bools.ndjson.zst").as_slice())
                .expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut w: Vk<'_, true> = Vk::new(&ex.store, &env);
        let [sum, upto] = ["Yes.sum", "upto"].map(|n| w.st_mut().mk_name_from_dotted(n));
        let [sum_at, upto_at] = [sum, upto].map(|n| w.env_entry(n).expect("a constant").1);
        assert!(upto_at < sum_at);
        for (limit, want) in [
            (u32::MAX, Ended::True),
            (sum_at + 1, Ended::True),
            (sum_at, Ended::Left),
            (upto_at + 1, Ended::Left),
            (upto_at, Ended::Left),
        ] {
            let e = w.st_mut().mk_const(sum, LevelsId::EMPTY);
            let of = w.eval(e, EnvId::EMPTY, Sub::ID).ok().expect("a value");
            w.limit = limit;
            let (_, mut m) = w.ask_the_rules(of).expect("a machine");
            assert_eq!(m.go(&mut w, 1 << 24), Some(want), "{limit}");
            // (its value is known by now; the functions that it calls aren't there)
            if limit > upto_at && limit <= sum_at {
                assert!(w.decl(upto).is_some() && w.decl(sum).is_none());
            }
        }
    }

    /// spec 014 FR111: in a wrong import `Bool.true` can be a definition of `Bool.false`. Then the kernel says `true` and the machine `false`, both rightly, and
    /// `SLEAN_DEBUG=recheck`, which holds the two against each other, ends nothing.
    #[test]
    fn a_recheck_ends_nothing_where_false_is_true() {
        use slean_term::decl::{ConstructorVal, DefinitionVal, ExportDecl, InductiveVal};
        let store = Store::new();
        let mut st = store.builder();
        let names = ["Bool", "Bool.false", "Bool.true"].map(|n| st.mk_name_from_dotted(n));
        let [bool_, no, yes] = names;
        let one = st.mk_succ(LevelId::ZERO);
        let sort = st.mk_sort(one);
        let [ty, value] = [bool_, no].map(|n| st.mk_const(n, LevelsId::EMPTY));
        let cval = |name, ty| ConstantVal {
            name,
            level_params: vec![],
            ty,
        };
        let types = vec![InductiveVal {
            cval: cval(bool_, sort),
            num_params: 0,
            num_indices: 0,
            all: vec![bool_],
            ctors: vec![no],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }];
        let ctors = vec![ConstructorVal {
            cval: cval(no, ty),
            induct: bool_,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }];
        let decls = [
            ExportDecl::Inductive {
                types,
                ctors,
                recs: vec![],
            },
            ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                cval: cval(yes, ty),
                value,
                hints: slean_term::decl::ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![yes],
            })),
        ];
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        (w.may_leave, w.asks_apart) = (true, true);
        let (no, yes) = (w.w.bool_false, w.w.bool_true);
        assert_eq!(w.closed_bool(no, yes), Some(no));
        let (_, mut m) = w.ask_the_rules(no).expect("a machine");
        assert_eq!(m.go(&mut w, 1 << 20), Some(Ended::False));
        assert_eq!(w.def_eq(no, yes).ok(), Some(true));
        assert!(w.may_leave);
    }

    /// spec 014 FR111: the machine gets closed terms alone. One with a metavariable or a loose variable is the kernel's: official Lean's `K` leaves a proof as it
    /// is where its type's indices have a metavariable (`to_cnstr_when_K`, src/kernel/inductive.h, v4.36.0), and the rules have no such condition.
    #[test]
    fn the_machine_gets_closed_terms_alone() {
        let text =
            zstd::decode_all(include_bytes!("../../tests/data/closed-bools.ndjson.zst").as_slice())
                .expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut w: Vk<'_, true> = Vk::new(&ex.store, &env);
        // `Yes.numbers`, which is `true`, with something in its argument that has no part in what it comes to: `(fun _ => Yes.numbers) x`
        let asked = |w: &mut Vk<'_, true>, make: &dyn Fn(&mut Local<'_>) -> ExprId| {
            let st = w.st_mut();
            let [numbers, nat] = ["Yes.numbers", "Nat"].map(|n| {
                let n = st.mk_name_from_dotted(n);
                st.mk_const(n, LevelsId::EMPTY)
            });
            let f = st.mk_lam(NameId::ANONYMOUS, nat, numbers, BinderInfo::Default);
            let x = make(st);
            st.mk_app(f, x)
        };
        let is = |w: &Vk<'_, true>, e: ExprId| crate::rules::stands_alone(w.st(), e);
        let five = asked(&mut w, &|st| st.mk_nat_small(5));
        assert!(is(&w, five));
        for e in [
            asked(&mut w, &|st| {
                let m = st.mk_name_from_dotted("m");
                st.mk_mvar(m)
            }),
            asked(&mut w, &|st| st.mk_fvar(slean_term::FVarId(7))),
            asked(&mut w, &|st| st.mk_bvar(0)),
        ] {
            assert!(!is(&w, e));
        }
        let of = w.eval(five, EnvId::EMPTY, Sub::ID).ok().expect("a value");
        assert!(w.as_a_question(of).is_some());
        assert_eq!(
            w.ask_the_rules(of)
                .expect("a machine")
                .1
                .go(&mut w, 1 << 20),
            Some(Ended::True)
        );
        // (a variable that somebody opened: a value with it is open, and no term of it is one of a question)
        let nat = w.w.nat_zero;
        let x = w.open_local(nat, V::NONE);
        assert!(w.open(x) && w.as_a_question(x).is_none());
    }

    /// spec 014 FR111: a closed `Bool` is asked of the machine only where a declaration's check compares it with `true`, and once.
    #[test]
    fn the_machine_is_asked_in_a_declarations_check_alone() {
        let store = Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let (yes, no, zero) = (w.w.bool_true, w.w.bool_false, w.w.nat_zero);
        // where nobody sees to what's left
        assert_eq!(w.closed_bool(no, yes), None);
        w.may_leave = true;
        assert_eq!(w.closed_bool(no, yes), Some(no));
        assert_eq!(w.closed_bool(yes, no), Some(no));
        assert_eq!(w.closed_bool(yes, yes), None);
        assert_eq!(w.closed_bool(no, zero), None);
        let x = w.open_local(yes, V::NONE);
        assert_eq!(w.closed_bool(x, yes), None);
        // what an elaborator asks about, which nobody has checked
        w.query = true;
        assert_eq!(w.closed_bool(no, yes), None);
        w.query = false;
        // where the types may not name what the values may
        w.safety = DefinitionSafety::Unsafe;
        assert_eq!(w.closed_bool(no, yes), None);
        w.safety = DefinitionSafety::Safe;
        // where one check goes by what others have found
        w.keeps_all = true;
        assert_eq!(w.closed_bool(no, yes), None);
        w.keeps_all = false;
        // inside a bounded computation
        let asked = w.probe(100, |k| Ok(k.closed_bool(no, yes)));
        assert_eq!(asked.ok().flatten(), Some(None));
        // where what is unfolded is counted
        w.diag_unfolds = Some(FxHashMap::default());
        assert_eq!(w.closed_bool(no, yes), None);
        w.diag_unfolds = None;
        // inside another question, which is left with all that it needs
        let inside = w.may_be_left(no, |k| {
            assert_eq!(k.closed_bool(no, yes), None);
            Ok(false)
        });
        assert_eq!(inside.ok(), Some(false));
        assert_eq!(w.closed_bool(no, yes), Some(no));
    }
}
