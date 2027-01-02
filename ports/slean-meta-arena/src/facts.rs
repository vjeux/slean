//! What the engine knows of reductions, types and functions' arguments (spec 027 FR43), and how it comes to
//! know it.
//!
//! There are two memories for them. Meta's caches are Lean's objects, whose keys leave out what an answer can
//! depend on: an option, `maxRecDepth`, a caller's `canUnfold?` predicate. What's there stays whatever is set
//! since. The other is [`Facts`], the engine's, in front of them. They can't disagree:
//!
//! - **One key** ([`FactKey`]), made here alone: the term, all of Meta's configuration and what of the
//!   environment is in view ([`Rules`]), and the local context where the term has variables. The table itself
//!   belongs to a term store and to an environment, and ends with them. Within a question it's Meta's own key: so
//!   an answer that Meta's caches have is found wherever Meta finds it.
//! - **Two ways to end** ([`Answer`]). A [`Fact`] rests on its key alone, and answers later questions too. A
//!   [`Read`] read something the key doesn't say: it answers its own question, and only Meta's caches give it to
//!   the next. [`Checker::answer`] says which it is, from what the computation read, and the table takes nothing
//!   else.
//! - **A `Read` that Meta doesn't keep holds where it was found:** a question changes three settings of
//!   `Meta.Context` while it runs (it searches an instance, say), and Lean works out a `whnfCore`, and the `whnf`
//!   of a term with variables, again in each. So their keys have them ([`Rules::SETTINGS`]); Meta's have not.
//! - **One mark** says that Meta's caches have the answer too ([`Facts::find_metas`]): where Lean takes a name
//!   from the generator, or counts, on a miss of theirs, only such an answer is a hit.
//!
//! An answer comes with what it took, and [`Checker::take_again`] gives that back where Lean would work it out
//! again. With `SLEAN_DEBUG=recheck` each lasting fact that a question uses is worked out once more, from nothing
//! ([`Checker::recheck`]).

use std::rc::Rc;

use crate::checker::Checker;
use crate::ctx::{Effects, ReduceCtx, Spent, UnkeyedReads};
use crate::funinfo::FunInfo;
use crate::{Config, FxHashMap, FxHashSet, R};
use slean_term::{ExprId, Terms as _};

/// What a reduction goes by besides its term and its variables: all of Meta's configuration, whether the
/// environment shows only what is exported, and whether a predicate of the caller's says what unfolds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Rules(u32);

impl Rules {
    /// The rules of `config`, the whole environment in view and no predicate.
    pub fn of(config: &Config) -> Rules {
        Rules(config.lean_key() as u32 | config.settings_key() << Self::SETTINGS.trailing_zeros())
    }

    /// The same, where the environment shows only what is exported.
    pub fn exporting(self, exporting: bool) -> Rules {
        Rules(self.0 | u32::from(exporting) << 25)
    }

    /// The same, under a predicate of the caller's or not. Nothing says which predicate, so what is found
    /// under one is its question's.
    pub fn under_a_predicate(self, custom: bool) -> Rules {
        Rules(self.0 | if custom { Self::PREDICATE } else { 0 })
    }

    const PREDICATE: u32 = 1 << 26;
    /// [`Config::settings_key`]
    const SETTINGS: u32 = 31 << 27;
}

/// What an answer of the engine's is kept by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactKey {
    term: ExprId,
    /// The local context whose `let` variables the term's reduction goes by ([`Checker::context`]); 0 for the
    /// question's own, and where the term has none. And [`FactKey::OPEN`]. (v4.37's rules fill their 32 bits.)
    context: u32,
    rules: Rules,
}

impl std::hash::Hash for FactKey {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(u64::from(self.context) << 32 | u64::from(self.term.raw()));
        h.write_u32(self.rules.0);
    }
}

impl FactKey {
    /// The term has a variable or a metavariable, whose number another question gives to another.
    const OPEN: u32 = 1 << 31;

    /// The key of `e`'s reductions where Meta doesn't keep them.
    #[inline]
    pub(crate) fn reduction<C: ReduceCtx>(chk: &Checker<'_, C>, e: ExprId) -> FactKey {
        let n = chk.st.expr(e);
        let context = match chk.context {
            0 => 0,
            c if n.has_fvar() || n.has_expr_mvar() => c,
            _ => 0,
        };
        debug_assert_eq!(context & Self::OPEN, 0, "a question's local contexts");
        let open = n.has_fvar() || n.has_mvar();
        FactKey {
            term: e,
            context: context | if open { Self::OPEN } else { 0 },
            rules: chk.ctx.rules(),
        }
    }

    /// The key of `e`'s type and of what is known of its arguments, which Meta's caches keep whatever the local
    /// context (spec 027 FR55).
    #[inline]
    pub(crate) fn typing<C: ReduceCtx>(chk: &Checker<'_, C>, e: ExprId) -> FactKey {
        let key = Self::reduction(chk, e).of_metas();
        FactKey {
            context: key.context & Self::OPEN,
            ..key
        }
    }

    /// The key of `e`'s type where Meta infers each anew (`cacheInferType := false`).
    #[inline]
    pub(crate) fn typing_anew<C: ReduceCtx>(chk: &Checker<'_, C>, e: ExprId) -> FactKey {
        FactKey {
            context: u32::MAX,
            ..Self::reduction(chk, e).of_metas()
        }
    }

    /// The key of the type of the closed `e` where its universe parameters are metavariables: `Meta` infers it anew each time.
    pub(crate) fn typing_at_levels<C: ReduceCtx>(chk: &Checker<'_, C>, e: ExprId) -> FactKey {
        FactKey {
            context: !Self::OPEN - 1,
            ..Self::reduction(chk, e)
        }
    }

    /// The same as Meta's caches have it, whatever the settings.
    #[inline]
    pub(crate) fn of_metas(self) -> FactKey {
        FactKey {
            rules: Rules(self.rules.0 & !Rules::SETTINGS),
            ..self
        }
    }

    /// Whether a later question can ask by the same key.
    #[inline]
    fn lasts(self) -> bool {
        self.context & Self::OPEN == 0 && self.rules.0 & Rules::PREDICATE == 0
    }

    /// Whether the key says all settings: how deep a pending instance is has only so much room.
    #[inline]
    fn says_all(self) -> bool {
        const DEEP: u32 = Config::DEEP << 29;
        self.rules.0 & DEEP != DEEP
    }
}

/// What an answer took: the names of the generator, the heartbeats, and the frames of Meta's recursion inside it
/// ([`Checker::count_frames`]; the most there is room for stands for any more). And in the names' highest bits
/// what it read that its key doesn't say ([`UnkeyedReads::since`]), and whether it emptied `isDefEq`'s caches.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Took {
    names: u32,
    /// The heartbeats' low and high halves, 48 bits, and the frames'.
    beats: u32,
    beats_high: u16,
    frames: u16,
}

impl Took {
    /// What was read.
    const READS: u32 = UnkeyedReads::ANY | UnkeyedReads::INSTANCES;
    /// It emptied `isDefEq`'s caches ([`Effects::emptied`]).
    const EMPTIED: u32 = 1 << 28;
    /// What there is room for below that and what was read.
    const MOST_NAMES: u32 = !(Self::READS | Self::EMPTIED);

    /// Nothing: an answer of Meta's cache, which read who knows what.
    const FROM_META: Took = Took {
        names: UnkeyedReads::ANY,
        beats: 0,
        beats_high: 0,
        frames: 0,
    };

    fn new(effects: Effects, reads: u32, heartbeats: u64, frames: u32) -> Took {
        let heartbeats = heartbeats.min((1 << 48) - 1);
        let names = effects.names.min(Self::MOST_NAMES.into()) as u32;
        let emptied = if effects.emptied == 0 {
            0
        } else {
            Self::EMPTIED
        };
        Took {
            names: names | emptied | reads,
            beats: heartbeats as u32,
            beats_high: (heartbeats >> 32) as u16,
            frames: frames.min(u16::MAX.into()) as u16,
        }
    }

    #[inline(always)]
    fn effects(self) -> Effects {
        Effects {
            names: u64::from(self.names & Self::MOST_NAMES),
            emptied: u64::from(self.names & Self::EMPTIED != 0),
        }
    }

    #[inline(always)]
    fn reads(self) -> u32 {
        self.names & Self::READS
    }

    #[inline(always)]
    fn heartbeats(self) -> u64 {
        u64::from(self.beats_high) << 32 | u64::from(self.beats)
    }

    #[inline(always)]
    pub(crate) fn frames(self) -> u32 {
        match self.frames {
            u16::MAX => u32::MAX,
            frames => frames.into(),
        }
    }
}

/// An answer that is kept, with what it took.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Kept<V> {
    pub(crate) value: V,
    pub(crate) took: Took,
    /// The view of Meta's caches that has it too ([`Facts::view`]), or 0. Of a reduction that Lean makes again each time: the view
    /// of the types ([`Facts::types`]) in which it takes as many names, or 0 for every one ([`Checker::names_hold`]).
    metas: u32,
}

impl<V> Kept<V> {
    /// Whether it holds under every setting: it read none.
    #[inline]
    fn of_any_setting(&self) -> bool {
        self.took.reads() & UnkeyedReads::OPTION == 0
    }
}

/// What `t` has for `key`: found under the same settings, or without reading any.
#[inline]
fn held<V>(t: &FxHashMap<FactKey, Kept<V>>, key: FactKey) -> Option<&Kept<V>> {
    t.get(&key).or_else(|| {
        let usual = key.of_metas();
        if usual == key {
            return None;
        }
        t.get(&usual).filter(|k| k.of_any_setting())
    })
}

/// An answer that rests on its key alone.
pub(crate) struct Fact<V>(V, Took);

/// An answer that read something its key doesn't say.
pub(crate) struct Read<V>(V, Took);

/// How a computation ends, for the table: [`Checker::answer`]'s to say.
pub(crate) enum Answer<V> {
    Fact(Fact<V>),
    Read(Read<V>),
}

impl<V> Answer<V> {
    /// `value` as Meta's caches have it: found once under who knows which options.
    pub(crate) fn of_metas_cache(value: V) -> Answer<V> {
        Answer::Read(Read(value, Took::FROM_META))
    }

    /// The same with `f` of the value.
    pub(crate) fn map<T>(self, f: impl FnOnce(V) -> T) -> Answer<T> {
        match self {
            Answer::Fact(Fact(value, took)) => Answer::Fact(Fact(f(value), took)),
            Answer::Read(Read(value, took)) => Answer::Read(Read(f(value), took)),
        }
    }

    fn apart(self) -> (V, Took) {
        match self {
            Answer::Fact(Fact(value, took)) | Answer::Read(Read(value, took)) => (value, took),
        }
    }
}

/// Which reads make a computation's answer a [`Read`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unkeyed {
    /// An option. (Who says what unfolds is in the rules.)
    Options,
    /// An option, or whether something unfolds: Meta's cache has the same key whoever says it, so it may have
    /// another answer.
    All,
}

/// The counts at the start of a computation whose answer is kept.
#[derive(Clone, Copy)]
pub(crate) struct Meter {
    effects: Option<(Effects, Effects)>,
    /// The thread's heartbeats, and [`Checker::cached_beats`].
    pub(crate) beats: (u64, u64),
    /// [`Checker::mvar_reads`]
    pub(crate) mvar_reads: u64,
    unkeyed: UnkeyedReads,
    /// [`Checker::types_asked`] and [`Facts::types`]
    types: (u64, u32),
}

impl<C: ReduceCtx> Checker<'_, C> {
    pub(crate) fn meter(&self) -> Meter {
        Meter {
            effects: self.ctx.effects(),
            beats: (self.ctx.heartbeats(), self.cached_beats),
            mvar_reads: self.mvar_reads,
            unkeyed: self.ctx.unkeyed_reads(),
            types: (self.types_asked, self.facts.types),
        }
    }

    /// For how long a reduction made since `m` takes as many names as it says, where Lean makes it again: for good (0), or while
    /// Meta's caches are those of the view given. The types that it asked for took none, as Meta's `inferType` cache had them or has
    /// them since; and v4.37's can lose an entry (`BudgetedCache`), whose names Lean then takes again. Where one was lost since `m`,
    /// that view is gone.
    pub(crate) fn names_hold(&self, m: &Meter) -> u32 {
        let (asked, types) = m.types;
        if self.types_asked == asked { 0 } else { types }
    }

    /// Whether the kept reduction `k` takes as many names as it says ([`Checker::names_hold`]).
    #[inline]
    pub(crate) fn has_its_names(&mut self, k: &Kept<ExprId>) -> bool {
        if k.metas == 0 {
            return true;
        }
        self.types_asked += 1;
        k.metas == self.facts.types
    }

    /// `value`, found since `m`: with what it took (`again`, the effects that a hit has again, [`Checker::effects_since`],
    /// and `frames`), and as what it rests on, by `unkeyed`. Effects that a hit doesn't have were there since Meta's caches
    /// lacked something, this answer or one inside it. They may lack it again: so that's another read of what the key
    /// doesn't say.
    pub(crate) fn answer<V>(
        &self,
        m: &Meter,
        value: V,
        again: Effects,
        frames: u32,
        unkeyed: Unkeyed,
    ) -> Answer<V> {
        let reads = self.ctx.unkeyed_reads().since(m.unkeyed);
        let took = Took::new(again, reads, self.beats_again(m), frames);
        let rests = match unkeyed {
            Unkeyed::Options => UnkeyedReads::OPTION,
            Unkeyed::All => UnkeyedReads::ANY,
        } | UnkeyedReads::INSTANCES;
        let whole = self.effects_since(m).0 == again && again.names <= Took::MOST_NAMES.into();
        match (reads & rests, whole) {
            (0, true) => Answer::Fact(Fact(value, took)),
            _ => Answer::Read(Read(value, took)),
        }
    }

    /// Whether an instance was searched for since `m`. What was found then is right for the local instances that were there, which no
    /// key says, so an answer that Meta doesn't keep isn't kept here either: below the next binder there can be another one.
    pub(crate) fn asked_for_instances(&self, m: &Meter) -> bool {
        self.ctx.unkeyed_reads().since(m.unkeyed) & UnkeyedReads::INSTANCES != 0
    }

    /// Meta's caches have what was worked out since `m` from here on: a computation around it that's done again finds it there, and
    /// spends none of its heartbeats again.
    pub(crate) fn kept_by_meta(&mut self, m: &Meter) {
        self.cached_beats = m.beats.1 + self.ctx.heartbeats().saturating_sub(m.beats.0);
    }

    /// The heartbeats counted since `m` that a recomputation spends again: all but those of the computations
    /// Meta caches since ([`Checker::cached_beats`]), spec 001 FR5.
    fn beats_again(&self, m: &Meter) -> u64 {
        let spent = self.ctx.heartbeats().saturating_sub(m.beats.0);
        spent.saturating_sub(self.cached_beats.saturating_sub(m.beats.1))
    }

    /// What the computation since `m` did besides answering, and what of it a recomputation does again: all but what was for
    /// Meta's caches, which have it next time.
    ///
    /// Of the names a [`Took`] has room for so many, which stand for any more: where every hit takes its names again (a term
    /// with variables, `whnfCore`), their number doubles at each level of a term that uses what is below twice. Without its
    /// answer such a term would be reduced as often. (Names are passed over by it, fewer than there were. What the generator
    /// gives next is new all the same: its own number only goes up.)
    pub(crate) fn effects_since(&self, m: &Meter) -> (Effects, Effects) {
        let Some(((then, kept_then), (now, kept))) = m.effects.zip(self.ctx.effects()) else {
            return Default::default();
        };
        let all = now.since(then);
        (all, all.since(kept.since(kept_then)))
    }

    /// Whether a recomputation takes the names that [`Checker::effects_since`] says. Something that Meta's caches keep can have
    /// been worked out inside the computation since `m` and have emptied `isDefEq`'s caches there: what they had was then found
    /// once more. From now on it's known and empties nothing, so the next computation takes fewer names, and that one's answer
    /// is the one to keep.
    pub(crate) fn takes_the_same_again(&self, m: &Meter) -> bool {
        let (all, again) = self.effects_since(m);
        all.emptied == again.emptied
    }

    /// A kept answer is used that took `took`: what it read is noted, and where Lean works it out again, its
    /// effects (`effects`) and heartbeats (`heartbeats`, a step that may end the question) are there again.
    #[inline]
    pub(crate) fn take_again(&mut self, took: Took, effects: bool, heartbeats: bool) -> R<()> {
        self.ctx.note_unkeyed(took.reads());
        if effects && took.effects() != Effects::default() {
            self.ctx.repeat(took.effects());
        }
        if heartbeats && took.heartbeats() != 0 {
            C::check_whnf(self, Spent::Again(took.heartbeats()))?;
        }
        Ok(())
    }
}

impl<'a, C: ReduceCtx> Checker<'a, C> {
    /// Under `SLEAN_DEBUG=recheck`, what is known by `key` is found again by `k`, once, by a checker that knows
    /// nothing, and another answer panics. Only a lasting fact is: what is the question's own may rest on
    /// something that has changed since.
    #[inline(always)]
    pub(crate) fn recheck(
        &mut self,
        asked: Asked,
        key: FactKey,
        k: impl FnOnce(&mut Self) -> R<ExprId>,
    ) {
        let key = key.of_metas();
        if self.facts.rechecked.is_some()
            && let Some(known) = self.facts.lasting.terms[asked as usize].get(&key)
            && let known = known.value
            && let Some(again) = self.from_nothing((key, Some(asked), 0), k)
        {
            assert!(
                again == known,
                "slean recheck: {asked:?} of {} by {:?} is known as {}, and is {}",
                self.pp(key.term),
                key.rules,
                self.pp(known),
                self.pp(again),
            );
        }
    }

    /// [`Checker::recheck`], of a function's arguments.
    #[inline(always)]
    pub(crate) fn recheck_fun_info(
        &mut self,
        key: FactKey,
        n: u32,
        k: impl FnOnce(&mut Self) -> R<Rc<FunInfo>>,
    ) {
        if self.facts.rechecked.is_some()
            && let Some(known) = self.facts.lasting.fun_info.get(&(key, n))
            && let known = known.value.clone()
            && let Some(again) = self.from_nothing((key, None, n), k)
        {
            assert!(
                known == again,
                "slean recheck: the arguments of {} by {:?} are known as {known:?}, and are {again:?}",
                self.pp(key.term),
                key.rules,
            );
        }
    }

    /// What `k` answers where nothing is known, the first time that `what` is asked: `None` later, and where it
    /// gets to no answer.
    #[cold]
    fn from_nothing<T>(&mut self, what: Rechecked, k: impl FnOnce(&mut Self) -> R<T>) -> Option<T> {
        if !self.facts.rechecked.as_mut()?.insert(what) {
            return None;
        }
        self.knowing_nothing(k).ok()
    }

    /// What `k` answers where nothing is known, and nothing of it is known afterwards. Whoever counts anything doesn't see that
    /// it was asked.
    pub(crate) fn knowing_nothing<T>(&mut self, k: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let nothing = Facts {
            rechecked: None,
            ..Facts::default()
        };
        let known = std::mem::replace(&mut self.facts, Box::new(nothing));
        let unfolded = std::mem::take(&mut self.unfold_cache);
        let counts = self.counts.take();
        let depth = (self.rec_depth, self.max_rec_depth, self.deepest);
        (self.rec_depth, self.max_rec_depth) = (0, u32::MAX);
        let (beats, reads) = (self.cached_beats, self.mvar_reads);
        let again = C::aside(self, k);
        (self.cached_beats, self.mvar_reads) = (beats, reads);
        (self.rec_depth, self.max_rec_depth, self.deepest) = depth;
        self.counts = counts;
        self.unfold_cache = unfolded;
        self.facts = known;
        again
    }
}

/// A fact found again: what a term was asked for, or, of a function, what is known of so many arguments.
type Rechecked = (FactKey, Option<Asked>, u32);

/// What a term is asked for whose answer is a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Asked {
    /// `whnfCore`
    WhnfCore = 0,
    /// `whnf`
    Whnf = 1,
    /// `inferType` ([`crate::infer`]), of a term without metavariables, none in its type either
    /// (`Meta.Cache.inferType`).
    Type = 2,
}

/// One lifetime's answers.
#[derive(Default)]
struct Table {
    terms: [FxHashMap<FactKey, Kept<ExprId>>; 3],
    /// `getFunInfoNArgs` ([`crate::funinfo`]) by function and number of arguments (`Meta.Cache.funInfo`).
    fun_info: FxHashMap<(FactKey, u32), Kept<Rc<FunInfo>>>,
}

impl Table {
    /// Empties it, its room kept where that isn't more than `room`.
    fn empty(&mut self, room: usize) {
        for t in &mut self.terms {
            empty(t, room);
        }
        empty(&mut self.fun_info, room);
    }
}

/// Empties `t`, its room kept where that isn't more than `room` (emptying it costs its room).
fn empty<K, V>(t: &mut FxHashMap<K, V>, room: usize) {
    if t.capacity() > room {
        *t = FxHashMap::default();
    } else {
        t.clear();
    }
}

/// What the engine knows, of one term store and in one environment.
pub struct Facts {
    /// The facts about closed terms, for later questions too.
    lasting: Table,
    /// The question's own: its [`Read`]s, and all about a term with variables, which are numbered per question.
    question: Table,
    /// Whether a term without variables has an answer in `question`.
    closed_reads: bool,
    /// The number of Meta's caches as the question has them now, never 0: another when a question starts, and
    /// when code of Lean's has left others.
    view: u32,
    /// The same of its `inferType` cache, and for as long as that hasn't lost an entry either.
    types: u32,
    /// spec 027 FR32: `whnf` of terms with metavariables, each with the state it holds for
    /// ([`ReduceCtx::reduction_generation`]).
    at_state: FxHashMap<FactKey, ([u64; 3], Kept<ExprId>)>,
    /// The lasting facts that [`Checker::recheck`] has found again, where it does.
    rechecked: Option<Box<FxHashSet<Rechecked>>>,
}

impl Default for Facts {
    fn default() -> Self {
        Facts {
            lasting: Table::default(),
            question: Table::default(),
            closed_reads: false,
            view: 1,
            types: 1,
            at_state: FxHashMap::default(),
            rechecked: slean_base::rechecking().then(Box::default),
        }
    }
}

/// The most results [`Facts::at_state`] keeps before it starts again.
const AT_STATE_ROOM: usize = 1 << 16;
/// The largest room a table of the question's keeps for the next one.
const QUESTION_ROOM: usize = 1 << 12;
/// The largest room a table of lasting facts may have after a question: a larger one starts again.
const LASTING_ROOM: usize = 1 << 17;

impl Facts {
    /// Facts that are found again when they are used, as under `SLEAN_DEBUG=recheck`.
    pub fn rechecked() -> Facts {
        Facts {
            rechecked: Some(Box::default()),
            ..Facts::default()
        }
    }

    /// The answer known by `key`.
    #[inline]
    pub(crate) fn find(&self, asked: Asked, key: FactKey) -> Option<Kept<ExprId>> {
        let at = asked as usize;
        if key.lasts() {
            if let Some(k) = self.lasting.terms[at].get(&key.of_metas()) {
                return Some(*k);
            }
            if !self.closed_reads {
                return None;
            }
        }
        held(&self.question.terms[at], key).copied()
    }

    /// The answer known by `key` that Meta's caches have too, as far as the question has asked them.
    #[inline]
    pub(crate) fn find_metas(&self, asked: Asked, key: FactKey) -> Option<Kept<ExprId>> {
        let at = asked as usize;
        let tables = [&self.lasting, &self.question].into_iter();
        let mut found = tables.filter_map(|t| t.terms[at].get(&key));
        found.find(|k| k.metas == self.view).copied()
    }

    /// Keeps `answer` by `key`; `metas`: Meta's caches have it too.
    pub(crate) fn keep(&mut self, asked: Asked, key: FactKey, answer: Answer<ExprId>, metas: bool) {
        self.keep_in(asked, key, answer, if metas { self.view } else { 0 });
    }

    /// Keeps `answer` by `key`, with the view `metas` ([`Kept::metas`]).
    pub(crate) fn keep_in(
        &mut self,
        asked: Asked,
        key: FactKey,
        answer: Answer<ExprId>,
        metas: u32,
    ) {
        let Some((table, key, _)) = self.place(key, &answer, false) else {
            return;
        };
        let (value, took) = answer.apart();
        let kept = Kept { value, took, metas };
        table.terms[asked as usize].insert(key, kept);
    }

    /// [`Facts::find`], of a function's arguments.
    #[inline]
    pub(crate) fn find_fun_info(&self, key: FactKey, n: u32) -> Option<Kept<Rc<FunInfo>>> {
        let lasting = key.lasts().then(|| self.lasting.fun_info.get(&(key, n)));
        let found = lasting.flatten();
        found
            .or_else(|| self.question.fun_info.get(&(key, n)))
            .cloned()
    }

    /// [`Facts::find_metas`], of a function's arguments.
    #[inline]
    pub(crate) fn metas_fun_info(&self, key: FactKey, n: u32) -> Option<Kept<Rc<FunInfo>>> {
        let tables = [&self.lasting, &self.question].into_iter();
        let mut found = tables.filter_map(|t| t.fun_info.get(&(key, n)));
        found.find(|k| k.metas == self.view).cloned()
    }

    pub(crate) fn keep_fun_info(
        &mut self,
        key: FactKey,
        n: u32,
        answer: Answer<Rc<FunInfo>>,
        metas: bool,
    ) {
        let Some((table, key, metas)) = self.place(key, &answer, metas) else {
            return;
        };
        let (value, took) = answer.apart();
        table.fun_info.insert((key, n), Kept { value, took, metas });
    }

    /// Where an answer goes, by which key and with which mark: a fact that a later question can ask for among the
    /// lasting ones, and each fact as one of every setting. Nowhere, where the key can't say what it read.
    #[inline]
    fn place<V>(
        &mut self,
        key: FactKey,
        answer: &Answer<V>,
        metas: bool,
    ) -> Option<(&mut Table, FactKey, u32)> {
        let mark = if metas { self.view } else { 0 };
        let lasts = key.lasts();
        match answer {
            Answer::Fact(_) if lasts => Some((&mut self.lasting, key.of_metas(), mark)),
            Answer::Fact(_) => Some((&mut self.question, key.of_metas(), mark)),
            Answer::Read(_) => {
                self.closed_reads |= lasts;
                key.says_all().then_some((&mut self.question, key, mark))
            }
        }
    }

    /// Meta's caches are others from here: which answers they have is asked again.
    pub(crate) fn metas_changed(&mut self) {
        if self.view == u32::MAX {
            self.lasting.empty(0);
            self.question.empty(0);
            self.view = 0;
        }
        self.view += 1;
        self.type_lost();
    }

    /// Meta's `inferType` cache has lost an entry.
    pub(crate) fn type_lost(&mut self) {
        if self.types == u32::MAX {
            self.lasting.empty(0);
            self.question.empty(0);
            self.at_state.clear();
            self.types = 0;
        }
        self.types += 1;
    }

    /// The `whnf` kept for `key` in the state `state` of the metavariables.
    pub(crate) fn find_at(&self, key: FactKey, state: [u64; 3]) -> Option<Kept<ExprId>> {
        let (at, kept) = self.at_state.get(&key)?;
        (*at == state).then_some(*kept)
    }

    pub(crate) fn keep_at(
        &mut self,
        key: FactKey,
        state: [u64; 3],
        answer: Answer<ExprId>,
        metas: u32,
    ) {
        if !key.says_all() {
            return;
        }
        if self.at_state.len() >= AT_STATE_ROOM {
            self.at_state.clear();
        }
        let (value, took) = answer.apart();
        let kept = Kept { value, took, metas };
        self.at_state.insert(key, (state, kept));
    }

    /// Whether nothing is known.
    pub(crate) fn is_empty(&self) -> bool {
        let empty = |t: &Table| t.terms.iter().all(|t| t.is_empty()) && t.fun_info.is_empty();
        empty(&self.lasting) && empty(&self.question) && self.at_state.is_empty()
    }

    /// The question ends: only what lasts is kept for the next.
    pub fn end_question(&mut self) {
        self.question.empty(QUESTION_ROOM);
        self.closed_reads = false;
        empty(&mut self.at_state, QUESTION_ROOM);
        let large = |n: usize| n > LASTING_ROOM;
        for t in &mut self.lasting.terms {
            if large(t.capacity()) {
                *t = FxHashMap::default();
            }
        }
        if large(self.lasting.fun_info.capacity()) {
            self.lasting.fun_info = FxHashMap::default();
        }
        self.metas_changed();
    }

    /// Forgets everything: another environment, or rules that no key says.
    pub fn clear(&mut self) {
        self.end_question();
        self.lasting.empty(QUESTION_ROOM);
        if let Some(r) = &mut self.rechecked {
            r.clear();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ctx::Setting;
    use crate::{ProjMode, Transparency};

    fn config() -> Config {
        let none = Config {
            transparency: Transparency::All,
            beta: false,
            iota: false,
            zeta: false,
            zeta_have: false,
            zeta_delta: false,
            zeta_unused: false,
            proj: ProjMode::No,
            eta_struct: 0,
            proof_irrelevance: false,
            assign_synthetic_opaque: false,
            fo_approx: false,
            ctx_approx: false,
            const_approx: false,
            quasi_pattern_approx: false,
            is_def_eq_stuck_ex: false,
            unification_hints: false,
            offset_cnstrs: false,
            config_univ_approx: false,
            can_unfold_at_matcher: false,
            string_lit_to_ctor: false,
            in_type_class_resolution: Setting::default(),
            univ_approx: Setting::default(),
            synth_pending_depth: Setting::default(),
            max_synth_pending_depth: Setting::default(),
        };
        assert_eq!(none.lean_key(), 0);
        none
    }

    /// spec 027 FR43: in caches of its own (`withFreshCache`) a computation finds nothing that was known before, and nothing that it
    /// finds out is known after it; what was known is.
    #[test]
    fn fresh_caches_know_nothing_and_leave_nothing() {
        use crate::test_ctx::with_test_checker;
        use slean_term::{BinderInfo, LevelId, NameId, TermsMut as _};
        with_test_checker(|chk| {
            let t = chk.st.mk_sort(LevelId::ZERO);
            // (the identity, applied to a variable of the question's: each is worked out)
            let of = |chk: &mut Checker<'_, _>, i: u32| {
                let x = chk.st.mk_bvar(0);
                let id = chk.st.mk_lam(NameId::ANONYMOUS, t, x, BinderInfo::Default);
                let x = chk
                    .st
                    .mk_fvar(slean_term::FVarId(slean_term::FOREIGN_FVAR | i));
                (chk.st.mk_app(id, x), x)
            };
            let [before, inside] = [0, 1].map(|i| of(chk, i));
            let known = |chk: &Checker<'_, _>, (e, _): (ExprId, ExprId)| {
                let key = FactKey::reduction(chk, e);
                let known = chk.facts.find(Asked::WhnfCore, key);
                known.is_some()
            };
            assert_eq!(chk.whnf_core(before.0).unwrap(), before.1);
            assert!(known(chk, before) && !known(chk, inside));
            crate::with_fresh_cache(chk, |chk| {
                assert!(chk.facts.is_empty());
                for (e, r) in [before, inside] {
                    assert_eq!(chk.whnf_core(e).unwrap(), r);
                }
                assert!(known(chk, before) && known(chk, inside));
            });
            assert!(known(chk, before) && !known(chk, inside));
        });
    }

    /// spec 027 FR43: each rule has its own place in the key, and what's exported and a predicate have theirs.
    #[test]
    fn each_rule_has_its_place_in_the_key() {
        type Change = fn(&mut Config);
        let changes: [Change; 33] = [
            |c| c.transparency = Transparency::Default,
            |c| c.transparency = Transparency::Reducible,
            |c| c.transparency = Transparency::None,
            |c| c.beta = true,
            |c| c.iota = true,
            |c| c.zeta = true,
            |c| c.zeta_have = true,
            |c| c.zeta_delta = true,
            |c| c.zeta_unused = true,
            |c| c.proj = ProjMode::Yes,
            |c| c.proj = ProjMode::YesWithDelta,
            |c| c.eta_struct = 1,
            |c| c.eta_struct = 2,
            |c| c.proof_irrelevance = true,
            |c| c.assign_synthetic_opaque = true,
            |c| c.fo_approx = true,
            |c| c.ctx_approx = true,
            |c| c.const_approx = true,
            |c| c.quasi_pattern_approx = true,
            |c| c.is_def_eq_stuck_ex = true,
            |c| c.unification_hints = true,
            |c| c.offset_cnstrs = true,
            |c| c.config_univ_approx = true,
            |c| c.can_unfold_at_matcher = true,
            |c| c.string_lit_to_ctor = true,
            |c| c.in_type_class_resolution = true.into(),
            |c| c.univ_approx = true.into(),
            |c| c.synth_pending_depth = 1.into(),
            |c| c.synth_pending_depth = 2.into(),
            |c| c.synth_pending_depth = 4.into(),
            |c| c.transparency = Transparency::Instances,
            |c| c.transparency = Transparency::Implicit,
            |c| c.proj = ProjMode::YesWithDeltaI,
        ];
        let rules = |change: &Change| {
            let mut c = config();
            change(&mut c);
            Rules::of(&c)
        };
        let plain = Rules::of(&config());
        let mut bits: Vec<u32> = changes[..30].iter().map(|c| rules(c).0).collect();
        bits.extend([plain.exporting(true).0, plain.under_a_predicate(true).0]);
        // (The last three are two of a field's bits at once.)
        assert_eq!(rules(&changes[30]).0, bits[0] | bits[1]);
        assert_eq!(rules(&changes[31]).0, bits[0] | bits[2]);
        assert_eq!(rules(&changes[32]).0, bits[9] | bits[10]);
        assert!(bits.iter().all(|b| b.is_power_of_two()));
        let all: u32 = bits.iter().sum();
        assert_eq!(all.count_ones() as usize, bits.len());
        let settings: u32 = bits[25..30].iter().sum();
        assert_eq!(settings, Rules::SETTINGS);
    }

    /// spec 027 FR70: what an answer took is kept with it as it was, each part beside the others, and at the most there's
    /// room for past that.
    #[test]
    fn what_an_answer_took_is_kept_whole() {
        const NAMES: u64 = Took::MOST_NAMES as u64;
        const BEATS: u64 = (1 << 48) - 1;
        let reads = [
            0,
            UnkeyedReads::OPTION,
            UnkeyedReads::UNFOLD,
            UnkeyedReads::ANY,
            UnkeyedReads::INSTANCES,
            UnkeyedReads::ANY | UnkeyedReads::INSTANCES,
        ];
        let names = [0, 1, NAMES - 1, NAMES, NAMES + 1, u64::MAX];
        let beats = [0, 1, u64::from(u32::MAX) + 1, BEATS, BEATS + 1, u64::MAX];
        let frames = [0, 1, 65_534, 65_535, 65_536, u32::MAX];
        for reads in reads {
            for emptied in [0, 1, 2, u64::MAX] {
                for ((names, beats), frames) in names.into_iter().zip(beats).zip(frames) {
                    let took = Took::new(Effects { names, emptied }, reads, beats, frames);
                    let effects = Effects {
                        names: names.min(NAMES),
                        // (once or often, the caches are empty)
                        emptied: emptied.min(1),
                    };
                    assert_eq!((took.effects(), took.reads()), (effects, reads));
                    assert_eq!(took.heartbeats(), beats.min(BEATS));
                    let most = if frames < 65_535 { frames } else { u32::MAX };
                    assert_eq!(took.frames(), most);
                }
            }
        }
    }

    /// spec 027 FR43: a question's own answer that read something holds under the settings it was found under; one that
    /// read nothing holds under all of them, and so does what goes by Meta's key.
    #[test]
    fn a_read_holds_under_its_settings() {
        let key = |settings: u32, open| FactKey {
            term: ExprId(1),
            context: if open { FactKey::OPEN } else { 0 },
            rules: Rules(settings << 27),
        };
        let read = Took::new(Effects::default(), UnkeyedReads::OPTION, 0, 0);
        let fact = Took::new(Effects::default(), 0, 0, 0);
        // As a question usually starts, inside a search, and under a pending instance too deep to say how deep.
        let places = [0, 1, Config::DEEP << 2];
        for open in [true, false] {
            for from in places {
                let known = |answer: Answer<ExprId>, metas: bool| {
                    let mut facts = Facts::default();
                    let own = |k: FactKey| if metas { k.of_metas() } else { k };
                    facts.keep(Asked::Whnf, own(key(from, open)), answer, metas);
                    let at = |to| facts.find(Asked::Whnf, own(key(to, open)));
                    places.map(|to| at(to).is_some())
                };
                let of_read = known(Answer::Read(Read(ExprId(2), read)), false);
                assert_eq!(of_read, places.map(|to| to == from && to != places[2]));
                let of_fact = known(Answer::Fact(Fact(ExprId(2), fact)), false);
                assert_eq!(of_fact, [true; 3]);
                let of_metas = known(Answer::Read(Read(ExprId(2), read)), true);
                assert_eq!(of_metas, [true; 3]);
            }
        }
    }

    /// spec 027 FR43: what read something that its key doesn't say answers its own question only, and so does what is
    /// known of a term with variables; the rest is there for the next. What Meta's caches have is found as theirs until
    /// they are others.
    #[test]
    fn a_read_answers_its_question_alone() {
        let effects = Effects {
            names: 3,
            emptied: 1,
        };
        let took = Took::new(effects, 0, 7, 2);
        let said = (took.effects(), took.heartbeats(), took.frames());
        assert_eq!(said, (effects, 7, 2));
        let key = |term, open| FactKey {
            term: ExprId(term),
            context: if open { FactKey::OPEN } else { 0 },
            rules: Rules(0),
        };
        let (fact, read, open) = (key(1, false), key(2, false), key(3, true));
        let mut facts = Facts::default();
        facts.keep(
            Asked::Whnf,
            fact,
            Answer::Fact(Fact(ExprId(10), took)),
            true,
        );
        let of_metas = Answer::of_metas_cache(ExprId(20));
        facts.keep(Asked::Whnf, read, of_metas, true);
        facts.keep(
            Asked::Whnf,
            open,
            Answer::Fact(Fact(ExprId(30), took)),
            false,
        );
        let known = |facts: &Facts, asked| {
            [fact, read, open].map(|k| facts.find(asked, k).map(|k| k.value.0))
        };
        let metas = |facts: &Facts| {
            [fact, read, open].map(|k| facts.find_metas(Asked::Whnf, k).map(|k| k.value.0))
        };
        assert_eq!(known(&facts, Asked::Whnf), [Some(10), Some(20), Some(30)]);
        assert_eq!(known(&facts, Asked::WhnfCore), [None; 3]);
        assert_eq!(metas(&facts), [Some(10), Some(20), None]);
        facts.metas_changed();
        assert_eq!(known(&facts, Asked::Whnf), [Some(10), Some(20), Some(30)]);
        assert_eq!(metas(&facts), [None; 3]);
        facts.end_question();
        assert_eq!(known(&facts, Asked::Whnf), [Some(10), None, None]);
        facts.clear();
        assert_eq!(known(&facts, Asked::Whnf), [None; 3]);
    }
}
