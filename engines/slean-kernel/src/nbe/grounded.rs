//! spec 014 FR116: whether all that a question rests on is well typed, by this kernel's own checks and by nobody's word.
//!
//! The rules' machine ([`crate::rules`]) has steps that are right only among terms that have types, and an import can say anything. So where its `true`
//! rests on such a step, each constant that the question is made of is checked here first: the types and the values of definitions, the inductive types with
//! their constructors and recursors. A theorem, an opaque constant and an axiom are taken for what they say, once that is a type: nobody here puts a proof in,
//! and a check that would need one ends without an answer.
//!
//! **What was checked once needn't be again,** in this process and wherever it comes from: it's found by a digest of all that it says and of the digests of all
//! that it names ([`Grounding::digest`]). So nothing else has it, whatever its name is (`proofs/FoundRight.lean`). A constant that is made of itself has none.
//!
//! **What's found is what a new check would say,** whoever asks and whatever was asked before. A check sees nothing of the environment but what its digest is of ([`Sees`]): of any
//! other name there's no constant. And each has the same stack, wherever it's made ([`STACK`]).

use super::block::BlockTc;
use super::{Limits, Vk, decline};
use crate::builtins::{Builtins, asked_for};
use crate::error::{KernelError, Limit, R};
use crate::fingerprint::Fingerprints;
use crate::loader::EnvLoader;
use crate::names::Names;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::hash::{Digest, digest_parts};
use slean_term::decl::{ConstantInfo, DefinitionSafety, ExportDecl};
use slean_term::{
    ExprId, ExprView, LevelId, LevelView, NameId, NatValue, RestsOn, Terms, TermsMut,
};
use std::cell::{Cell, RefCell};

/// What this process has found right.
mod right {
    use super::*;
    use slean_base::sync::{Mutex, MutexGuard};

    /// Each constant, or inductive type's block, by its digest, with the steps that its check took.
    static RIGHT: Mutex<Option<FxHashMap<Digest, u64>>> = Mutex::new(None);

    fn all() -> MutexGuard<'static, Option<FxHashMap<Digest, u64>>> {
        RIGHT.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// That the last one under way is right, whose digest this is and which names nothing that wasn't found right. **Nobody else adds one.**
    pub(super) fn checks<'a, const FLAT: bool, L: EnvLoader>(
        g: &mut Grounding<'a, FLAT, L>,
        digest: Digest,
        limits: Limits<'a>,
    ) -> R<()> {
        let Some(last) = g.making.last() else {
            return decline("nothing is under way");
        };
        let sees = Sees::below(g.builtins, &last.names, std::mem::take(&mut g.found));
        let (r, sees) = g.k.sees_only(sees, |k| k.checks_again(&last.is, limits));
        let steps = g.k.steps_taken();
        g.has_seen(sees);
        r?;
        let before = all().get_or_insert_default().insert(digest, steps);
        // (whoever looks once more holds what's kept to that: what's found there is what he found)
        if !g.believes && before.is_some_and(|before| before != steps) {
            slean_base::panic::abort_with(&format!(
                "slean recheck (spec 014 FR116): {steps} steps for a constant whose check took {before:?} before"
            ));
        }
        Ok(())
    }

    /// Whether the one with this digest was found right by a check with as many steps, or fewer.
    pub(super) fn is_known(digest: &Digest, most: u64) -> bool {
        let all = all();
        let steps = all.as_ref().and_then(|all| all.get(digest));
        steps.is_some_and(|steps| *steps <= most)
    }

    /// Tests: somebody says that it's right.
    #[cfg(test)]
    pub(super) fn says_so(digest: Digest) {
        all().get_or_insert_default().insert(digest, 0);
    }
}

/// The place of what is being checked, behind that of every constant that it may name.
const HERE: u32 = u32::MAX - 1;

/// A projection's field from here on is another one by a table of its loader's: no digest says which.
const FIELDS: u32 = 1 << 31;

/// The stack that each check gets here, and none begins with less. One that needs more has no answer, wherever it's made: else it would go by what somebody with more has found. (Of the 43,678
/// constants that `decide` comes to in `vjeux/lean-web` one needs more than 256 KiB.)
const STACK: usize = 64 << 20;

/// It's under way, for one question.
pub(super) struct Grounding<'a, const FLAT: bool, L: EnvLoader> {
    k: Box<Vk<'a, true, FLAT, L>>,
    builtins: Builtins,
    /// What the kernel takes for its own here, and which of its checkers this is: every digest is made of this, too.
    own: Digest,
    rests_on: RestsOn,
    /// The declaration that asks may name the constants before this place.
    limit: u32,
    /// The question, and the universe parameters that it may name.
    question: (ExprId, Vec<NameId>),
    /// What it names, that nobody has looked at yet.
    left: Vec<NameId>,
    making: Vec<Making>,
    found: Found,
    texts: Fingerprints,
    /// What was done so far, as the machine's steps are counted.
    work: u64,
    /// There was less stack than [`STACK`]: it goes on where there's more.
    needs_stack: bool,
    /// Whether what was found right before counts.
    believes: bool,
}

/// What this question has come to so far.
#[derive(Default)]
struct Found {
    /// By constant, or by a block's first type. `None`: it's being made.
    done: FxHashMap<NameId, Option<Done>>,
    /// All constants of those, each with the one that stands for it there. (One can say that it's of a type which doesn't have it.)
    of: FxHashMap<NameId, NameId>,
}

/// One that was found right.
struct Done {
    digest: Digest,
    /// What it names: each constant once, and its block's first type or itself.
    names: Vec<(NameId, NameId)>,
}

/// A constant, or a block, whose digest is being made.
struct Making {
    of: NameId,
    is: ExportDecl,
    /// What it says, without what it names.
    says: Digest,
    /// As [`Done::names`].
    names: Vec<(NameId, NameId)>,
    asked: usize,
    /// The steps that its last check was given, if it needed more.
    tried: u64,
}

/// What a check sees of the environment: the constants that its digest is of, itself left out. (`World.under` in `proofs/FoundRight.lean`.)
pub(super) struct Sees {
    pub(super) builtins: Builtins,
    all: Found,
    /// `None`: all of them, for the question.
    below: Option<RefCell<Below>>,
    /// How many names were looked at for that.
    looked: Cell<u64>,
}

/// Those below a constant, as far as anybody has asked for one: what it names, then what these name, and so on.
struct Below {
    is: FxHashSet<NameId>,
    all: Vec<NameId>,
    /// Nobody has looked yet what the ones from here on name.
    from: usize,
}

impl Sees {
    /// What's below a constant that names these.
    fn below(builtins: Builtins, names: &[(NameId, NameId)], all: Found) -> Sees {
        let of: Vec<NameId> = names.iter().map(|(_, of)| *of).collect();
        let below = Below {
            is: of.iter().copied().collect(),
            all: of,
            from: 0,
        };
        Sees {
            builtins,
            all,
            below: Some(RefCell::new(below)),
            looked: Cell::new(names.len() as u64),
        }
    }

    /// Whether the constant `n` is one of them.
    pub(super) fn has(&self, n: NameId) -> bool {
        let Some(of) = self.all.of.get(&n) else {
            return false;
        };
        let Some(below) = &self.below else {
            return true;
        };
        let mut below = below.borrow_mut();
        while !below.is.contains(of) {
            let Some(next) = below.all.get(below.from) else {
                return false;
            };
            let next = self.all.done.get(next).and_then(Option::as_ref);
            let names = next.map_or(&[][..], |its| &its.names);
            self.looked.set(self.looked.get() + names.len() as u64);
            below.from += 1;
            for (_, of) in names {
                if below.is.insert(*of) {
                    below.all.push(*of);
                }
            }
        }
        true
    }
}

/// The constants that a check can ask for though no term names them ([`RestsOn`]).
fn by_itself(n: &Names) -> [NameId; 7] {
    [
        n.eq,
        n.quot,
        n.quot_mk,
        n.nat,
        n.string,
        n.string_of_list,
        n.char_of_nat,
    ]
}

/// Why there is no answer.
enum Ends {
    /// Something isn't right, or nobody here can say.
    No,
    /// Not yet.
    Later,
}

impl<'a, const FLAT: bool, L: EnvLoader> Grounding<'a, FLAT, L> {
    /// Of the closed `Bool` `e` and all that it's made of, as `of` sees them. `None`: nobody can tell here.
    pub(super) fn new<const OVERLAY: bool>(
        of: &mut Vk<'a, OVERLAY, FLAT, L>,
        e: ExprId,
        believes: bool,
    ) -> Option<Grounding<'a, FLAT, L>> {
        let builtins = of.builtins();
        let mut k = Box::new(Vk::with_buffers(of.base, of.env, super::Buffers::small()));
        k.loading = Some(of.loading?);
        k.texts = of.texts;
        k.theorems_say_nothing = true;
        k.used = true;
        for n in asked_for(&k.names.clone()) {
            k.ensure_const(n).ok()?;
        }
        let mut st = std::mem::replace(&mut k.st, of.base.local());
        let rests_on = RestsOn::new(&mut st, |n| k.decl_any(n).is_some());
        k.st = st;
        // (which constants one names goes by which of these there are; and how deep a check gets in its stack, by which checker this is)
        let there = by_itself(&k.names).map(|n| k.decl_any(n).is_some());
        let checker = std::any::type_name::<Vk<'_, true, FLAT, L>>();
        let own = format!("{builtins:?} {} {there:?} {checker}", k.texts);
        let own = digest_parts(&[own.as_bytes()]);
        let mut brought = Brought::default();
        let ps = of.uparam_names.iter();
        let ps = ps.map(|p| brought.name(&of.st, &mut k.st, *p)).collect();
        let e = brought.expr(&of.st, &mut k.st, e)?;
        let (mut visited, mut left) = (FxHashSet::default(), FxHashSet::default());
        rests_on.of_term(&k.st, e, &mut visited, &mut left);
        left.insert(k.names.bool_);
        Some(Grounding {
            k,
            builtins,
            own,
            rests_on,
            limit: of.limit,
            question: (e, ps),
            left: left.into_iter().collect(),
            making: Vec::new(),
            found: Found::default(),
            texts: Fingerprints::default(),
            work: 2 * visited.len() as u64,
            needs_stack: false,
            believes,
        })
    }

    pub(super) fn bytes(&self) -> usize {
        self.k.held_bytes().iter().sum()
    }

    /// Whether it has no answer because there was too little stack.
    pub(super) fn needs_stack(&self) -> bool {
        self.needs_stack
    }

    /// Goes on until it has done as much as `to`: whether all is right, once that's known. `limits`: of the check that asks. `to` is `u64::MAX` where that has come to its end.
    ///
    /// **What it says never goes by what was found right before.** Each constant has as many steps here as the check that asks, and one that was found right with more of them isn't
    /// taken for right ([`Grounding::is_right`]). Each check has [`STACK`], and nothing is done where there's less, not even what somebody has found: the question's own check needs as much. How deep
    /// the calls of the check that asks may go says nothing of what an import has.
    pub(super) fn go(&mut self, to: u64, limits: Limits<'a>, stack_floor: usize) -> Option<bool> {
        let left = slean_base::stack::here().saturating_sub(stack_floor);
        self.needs_stack = left < STACK;
        if self.needs_stack {
            return None;
        }
        let limits = Limits {
            rec_depth: None,
            successors: Limits::default().successors,
            ..limits
        };
        while self.work < to {
            match self.goes_on(to, limits) {
                Ok(false) => {}
                Ok(true) => return Some(true),
                Err(Ends::No) => return Some(false),
                Err(Ends::Later) => return None,
            }
        }
        None
    }

    /// One piece of it: whether that was the last one.
    fn goes_on(&mut self, to: u64, limits: Limits<'a>) -> Result<bool, Ends> {
        self.work += super::closed::A_VALUE;
        if let Some(n) = self.next() {
            self.begins(n)?;
        } else if self.making.is_empty() {
            self.is_a_bool(to, limits)?;
            return Ok(true);
        } else {
            let digest = self.digest()?;
            self.is_right(digest, to, limits)?;
            self.has(digest);
        }
        Ok(false)
    }

    /// The next constant to look at: one that the last one under way names, or the question where none is.
    fn next(&mut self) -> Option<NameId> {
        let Some(last) = self.making.last_mut() else {
            return self.left.pop();
        };
        let &(n, _) = last.names.get(last.asked)?;
        last.asked += 1;
        Some(n)
    }

    /// Of all that the last one says, and of the digests of all that it names.
    fn digest(&self) -> Result<Digest, Ends> {
        let last = self.making.last().ok_or(Ends::No)?;
        let mut parts: Vec<&[u8]> = vec![&last.says];
        for (_, of) in &last.names {
            // (one that's being made is made of itself)
            let Some(Some(d)) = self.found.done.get(of) else {
                return Err(Ends::No);
            };
            parts.push(&d.digest);
        }
        Ok(digest_parts(&parts))
    }

    /// The last one is done, and has this digest.
    fn has(&mut self, digest: Digest) {
        if let Some(Making { of, names, .. }) = self.making.pop() {
            self.found.done.insert(of, Some(Done { digest, names }));
        }
    }

    /// That the question is a `Bool`, once all that it names is right: it came out of steps by what an import says, so nobody knows that yet.
    fn is_a_bool(&mut self, to: u64, limits: Limits<'a>) -> Result<(), Ends> {
        let most = limits.steps.unwrap_or(u64::MAX);
        let steps = most.min(to.saturating_sub(self.work));
        let limits = Limits {
            steps: Some(steps),
            ..limits
        };
        // (all of them are done by now, and nothing else is seen)
        let sees = Sees {
            builtins: self.builtins,
            all: std::mem::take(&mut self.found),
            below: None,
            looked: Cell::new(0),
        };
        let of = &self.question;
        let (r, sees) = self
            .k
            .sees_only(sees, |k| k.checks_the_question(of, limits));
        self.has_seen(sees);
        self.work += self.k.work();
        self.ended(r, steps < most)
    }

    /// What a check has seen is this question's again.
    fn has_seen(&mut self, sees: Sees) {
        self.found = sees.all;
        self.work += sees.looked.get();
    }

    /// What it means here how a check ended. `was_short`: it had fewer steps than it may take in all.
    fn ended(&self, r: R<()>, was_short: bool) -> Result<(), Ends> {
        let Err(e) = r else {
            return Ok(());
        };
        match *e {
            KernelError::Stopped(Limit::Steps) if was_short => Err(Ends::Later),
            KernelError::Stopped(Limit::Cancelled | Limit::Memory) => Err(Ends::Later),
            _ => Err(Ends::No),
        }
    }

    /// The first type of the block that `n` is one of, or `n`.
    fn unit(&mut self, n: NameId) -> Result<NameId, Ends> {
        let all = match self.info(n)? {
            ConstantInfo::Induct(t) => &t.all,
            ConstantInfo::Rec(r) => &r.all,
            ConstantInfo::Ctor(c) => match self.info(c.induct)? {
                ConstantInfo::Induct(t) => &t.all,
                _ => return Err(Ends::No),
            },
            _ => return Ok(n),
        };
        all.first().copied().ok_or(Ends::No)
    }

    /// The constant `n`, if the declaration that asks may name it.
    fn info(&mut self, n: NameId) -> Result<&'a ConstantInfo, Ends> {
        self.k.ensure_const(n).map_err(|_| Ends::No)?;
        match self.k.env_entry(n) {
            Some((c, place)) if place < self.limit => Ok(c),
            Some(_) => Err(Ends::No),
            // (one that a loader has is there for all)
            None => self.k.decl_any(n).ok_or(Ends::No),
        }
    }

    /// The next one is `n`, or its block, if nobody has looked at that yet.
    fn begins(&mut self, n: NameId) -> Result<(), Ends> {
        let of = self.unit(n)?;
        if !self.found.done.contains_key(&of) {
            self.found.done.insert(of, None);
            let is = self.whole(of)?;
            let making = self.making_of(of, is)?;
            for c in making.is.constants() {
                // (each says itself whose it is: no constant is one of two blocks)
                if self.unit(c.name())? != of {
                    return Err(Ends::No);
                }
                self.found.of.insert(c.name(), of);
            }
            self.making.push(making);
        } else if matches!(self.found.done.get(&of), Some(None)) {
            return Err(Ends::No);
        }
        match self.found.of.get(&n) {
            Some(is) if *is == of => Ok(()),
            _ => Err(Ends::No),
        }
    }

    /// What `is` says, which `of` stands for, and what it names.
    fn making_of(&mut self, of: NameId, is: ExportDecl) -> Result<Making, Ends> {
        let (mut visited, mut others) = (FxHashSet::default(), FxHashSet::default());
        let (mut names, mut says): (Vec<NameId>, Vec<u8>) = (Vec::new(), Vec::new());
        let odd = Cell::new(false);
        let fields = |i: u32| {
            odd.set(odd.get() || i >= FIELDS);
            None
        };
        for c in is.constants() {
            let (f, its) = self.texts.with_names(&self.k.st, &fields, &c);
            says.extend(f.statement);
            says.push(u8::from(f.value.is_some()));
            says.extend(f.value.unwrap_or_default());
            names.extend(its);
            names.extend(c.related());
            self.rests_on.of(&self.k.st, &c, &mut visited, &mut others);
        }
        if odd.get() {
            return Err(Ends::No);
        }
        // (what no term names comes in an order of its own: the set has none)
        let by_itself = by_itself(&self.k.names).into_iter();
        names.extend(by_itself.filter(|n| others.contains(n)));
        self.work += 2 * visited.len() as u64 + names.len() as u64;
        let mut seen: FxHashSet<NameId> = is.constants().iter().map(ConstantInfo::name).collect();
        let mut named = Vec::with_capacity(names.len());
        for n in names {
            if seen.insert(n) {
                named.push((n, self.unit(n)?));
            }
        }
        Ok(Making {
            of,
            is,
            says: digest_parts(&[&self.own, &says]),
            names: named,
            asked: 0,
            tried: 0,
        })
    }

    /// The constant `n` as it's checked here, or the block whose first type it is.
    fn whole(&mut self, n: NameId) -> Result<ExportDecl, Ends> {
        let info = self.info(n)?;
        let ConstantInfo::Induct(first) = info else {
            let mut c = info.clone();
            match &mut c {
                ConstantInfo::Defn(d) if d.safety == DefinitionSafety::Safe => {
                    d.value = self.k.def_value(n, d.value).map_err(|_| Ends::No)?;
                }
                ConstantInfo::Thm(t) => t.value = ExprId::NONE,
                ConstantInfo::Opaque(o) if !o.is_unsafe => o.value = ExprId::NONE,
                ConstantInfo::Axiom(a) if !a.is_unsafe => {}
                ConstantInfo::Quot(_) => {}
                _ => return Err(Ends::No),
            }
            return Ok(ExportDecl::Constant(c));
        };
        let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
        for &t in &first.all {
            let ConstantInfo::Induct(t) = self.info(t)? else {
                return Err(Ends::No);
            };
            if t.is_unsafe {
                return Err(Ends::No);
            }
            for &c in &t.ctors {
                let ConstantInfo::Ctor(c) = self.info(c)? else {
                    return Err(Ends::No);
                };
                ctors.push(c.clone());
            }
            types.push(t.clone());
            let rec = self.k.st.mk_name_str(t.cval.name, "rec");
            recs.push(rec);
        }
        // (one that isn't there ends it, however many the first type says)
        for i in 1..=first.num_nested {
            let rec = self.k.st.mk_name_str(n, &format!("rec_{i}"));
            self.info(rec)?;
            recs.push(rec);
        }
        let mut its = Vec::with_capacity(recs.len());
        for r in recs {
            let ConstantInfo::Rec(r) = self.info(r)? else {
                return Err(Ends::No);
            };
            its.push(r.clone());
        }
        Ok(ExportDecl::Inductive {
            types,
            ctors,
            recs: its,
        })
    }

    /// That the last one is right, whose digest this is and which names nothing that isn't: it was found so before, or it's checked now.
    fn is_right(&mut self, digest: Digest, to: u64, limits: Limits<'a>) -> Result<(), Ends> {
        let most = limits.steps.unwrap_or(u64::MAX);
        if self.believes && right::is_known(&digest, most) {
            return Ok(());
        }
        let Some(last) = self.making.last_mut() else {
            return Err(Ends::No);
        };
        let room = to.saturating_sub(self.work);
        if to != u64::MAX && room < last.tried.saturating_mul(2) {
            return Err(Ends::Later);
        }
        let steps = most.min(room);
        let limits = Limits {
            steps: Some(steps),
            ..limits
        };
        last.tried = steps;
        let r = right::checks(self, digest, limits);
        self.work += self.k.work();
        self.ended(r, steps < most)
    }
}

/// Terms of one overlay in another one over the same store, without metadata and binders' names: neither says anything of a type.
#[derive(Default)]
struct Brought {
    names: FxHashMap<NameId, NameId>,
    levels: FxHashMap<LevelId, LevelId>,
    exprs: FxHashMap<ExprId, ExprId>,
}

impl Brought {
    fn name(&mut self, from: &impl Terms, to: &mut impl TermsMut, n: NameId) -> NameId {
        if !n.is_local() {
            return n;
        }
        let mut new = || to.mk_kept_name(&from.kept_name(n));
        *self.names.entry(n).or_insert_with(&mut new)
    }

    /// The level that `l` is there, if it's known.
    fn known_level(&self, l: LevelId) -> Option<LevelId> {
        match l.is_local() {
            true => self.levels.get(&l).copied(),
            false => Some(l),
        }
    }

    fn level(&mut self, from: &impl Terms, to: &mut impl TermsMut, l: LevelId) -> LevelId {
        let mut todo = vec![l];
        while let Some(&l) = todo.last() {
            if self.known_level(l).is_some() {
                todo.pop();
                continue;
            }
            let view = from.level_view(l);
            let parts = match view {
                LevelView::Succ(a) => [Some(a), None],
                LevelView::Max(a, b) | LevelView::IMax(a, b) => [Some(a), Some(b)],
                _ => [None, None],
            };
            let before = todo.len();
            let news = parts.into_iter().flatten();
            todo.extend(news.filter(|p| self.known_level(*p).is_none()));
            if todo.len() > before {
                continue;
            }
            let [a, b] =
                parts.map(|p| p.and_then(|p| self.known_level(p)).unwrap_or(LevelId::ZERO));
            let is = match view {
                LevelView::Zero => LevelId::ZERO,
                LevelView::Succ(_) => to.mk_succ(a),
                LevelView::Max(..) => to.mk_max(a, b),
                LevelView::IMax(..) => to.mk_imax(a, b),
                LevelView::Param(n) => {
                    let n = self.name(from, to, n);
                    to.mk_param(n)
                }
                LevelView::MVar(n) => {
                    let n = self.name(from, to, n);
                    to.mk_level_mvar(n)
                }
            };
            self.levels.insert(l, is);
        }
        self.known_level(l).unwrap_or(l)
    }

    /// The term that `e` is there, if it's known.
    fn known(&self, e: ExprId) -> Option<ExprId> {
        match e.is_local() {
            true => self.exprs.get(&e).copied(),
            false => Some(e),
        }
    }

    /// `None`: it has a free variable or a metavariable.
    fn expr(&mut self, from: &impl Terms, to: &mut impl TermsMut, e: ExprId) -> Option<ExprId> {
        let mut todo = vec![e];
        while let Some(&e) = todo.last() {
            if self.known(e).is_some() {
                todo.pop();
                continue;
            }
            let view = from.expr_view(e);
            let parts = view.subterms();
            let before = todo.len();
            let news = parts.into_iter().flatten();
            todo.extend(news.filter(|p| self.known(*p).is_none()));
            if todo.len() > before {
                continue;
            }
            let [a, b, c] = parts.map(|p| p.and_then(|p| self.known(p)).unwrap_or(ExprId::NONE));
            let x = NameId::ANONYMOUS;
            let is = match view {
                ExprView::BVar(i) => to.mk_bvar(i),
                ExprView::FVar(_) | ExprView::MVar(_) => return None,
                ExprView::Sort(l) => {
                    let l = self.level(from, to, l);
                    to.mk_sort(l)
                }
                ExprView::Const(n, ls) => {
                    let n = self.name(from, to, n);
                    let ls = from.levels(ls).iter();
                    let ls: Vec<LevelId> = ls.map(|l| self.level(from, to, *l)).collect();
                    let ls = to.intern_levels(&ls);
                    to.mk_const(n, ls)
                }
                ExprView::App(..) => to.mk_app(a, b),
                ExprView::Lam(_, _, _, bi) => to.mk_lam(x, a, b, bi),
                ExprView::Pi(_, _, _, bi) => to.mk_pi(x, a, b, bi),
                ExprView::Let(_, _, _, _, nondep) => to.mk_let(x, a, b, c, nondep),
                ExprView::Nat(NatValue::Small(n)) => to.mk_nat_small(n),
                ExprView::Nat(NatValue::Big(n)) => to.mk_nat_lit(from.nat(n)),
                ExprView::Str(s) => to.mk_str_lit(from.str(s)),
                ExprView::MData(..) => a,
                ExprView::Proj(s, i, _) => {
                    let s = self.name(from, to, s);
                    to.mk_proj(s, i, a)
                }
            };
            self.exprs.insert(e, is);
        }
        self.known(e)
    }
}

impl<'a, const FLAT: bool, L: EnvLoader> Vk<'a, true, FLAT, L> {
    /// What `check` says, begun from nothing, that sees no other constants of the environment, and has [`STACK`].
    fn sees_only(&mut self, sees: Sees, check: impl FnOnce(&mut Self) -> R<()>) -> (R<()>, Sees) {
        self.forget_values();
        self.missed.borrow_mut().clear();
        self.limit = HERE;
        self.stack_floor = slean_base::stack::here().saturating_sub(STACK);
        self.sees = Some(Box::new(sees));
        let r = check(self);
        (r, *self.sees.take().expect("what it sees"))
    }

    /// Checks that `e`, which may name these universe parameters, is a `Bool`.
    fn checks_the_question(
        &mut self,
        (e, ps): &(ExprId, Vec<NameId>),
        limits: Limits<'a>,
    ) -> R<()> {
        self.set_limits(limits);
        self.checks_a_bool(*e, ps)
    }

    /// Checks `d`, of which the environment has the constants already, as if it had none of them.
    fn checks_again(&mut self, d: &ExportDecl, limits: Limits<'a>) -> R<()> {
        self.set_limits(limits);
        // (it sees none of its own there: each is what the block's checker finds declared)
        let names: Vec<NameId> = d.constants().iter().map(ConstantInfo::name).collect();
        for n in names {
            if let Some(c) = self.of_the_environment(n) {
                self.own_consts.insert(n, (c, HERE));
            }
        }
        let r = match d {
            ExportDecl::Constant(c) if !matches!(c, ConstantInfo::Quot(_)) => {
                self.checks_what_it_says(c)
            }
            _ => match self.loading {
                Some(loading) => {
                    self.keeps_all = true;
                    let mut tc = BlockTc::new(self, loading, HERE);
                    let r = tc.check_generated(d);
                    let r = tc.finish(r);
                    self.keeps_all = false;
                    r
                }
                None => super::decline("a block can't be checked here"),
            },
        };
        self.own_consts.clear();
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::tests::changed;
    use crate::{Env, Loading, NoLoader};
    use slean_term::decl::{ConstantVal, QuotKind, ReducibilityHints};
    use slean_term::{Frozen, LevelsId};
    use std::collections::BTreeMap;

    const STACK: usize = 256 << 20;

    /// What `f` makes of the question whether the definition `n` is right with all that it's made of, as a declaration sees it that stands at `limit`.
    fn asked<T>(
        ex: &(Frozen, Vec<ExportDecl>),
        of: (&str, u32, bool),
        f: impl FnOnce(&mut Grounding<'_, false, NoLoader>, usize) -> T,
    ) -> T {
        asked_with(&Loading::new(NoLoader), STACK, ex, of, f)
    }

    /// The same where a loader is asked for what the environment lacks, and so many bytes of stack are left for it.
    fn asked_with<L: EnvLoader, T>(
        loading: &Loading<L>,
        room: usize,
        (store, decls): &(Frozen, Vec<ExportDecl>),
        (n, limit, believes): (&str, u32, bool),
        f: impl FnOnce(&mut Grounding<'_, false, L>, usize) -> T,
    ) -> T {
        // (an import can have anything by the names of the quotients')
        let env: Env<'_> = crate::constants_env(store, decls).expect("the environment");
        let mut w: Vk<'_, true, false, L> = Vk::new(store, &env);
        w.loading = Some(loading);
        w.set_stack_room(room + crate::limits::STACK_MARGIN);
        w.limit = limit;
        let floor = w.stack_floor;
        let n = w.st.mk_name_from_dotted(n);
        let e = w.st.mk_const(n, LevelsId::EMPTY);
        let mut g = Grounding::new(&mut w, e, believes).expect("one to ask");
        f(&mut g, floor)
    }

    /// Whether it is, by whatever was found before, too, and the work that it took.
    fn of(ex: &(Frozen, Vec<ExportDecl>), n: &str) -> (Option<bool>, u64) {
        asked(ex, (n, u32::MAX, true), |g, floor| {
            (g.go(u64::MAX, Limits::default(), floor), g.work)
        })
    }

    /// The digests of all that it's made of, none of which is checked; and what the kernel takes for its own there.
    fn digests(ex: &(Frozen, Vec<ExportDecl>), n: &str) -> (BTreeMap<String, Digest>, Builtins) {
        asked(ex, (n, u32::MAX, true), |g, _| {
            while let Some(more) = g
                .next()
                .map(Some)
                .or((!g.making.is_empty()).then_some(None))
            {
                let is = match more {
                    Some(n) => g.begins(n),
                    None => g.digest().map(|d| g.has(d)),
                };
                assert!(is.is_ok(), "{n} has a digest");
            }
            let its = g.found.done.iter();
            // order: into a tree
            let its = its.map(|(n, d)| {
                let d = d.as_ref().expect("one that's done");
                (g.k.name_str(*n), d.digest)
            });
            (its.collect(), g.builtins)
        })
    }

    fn with_room(f: impl FnOnce() + Send + 'static) {
        let run = slean_base::thread::Builder::new()
            .stack_size(2 * STACK)
            .spawn(f);
        run.expect("a thread").join().expect("the test is right");
    }

    fn as_it_is() -> (Frozen, Vec<ExportDecl>) {
        changed(&[], |_, _| {})
    }

    /// spec 014 FR116: each closed `Bool` of a right environment is right with all that it's made of, and what was checked once isn't checked again.
    #[test]
    fn what_a_right_environment_has_is_right() {
        with_room(|| {
            let ex = as_it_is();
            let (mut all, mut not) = (0, Vec::new());
            for d in &ex.1 {
                let ExportDecl::Constant(ConstantInfo::Defn(d)) = d else {
                    continue;
                };
                let n = ex.0.name_to_string(d.cval.name);
                let its = ["Yes.", "No.", "Neither."];
                if !its.iter().any(|of| n.starts_with(of)) {
                    continue;
                }
                all += 1;
                let (is, work) = of(&ex, &n);
                match is {
                    Some(true) => {
                        let (again, less) = of(&ex, &n);
                        assert_eq!(again, Some(true), "{n}");
                        assert!(less <= work, "{n}: {less} again, {work} before");
                    }
                    _ => not.push(n),
                }
            }
            assert_eq!(all, 81);
            // (the first one's type is right by a proof, which nobody looks at here; the second one's value names it)
            not.sort_unstable();
            assert_eq!(not, ["Neither.itself", "Yes.quotient_rec"]);
            // (`Yes.long` is made of constants that others are made of, too)
            let (is, all) = asked(&ex, ("Yes.long", u32::MAX, false), |g, floor| {
                (g.go(u64::MAX, Limits::default(), floor), g.work)
            });
            let (_, less) = of(&ex, "Yes.long");
            assert_eq!(is, Some(true));
            assert!(3 * less < all, "{less} again, {all} from nothing");
        });
    }

    fn cval(c: &mut ConstantInfo) -> &mut ConstantVal {
        match c {
            ConstantInfo::Axiom(v) => &mut v.cval,
            ConstantInfo::Defn(v) => &mut v.cval,
            ConstantInfo::Thm(v) => &mut v.cval,
            ConstantInfo::Opaque(v) => &mut v.cval,
            ConstantInfo::Quot(v) => &mut v.cval,
            ConstantInfo::Induct(v) => &mut v.cval,
            ConstantInfo::Ctor(v) => &mut v.cval,
            ConstantInfo::Rec(v) => &mut v.cval,
        }
    }

    /// What a test makes of a constant.
    type Change = fn(&mut ConstantInfo, &mut slean_term::Builder<'_>);

    /// Each part that a constant of one kind has, and another one for it.
    fn each_part() -> Vec<(&'static str, &'static str, Change)> {
        use ConstantInfo as Is;
        vec![
            ("Lst.sum", "its type", |c, st| {
                let e = st.mk_sort(LevelId::ZERO);
                cval(c).ty = e;
            }),
            ("Lst.sum", "its universe parameters", |c, st| {
                let u = st.mk_name_from_dotted("u");
                cval(c).level_params.push(u);
            }),
            ("Lst.sum", "its value", |c, st| {
                let yes = st.mk_name_from_dotted("Bool.true");
                let yes = st.mk_const(yes, LevelsId::EMPTY);
                let Is::Defn(d) = c else { unreachable!() };
                d.value = yes;
            }),
            ("Lst.sum", "a definition's hints", |c, _| {
                let Is::Defn(d) = c else { unreachable!() };
                d.hints = match d.hints {
                    ReducibilityHints::Opaque => ReducibilityHints::Abbrev,
                    _ => ReducibilityHints::Opaque,
                };
            }),
            ("Lst.sum", "a definition's block", |c, _| {
                let Is::Defn(d) = c else { unreachable!() };
                d.all.clear();
            }),
            ("Lst", "a type's parameters", |c, _| {
                let Is::Induct(t) = c else { unreachable!() };
                t.num_params += 1;
            }),
            ("Lst", "a type's indices", |c, _| {
                let Is::Induct(t) = c else { unreachable!() };
                t.num_indices += 1;
            }),
            ("Lst", "the order of a type's constructors", |c, _| {
                let Is::Induct(t) = c else { unreachable!() };
                t.ctors.reverse();
            }),
            ("Lst", "whether a type is recursive", |c, _| {
                let Is::Induct(t) = c else { unreachable!() };
                t.is_rec = !t.is_rec;
            }),
            ("Lst", "whether a type is reflexive", |c, _| {
                let Is::Induct(t) = c else { unreachable!() };
                t.is_reflexive = !t.is_reflexive;
            }),
            ("Lst.cons", "a constructor's number", |c, _| {
                let Is::Ctor(k) = c else { unreachable!() };
                k.cidx += 1;
            }),
            ("Lst.cons", "a constructor's parameters", |c, _| {
                let Is::Ctor(k) = c else { unreachable!() };
                k.num_params += 1;
            }),
            ("Lst.cons", "a constructor's fields", |c, _| {
                let Is::Ctor(k) = c else { unreachable!() };
                k.num_fields += 1;
            }),
            ("Lst.rec", "a recursor's parameters", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.num_params += 1;
            }),
            ("Lst.rec", "a recursor's indices", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.num_indices += 1;
            }),
            ("Lst.rec", "a recursor's motives", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.num_motives += 1;
            }),
            ("Lst.rec", "a recursor's minor premises", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.num_minors += 1;
            }),
            ("Lst.rec", "whether a recursor is of `K`'s kind", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.k = !r.k;
            }),
            ("Lst.rec", "the order of a recursor's rules", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                r.rules.reverse();
            }),
            ("Lst.rec", "the constructor of a rule", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                let [one, two] = &mut r.rules[..] else {
                    unreachable!()
                };
                one.ctor = two.ctor;
            }),
            ("Lst.rec", "the fields of a rule", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                let [_, two] = &mut r.rules[..] else {
                    unreachable!()
                };
                two.nfields += 1;
            }),
            ("Lst.rec", "what a rule gives", |c, _| {
                let Is::Rec(r) = c else { unreachable!() };
                let [one, two] = &mut r.rules[..] else {
                    unreachable!()
                };
                two.rhs = one.rhs;
            }),
        ]
    }

    /// spec 014 FR116: a check sees no constant that its digest isn't of, whether one that the constant names was left out or one that such a one names. So it says no, and nobody keeps it.
    #[test]
    fn a_check_sees_nothing_that_its_digest_leaves_out() {
        with_room(|| {
            let ex = as_it_is();
            // whether all is found right where `of` says nothing of `left_out`
            let is_right = |of: &str, left_out: &str| {
                asked(&ex, ("Yes.sum", u32::MAX, false), |g, floor| {
                    g.k.stack_floor = floor;
                    while let Some(more) = g
                        .next()
                        .map(Some)
                        .or((!g.making.is_empty()).then_some(None))
                    {
                        if let Some(n) = more {
                            assert!(g.begins(n).is_ok());
                            continue;
                        }
                        let d = g.digest().ok().expect("its digest");
                        if let Some(last) = g.making.last_mut()
                            && g.k.name_str(last.of) == of
                        {
                            let name = |n| g.k.name_str(n);
                            last.names.retain(|(_, of)| name(*of) != left_out);
                        }
                        let ours = digest_parts(&[&d, of.as_bytes(), left_out.as_bytes()]);
                        if g.is_right(ours, u64::MAX, Limits::default()).is_err() {
                            assert!(!right::is_known(&ours, u64::MAX));
                            return false;
                        }
                        assert!(right::is_known(&ours, u64::MAX));
                        g.has(d);
                    }
                    true
                })
            };
            for (of, left_out, want) in [
                // (what's left out is one that another one of these names: its digest is that one's part, too)
                ("sums", "Lst", true),
                ("Yes.sum", "Bool", true),
                ("sums", "Lst.sum", false),
                ("Yes.sum", "sums", false),
                ("Yes.sum", "upto", false),
            ] {
                assert_eq!(is_right(of, left_out), want, "{of} without {left_out}");
            }
        });
    }

    /// spec 014 FR116: a check goes by nothing else that the environment has. The kernel asks whether somebody has the name of the helper that it makes for a nested type, and that's no constant that the type names. Where
    /// there's one the type is as right as anywhere else, by the same digest, whether it was found so before or not.
    #[test]
    fn a_check_goes_by_nothing_that_its_digest_is_not_of() {
        with_room(|| {
            const Q: &str = "Yes.nested";
            let ex = as_it_is();
            let (store, mut decls) = as_it_is();
            let store = store.thaw().unwrap_or_else(|_| panic!("in memory"));
            {
                let mut st = store.builder();
                let name = st.mk_name_from_dotted("_nested.Lst_1");
                let ty = st.mk_sort(LevelId::ZERO);
                let level_params = Vec::new();
                let cval = ConstantVal {
                    name,
                    level_params,
                    ty,
                };
                let c = ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                    cval,
                    is_unsafe: false,
                });
                decls.insert(0, ExportDecl::Constant(c));
            }
            let taken = (store.freeze(), decls);
            assert_eq!(digests(&taken, Q), digests(&ex, Q));
            for ex in [&taken, &ex] {
                for believes in [false, true] {
                    let is = asked(ex, (Q, u32::MAX, believes), |g, floor| {
                        g.go(u64::MAX, Limits::default(), floor)
                    });
                    assert_eq!(is, Some(true), "{believes}");
                }
            }
            // and no loader is asked for that name: it could have no answer
            let loading = Loading::new(Notes::default());
            let is = asked_with(&loading, STACK, &ex, (Q, u32::MAX, false), |g, floor| {
                g.go(u64::MAX, Limits::default(), floor)
            });
            let asked = loading.loader().0.borrow();
            let theirs: Vec<_> = asked.iter().filter(|n| n.starts_with("_nested")).collect();
            assert_eq!((is, theirs), (Some(true), Vec::<&String>::new()));
            assert!(
                !asked.is_empty(),
                "it's asked for what the kernel has rules for"
            );
        });
    }

    /// A loader that has nothing, and what it was asked for.
    #[derive(Default)]
    struct Notes(RefCell<Vec<String>>);

    impl EnvLoader for Notes {
        fn load(
            &self,
            n: NameId,
            local: &mut slean_term::Local<'_>,
        ) -> Result<Option<ConstantInfo>, String> {
            self.0.borrow_mut().push(local.name_to_string(n));
            Ok(None)
        }
    }

    /// spec 014 FR116: each check has as much stack as any other one has here, however much there is. So a definition that's too deep for that is found right by nobody, and one that isn't by
    /// everybody; and where there's less than that nobody says anything, whatever was found before.
    #[test]
    fn a_check_has_the_same_stack_wherever_it_is_made() {
        const Q: &str = "Yes.before1";
        // `before (before (… 7))`, so many of them
        let deep = |levels: u32| {
            changed(&[Q], |c, st| {
                let [of, beq] = ["before", "Nat.beq"].map(|n| {
                    let n = st.mk_name_from_dotted(n);
                    st.mk_const(n, LevelsId::EMPTY)
                });
                let seven = st.mk_nat_small(7);
                let e = (0..levels).fold(seven, |e, _| st.mk_app(of, e));
                let ConstantInfo::Defn(d) = c else {
                    unreachable!()
                };
                d.value = st.mk_apps(beq, &[e, seven]);
            })
        };
        let run = slean_base::thread::Builder::new()
            .stack_size(5 * STACK)
            .spawn(move || {
                let loading = Loading::new(NoLoader);
                for (levels, want) in [(1 << 10, Some(true)), (1 << 20, Some(false))] {
                    let ex = deep(levels);
                    for room in [super::STACK + (1 << 20), 4 * STACK] {
                        for believes in [false, true, true] {
                            let of = (Q, u32::MAX, believes);
                            let is = asked_with(&loading, room, &ex, of, |g, floor| {
                                g.go(u64::MAX, Limits::default(), floor)
                            });
                            assert_eq!(is, want, "{levels} levels, {room} bytes, {believes}");
                        }
                    }
                    let (little, of) = (super::STACK / 2, (Q, u32::MAX, true));
                    let is = asked_with(&loading, little, &ex, of, |g, floor| {
                        let is = g.go(u64::MAX, Limits::default(), floor);
                        (is, g.needs_stack())
                    });
                    assert_eq!(is, (None, true), "{levels} levels");
                }
            });
        run.expect("a thread").join().expect("the test is right");
    }

    /// spec 014 FR116: a constant's digest is another one when anything is that it says, and so is that of whatever names it, at any distance; all others keep theirs.
    #[test]
    fn a_digest_leaves_nothing_out() {
        const ROOT: &str = "Yes.long";
        with_room(|| {
            let ex = as_it_is();
            let (before, own) = digests(&ex, ROOT);
            assert_eq!(digests(&as_it_is(), ROOT), (before.clone(), own));
            // who names whom, by the first types of blocks
            let names = asked(&ex, (ROOT, u32::MAX, true), |g, _| {
                let mut all: BTreeMap<String, Vec<String>> = BTreeMap::new();
                while let Some(more) = g
                    .next()
                    .map(Some)
                    .or((!g.making.is_empty()).then_some(None))
                {
                    if let Some(n) = more {
                        assert!(g.begins(n).is_ok());
                        continue;
                    }
                    let last = g.making.last().expect("one under way");
                    let its = last.names.iter().map(|(_, of)| g.k.name_str(*of));
                    let its = its.collect();
                    all.insert(g.k.name_str(last.of), its);
                    let d = g.digest().ok().expect("its digest");
                    g.has(d);
                }
                all
            });
            let named_by = |of: &str| {
                let mut its = vec![of.to_owned()];
                let mut at = 0;
                while let Some(n) = its.get(at).cloned() {
                    at += 1;
                    let who = names.iter().filter(|(_, all)| all.contains(&n));
                    let who: Vec<_> = who.map(|(w, _)| w.clone()).collect();
                    its.extend(
                        who.into_iter()
                            .filter(|w| !its.contains(w))
                            .collect::<Vec<_>>(),
                    );
                }
                its
            };
            // each constant's type is another one
            for of in before.keys().filter(|n| *n != "Nat" && *n != "Bool") {
                let other = changed(&[of], |c, st| {
                    let m = st.mk_sort(LevelId::ZERO);
                    cval(c).ty = st.mk_app(m, m);
                });
                let (after, its_own) = digests(&other, ROOT);
                let its = named_by(of);
                assert!(
                    its.iter().any(|n| n == ROOT),
                    "{of} is one that it's made of"
                );
                for (n, d) in &before {
                    // (every check goes by the constants that the kernel has rules for)
                    let want = its.contains(n) || its_own != own;
                    let is_another = after.get(n) != Some(d);
                    assert_eq!(is_another, want, "{of} is another one, and {n}");
                }
            }
            // each part of one constant is another one
            for (of, what, change) in each_part() {
                let after = digests(&changed(&[of], change), ROOT).0;
                assert_ne!(after.get(ROOT), before.get(ROOT), "{of}: {what}");
            }
            // of a quotient's constant: which one of the four it is
            let of = "Yes.quotient";
            let before = digests(&ex, of).0;
            let after = changed(&["Quot.lift"], |c, _| {
                let ConstantInfo::Quot(q) = c else {
                    unreachable!()
                };
                q.kind = QuotKind::Ind;
            });
            assert_ne!(digests(&after, of).0.get(of), before.get(of));
        });
    }

    /// spec 014 FR116: another constant under a name whose constant was found right is checked by itself, and so is whatever names it.
    #[test]
    fn a_forged_constant_is_found_by_no_name() {
        with_room(|| {
            let ex = as_it_is();
            for n in ["Yes.long", "Yes.numbers", "Yes.two"] {
                assert_eq!(of(&ex, n).0, Some(true), "{n}");
            }
            let mut wrong = 0;
            for (forged, what, change) in each_part() {
                let (is, _) = of(&changed(&[forged], change), "Yes.long");
                // (a definition's hints and its block's names say nothing of types)
                let says_nothing = ["a definition's hints", "a definition's block"].contains(&what);
                assert_eq!(is, Some(says_nothing), "{forged}: {what}");
                wrong += u32::from(!says_nothing);
            }
            assert!(wrong > 15, "{wrong}");
            // an axiom's statement that has no type, and one that isn't what the question needs. (`Yes.two` names `anyOne` in a theorem's proof alone, and nobody looks at that.)
            let no_type: Change = |c, st| {
                let m = st.mk_sort(LevelId::ZERO);
                cval(c).ty = st.mk_app(m, m);
            };
            let another: Change = |c, st| {
                let nat = st.mk_name_from_dotted("Nat");
                cval(c).ty = st.mk_const(nat, LevelsId::EMPTY);
            };
            assert_eq!(of(&ex, "Yes.like'").0, Some(true));
            for change in [no_type, another] {
                let of = |axiom, n| of(&changed(&[axiom], change), n).0;
                assert_eq!(of("same23", "Yes.like'"), Some(false));
                assert_eq!(of("anyOne", "Yes.two"), Some(true));
            }
            // and the question itself is another one
            let other = changed(&["Yes.numbers"], |c, st| {
                let nat = st.mk_name_from_dotted("Nat");
                let nat = st.mk_const(nat, LevelsId::EMPTY);
                let ConstantInfo::Defn(d) = c else {
                    unreachable!()
                };
                (d.cval.ty, d.value) = (nat, st.mk_nat_small(1));
            });
            assert_eq!(
                of(&other, "Yes.numbers").0,
                Some(false),
                "a `Nat` is no question"
            );
        });
    }

    /// spec 014 FR116: a recheck goes by nothing that was found before, whatever that says.
    #[test]
    fn a_recheck_asks_no_set() {
        with_room(|| {
            let wrong = changed(&["upto"], |c, st| {
                let ConstantInfo::Defn(d) = c else {
                    unreachable!()
                };
                d.value = st.mk_nat_small(7);
            });
            const Q: &str = "Yes.sum";
            assert_eq!(of(&wrong, Q).0, Some(false));
            // somebody says that the wrong one is right, and what names it
            let its = digests(&wrong, Q).0;
            for n in ["upto", Q] {
                right::says_so(*its.get(n).expect("its digest"));
            }
            assert_eq!(of(&wrong, Q).0, Some(true));
            let without = asked(&wrong, (Q, u32::MAX, false), |g, floor| {
                g.go(u64::MAX, Limits::default(), floor)
            });
            assert_eq!(without, Some(false));
            // and so it is where `SLEAN_DEBUG=recheck` asks
            let (store, decls) = &wrong;
            let env = crate::build_env(store, decls).expect("the environment");
            let loading = Loading::new(NoLoader);
            let mut w: Vk<'_, true, false, NoLoader> = Vk::new(store, &env);
            w.loading = Some(&loading);
            w.set_stack_room(STACK);
            let n = w.st.mk_name_from_dotted(Q);
            let e = w.st.mk_const(n, LevelsId::EMPTY);
            assert!(!w.is_grounded(e));
        });
    }

    /// spec 014 FR116: what a check with more steps has found right doesn't count for one that may take fewer; a constant that comes later than the declaration that asks isn't there; and where
    /// it's done piece by piece it comes to the same.
    #[test]
    fn a_grounding_goes_by_its_own_check() {
        with_room(|| {
            let ex = as_it_is();
            const Q: &str = "Yes.again2";
            assert_eq!(of(&ex, Q).0, Some(true));
            for (steps, want) in [(1, Some(false)), (1 << 30, Some(true))] {
                for believes in [true, false] {
                    let is = asked(&ex, (Q, u32::MAX, believes), |g, floor| {
                        let limits = Limits {
                            steps: Some(steps),
                            ..Limits::default()
                        };
                        g.go(u64::MAX, limits, floor)
                    });
                    assert_eq!(is, want, "{steps} steps, {believes}");
                }
            }
            let place = |n: &str| {
                let has = |d: &ExportDecl| {
                    let its = d.constants();
                    its.iter().any(|c| ex.0.name_to_string(c.name()) == n)
                };
                ex.1.iter().position(has).expect("a declaration") as u32
            };
            for (limit, want) in [
                (place(Q) + 1, Some(true)),
                (place(Q), Some(false)),
                (place("again"), Some(false)),
            ] {
                let is = asked(&ex, (Q, limit, true), |g, floor| {
                    g.go(u64::MAX, Limits::default(), floor)
                });
                assert_eq!(is, want, "at {limit}");
            }
            let mut turns = 0;
            let is = asked(&ex, (Q, u32::MAX, false), |g, floor| {
                (1..).find_map(|k| {
                    turns += 1;
                    g.go(k << 10, Limits::default(), floor)
                })
            });
            assert_eq!(is, Some(true));
            assert!(turns > 5, "{turns} turns");
        });
    }
}
