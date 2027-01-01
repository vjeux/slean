//! The environment: constants by name, with the order in which they were declared.

use crate::builtins::{Builtins, asked_for};
use crate::names::Names;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::sync::{Arc, OnceLock};
use slean_term::decl::*;
use slean_term::*;

/// A constant of the environment, as [`Env::get`] finds it.
#[derive(Clone, Copy, Debug)]
pub struct Entry<'e> {
    /// The constant.
    pub info: &'e ConstantInfo,
    /// Its position in declaration order: a declaration checked at position `k` sees
    /// only constants of order `< k`.
    pub order: u32,
}

/// Where an entry's constant is: the export declaration of that index (an
/// [`ExportDecl::Constant`]), or the environment's own copy ([`OWNED`] set).
#[derive(Clone, Copy, Debug)]
struct Slot {
    at: u32,
    order: u32,
}

/// [`Slot::at`]: the constant is `owned[at & !OWNED]`. So an environment has fewer declarations and
/// constants than this ([`crate::build_env`] refuses more; spec 014 FR82).
pub(crate) const OWNED: u32 = 1 << 31;

/// The place `at` of a declaration or a constant, below [`OWNED`]. (The names of a store are fewer,
/// and a name is taken once.)
fn place(at: usize) -> u32 {
    slean_term::number(at, OWNED).expect("fewer than 2^31 declarations and constants")
}

/// The constants known to the kernel. The constants an export declares one by one are read in
/// place, from the declarations the environment was built from ([`Env::of_decls`]): copying them
/// held Mathlib's 739 K constants twice (78 MB of entries and 41 MB of their lists). Every other
/// constant (an inductive block's, one added later) is the environment's own.
#[derive(Default, Clone)]
pub struct Env<'d> {
    decls: &'d [ExportDecl],
    owned: Vec<ConstantInfo>,
    entries: Vec<Slot>,
    /// The entry of each name the dense index does not cover (ids from [`DENSE_NAMES`]).
    map: FxHashMap<NameId, u32>,
    /// The entry of each name below `dense.len()` (`u32::MAX`: none), indexed by name id:
    /// a store's name ids are dense, so most lookups need no hashing.
    dense: Vec<u32>,
    /// What [`Env::own`] found.
    own: OnceLock<Vec<NameId>>,
    /// What [`Env::names`] found.
    names: OnceLock<Option<Names>>,
    /// What [`Env::builtins`] found.
    builtins: OnceLock<Option<Builtins>>,
    /// What [`Env::checked`] keeps.
    checked: OnceLock<Builtins>,
    /// The constants that it began with ([`Env::on`]).
    began: Option<Began>,
}

/// Constants that others have, too.
#[derive(Clone)]
struct Began {
    env: Arc<Env<'static>>,
    /// The first name that isn't of their store.
    first: NameId,
}

/// The largest name id the dense index covers (larger and local ids use the map).
const DENSE_NAMES: u32 = 1 << 26;

impl<'d> Env<'d> {
    /// An empty environment.
    pub fn new() -> Env<'d> {
        Env::default()
    }

    /// An empty environment whose constants [`Env::add_decl`] reads from `decls`.
    pub fn of_decls(decls: &'d [ExportDecl]) -> Env<'d> {
        Env {
            decls,
            ..Env::default()
        }
    }

    /// spec 014 FR118: an environment that begins with the constants of `env`, for a store that begins with their terms and whose first name of its own is `first` ([`Store::on`](slean_term::Store::on)). What's added or
    /// replaced here is this one's alone.
    pub fn on(env: Arc<Env<'static>>, first: NameId) -> Env<'d> {
        assert!(env.began.is_none(), "constants that are all its own");
        Env {
            began: Some(Began { env, first }),
            ..Env::default()
        }
    }

    /// The number of constants.
    pub fn len(&self) -> usize {
        self.iter().count()
    }

    /// Whether there is no constant.
    pub fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    /// The constant of slot `s`.
    #[inline]
    fn info(&self, s: Slot) -> &ConstantInfo {
        if s.at & OWNED != 0 {
            &self.owned[(s.at & !OWNED) as usize]
        } else {
            match &self.decls[s.at as usize] {
                ExportDecl::Constant(c) => c,
                ExportDecl::Inductive { .. } => unreachable!("a block's constants are owned"),
            }
        }
    }

    /// The entry of slot `i`.
    #[inline]
    fn entry(&self, i: u32) -> Entry<'_> {
        let s = self.entries[i as usize];
        Entry {
            info: self.info(s),
            order: s.order,
        }
    }

    /// Where the name `n` is in the dense index, if it goes there: it begins with the first name that isn't of the store that this one began with.
    #[inline]
    fn dense_place(&self, n: NameId) -> Option<usize> {
        let first = self.began.as_ref().map_or(0, |its| its.first.0);
        let place = n.0.checked_sub(first)?;
        (n.0 < DENSE_NAMES).then_some(place as usize)
    }

    /// The slot of the constant named `n`, one of its own.
    #[inline]
    fn slot_of(&self, n: NameId) -> Option<u32> {
        match self.dense_place(n) {
            Some(place) => Some(*self.dense.get(place)?).filter(|i| *i != u32::MAX),
            None => self.map.get(&n).copied(),
        }
    }

    /// Whether the constant named `n` is one that this environment began with ([`Env::on`]).
    pub fn began_with(&self, n: NameId) -> bool {
        let began = self.began.as_ref();
        began.is_some_and(|its| its.env.get(n).is_some())
    }

    /// The constant named `n`, whatever its order.
    #[inline]
    pub fn get(&self, n: NameId) -> Option<Entry<'_>> {
        match self.slot_of(n) {
            Some(i) => Some(self.entry(i)),
            None => self.began.as_ref()?.env.get(n),
        }
    }

    /// Those of `names` that are a Lean release's own here, with all that they're made of ([`crate::own`]): found once, for whoever asks. The
    /// constants' names and terms are `st`'s.
    pub(crate) fn own(&self, st: &Frozen, names: &[NameId]) -> &[NameId] {
        (self.own).get_or_init(|| crate::own::own_of(st, self, names))
    }

    /// The well-known names in `st`, whose names the constants' are, if it has them all: found once, for whoever asks, since an id stays what it is.
    pub(crate) fn names(&self, st: &Frozen) -> Option<&Names> {
        let find = || Some(Names::new(&mut st.local())).filter(Names::is_of_base);
        self.names.get_or_init(find).as_ref()
    }

    /// The built-ins by their shapes ([`Builtins::of`]), where each constant that says which they are is one of these, and all that belong with them: found
    /// once, for whoever asks. None where one isn't: a loader may have it.
    pub(crate) fn builtins(&self, st: &Frozen) -> Option<Builtins> {
        *self.builtins.get_or_init(|| {
            let n = self.names(st)?;
            let mut left = asked_for(n);
            let mut seen: FxHashSet<NameId> = left.iter().copied().collect();
            while let Some(c) = left.pop() {
                let related = self.get(c)?.info.related();
                left.extend(related.copied().filter(|m| seen.insert(*m)));
            }
            Some(Builtins::of(st, n, &|c| Some(self.get(c)?.info.clone())))
        })
    }

    /// The built-ins that are Lean's by more than their shapes, as an export's check takes them (spec 014 FR63, FR64), if somebody has found them.
    pub(crate) fn checked(&self) -> Option<Builtins> {
        self.checked.get().copied()
    }

    /// `find` finds those: once, for whoever asks, who waits for it meanwhile.
    pub(crate) fn checks(&self, find: impl FnOnce() -> Builtins) {
        self.checked.get_or_init(find);
    }

    /// Another constant of a name than before, or one more: what was found of all is asked again.
    fn changes(&mut self) {
        self.own = OnceLock::new();
        self.builtins = OnceLock::new();
        self.checked = OnceLock::new();
    }

    /// Records slot `s` for name `n`, which has none here.
    fn put(&mut self, n: NameId, s: Slot) {
        self.changes();
        let i = place(self.entries.len());
        match self.dense_place(n) {
            Some(place) => {
                if self.dense.len() <= place {
                    self.dense.resize(place + 1, u32::MAX);
                }
                self.dense[place] = i;
            }
            None => _ = self.map.insert(n, i),
        }
        self.entries.push(s);
    }

    /// The constant `info` in a slot of its own.
    fn put_own(&mut self, info: ConstantInfo, order: u32) {
        let (n, at) = (info.name(), place(self.owned.len()) | OWNED);
        self.owned.push(info);
        self.put(n, Slot { at, order });
    }

    /// Adds a constant; returns false if the name is taken.
    pub fn add(&mut self, info: ConstantInfo, order: u32) -> bool {
        let is_free = self.get(info.name()).is_none();
        if is_free {
            self.put_own(info, order);
        }
        is_free
    }

    /// Adds the constant declaration `k` of [`Env::of_decls`]' declarations declares (an
    /// [`ExportDecl::Constant`]), read in place; returns false if the name is taken.
    pub fn add_decl(&mut self, k: usize, order: u32) -> bool {
        let ExportDecl::Constant(c) = &self.decls[k] else {
            unreachable!("declaration {k} declares one constant");
        };
        let (n, at) = (c.name(), place(k));
        let is_free = self.get(n).is_none();
        if is_free {
            self.put(n, Slot { at, order });
        }
        is_free
    }

    /// Replaces a constant in place (same name). One that this environment began with stays as it is for the others.
    pub fn replace(&mut self, info: ConstantInfo) {
        let n = info.name();
        if let Some(i) = self.slot_of(n) {
            self.changes();
            let at = place(self.owned.len()) | OWNED;
            self.owned.push(info);
            self.entries[i as usize].at = at;
        } else if let Some(order) = self.get(n).map(|its| its.order) {
            self.put_own(info, order);
        }
    }

    /// Removes constant `n`: it is no longer found (its entry stays, out of reach). Whether it
    /// was there. (One that the environment began with isn't its own to remove: what it had of its own in place of that goes, and that is found again.)
    pub fn hide(&mut self, n: NameId) -> bool {
        self.changes();
        match self.dense_place(n) {
            Some(place) => {
                let slot = self.dense.get_mut(place);
                slot.is_some_and(|slot| std::mem::replace(slot, u32::MAX) != u32::MAX)
            }
            None => self.map.remove(&n).is_some(),
        }
    }

    /// Iterates over the constants, those that it began with first, each in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = Entry<'_>> {
        let began = self.began.iter().flat_map(|its| its.env.iter_own());
        let began = began.filter(|e| self.slot_of(e.info.name()).is_none());
        began.chain(self.iter_own())
    }

    /// Those of its own.
    fn iter_own(&self) -> impl Iterator<Item = Entry<'_>> {
        (0..self.entries.len() as u32)
            .map(|i| (i, self.entry(i)))
            .filter(|(i, e)| self.slot_of(e.info.name()) == Some(*i))
            .map(|(_, e)| e)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use slean_base::random::Random;

    fn axiom(n: u32, ty: ExprId) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: NameId(n),
                level_params: vec![],
                ty,
            },
            is_unsafe: false,
        })
    }

    /// spec 014 FR82: an export with as many declarations as places have no number is declined, one
    /// fewer is not, and no place past them is another's.
    #[test]
    fn a_declaration_past_the_last_place_is_declined() {
        let store = slean_term::Store::new();
        let decls: Vec<ExportDecl> = {
            use slean_term::TermsMut;
            let mut b = store.builder();
            let ty = b.mk_sort(slean_term::LevelId::ZERO);
            let names = ["a", "b", "c"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
            names.map(|n| ExportDecl::Constant(axiom(n.0, ty))).to_vec()
        };
        let store = store.freeze();
        let env = crate::build_env_below(4, &store, &decls).expect("fewer than four");
        assert_eq!(env.len(), 3);
        let Err(e) = crate::build_env_below(3, &store, &decls) else {
            panic!("three are not fewer than three");
        };
        assert_eq!((e.decl, e.name.as_str()), (2, "c"));
        assert_eq!(e.error.failure(), crate::error::Failure::Decline);
        assert_eq!(place(OWNED as usize - 1), OWNED - 1);
        for past in [OWNED as usize, 1 << 32] {
            std::panic::catch_unwind(|| place(past)).expect_err("no place");
        }
    }

    /// A store with the kernel's names, and constants for those that [`asked_for`] has: `Nat` and its constructors as Lean's are, all others axioms of type `Type`.
    pub(crate) struct Lean {
        pub(crate) store: Frozen,
        pub(crate) names: Names,
        ty: ExprId,
        nat: ExprId,
        to_nat: ExprId,
    }

    impl Lean {
        pub(crate) fn new() -> Lean {
            use slean_term::{LevelId, LevelsId, TermsMut};
            let store = Names::new_store();
            let mut b = store.builder();
            let names = Names::new(&mut b);
            let one = b.mk_succ(LevelId::ZERO);
            let ty = b.mk_sort(one);
            let nat = b.mk_const(names.nat, LevelsId::EMPTY);
            let to_nat = b.mk_pi(names.nat, nat, nat, BinderInfo::Default);
            Lean {
                store: store.freeze(),
                names,
                ty,
                nat,
                to_nat,
            }
        }

        pub(crate) fn axiom(&self, name: NameId) -> ConstantInfo {
            axiom(name.0, self.ty)
        }

        /// `Nat` with the constructors `ctors`.
        fn nat(&self, ctors: Vec<NameId>) -> ConstantInfo {
            ConstantInfo::Induct(InductiveVal {
                cval: ConstantVal {
                    name: self.names.nat,
                    level_params: vec![],
                    ty: self.ty,
                },
                num_params: 0,
                num_indices: 0,
                all: vec![self.names.nat],
                ctors,
                num_nested: 0,
                is_rec: true,
                is_unsafe: false,
                is_reflexive: false,
            })
        }

        fn ctor(&self, name: NameId, cidx: u32, ty: ExprId) -> ConstantInfo {
            ConstantInfo::Ctor(ConstructorVal {
                cval: ConstantVal {
                    name,
                    level_params: vec![],
                    ty,
                },
                induct: self.names.nat,
                cidx,
                num_params: 0,
                num_fields: cidx,
                is_unsafe: false,
            })
        }

        /// All of them, each that belongs to another behind none that isn't there yet but itself.
        pub(crate) fn constants(&self) -> Vec<ConstantInfo> {
            let n = &self.names;
            let constant = |c| match c {
                c if c == n.nat => self.nat(vec![n.nat_zero, n.nat_succ]),
                c if c == n.nat_zero => self.ctor(c, 0, self.nat),
                c if c == n.nat_succ => self.ctor(c, 1, self.to_nat),
                c => self.axiom(c),
            };
            asked_for(n).into_iter().map(constant).collect()
        }
    }

    /// spec 014 FR29, FR20: the built-ins of an environment are found once, and again after each change of its constants: another one of a name, one more,
    /// one that's hidden. One that lacks a constant which says what they are, or one that belongs with it, can't say.
    #[test]
    fn the_built_ins_are_found_again_after_a_change() {
        let lean = Lean::new();
        let (store, n) = (&lean.store, &lean.names);
        let mut env = Env::new();
        for c in lean.constants() {
            assert_eq!(env.builtins(store), None, "not all are there");
            assert!(env.add(c, 0));
        }
        let is = |env: &Env<'_>| env.builtins(store).map(|b| b.nat);
        assert_eq!(is(&env), Some(true));
        env.replace(lean.nat(vec![n.nat_succ, n.nat_zero]));
        assert_eq!(is(&env), Some(false), "another one");
        env.replace(lean.nat(vec![n.nat_zero, n.nat_succ, n.eq]));
        assert_eq!(is(&env), None, "one that belongs with it isn't there");
        assert!(env.add(lean.axiom(n.eq), 0));
        assert_eq!(is(&env), Some(false), "three constructors");
        env.replace(lean.nat(vec![n.nat_zero, n.nat_succ]));
        assert_eq!(is(&env), Some(true));
        assert!(env.hide(n.list_cons));
        assert_eq!(is(&env), None, "one is hidden");
        assert!(env.add(lean.axiom(n.list_cons), 0));
        assert_eq!(is(&env), Some(true));
        // a store without the names
        let without = slean_term::Store::new().freeze();
        assert_eq!(Env::new().builtins(&without), None);
    }

    /// spec 014 FR118: an environment that begins with others' constants answers as one that has all of them itself, whatever is added, replaced and hidden in it, in any order; and what others began with is as it was. Its own index
    /// has places from its store's first own name on, so what a file adds takes no more than that.
    #[test]
    fn an_environment_on_anothers_constants_answers_as_one_with_all_of_them() {
        // (a name's number, and what its constant says)
        const FIRST: u32 = 1 << 16;
        let says =
            |env: &Env<'_>, n: u32| env.get(NameId(n)).map(|e| (e.info.cval().ty.0, e.order));
        let mut theirs = Env::new();
        (0..60).for_each(|n| assert!(theirs.add(axiom(3 * n, ExprId(n)), 0)));
        let theirs = Arc::new(theirs);
        let mut random = Random::new(118);
        for _ in 0..200 {
            let mut env = Env::on(theirs.clone(), NameId(FIRST));
            let mut alone = Env::new();
            (0..60).for_each(|n| assert!(alone.add(axiom(3 * n, ExprId(n)), 0)));
            for step in 0..60 {
                let n = match random.below(3) {
                    0 => 3 * random.below(60) as u32,
                    1 => random.below(180) as u32,
                    _ => FIRST + random.below(40) as u32,
                };
                let c = axiom(n, ExprId(1000 + step));
                let is_theirs = theirs.get(NameId(n)).is_some();
                match random.below(3) {
                    0 => assert_eq!(env.add(c.clone(), step), alone.add(c, step)),
                    1 => {
                        env.replace(c.clone());
                        alone.replace(c);
                    }
                    _ if is_theirs => {
                        // (what the environment had in its place goes: it's theirs again)
                        env.hide(NameId(n));
                        alone.replace(axiom(n, ExprId(n / 3)));
                    }
                    _ => assert_eq!(env.hide(NameId(n)), alone.hide(NameId(n))),
                }
                assert_eq!(env.began_with(NameId(n)), is_theirs);
            }
            let names = (0..200).chain(FIRST..FIRST + 50);
            names.for_each(|n| assert_eq!(says(&env, n), says(&alone, n), "{n}"));
            let all = |env: &Env<'_>| {
                let mut all: Vec<_> = env.iter().map(|e| e.info.name().0).collect();
                all.sort_unstable();
                all
            };
            assert_eq!(all(&env), all(&alone));
            assert_eq!((env.len(), env.is_empty()), (alone.len(), alone.is_empty()));
            assert!(env.dense.len() <= 50);
        }
        assert_eq!(says(&theirs, 3), Some((1, 0)));
        assert_eq!(theirs.len(), 60);
        let none = Env::on(Arc::new(Env::new()), NameId(FIRST));
        assert!(none.is_empty() && none.get(NameId(0)).is_none());
    }

    /// spec 014 FR118, FR29: which built-ins there are is found again where one is added to those that an environment began with, or stands in the place of one of these.
    #[test]
    fn the_built_ins_are_of_what_it_began_with_too() {
        let lean = Lean::new();
        let (store, n) = (&lean.store, &lean.names);
        let (mut theirs, all) = (Env::new(), lean.constants());
        let (last, first) = all.split_last().expect("some");
        first.iter().for_each(|c| assert!(theirs.add(c.clone(), 0)));
        // (nobody finds them there, and that's kept)
        assert_eq!(theirs.builtins(store), None);
        let mut env = Env::on(Arc::new(theirs), store.first_name_behind());
        assert_eq!(env.builtins(store), None);
        assert!(env.add(last.clone(), 0));
        let is = |env: &Env<'_>| env.builtins(store).map(|b| b.nat);
        assert_eq!(is(&env), Some(true));
        env.replace(lean.nat(vec![n.nat_succ, n.nat_zero]));
        assert_eq!(is(&env), Some(false), "another one in its place");
        assert!(env.hide(n.nat));
        assert_eq!(is(&env), Some(true), "the one that it began with");
        assert!(env.hide(last.name()));
        assert_eq!(is(&env), None);
    }

    /// spec 014 FR69, FR20: a declared constant is read in place from its declaration, an added one is
    /// the environment's own, a name is taken once, the anonymous one like any other, and a hidden
    /// constant is found no more (and its name is free again).
    #[test]
    fn constants_are_read_in_place_and_found_by_name() {
        let decls = vec![
            ExportDecl::Constant(axiom(5, ExprId(1))),
            ExportDecl::Constant(axiom(6, ExprId(2))),
        ];
        let mut env = Env::of_decls(&decls);
        assert!(env.add_decl(0, 0));
        assert!(env.add_decl(1, 1));
        assert!(!env.add(axiom(5, ExprId(3)), 2), "a name is taken once");
        assert!(env.get(NameId::ANONYMOUS).is_none());
        assert!(env.add(axiom(0, ExprId(4)), 2));
        assert!(!env.add(axiom(0, ExprId(4)), 3), "once");
        let e = env.get(NameId::ANONYMOUS).expect("the anonymous name");
        assert_eq!((e.info.cval().ty, e.order), (ExprId(4), 2));
        let e = env.get(NameId(6)).expect("declared");
        assert!(std::ptr::eq(
            e.info,
            match &decls[1] {
                ExportDecl::Constant(c) => c,
                _ => unreachable!(),
            }
        ));
        assert_eq!(e.order, 1);
        assert!(
            env.add(axiom(u32::MAX >> 1, ExprId(5)), 4),
            "a name past the dense index"
        );
        assert!(env.get(NameId(u32::MAX >> 1)).is_some());
        env.replace(axiom(6, ExprId(7)));
        assert_eq!(
            env.get(NameId(6)).map(|e| e.info.cval().ty),
            Some(ExprId(7))
        );
        assert!(env.hide(NameId(5)));
        assert!(env.get(NameId(5)).is_none());
        let names: Vec<u32> = env.iter().map(|e| e.info.name().0).collect();
        assert_eq!(names, vec![6, 0, u32::MAX >> 1]);
        assert!(
            env.add(axiom(5, ExprId(8)), 5),
            "a hidden name is free again"
        );
    }
}
