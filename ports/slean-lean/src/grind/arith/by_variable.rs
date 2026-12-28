//! What a solver of `grind`'s keeps for each of its variables, in the engine's form, with what's needed to fill the `PersistentArray`s that Lean
//! has for it (spec 027 FR81): a field says what it did when Lean's code last had the goal, and is filled with what came since by the steps that
//! Lean's functions take.

use crate::data::data::persistent_array::{get_bang, is_as_pushed, map_with, modify, set};
use crate::data::panic::out_of_bounds;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_base::number::Natural;
use slean_base::rational::Rational;
use slean_base::sync::Arc;
use slean_init::arith::init::data::rat::basic::{lean_rat, rational};
use slean_meta_arena::grind::shared::{Pages, shared};
use slean_rt::containers::PersistentArrayExt;

/// Where the elements of a `PersistentArray` are, which stand here in the order in which `for` goes through them. In one that Lean's functions
/// made each is at its number: `None`. A program can make another one, whose `size` isn't that of its elements, or that has them elsewhere than
/// it says (spec 002 FR36). Then it's that array, with the elements' numbers in their places, and Lean's own functions on it say what's found,
/// changed, added or taken off, and what's reported.
#[derive(Clone, Default)]
struct Places(Option<ByHand>);

#[derive(Clone)]
struct ByHand {
    now: PersistentArray<Nat>,
    /// As it was when its field was filled.
    filled: PersistentArray<Nat>,
}

impl Places {
    /// Those of the field `a`.
    fn of<L: Value>(a: &PersistentArray<L>) -> Places {
        if is_as_pushed(a) {
            return Places(None);
        }
        let mut n = 0;
        let now = map_with(a.clone(), |_| {
            n += 1;
            Nat::small(n - 1)
        });
        let filled = now.clone();
        Places(Some(ByHand { now, filled }))
    }

    /// The array that a program made; else one without elements, whose reports are those of any other.
    fn array(&self) -> PersistentArray<Nat> {
        let hand = self.0.as_ref();
        hand.map_or_else(PersistentArray::empty, |h| h.now.clone())
    }

    /// `xs.size`, where `xs` has `n` elements.
    fn size(&self, n: usize) -> Nat {
        let hand = self.0.as_ref();
        hand.map_or_else(
            || Nat::small(n),
            |h| PersistentArrayExt::size(&h.now).clone(),
        )
    }

    /// The element that `xs.modify x` changes.
    fn at(&self, x: &Natural, n: usize) -> Option<usize> {
        let Some(hand) = &self.0 else {
            return Some(x.cut().min(n)).filter(|i| *i < n);
        };
        let mut at = None;
        modify(hand.now.clone(), &Nat::from(x), |i| {
            at = i.to_small();
            i
        });
        at
    }

    /// The element that `xs.set x` changes, and Lean's report where there's none.
    fn set(&self, x: &Natural, n: usize) -> Option<usize> {
        self.at(x, n).or_else(|| {
            set(self.array(), &Nat::from(x), Nat::small(0));
            None
        })
    }

    /// `xs.get! x`, and Lean's report where there's none.
    fn get_bang(&self, x: &Natural, n: usize) -> Option<usize> {
        self.at(x, n).or_else(|| {
            let none = Inhabited::mk(Nat::small(0));
            get_bang(&none, &self.array(), &Nat::from(x));
            None
        })
    }

    /// `xs[x]!`, which asks `size` before that.
    fn get(&self, x: &Natural, n: usize) -> Option<usize> {
        if Nat::from(x) < self.size(n) {
            return self.get_bang(x, n);
        }
        out_of_bounds(Nat::small(0));
        None
    }

    /// The elements' numbers as `for` goes through them.
    fn iter(&self, n: usize) -> impl Iterator<Item = usize> {
        let each = self.0.is_none().then_some(0..n);
        let hand = self.0.iter().flat_map(|h| h.now.elems());
        let hand = hand.filter_map(|i| i.to_small());
        each.into_iter().flatten().chain(hand)
    }

    /// `xs.push` of an element behind `n` others.
    fn push(&mut self, n: usize) {
        if let Some(hand) = &mut self.0 {
            let now = std::mem::replace(&mut hand.now, PersistentArray::empty());
            hand.now = now.push(Nat::small(n));
        }
    }

    /// The field `a` of an array that a program made, with `n` elements now: each is what `lean` gives for its number and for what `a` has there.
    fn fill<L: Value>(
        &mut self,
        a: &PersistentArray<L>,
        n: usize,
        mut lean: impl FnMut(usize, Option<L>) -> L,
    ) -> Option<Obj> {
        let hand = self.0.as_mut()?;
        // (each is below `n`)
        let number = |i: &Nat| i.cut().min(n - 1);
        let there = hand.filled.elems().into_iter().zip(a.elems());
        let mut there: FxHashMap<usize, L> = there.map(|(i, x)| (number(&i), x)).collect();
        hand.filled = hand.now.clone();
        let of = |i: &Nat| lean(number(i), there.remove(&number(i)));
        Some(map_with(hand.now.clone(), of).into_obj())
    }

    /// The objects that it holds.
    fn objs(&self) -> impl Iterator<Item = &Obj> {
        let hand = self.0.iter();
        hand.flat_map(|h| [h.now.as_obj(), h.filled.as_obj()])
    }
}

/// Constraints in the order that they came in. (Behind one more [`Arc`]: whoever goes through them holds them all for as long.)
pub(crate) type All<C> = Arc<Pages<C>>;

/// A variable's constraints of one kind.
#[derive(Clone)]
struct List<C> {
    all: All<C>,
    /// How many of them its place in the field has; `None`: that has others.
    filled: Option<usize>,
    /// Whether that's an array which a program made.
    by_hand: bool,
}

/// Each variable's constraints of one kind: a field `PArray (PArray C)`.
#[derive(Clone)]
pub(crate) struct Lists<C> {
    lists: Pages<List<C>>,
    places: Places,
    /// How many variables the field has, and which of their lists changed since.
    there: usize,
    changed: Vec<usize>,
}

impl<C: Clone> Lists<C> {
    /// What the field says.
    pub(crate) fn of<L: Value>(field: &Obj, mut of: impl FnMut(&L) -> C) -> Self {
        let field = PersistentArray::<PersistentArray<L>>::cast_ref(field);
        let mut lists = Pages::default();
        field.foldl((), |(), cs| {
            let mut all = Pages::default();
            cs.foldl((), |(), c| all.push(of(c)));
            let (filled, by_hand) = (Some(all.len()), !is_as_pushed(cs));
            let all = shared(all);
            lists.push(List {
                all,
                filled,
                by_hand,
            });
        });
        let (places, there, changed) = (Places::of(field), lists.len(), Vec::new());
        Lists {
            lists,
            places,
            there,
            changed,
        }
    }

    /// `xs.size`
    pub(crate) fn size(&self) -> Nat {
        self.places.size(self.lists.len())
    }

    /// `xs[x]!`
    pub(crate) fn get(&self, x: &Natural) -> All<C> {
        let i = self.places.get(x, self.lists.len());
        i.map_or_else(All::default, |i| Arc::clone(&self.lists[i].all))
    }

    /// `for cs in xs`
    pub(crate) fn lists(&self) -> impl Iterator<Item = &All<C>> {
        let places = self.places.iter(self.lists.len());
        places.map(|i| &self.lists[i].all)
    }

    /// `for cs in xs do for c in cs`
    pub(crate) fn iter(&self) -> impl Iterator<Item = &C> {
        self.lists().flat_map(|l| l.iter())
    }

    /// `xs.push {}`
    pub(crate) fn add_variable(&mut self) {
        self.places.push(self.lists.len());
        let (all, filled, by_hand) = (All::default(), Some(0), false);
        self.lists.push(List {
            all,
            filled,
            by_hand,
        });
    }

    /// `xs.rightpad n {}`
    pub(crate) fn pad(&mut self, n: &Nat) {
        for _ in 0..n.cut().min(usize::MAX) {
            if self.size() >= *n {
                return;
            }
            self.add_variable();
        }
    }

    /// The list numbered `i`, about to change.
    fn list(&mut self, i: usize) -> &mut List<C> {
        let list = &self.lists[i];
        if i < self.there && list.filled == Some(list.all.len()) {
            self.changed.push(i);
        }
        &mut self.lists[i]
    }

    /// `xs.modify x (·.push c)`
    pub(crate) fn push(&mut self, x: &Natural, c: C) {
        if let Some(i) = self.places.at(x, self.lists.len()) {
            Arc::make_mut(&mut self.list(i).all).push(c);
        }
    }

    /// The list numbered `i` made anew of those that stay. The others, each with what `goes` says of it.
    fn part<K>(&mut self, i: usize, goes: impl Fn(&C) -> Option<K>) -> Vec<(K, C)> {
        let all = Arc::clone(&self.lists[i].all);
        let (mut taken, mut kept) = (Vec::new(), Pages::default());
        for c in all.iter() {
            match goes(c) {
                Some(k) => taken.push((k, c.clone())),
                None => kept.push(c.clone()),
            }
        }
        // (where none goes, Lean makes an array of the same constraints)
        if !taken.is_empty() || self.lists[i].by_hand {
            let (all, filled, by_hand) = (shared(kept), None, false);
            *self.list(i) = List {
                all,
                filled,
                by_hand,
            };
        }
        taken
    }

    /// `xs.modify x (·.filter …)`: without those that go.
    pub(crate) fn remove(&mut self, x: &Natural, goes: impl Fn(&C) -> bool) {
        if let Some(i) = self.places.at(x, self.lists.len()) {
            self.part(i, |c| goes(c).then_some(()));
        }
    }

    /// `xs.set x` with those of `xs[x]!` that stay. The others, each with what `goes` says of it.
    pub(crate) fn take<K>(&mut self, x: &Natural, goes: impl Fn(&C) -> Option<K>) -> Vec<(K, C)> {
        let from = self.places.get(x, self.lists.len());
        let at = self.places.set(x, self.lists.len());
        match (from, at) {
            (Some(i), _) => self.part(i, goes),
            (None, at) => {
                // (`size` says that there's none, and there is one: it's given none)
                at.map(|i| self.part(i, |_| Some(())));
                Vec::new()
            }
        }
    }

    /// `xs.map fun _ => {}`
    pub(crate) fn clear(&mut self) {
        for i in 0..self.lists.len() {
            self.part(i, |_| Some(()));
        }
    }

    pub(crate) fn is_behind(&self) -> bool {
        self.there < self.lists.len() || !self.changed.is_empty()
    }

    /// The field with what came since it was filled.
    pub(crate) fn fill<L: Value>(&mut self, field: Obj, mut lean: impl FnMut(&C) -> L) -> Obj {
        let mut a = PersistentArray::<PersistentArray<L>>::from_obj(field);
        let changed = std::mem::take(&mut self.changed);
        let new = std::mem::replace(&mut self.there, self.lists.len())..self.lists.len();
        let lists = &mut self.lists;
        let mut filled = |i: usize, there: Option<PersistentArray<L>>| {
            let list = &mut lists[i];
            let (cs, first) = match (there, list.filled) {
                (Some(cs), Some(n)) => (cs, n),
                _ => (PersistentArray::empty(), 0),
            };
            list.filled = Some(list.all.len());
            let news = list.all.iter_from(first).map(&mut lean);
            news.fold(cs, |cs, c| cs.push(c))
        };
        if let Some(field) = self.places.fill(&a, new.end, &mut filled) {
            return field;
        }
        for i in changed {
            a = modify(a, &Nat::small(i), |cs| filled(i, Some(cs)));
        }
        new.fold(a, |a, i| a.push(filled(i, None))).into_obj()
    }

    /// The objects that it holds itself.
    pub(crate) fn objs(&self) -> impl Iterator<Item = &Obj> {
        self.places.objs()
    }
}

/// A variable's constraint of one kind, if it has one.
#[derive(Clone)]
struct Slot<C> {
    c: Option<C>,
    /// Whether its place in the field has another one.
    is_new: bool,
}

/// Each variable's constraint of one kind, if it has one: a field `PArray (Option C)`.
#[derive(Clone)]
pub(crate) struct Slots<C> {
    slots: Pages<Slot<C>>,
    places: Places,
    /// How many variables the field has, and which of their constraints changed since; `None`: it's to be made anew.
    there: Option<usize>,
    changed: Vec<usize>,
}

impl<C: Clone> Slots<C> {
    /// What the field says.
    pub(crate) fn of<L: Value>(field: &Obj, mut of: impl FnMut(&L) -> C) -> Self {
        let field = PersistentArray::<LOption<L>>::cast_ref(field);
        let mut slots = Pages::default();
        field.foldl((), |(), c| {
            let (c, is_new) = (c.get().map(&mut of), false);
            slots.push(Slot { c, is_new });
        });
        let (places, there, changed) = (Places::of(field), Some(slots.len()), Vec::new());
        Slots {
            slots,
            places,
            there,
            changed,
        }
    }

    /// `xs.size`
    pub(crate) fn size(&self) -> Nat {
        self.places.size(self.slots.len())
    }

    /// `xs[x]!`
    pub(crate) fn get(&self, x: &Natural) -> Option<&C> {
        let i = self.places.get(x, self.slots.len())?;
        self.slots[i].c.as_ref()
    }

    /// `xs[x]?.bind id`
    pub(crate) fn find(&self, x: &Natural) -> Option<&C> {
        let is_there = Nat::from(x) < self.size();
        is_there.then(|| self.get(x)).flatten()
    }

    /// `for c in xs`
    pub(crate) fn iter(&self) -> impl Iterator<Item = Option<&C>> {
        let places = self.places.iter(self.slots.len());
        places.map(|i| self.slots[i].c.as_ref())
    }

    /// `xs.push none`
    pub(crate) fn add_variable(&mut self) {
        self.places.push(self.slots.len());
        let (c, is_new) = (None, true);
        self.slots.push(Slot { c, is_new });
    }

    /// `xs.rightpad n none`
    pub(crate) fn pad(&mut self, n: &Nat) {
        for _ in 0..n.cut().min(usize::MAX) {
            if self.size() >= *n {
                return;
            }
            self.add_variable();
        }
    }

    fn change(&mut self, i: usize, c: Option<C>) {
        let slot = &mut self.slots[i];
        slot.c = c;
        if !std::mem::replace(&mut slot.is_new, true) {
            self.changed.push(i);
        }
    }

    /// `xs.set x c`
    pub(crate) fn set(&mut self, x: &Natural, c: Option<C>) {
        if let Some(i) = self.places.set(x, self.slots.len()) {
            self.change(i, c);
        }
    }

    /// `xs.map fun _ => none`
    pub(crate) fn clear(&mut self) {
        for i in 0..self.slots.len() {
            if self.slots[i].c.is_some() {
                self.change(i, None);
            }
        }
    }

    /// The array of what `new` makes of `xs.get! x`, for each `x` of `xs`.
    pub(crate) fn reorder(&mut self, xs: &[usize], new: impl Fn(&C) -> C) {
        let mut slots = Pages::default();
        for x in xs {
            let i = self.places.get_bang(&(*x).into(), self.slots.len());
            let c = i.and_then(|i| self.slots[i].c.as_ref()).map(&new);
            slots.push(Slot { c, is_new: true });
        }
        let (places, there, changed) = (Places(None), None, Vec::new());
        *self = Slots {
            slots,
            places,
            there,
            changed,
        };
    }

    pub(crate) fn is_behind(&self) -> bool {
        self.there != Some(self.slots.len()) || !self.changed.is_empty()
    }

    /// The field with what came since it was filled.
    pub(crate) fn fill<L: Value>(&mut self, field: Obj, mut lean: impl FnMut(&C) -> L) -> Obj {
        let there = self.there.replace(self.slots.len());
        let mut a = match there {
            Some(_) => PersistentArray::<LOption<L>>::from_obj(field),
            None => PersistentArray::empty(),
        };
        let changed = std::mem::take(&mut self.changed);
        let new = there.unwrap_or(0)..self.slots.len();
        let slots = &mut self.slots;
        let mut filled = |i: usize, there: Option<LOption<L>>| match there {
            Some(c) if !slots[i].is_new => c,
            _ => {
                slots[i].is_new = false;
                LOption::from_option(slots[i].c.as_ref().map(&mut lean))
            }
        };
        if let Some(field) = self.places.fill(&a, new.end, &mut filled) {
            return field;
        }
        for i in changed.into_iter().filter(|i| *i < new.start) {
            a = modify(a, &Nat::small(i), |c| filled(i, Some(c)));
        }
        new.fold(a, |a, i| a.push(filled(i, None))).into_obj()
    }

    /// The objects that it holds itself.
    pub(crate) fn objs(&self) -> impl Iterator<Item = &Obj> {
        self.places.objs()
    }
}

/// The values that a search has given the first of the variables: a field `PArray Rat`.
#[derive(Clone, Default)]
pub(crate) struct Values {
    all: Arc<Vec<Rational>>,
    places: Places,
    /// How many its field has, and how many of these, from the first on, are still the same; `None`: it's to be made anew.
    filled: Option<(usize, usize)>,
}

/// What a value is that `size` says is there, and that isn't.
static NO_VALUE: Rational = Rational::ZERO;

impl Values {
    /// What the field says.
    pub(crate) fn of(field: &Obj) -> Self {
        let field = PersistentArray::<Rat>::cast_ref(field);
        let all: Vec<_> = field.elems().iter().map(rational).collect();
        let (places, filled) = (Places::of(field), Some((all.len(), all.len())));
        let all = shared(all);
        Values {
            all,
            places,
            filled,
        }
    }

    /// `xs.size`
    pub(crate) fn size(&self) -> Nat {
        self.places.size(self.all.len())
    }

    /// `xs[x]`; `None` where `x` isn't below `xs.size`.
    pub(crate) fn get(&self, x: &Natural) -> Option<&Rational> {
        if self.places.0.is_none() {
            return x.cut().of(&self.all);
        }
        let is_there = Nat::from(x) < self.size();
        let i = is_there.then(|| self.places.get_bang(x, self.all.len()))?;
        Some(i.map_or(&NO_VALUE, |i| &self.all[i]))
    }

    /// `for v in xs`
    pub(crate) fn iter(&self) -> impl Iterator<Item = &Rational> {
        self.places.iter(self.all.len()).map(|i| &self.all[i])
    }

    /// Those from the one numbered `i` on, about to change.
    fn change(&mut self, i: usize) -> &mut Vec<Rational> {
        let is_kept = self.places.0.is_none();
        let filled = self.filled.filter(|_| is_kept);
        self.filled = filled.map(|(there, same)| (there, same.min(i)));
        Arc::make_mut(&mut self.all)
    }

    /// `xs.push v`
    pub(crate) fn push(&mut self, v: Rational) {
        let n = self.all.len();
        self.places.push(n);
        self.change(n).push(v);
    }

    /// `xs.set x v`
    pub(crate) fn set(&mut self, x: &Natural, v: Rational) {
        if let Some(i) = self.places.set(x, self.all.len()) {
            self.change(i)[i] = v;
        }
    }

    /// `shrink xs x`
    pub(crate) fn keep(&mut self, x: &Natural) {
        if self.places.0.is_none() {
            let n = x.cut().min(self.all.len());
            if n < self.all.len() {
                self.change(n).truncate(n);
            }
            return;
        }
        let x = Nat::from(x);
        while let Some(hand) = self
            .places
            .0
            .as_mut()
            .filter(|h| x < *PersistentArrayExt::size(&h.now))
        {
            let now = std::mem::replace(&mut hand.now, PersistentArray::empty());
            hand.now = now.pop();
            self.filled = None;
        }
    }

    /// `by` in their place: those of another time, or none.
    pub(crate) fn replace(&mut self, by: Values) {
        let both = self.all.iter().zip(by.all.iter());
        let same = both.take_while(|(a, b)| a == b).count();
        let is_kept = self.places.0.is_none() && by.places.0.is_none();
        let filled = self.filled.filter(|_| is_kept);
        let filled = filled.map(|(there, was)| (there, was.min(same)));
        *self = Values { filled, ..by };
    }

    pub(crate) fn is_behind(&self) -> bool {
        let n = self.all.len();
        self.filled.is_none_or(|(there, same)| same < there.max(n))
    }

    /// The field with what came since it was filled.
    pub(crate) fn fill(&mut self, field: Obj) -> Obj {
        let (all, n) = (&self.all, self.all.len());
        let a = PersistentArray::<Rat>::from_obj(field);
        if let Some(field) = self.places.fill(&a, n, |i, _| lean_rat(&all[i])) {
            self.filled = Some((n, n));
            return field;
        }
        let (a, same) = match self.filled.replace((n, n)) {
            Some((there, same)) => ((same..there).fold(a, |a, _| a.pop()), same),
            None => (PersistentArray::empty(), 0),
        };
        let news = all[same..].iter().map(lean_rat);
        news.fold(a, |a, v| a.push(v)).into_obj()
    }

    /// The objects that it holds itself.
    pub(crate) fn objs(&self) -> impl Iterator<Item = &Obj> {
        self.places.objs()
    }
}
