//! What constants rest on (spec 014 FR99): `CollectAxioms.collect` (Lean/Util/CollectAxioms.lean), for whoever tells it or writes it into a module.
//!
//! Lean has a tree map from each constant to the array of its axioms and a tree of those of the moment, and puts each array into that, name by name. Here a name has a number
//! ([`NamesOnce`]), and so has each set of axioms, of which a file has few: what two of them have together is asked once. And what a constant of the file's own
//! names is told by the text that the kernel keeps of it ([`crate::environment::TakenIn::leads_to`]), of which nobody has to ask whether it still says what the kernel
//! took in, as of Lean's objects. `proofs/AxiomsOnce.lean` proves that this comes to the same sets.

use crate::names::NamesOnce;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use slean_base::hash::table::FxHashMap;
use std::rc::Rc;

/// What a report on axioms goes by.
pub trait Ask {
    /// What's said of the axioms of `c`, without a look at what it's made of.
    fn said(&mut self, c: &Name) -> Option<LArray<Name>>;
    /// Whether `c` is an axiom by itself, and where Lean goes from it: the constants of its type, of its value, and its constructors.
    fn leads_to(&mut self, c: &Name, names: &mut NamesOnce) -> (bool, Vec<u32>);
}

/// A report: what the constants rest on that were asked for, and all that they come by.
pub struct RestsOn<A> {
    asks: A,
    names: NamesOnce,
    /// By a name's number, the set of its axioms. A constant that's being gone through rests on nothing yet, as in Lean.
    on: Vec<Option<u32>>,
    sets: Sets,
}

/// Sets of axioms, each once.
#[derive(Default)]
struct Sets {
    /// Each one's names, by their numbers, in order. The number of the first is 1; 0 is that of the set that has none.
    all: Vec<Rc<[u32]>>,
    numbers: FxHashMap<Rc<[u32]>, u32>,
    /// What two of them have together.
    both: FxHashMap<(u32, u32), u32>,
}

const NOTHING: u32 = 0;

impl Sets {
    fn names(&self, set: u32) -> &[u32] {
        let before = (set as usize).checked_sub(1);
        before.map_or(&[], |i| &self.all[i])
    }

    fn of(&mut self, mut names: Vec<u32>) -> u32 {
        names.sort_unstable();
        names.dedup();
        if names.is_empty() {
            return NOTHING;
        }
        if let Some(set) = self.numbers.get(&names[..]) {
            return *set;
        }
        let names: Rc<[u32]> = names.into();
        self.all.push(names.clone());
        let new = u32::try_from(self.all.len()).expect("fewer sets than names");
        self.numbers.insert(names, new);
        new
    }

    fn both(&mut self, a: u32, b: u32) -> u32 {
        if a == b || b == NOTHING {
            return a;
        }
        if a == NOTHING {
            return b;
        }
        if let Some(both) = self.both.get(&(a, b)) {
            return *both;
        }
        let both = self.of([self.names(a), self.names(b)].concat());
        self.both.insert((a, b), both);
        both
    }
}

impl<A: Ask> RestsOn<A> {
    pub fn new(asks: A) -> RestsOn<A> {
        RestsOn {
            asks,
            names: NamesOnce::default(),
            on: Vec::new(),
            sets: Sets::default(),
        }
    }

    /// What `c` rests on: a number for the set.
    pub fn set(&mut self, c: &Name) -> u32 {
        let c = self.names.number(c);
        self.collect(c)
    }

    /// What two sets have together.
    pub fn both(&mut self, a: u32, b: u32) -> u32 {
        self.sets.both(a, b)
    }

    /// A set's names, in no order.
    pub fn names(&self, set: u32) -> Vec<Name> {
        let its = self.sets.names(set).iter();
        its.map(|name| self.names.object(*name)).collect()
    }

    /// `CollectAxioms.collect`: the set that the constant with the number `c` rests on.
    fn collect(&mut self, c: u32) -> u32 {
        let at = c as usize;
        if self.on.len() <= at {
            self.on.resize(at + 1, None);
        }
        if let Some(set) = self.on[at] {
            return set;
        }
        let name = self.names.object(c);
        if let Some(axioms) = self.asks.said(&name) {
            let axioms = axioms.iter().map(|n| self.names.number(n));
            let set = self.sets.of(axioms.collect());
            self.on[at] = Some(set);
            return set;
        }
        self.on[at] = Some(NOTHING);
        let (is_an_axiom, to) = self.asks.leads_to(&name, &mut self.names);
        let mut on = match is_an_axiom {
            true => self.sets.of(vec![c]),
            false => NOTHING,
        };
        for c in to {
            let its = self.collect(c);
            on = self.sets.both(on, its);
        }
        self.on[at] = Some(on);
        on
    }
}
