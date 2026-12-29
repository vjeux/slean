//! What constants rest on (spec 014 FR99): `CollectAxioms.collect` (Lean/Util/CollectAxioms.lean), for whoever tells it, writes it into a module, or holds what a module
//! says of it against its constants.
//!
//! Lean has a tree map from each constant to the array of its axioms and a tree of those of the moment, and puts each array into that, name by name. Here a name has a number,
//! which whoever asks gives it, and so has each set of axioms, of which a file has few: what two of them have together is asked once. And what a constant of the file's own
//! names is told by the text that the kernel keeps of it ([`crate::environment::TakenIn::leads_to`]), of which nobody has to ask whether it still says what the kernel
//! took in, as of Lean's objects. `proofs/AxiomsOnce.lean` proves that this comes to the same sets.

use slean_base::hash::table::FxHashMap;
use std::rc::Rc;

/// What a report on axioms goes by. It gives the names their numbers, one for each, from 0 on.
pub trait Ask {
    /// What's said of the axioms of `c`, without a look at what it's made of.
    fn said(&mut self, c: u32) -> Option<Vec<u32>>;
    /// Whether `c` is an axiom by itself, and where Lean goes from it: the constants of its type, of its value, and its constructors.
    fn leads_to(&mut self, c: u32) -> (bool, Vec<u32>);
}

/// A report: what the constants rest on that were asked for, and all that they come by.
pub struct RestsOn<A> {
    pub asks: A,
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

/// A constant that's being gone through: what it rests on by those that were gone to from it, and the others.
struct Open {
    c: u32,
    on: u32,
    to: std::vec::IntoIter<u32>,
}

impl<A: Ask> RestsOn<A> {
    pub fn new(asks: A) -> RestsOn<A> {
        RestsOn {
            asks,
            on: Vec::new(),
            sets: Sets::default(),
        }
    }

    /// What two sets have together.
    pub fn both(&mut self, a: u32, b: u32) -> u32 {
        self.sets.both(a, b)
    }

    /// A set's names, by their numbers, in order.
    pub fn names(&self, set: u32) -> &[u32] {
        self.sets.names(set)
    }

    /// The set of `c`, where it's known already or somebody says it.
    fn known(&mut self, c: u32) -> Option<u32> {
        let at = c as usize;
        if self.on.len() <= at {
            self.on.resize(at + 1, None);
        }
        if self.on[at].is_none() {
            self.on[at] = self.asks.said(c).map(|axioms| self.sets.of(axioms));
        }
        self.on[at]
    }

    fn begins(&mut self, c: u32) -> Open {
        self.on[c as usize] = Some(NOTHING);
        let (is_an_axiom, to) = self.asks.leads_to(c);
        let on = match is_an_axiom {
            true => self.sets.of(vec![c]),
            false => NOTHING,
        };
        let to = to.into_iter();
        Open { c, on, to }
    }

    /// `CollectAxioms.collect`: the set that the constant with the number `c` rests on. (Without recursion: a module's constants can name one another in a chain that's longer than a
    /// stack is deep.)
    pub fn collect(&mut self, c: u32) -> u32 {
        if let Some(set) = self.known(c) {
            return set;
        }
        let mut open = Vec::new();
        let mut last = self.begins(c);
        loop {
            let Some(next) = last.to.next() else {
                self.on[last.c as usize] = Some(last.on);
                let Some(above) = open.pop() else {
                    return last.on;
                };
                let its = std::mem::replace(&mut last, above).on;
                last.on = self.sets.both(last.on, its);
                continue;
            };
            match self.known(next) {
                Some(its) => last.on = self.sets.both(last.on, its),
                None => {
                    let below = self.begins(next);
                    open.push(std::mem::replace(&mut last, below));
                }
            }
        }
    }
}
