//! spec 027 FR75: an order that hashes decide, as a step sees it whose result may be used again ([`slean_base::step`]). The names that
//! the step makes have other numbers when it's made another time, so other hashes, and what goes over a map of them, or sorts by them,
//! can meet them in another order. The maps' walks tell here, and the comparisons that sort: such a step isn't used again.
//!
//! spec 043 FR38: it's the same with a command, whose fresh names have other numbers below an edit ([`slean_base::numbers`]). Its walks and comparisons are
//! noted, unless what comes of one is the same in any order: whoever does that says so by the function that he calls (`fold_in_any_order`), and why.

use crate::lean::LeanMPZ;
use lean_obj::graph::{Node, node};
use lean_obj::threads::Persistent;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use slean_base::hash::table::FxHashMap;
use slean_base::{numbers, step};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::collections::hash_map::Entry;
use std::ops::Range;

thread_local! {
    /// The names that the step makes: what they begin with, and the first one's number.
    static OWN: RefCell<Option<(Name, u64)>> = const { RefCell::new(None) };
}

slean_base::noted! {
    /// The step's names, noted before an evaluation (`slean_base::scoped`).
    pub fn note { own: none(OWN) }
}

/// The names that a step makes begin with `prefix`, and `first` is the first one's number, while `f` runs.
pub fn with_names<R>(prefix: Name, first: u64, f: impl FnOnce() -> R) -> R {
    let _own = slean_base::scoped::replace(&OWN, Some((prefix, first)));
    f()
}

/// How many objects of a key are looked at: one with more counts as one with a name of the step's.
const LOOKED_AT: usize = 10_000;

/// Objects that were looked at for a name of a step's, each once.
pub struct Looked<'a> {
    /// What its names begin with, and the numbers that they have.
    own: (&'a Name, Range<u64>),
    /// Those with more than one reference, by their addresses: which of them have one. (One with a single reference is met once, where the
    /// object is that has it.)
    seen: FxHashMap<usize, bool>,
    /// How many more may be looked at.
    left: usize,
    /// Whether a cell was met: what's in one can lead back to what has it.
    met_a_cell: bool,
    unsure: Option<Unsure>,
}

/// Why something counts as if it had a name of the step's, though nobody saw one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unsure {
    /// There are more objects than are looked at.
    TooMany,
    /// A task, a thunk that nobody has asked, a value of a program's own, something that waits for what a file says and can't tell what that is.
    Closed,
}

/// What a walk has to do yet.
enum Todo<'a> {
    Look(&'a Obj),
    /// All below this one, which has more than one reference, is looked at.
    Done(&'a Obj),
}

impl<'a> Looked<'a> {
    /// For the names that begin with `prefix` and have one of the numbers `own`, in at most `most` objects.
    pub fn new(prefix: &'a Name, own: Range<u64>, most: usize) -> Looked<'a> {
        Looked {
            own: (prefix, own),
            seen: FxHashMap::default(),
            left: most,
            met_a_cell: false,
            unsure: None,
        }
    }

    /// The numbers of all names in `these` that begin as the step's do; `None` where nobody can say ([`Looked::unsure`]). `these` were there
    /// before the step, so none of the names is its own, whatever its number. An import is looked through as well: a pattern of `grind`'s has
    /// the names of its level variables from when it was made. (Where none of the numbers is one of the step's, [`Looked::finds`] needn't look
    /// at these objects again.)
    ///
    /// `in_file` adds the numbers of an array that waits for a module's entries, or says why nobody can: they're in a file, and none is made for
    /// this. It's given how many objects may still be looked at, and says how many are left.
    pub fn were_there<'b>(
        &mut self,
        these: impl Iterator<Item = &'b Obj>,
        mut in_file: impl FnMut(&LArray<Obj>, &mut usize, &mut BTreeSet<u64>) -> Result<(), Unsure>,
    ) -> Option<BTreeSet<u64>> {
        let mut numbers = BTreeSet::new();
        let mut todo: Vec<&Obj> = these.collect();
        while let Some(o) = todo.pop() {
            if o.is_scalar() || o.rc() != 1 && self.seen.insert(o.addr(), false).is_some() {
                continue;
            }
            if let Some(map) = lean_obj::later::of(o) {
                match map.made_of() {
                    Some(its) => todo.push(its),
                    None => return self.isnt_sure(Unsure::Closed),
                }
                continue;
            }
            if let Some(entries) = waits_for_entries(o) {
                if let Err(why) = in_file(entries, &mut self.left, &mut numbers) {
                    return self.isnt_sure(why);
                }
                continue;
            }
            match self.number(o) {
                Some(n) => drop(numbers.insert(n)),
                None => todo.extend(self.parts(o)?),
            }
        }
        Some(numbers)
    }

    /// Whether `o` has a name of the step's. Where there are more objects than are looked at, or one that can't be looked into, it counts as if
    /// it had one ([`Looked::unsure`]).
    pub fn finds(&mut self, o: &Obj) -> bool {
        let mut todo = vec![Todo::Look(o)];
        while let Some(next) = todo.pop() {
            let Todo::Look(o) = next else { continue };
            // (a scalar, or what's never freed: an import, an initializer or a compiled constant made it, not the step. A name in it is
            // another one, whatever its number)
            if o.is_scalar() || is_old(o) {
                continue;
            }
            // (whether it's shared is asked once: another thread may change it)
            if !matches!(o.rc(), 1 | -1) {
                match self.seen.entry(o.addr()) {
                    // (it was looked at to the end, since nothing is below itself)
                    Entry::Occupied(known) if !*known.get() => continue,
                    Entry::Occupied(_) => return self.found_below(&todo),
                    Entry::Vacant(new) => new.insert(false),
                };
                todo.push(Todo::Done(o));
            }
            let is_own = self.number(o).is_some_and(|n| self.own.1.contains(&n));
            match self.parts(o) {
                Some(parts) if !is_own => todo.extend(parts.iter().map(Todo::Look)),
                _ => return self.found_below(&todo),
            }
        }
        false
    }

    /// One was found: those that aren't done yet are above it, so they have it, too. (And one that's done may lead to them by a cell.)
    fn found_below(&mut self, todo: &[Todo<'_>]) -> bool {
        if self.met_a_cell {
            self.seen.retain(|_, has_one| *has_one);
        }
        for above in todo {
            if let Todo::Done(o) = above {
                self.seen.insert(o.addr(), true);
            }
        }
        true
    }

    /// The objects that `o` holds; none where nobody can say, or there are more than are looked at.
    fn parts<'b>(&mut self, o: &'b Obj) -> Option<&'b [Obj]> {
        let Some(left) = self.left.checked_sub(1) else {
            return self.isnt_sure(Unsure::TooMany);
        };
        self.left = left;
        let node = node(o);
        self.met_a_cell |= matches!(node, Node::Ref(_));
        match node {
            // (made of what files say, now or later: no step's name is in it)
            Node::Ctor { .. } if lean_obj::later::of(o).is_some() => Some(&[]),
            // (what slean keeps behind a type's fields is looked at by whoever knows it)
            Node::Ctor { .. } => Some(o.ctor().expect("a constructor").own_fields()),
            Node::Array(fields) => Some(fields),
            Node::Closure { fixed, .. } => Some(fixed),
            // (a cell that's never freed can hold what's new. No step that's kept reads one: `step::reaches`)
            Node::Ref(_) if is_old(o) => Some(&[]),
            Node::Ref(inside) | Node::Thunk(Some(inside)) => Some(std::slice::from_ref(inside)),
            Node::Scalar(_) | Node::ScalarArray { .. } | Node::String(_) => Some(&[]),
            Node::Opaque(tag) if tag == LeanMPZ => Some(&[]),
            Node::Thunk(None) | Node::Opaque(_) => self.isnt_sure(Unsure::Closed),
        }
    }

    fn isnt_sure<T>(&mut self, why: Unsure) -> Option<T> {
        self.unsure = self.unsure.or(Some(why));
        None
    }

    /// Why some answer so far says that there's one though nobody saw it; `None` where each says what is.
    pub fn unsure(&self) -> Option<Unsure> {
        self.unsure
    }

    /// The number of the name `o`, if it begins as the step's do: `Name.num prefix n`. (None past a word: no step has names there.)
    fn number(&self, o: &Obj) -> Option<u64> {
        let c = (o.ctor()).filter(|c| c.tag() == 2 && c.scalar_size() == 8)?;
        match c.fields() {
            [prefix, n] if Name::cast_ref(prefix) == self.own.0 => Nat::cast_ref(n).to_u64(),
            _ => None,
        }
    }
}

/// The array `o`, if it's one that a module's entries go into once somebody reads them. (Such an array is never freed.)
fn waits_for_entries(o: &Obj) -> Option<&LArray<Obj>> {
    let array = || LArray::<Obj>::cast_ref(o);
    (o.is_array() && array().may_wait()).then(array)
}

/// Whether `o` is never freed.
fn is_old(o: &Obj) -> bool {
    Persistent::of(o).is_some()
}

/// Whether `o` has a name that the step made.
fn has_own(o: &Obj) -> bool {
    OWN.with_borrow(|own| {
        own.as_ref().is_some_and(|(prefix, first)| {
            Looked::new(prefix, *first..u64::MAX, LOOKED_AT).finds(o)
        })
    })
}

/// A walk over a map's keys.
pub(crate) struct Walk {
    /// Whether a step runs that may be kept.
    step: bool,
    /// Whether a step's own name was met.
    own: Cell<bool>,
    /// What the command's own numbers begin with, where one that shows is to be noted.
    first: Option<u64>,
    /// Whether a name with one was met.
    has_number: Cell<bool>,
    keys: Cell<u32>,
}

impl Walk {
    #[inline]
    pub(crate) fn begins() -> Walk {
        Walk::from(numbers::from())
    }

    /// The same, of whose order nothing shows.
    #[inline]
    pub(crate) fn begins_in_any_order() -> Walk {
        Walk::from(None)
    }

    #[inline]
    fn from(first: Option<u64>) -> Walk {
        Walk {
            step: step::now() != 0,
            own: Cell::new(false),
            first,
            has_number: Cell::new(false),
            keys: Cell::new(0),
        }
    }

    /// The walk meets `key`. (One key alone has no order.)
    #[inline]
    pub(crate) fn meets(&self, key: &Obj) {
        if self.step || self.first.is_some() {
            self.look(key);
        }
    }

    /// `f` of each key that the walk meets, with its value.
    #[inline]
    pub(crate) fn of<K: Value, V: Value, A>(
        self,
        mut f: impl FnMut(A, &K, &V) -> A,
    ) -> impl FnMut(A, &K, &V) -> A {
        move |acc, k, v| {
            self.meets(k.as_obj());
            f(acc, k, v)
        }
    }

    #[cold]
    fn look(&self, key: &Obj) {
        self.keys.set(self.keys.get().saturating_add(1));
        let is_second = self.keys.get() > 1;
        if self.step {
            self.own.set(self.own.get() || has_own(key));
            if self.own.get() && is_second {
                step::spoils("an order of its own names' hashes");
            }
        }
        if let Some(first) = self.first
            && !(self.has_number.get() && self.keys.get() > 2)
        {
            let has = self.has_number.get() || lean_obj::numbers::has_number(key, first);
            self.has_number.set(has);
            if has && is_second {
                numbers::shows();
            }
        }
    }
}

/// Somebody gets at the parts of the map `o` that say where a key is, and may go through some of it only: a node's fields, the least key.
#[inline]
pub fn looked_into(o: &Obj) {
    lean_obj::numbers::looks_into(o);
    step::spoils_if(|| has_own(o), "an order of its own names' hashes");
}

/// Something is sorted by the hashes of `a` and `b`.
#[inline(always)]
pub fn compared(a: &Obj, b: &Obj) {
    if !a.ptr_eq(b) {
        lean_obj::numbers::show([a, b]);
    }
    compared_in_any_order(a, b);
}

/// The same, where nothing shows of which of the two is the lower one.
#[inline(always)]
pub fn compared_in_any_order(a: &Obj, b: &Obj) {
    let by_its_own = || !a.ptr_eq(b) && (has_own(a) || has_own(b));
    step::spoils_if(by_its_own, "an order of its own names' hashes");
}
