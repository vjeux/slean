//! What a solver of `grind`'s has of a structure in which it completes a basis, an operator of `ac`'s or a ring (spec 027 FR81, FR82): Lean's
//! fields `queue`, `basis` and `diseqs`, and what those lack of it.

use lean_obj::{Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::{List, ListApi as _};
use slean_base::sync::Arc;
use slean_meta_arena::grind::shared::{Pages, shared};
use slean_rt::containers::PersistentArrayExt as _;
use slean_rt::containers::tree_map::raw as tree;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// An equation that waits in a queue.
pub(crate) trait Waits: Clone {
    /// Where it stands: what `EqCnstr.compare` goes by.
    type Place: Ord + Clone;
    /// (see [`Waits::Place`])
    fn place(&self) -> Self::Place;
}

/// What the queue got since its field was filled.
#[derive(Clone)]
enum Queued<E> {
    In(E),
    Out(E),
}

/// The equations `E` and the disequalities `D` of one structure.
#[derive(Clone)]
pub(crate) struct Completion<E: Waits, D> {
    queue: Arc<BTreeMap<E::Place, E>>,
    /// (what came since; `emptied`: beginning with an empty queue)
    queued: Vec<Queued<E>>,
    emptied: bool,
    basis: Arc<Vec<E>>,
    basis_is_new: bool,
    diseqs: Pages<D>,
    /// How many of `diseqs` its field has; `None`: the field has others.
    diseqs_filled: Option<usize>,
}

impl<E: Waits, D: Clone> Completion<E, D> {
    pub(crate) fn basis(&self) -> &Arc<Vec<E>> {
        &self.basis
    }

    pub(crate) fn set_basis(&mut self, basis: Vec<E>) {
        self.basis = shared(basis);
        self.basis_is_new = true;
    }

    pub(crate) fn queue(&self) -> impl Iterator<Item = &E> {
        self.queue.values()
    }

    pub(crate) fn queue_len(&self) -> usize {
        self.queue.len()
    }

    /// `queue.insert c`: one that's as high there stays.
    pub(crate) fn enqueue(&mut self, c: E) {
        let place = c.place();
        if !self.queue.contains_key(&place) {
            Arc::make_mut(&mut self.queue).insert(place, c.clone());
            self.queued.push(Queued::In(c));
        }
    }

    /// `queue.min?`, taken out.
    pub(crate) fn next(&mut self) -> Option<E> {
        if self.queue.is_empty() {
            return None;
        }
        let (_, c) = Arc::make_mut(&mut self.queue).pop_first()?;
        if self.queue.is_empty() {
            // (an empty tree is the same, whatever was in it)
            (self.emptied, self.queued) = (true, Vec::new());
        } else {
            self.queued.push(Queued::Out(c.clone()));
        }
        Some(c)
    }

    pub(crate) fn diseqs(&self) -> &Pages<D> {
        &self.diseqs
    }

    pub(crate) fn add_diseq(&mut self, c: D) {
        self.diseqs.push(c);
    }

    pub(crate) fn take_diseqs(&mut self) -> Pages<D> {
        self.diseqs_filled = None;
        std::mem::take(&mut self.diseqs)
    }

    /// Every equation that it has, those that were taken out of the queue since its field was filled, too.
    pub(crate) fn eqs(&self) -> impl Iterator<Item = &E> {
        let queued = self.queued.iter().map(|q| match q {
            Queued::In(c) | Queued::Out(c) => c,
        });
        self.queue().chain(self.basis.iter()).chain(queued)
    }

    /// What the three fields say; `eq` and `diseq`: the constraint that an object is.
    pub(crate) fn read<K, L: Value, M: Value>(
        (queue, basis, diseqs): (&Obj, &List<L>, &Obj),
        known: &mut K,
        eq: impl Fn(&mut K, &L) -> E,
        diseq: impl Fn(&mut K, &M) -> D,
    ) -> Self {
        let mut waits = BTreeMap::new();
        tree::foldl(queue, (), |(), c, _| {
            let c = eq(known, L::cast_ref(c));
            waits.insert(c.place(), c);
        });
        let basis = basis.iter().map(|c| eq(known, c)).collect();
        let mut all = Pages::default();
        PersistentArray::<M>::cast_ref(diseqs).foldl((), |(), c| all.push(diseq(known, c)));
        Completion {
            queue: shared(waits),
            queued: Vec::new(),
            emptied: false,
            basis: shared(basis),
            basis_is_new: false,
            diseqs_filled: Some(all.len()),
            diseqs: all,
        }
    }

    /// Whether it has something that the fields haven't.
    pub(crate) fn is_behind(&self) -> bool {
        self.emptied
            || !self.queued.is_empty()
            || self.basis_is_new
            || self.diseqs_filled != Some(self.diseqs.len())
    }

    /// The fields `queue`, `basis` and `diseqs`, brought up to it by the steps that Lean's functions take. `compare`: `EqCnstr.compare`; `eq` and
    /// `diseq`: the object that a constraint is.
    pub(crate) fn fill<K, L: Value, M: Value>(
        &mut self,
        [mut queue, mut basis, diseqs]: [Obj; 3],
        known: &mut K,
        compare: &impl Fn(&Obj, &Obj) -> Ordering,
        eq: impl Fn(&mut K, &E) -> L,
        diseq: impl Fn(&mut K, &D) -> M,
    ) -> [Obj; 3] {
        if std::mem::take(&mut self.emptied) {
            queue = tree::empty();
        }
        for c in std::mem::take(&mut self.queued) {
            queue = match c {
                Queued::In(c) => {
                    tree::insert(compare, queue, eq(known, &c).into_obj(), Obj::boxed(0))
                }
                Queued::Out(c) => tree::erase(compare, queue, eq(known, &c).as_obj()),
            };
        }
        if std::mem::take(&mut self.basis_is_new) {
            let all = self.basis.iter().map(|c| eq(known, c)).collect();
            basis = List::<L>::from_vec(all).into_obj();
        }
        let filled = self.diseqs_filled.replace(self.diseqs.len());
        let all = match filled {
            Some(_) => PersistentArray::<M>::from_obj(diseqs),
            None => PersistentArray::empty(),
        };
        let new = self.diseqs.iter_from(filled.unwrap_or(0));
        let all = new.fold(all, |all, c| all.push(diseq(known, c)));
        [queue, basis, all.into_obj()]
    }
}
