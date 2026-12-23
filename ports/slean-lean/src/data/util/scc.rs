//! Lean/Util/SCC.lean (Lean 4, Apache 2.0): Tarjan's strongly connected components, once: for the ports, of declarations
//! by their names, and for programs that call `Lean.SCC.scc`, by the `BEq` and `Hashable` instances that they give.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::{DEFAULT_CAPACITY, raw};
use slean_rt::containers::key::{Instances, KeyOps};

/// `Data` of a vertex that was met: its `index?` is its place among them.
#[derive(Clone, Copy)]
struct Data {
    lowlink: usize,
    on_stack: bool,
}

struct Tarjan<'a, T, O, S> {
    ops: &'a O,
    successors_of: S,
    /// `State.data`, a `Std.HashMap`: a vertex's place in `met`.
    places: Obj,
    met: Vec<Data>,
    /// The list's head is the last one.
    stack: Vec<T>,
    sccs: Vec<Vec<T>>,
}

impl<T: Value + Clone, O: KeyOps, S: FnMut(&T) -> Vec<T>> Tarjan<'_, T, O, S> {
    /// `getDataOf a`: its index with it, `None` for one that wasn't met.
    fn data_of(&self, a: &T) -> Option<(usize, Data)> {
        let (_, place) = raw::find_entry(self.ops, &self.places, a.as_obj())?;
        let place = place.unbox().expect("a place in `met`");
        Some((place, self.met[place]))
    }

    fn insert(&mut self, a: &T, place: usize) {
        let places = std::mem::replace(&mut self.places, Obj::boxed(0));
        let (a, place) = (a.as_obj().clone(), Obj::boxed(place));
        self.places = raw::insert(self.ops, places, a, place, true);
    }

    /// `push a`.
    fn push(&mut self, a: &T) {
        self.stack.push(a.clone());
        let index = self.met.len();
        self.met.push(Data {
            lowlink: index,
            on_stack: true,
        });
        self.insert(a, index);
    }

    /// `modifyDataOf a f`: of one that was met.
    fn modify(&mut self, a: &T, f: impl FnOnce(&mut Data)) {
        if let Some((place, _)) = self.data_of(a) {
            f(&mut self.met[place]);
            self.insert(a, place);
        }
    }

    /// `updateLowLinkOf a v`.
    fn update_low_link(&mut self, a: &T, v: usize) {
        self.modify(a, |d| d.lowlink = d.lowlink.min(v));
    }

    /// `addSCC a`: the stack down to `a`, or all of it.
    fn add_scc(&mut self, a: &T) {
        let mut from = self.stack.len();
        while from > 0 {
            from -= 1;
            let b = self.stack[from].clone();
            self.modify(&b, |d| d.on_stack = false);
            if self.ops.eq(a.as_obj(), b.as_obj()) {
                break;
            }
        }
        self.sccs.push(self.stack.split_off(from));
    }

    /// `sccAux successorsOf a`.
    fn visit(&mut self, a: &T) {
        self.push(a);
        for b in (self.successors_of)(a) {
            match self.data_of(&b) {
                None => {
                    self.visit(&b);
                    match self.data_of(&b) {
                        Some((_, d)) => self.update_low_link(a, d.lowlink),
                        // (`updateLowLinkOf a none` stores what `a` finds under `a`, which shows where
                        // `==` doesn't hold of a vertex and itself)
                        None => self.modify(a, |_| {}),
                    }
                }
                Some((index, d)) if d.on_stack => self.update_low_link(a, index),
                Some(_) => {}
            }
        }
        if self.data_of(a).is_none_or(|(index, d)| d.lowlink == index) {
            self.add_scc(a);
        }
    }
}

/// `SCC.scc vertices successorsOf`, the vertices compared and hashed by `ops`: the components in the order they are
/// completed, each in the order its vertices were met.
pub fn components<T: Value + Clone>(
    ops: &impl KeyOps,
    vertices: &[T],
    successors_of: impl FnMut(&T) -> Vec<T>,
) -> Vec<Vec<T>> {
    let mut t = Tarjan {
        ops,
        successors_of,
        places: raw::empty(DEFAULT_CAPACITY),
        met: Vec::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for a in vertices {
        if t.data_of(a).is_none() {
            t.visit(a);
        }
    }
    t.sccs
}

/// `Lean.SCC.scc` as compiled code calls it.
#[lean_obj::lean_export("Lean.SCC.scc", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn scc(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    vertices: List<Obj>,
    successors_of: Obj,
) -> List<List<Obj>> {
    let ops = Instances {
        beq: beq.as_obj(),
        hash: hash.as_obj(),
    };
    let successors_of = Closure::from_obj(successors_of);
    let vertices: Vec<Obj> = vertices.iter().cloned().collect();
    let sccs = components(&ops, &vertices, |a| {
        let next = List::<Obj>::from_obj(successors_of.apply1(a.clone()));
        next.iter().cloned().collect()
    });
    List::from_vec(sccs.into_iter().map(List::from_vec).collect())
}
