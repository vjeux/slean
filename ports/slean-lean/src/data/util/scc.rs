//! Lean/Util/SCC.lean: Tarjan's strongly connected components, keyed by the `BEq`/`Hashable`
//! instances the declaration receives.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{BEq, Hashable};
use lean_types::prelude::*;
use slean_leanobj::fx::FxHashMap as HashMap;
use slean_rt::containers::key::{Instances, KeyOps};

#[derive(Clone, Copy, Default)]
struct Data {
    index: Option<u64>,
    lowlink: Option<u64>,
    on_stack: bool,
}

struct Tarjan<'a> {
    ops: Instances<'a>,
    succ: &'a Closure,
    /// Vertices by hash, each with its data (`Std.HashMap α Data`).
    data: HashMap<u64, Vec<(Obj, Data)>>,
    stack: Vec<Obj>,
    next_index: u64,
    sccs: Vec<Vec<Obj>>,
}

impl Tarjan<'_> {
    fn get(&self, a: &Obj) -> Data {
        self.data
            .get(&self.ops.hash(a))
            .and_then(|v| v.iter().find(|(k, _)| self.ops.eq(k, a)))
            .map(|(_, d)| *d)
            .unwrap_or_default()
    }
    fn set(&mut self, a: &Obj, d: Data) {
        let h = self.ops.hash(a);
        let ops = &self.ops;
        let bucket = self.data.entry(h).or_default();
        match bucket.iter_mut().find(|(k, _)| ops.eq(k, a)) {
            Some(slot) => slot.1 = d,
            None => bucket.push((a.clone(), d)),
        }
    }
    /// `modifyDataOf a f`: only an existing entry changes.
    fn modify(&mut self, a: &Obj, f: impl FnOnce(&mut Data)) {
        let h = self.ops.hash(a);
        let ops = &self.ops;
        if let Some(slot) = self
            .data
            .get_mut(&h)
            .and_then(|v| v.iter_mut().find(|(k, _)| ops.eq(k, a)))
        {
            f(&mut slot.1);
        }
    }
    fn update_low_link(&mut self, a: &Obj, v: Option<u64>) {
        self.modify(a, |d| {
            d.lowlink = match (d.lowlink, v) {
                (i, None) => i,
                (None, i) => i,
                (Some(i), Some(j)) => Some(if i < j { i } else { j }),
            }
        });
    }
    fn push(&mut self, a: &Obj) {
        self.stack.push(a.clone());
        let i = self.next_index;
        self.next_index += 1;
        self.set(
            a,
            Data {
                index: Some(i),
                lowlink: Some(i),
                on_stack: true,
            },
        );
    }
    /// `addSCC a`: pops the stack down to `a` (or empties it).
    fn add_scc(&mut self, a: &Obj) {
        let mut scc = Vec::new();
        while let Some(b) = self.stack.pop() {
            self.modify(&b, |d| d.on_stack = false);
            let last = self.ops.eq(a, &b);
            scc.insert(0, b);
            if last {
                break;
            }
        }
        self.sccs.push(scc);
    }
    fn scc_aux(&mut self, a: &Obj) {
        self.push(a);
        let succs = List::<Obj>::from_obj(self.succ.apply1(a.clone()));
        for b in succs.iter() {
            let bd = self.get(b);
            if bd.index.is_none() {
                self.scc_aux(b);
                let bd = self.get(b);
                self.update_low_link(a, bd.lowlink);
            } else if bd.on_stack {
                self.update_low_link(a, bd.index);
            }
        }
        let ad = self.get(a);
        if ad.lowlink == ad.index {
            self.add_scc(a);
        }
    }
}

/// `scc vertices successorsOf`: the components in the order they are completed.
#[lean_obj::lean_export("Lean.SCC.scc", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn scc(
    beq: BEq<Obj>,
    hash: Hashable<Obj>,
    vertices: List<Obj>,
    successors_of: Obj,
) -> List<List<Obj>> {
    let succ = Closure::from_obj(successors_of);
    let mut t = Tarjan {
        ops: Instances {
            beq: beq.as_obj(),
            hash: hash.as_obj(),
        },
        succ: &succ,
        data: HashMap::default(),
        stack: Vec::new(),
        next_index: 0,
        sccs: Vec::new(),
    };
    for a in vertices.iter() {
        if t.get(a).index.is_none() {
            t.scc_aux(a);
        }
    }
    List::from_vec(t.sccs.into_iter().map(List::from_vec).collect())
}
