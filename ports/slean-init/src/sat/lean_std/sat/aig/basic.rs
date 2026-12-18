//! Port of `Std/Sat/AIG/Basic.lean` (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29):
//! AIG, and an AIG drawn as a Graphviz digraph from an entry node.

use lean_obj::LArray;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::to_string::basic::ToString;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::sat::aig::basic::{
    AIG, AIGApi, Decl, DeclApi, DeclView, Entrypoint, EntrypointApi, RefApi,
};
use slean_rt::containers::hash_set::HashSetExt;
use std::fmt::Write as _;

/// `AIG.empty`: `{ decls := #[.false], cache := Cache.empty }`, the proofs erased: the circuit that
/// holds only the constant `false` node, and an empty `Decl` cache (`{}`: `emptyWithCapacity 8`).
/// `α`'s `Hashable` and `DecidableEq` instances are not used.
pub fn aig_empty<T: Value>() -> AIG<T> {
    AIG::mk(
        LArray::from_vec(vec![Decl::r#false()]),
        slean_rt::containers::hash_map::raw::empty(8),
    )
}

/// `AIG.empty` as compiled code calls it (`Std.Sat.AIG.empty`, its type erased and its instances
/// borrowed and not used).
#[lean_obj::lean_export("Std.Sat.AIG.empty", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn aig_empty_with(_hashable: &Hashable<Obj>, _dec_eq: &Obj) -> AIG<Obj> {
    aig_empty()
}

/// `toGraphviz.invEdgeStyle isInv`.
fn inv_edge_style(is_inv: bool) -> &'static str {
    if is_inv {
        " [color=red]"
    } else {
        " [color=blue]"
    }
}

/// `toGraphviz entry`: the edges of the nodes below `entry`'s in depth-first order (`go`), then
/// each visited node's label in the visited set's order (`toGraphvizString`), an atom's by `α`'s
/// `ToString`.
#[lean_obj::lean_export("Std.Sat.AIG.toGraphviz", erased = [0], boxed, red_arg(x2, x4))]
pub fn to_graphviz(
    _inst1: &Obj,
    inst2: ToString<Obj>,
    _inst3: &Hashable<Obj>,
    entry: Entrypoint<Obj>,
) -> LString {
    let aig = entry.aig();
    let decls = aig.decls();
    let decl = |i: usize| decls.get(i).expect("an AIG node index is in the AIG");
    let index = |n: &Nat| n.to_u64().expect("an AIG node index is an array index") as usize;
    // `go "" decls hinv idx h |>.run ∅`, the recursion's pending right inputs on a stack.
    let mut dag = String::new();
    let mut visited: HashSet<Nat> = HashSet::empty();
    let mut stack = vec![index(entry.r#ref().gate())];
    while let Some(idx) = stack.pop() {
        let key = Nat::from_u64(idx as u64);
        if visited.contains(&key) {
            continue;
        }
        visited = visited.insert(key);
        if let DeclView::Gate { l, r } = decl(idx).view() {
            let (l, r) = (index(l.view()), index(r.view()));
            let (lidx, linv, ridx, rinv) = (l >> 1, l & 1 != 0, r >> 1, r & 1 != 0);
            let _ = write!(
                dag,
                "{idx} -> {lidx}{}; {idx} -> {ridx}{};",
                inv_edge_style(linv),
                inv_edge_style(rinv)
            );
            stack.push(ridx);
            stack.push(lidx);
        }
    }
    let to_string = Closure::cast_ref(inst2.as_obj());
    let nodes = visited.fold(String::new(), |mut acc, y| {
        let idx = index(y);
        match decl(idx).view() {
            DeclView::False => {
                let _ = write!(acc, "{idx} [label=\"false\", shape=box];");
            }
            DeclView::Atom { idx: a } => {
                let label = LString::from_obj(to_string.apply1(a.clone()));
                let _ = write!(
                    acc,
                    "{idx} [label=\"{}\", shape=doublecircle];",
                    label.as_str()
                );
            }
            DeclView::Gate { .. } => {
                let _ = write!(acc, "{idx} [label=\"{idx} ∧\",shape=trapezium];");
            }
            DeclView::_Phantom(never, _) => match never {},
        }
        acc
    });
    LString::new(&format!("Digraph AIG {{{nodes}{dag}}}"))
}
