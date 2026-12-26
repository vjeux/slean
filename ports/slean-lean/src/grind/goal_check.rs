//! `SLEAN_DEBUG=grind-goal-fields`: a goal's Lean fields say all its store does (spec 003 FR27). Every
//! call in `grind`'s monads then counts as one of Lean's code, and what takes the goal up after it makes
//! the store again from the fields: the two must say the same, and `grind` goes on with the new one.

use crate::grind::egraph_store::{EGraphSlot, HeadIndexKey};
use lean_obj::{Obj, Value};
use lean_types::lean::head_index::HeadIndex;
use slean_meta_arena::grind::NodeId;
use slean_meta_arena::grind::egraph::node_flag as flag;

/// What one line of a store says: what it is about, then addresses and numbers.
type Line = (&'static str, Vec<u64>);

/// The flags an `ENode` or a map of the goal's says.
const SAID: u16 = flag::FLIPPED
    | flag::INTERPRETED
    | flag::CTOR
    | flag::HAS_LAMBDAS
    | flag::HEQ_PROOFS
    | flag::FUN_CC
    | flag::IS_EQ3
    | flag::IS_CONGR_RELEVANT
    | flag::HAS_PROOF
    | flag::HAS_PARENTS
    | flag::UNLISTED;

/// Panics unless the stores `kept` and `made` say the same.
pub(super) fn assert_same(kept: &EGraphSlot, made: &EGraphSlot) {
    let (kept, made) = (lines(kept), lines(made));
    let lost = kept.iter().find(|l| !made.contains(l));
    let added = made.iter().find(|l| !kept.contains(l));
    assert!(
        kept == made,
        "grind's goal: its Lean fields and its store differ (spec 003 FR27): {lost:?} {added:?}"
    );
}

/// What the store `s` says, by terms and not by the numbers of its nodes, sorted.
fn lines(s: &EGraphSlot) -> Vec<Line> {
    let core = &s.core;
    let of = |o: &Obj| o.addr() as u64;
    let term = |id: NodeId| match id.is_some() {
        true => core.node(id).addr as u64,
        false => 0,
    };
    let terms = |ids: &[NodeId]| ids.iter().map(|&id| term(id)).collect::<Vec<_>>();
    let mut lines: Vec<Line> = Vec::new();
    lines.push(("exprs", core.listed_from(0).map(term).collect()));
    lines.push(("nextIdx", vec![core.next_idx()]));
    for id in (0..core.len() as u32).map(NodeId) {
        let n = core.node(id);
        if n.has_flag(flag::ABSENT) {
            continue;
        }
        let i = id.0 as usize;
        let proof = s.proofs[i].as_ref().map_or(0, |p| of(p.as_obj()));
        let mut l = vec![n.addr as u64, term(n.next), term(n.root), term(n.congr)];
        l.extend([term(n.target), proof, n.idx, n.generation, n.size.into()]);
        l.extend([n.mt.into(), (n.flags & SAID).into(), n.congr_kind as u64]);
        l.extend([of(s.solver_terms[i].as_obj()), of(s.diags[i].as_obj())]);
        let args = core.congr_slice(id).iter();
        l.extend(args.map(|&a| core.root_addr_of_arg(a) as u64));
        lines.push(("node", l));
        let mut l = vec![n.addr as u64];
        l.extend(terms(core.parents_of(id)));
        lines.push(("parents", l));
    }
    for &addr in s.unint.keys() {
        if let Some(ps) = core.unint_parents_of(addr) {
            let mut l = vec![addr as u64];
            l.extend(terms(ps));
            lines.push(("parents of a term without a node", l));
        }
    }
    for (hash, id) in core.congr_entries() {
        lines.push(("congrTable", vec![hash, term(id)]));
    }
    // By its hash: Lean's map takes the newest of the equal keys it's given.
    let head = |k: &HeadIndex| HeadIndexKey::new(k.clone()).hash;
    for (k, a) in s.app_map.iter() {
        let mut l = vec![head(&k.key)];
        l.extend(a.terms.iter().map(|t| of(s.term(t).as_obj())));
        lines.push(("appMap", l));
    }
    for k in s.indices.iter() {
        lines.push(("indicesFound", vec![head(k)]));
    }
    for (proof, assignment) in s.instances.iter() {
        let mut l = vec![of(proof.as_obj())];
        l.extend(assignment.iter().map(|a| of(a.as_obj())));
        lines.push(("preInstances", l));
    }
    for t in s.hom.iter() {
        let e = s.term(t);
        lines.push((
            "internalized",
            vec![of(e.as_obj()), s.hom_visited(e).into()],
        ));
    }
    lines.sort_unstable();
    lines
}
