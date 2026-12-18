//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): trimming an LRAT proof to the steps the empty clause depends on,
//! renumbered without gaps, each clause deleted after its last use.
//!
//! The file's monad `M` is private to it and never escapes `trim`: its context and state are
//! plain Rust here (PORT-DESIGN: data that never escapes). Safe code over lean-types handles;
//! its C entry is generated (by its `#[lean_export]` attributes).

use lean_obj::{Int, LArray, LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionApi, ActionView};
use lean_types::prelude::*;
use std::collections::HashMap;

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<Int>, Nat>;

/// A Lean `Nat` as an index.
fn ix(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// A step's id (`None` for a deletion).
fn step_id(a: &IntAction) -> Option<Nat> {
    match a.view() {
        ActionView::AddEmpty { id, .. }
        | ActionView::AddRup { id, .. }
        | ActionView::AddRat { id, .. } => Some(id.clone()),
        ActionView::Del { .. } => None,
        ActionView::_Phantom(..) => unreachable!(),
    }
}

/// `trim.State`, with `trim.Context`.
struct M {
    initial_id: usize,
    add_empty_id: usize,
    proof: HashMap<usize, IntAction>,
    used: Vec<u8>,
    mapped: Vec<Nat>,
    last_use: Vec<i64>,
}

/// An `xs[i]!` read: the panic and the default when out of bounds.
fn get_or<T: Clone>(xs: &[T], i: usize, default: T) -> T {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            default
        }
    }
}

impl M {
    /// `M.idIndex id`.
    fn id_index(&self, id: usize) -> usize {
        id.saturating_sub(self.initial_id)
    }

    /// `M.isUsed id` (`ByteArray.get!` reads 0 out of bounds, without a panic: `lean.h`).
    fn is_used(&self, id: usize) -> bool {
        self.used.get(self.id_index(id)).copied().unwrap_or(0) == 1
    }

    /// `M.markUsed id`.
    fn mark_used(&mut self, id: usize) {
        if id >= self.initial_id {
            let idx = self.id_index(id);
            if let Some(u) = self.used.get_mut(idx) {
                *u = 1;
            }
        }
    }

    /// `M.registerIdMap oldId newId`.
    fn register_id_map(&mut self, old: usize, new: usize) {
        let idx = self.id_index(old);
        if let Some(m) = self.mapped.get_mut(idx) {
            *m = Nat::from_u64(new as u64);
        }
    }

    /// `M.updateLastUse hint user`.
    fn update_last_use(&mut self, hint: &Nat, user: usize) {
        let h = ix(hint);
        let prev = get_or(&self.last_use, h, 0);
        if let Some(x) = self.last_use.get_mut(h) {
            *x = prev.max(user as i64);
        }
    }

    /// `M.mapIdent ident`.
    fn map_ident(&self, ident: &Nat) -> Nat {
        let i = ix(ident);
        if i < self.initial_id {
            return ident.clone();
        }
        get_or(&self.mapped, self.id_index(i), Nat::small(0))
    }

    /// `M.mapIdent` over an array of hints.
    fn map_hints(&self, hints: &LArray<Nat>) -> LArray<Nat> {
        LArray::from_vec(hints.iter().map(|h| self.map_ident(h)).collect())
    }

    /// `M.mapStep step`.
    fn map_step(&self, step: &IntAction) -> IntAction {
        match step.view() {
            ActionView::AddEmpty { id, rup_hints } => {
                IntAction::add_empty(self.map_ident(id), self.map_hints(rup_hints))
            }
            ActionView::AddRup { id, c, rup_hints } => {
                IntAction::add_rup(self.map_ident(id), c.clone(), self.map_hints(rup_hints))
            }
            ActionView::AddRat {
                id,
                c,
                pivot,
                rup_hints,
                rat_hints,
            } => {
                let rat = LArray::from_vec(
                    rat_hints
                        .iter()
                        .map(|p| {
                            lean_types::Prod::new(self.map_ident(p.fst()), self.map_hints(p.snd()))
                        })
                        .collect(),
                );
                IntAction::add_rat(
                    self.map_ident(id),
                    c.clone(),
                    pivot.clone(),
                    self.map_hints(rup_hints),
                    rat,
                )
            }
            ActionView::Del { .. } => {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.LRAT.Trim.0.Lean.Meta.Tactic.BVDecide.LRAT.trim.M.mapStep Lean.Meta.Tactic.BVDecide.LRAT.Trim:169:15: unreachable code has been reached",
                );
                IntAction::del(LArray::from_vec(Vec::new()))
            }
            ActionView::_Phantom(..) => unreachable!(),
        }
    }

    /// `useAnalysis`: the steps the empty clause depends on, and each clause's last use.
    fn use_analysis(&mut self) {
        let mut worklist: Vec<Nat> = vec![Nat::from_u64(self.add_empty_id as u64)];
        while let Some(id) = worklist.pop() {
            let idn = ix(&id);
            if self.is_used(idn) {
                continue;
            }
            self.mark_used(idn);
            let Some(step) = self.proof.get(&idn).cloned() else {
                continue;
            };
            match step.view() {
                ActionView::AddEmpty { rup_hints, .. } | ActionView::AddRup { rup_hints, .. } => {
                    for h in rup_hints.iter() {
                        self.update_last_use(h, idn);
                    }
                    worklist.extend(rup_hints.iter().cloned());
                }
                ActionView::AddRat {
                    rup_hints,
                    rat_hints,
                    ..
                } => {
                    for h in rup_hints.iter() {
                        self.update_last_use(h, idn);
                    }
                    for h in rup_hints.iter() {
                        self.update_last_use(h, idn);
                    }
                    let mut flat: Vec<Nat> = Vec::with_capacity(rat_hints.len());
                    for p in rat_hints.iter() {
                        flat.push(p.fst().clone());
                        flat.extend(p.snd().iter().cloned());
                    }
                    for h in &flat {
                        self.update_last_use(h, idn);
                    }
                    worklist.extend(flat);
                    worklist.extend(rup_hints.iter().cloned());
                }
                ActionView::Del { .. } => {}
                ActionView::_Phantom(..) => unreachable!(),
            }
        }
    }

    /// `mapping`: the used steps renumbered, each followed by the deletion of the clauses it
    /// uses last (`M.getInitialId`, `M.getEmptyId`, `M.getProofStep` and `M.consumeProofStep`
    /// are its field reads and the step's removal from `proof`).
    fn mapping(&mut self) -> Vec<IntAction> {
        let (empty_id, initial_id) = (self.add_empty_id, self.initial_id);
        let mut next_mapped = initial_id;
        let mut new_proof = Vec::new();
        let mut id = initial_id;
        while id <= empty_id {
            if self.is_used(id) {
                self.register_id_map(id, next_mapped);
                let step = match self.proof.remove(&id) {
                    Some(s) => s,
                    None => {
                        crate::sym::sym_m::lean_panic(
                            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                        );
                        IntAction::del(LArray::from_vec(Vec::new()))
                    }
                };
                let mut deletions: Vec<Nat> = Vec::new();
                if id != empty_id {
                    let last = |m: &M, h: &Nat| get_or(&m.last_use, ix(h), 0) == id as i64;
                    match step.view() {
                        ActionView::AddRup { rup_hints, .. } => {
                            for h in rup_hints.iter() {
                                if last(self, h) {
                                    deletions.push(h.clone());
                                }
                            }
                        }
                        ActionView::AddRat {
                            rup_hints,
                            rat_hints,
                            ..
                        } => {
                            for h in rup_hints.iter() {
                                if last(self, h) {
                                    deletions.push(h.clone());
                                }
                            }
                            for p in rat_hints.iter() {
                                if last(self, p.fst()) {
                                    deletions.push(p.fst().clone());
                                }
                                for h in p.snd().iter() {
                                    if last(self, h) {
                                        deletions.push(h.clone());
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let new_step = self.map_step(&step);
                let deletions: Vec<Nat> = deletions.iter().map(|h| self.map_ident(h)).collect();
                new_proof.push(new_step);
                if !deletions.is_empty() {
                    new_proof.push(IntAction::del(LArray::from_vec(deletions)));
                }
                next_mapped += 1;
            }
            id += 1;
        }
        new_proof
    }
}

/// `trim proof`: the trimmed proof, or an error for a proof with no first step or no empty
/// clause. `M.findInitialId`, `M.findEmptyId` and `M.run` (the context and the initial state) are
/// inline here, and `go` is `useAnalysis` then `mapping`.
pub fn trim(proof: &LArray<IntAction>) -> Result<Vec<IntAction>, String> {
    // `findInitialId`.
    let Some(initial_id) = proof.iter().find_map(step_id) else {
        return Err("LRAT proof doesn't contain a proper first proof step.".to_string());
    };
    // `findEmptyId`.
    let steps: Vec<IntAction> = proof.iter().cloned().collect();
    let Some(add_empty_id) = steps.iter().rev().find_map(|a| match a.view() {
        ActionView::AddEmpty { id, .. } => Some(id.clone()),
        _ => None,
    }) else {
        return Err("LRAT proof doesn't contain the empty clause.".to_string());
    };
    let mut map: HashMap<usize, IntAction> = HashMap::new();
    for a in steps.iter() {
        if let Some(id) = step_id(a) {
            map.insert(ix(&id), a.clone());
        }
    }
    let size = map.len();
    let initial = ix(&initial_id);
    let mut m = M {
        initial_id: initial,
        add_empty_id: ix(&add_empty_id),
        proof: map,
        used: vec![0; size],
        mapped: vec![Nat::small(0); size],
        last_use: vec![-1; initial.saturating_add(size)],
    };
    m.use_analysis();
    Ok(m.mapping())
}

/// `trim proof` (the compiled signature's forms: `Except String (Array IntAction)`).
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LRAT.trim", boxed)]
pub fn entry_trim(proof: &LArray<IntAction>) -> Except<LString, LArray<IntAction>> {
    match trim(proof) {
        Ok(v) => Except::ok(LArray::from_vec(v)),
        Err(e) => Except::error(LString::new(&e)),
    }
}
