//! Std/Tactic/BVDecide/LRAT/Internal/Assignment.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0;
//! spec 002 FR29): the LRAT checker's partial assignment of atoms, the functions compiled code
//! calls once the module is swapped.
//!
//! `AssignValue` is an enumeration (`unassigned` 0, `true` 1, `false` 2, a boxed scalar in the
//! map); an `Assignment` is its one field, a `Std.HashMap Nat AssignValue`. A `CNF.Clause Nat` is
//! its atoms and their polarities (a byte each, 1 for `true`); a `CNF Nat` is its clauses' array.

use lean_obj::{LArray, LByteArray, Nat, Obj, Value};
use lean_types::lean_std::internal::sat::cnf::basic::{CNF, CNFApi};
use lean_types::lean_std::internal::sat::cnf::basic::{Clause, ClauseApi};
use lean_types::lean_std::tactic::bv_decide::lrat::internal::assignment::{
    AssignValue, Assignment,
};
use lean_types::{Boxed, BoxedApi, ByteArray, Option as LOption, OptionApi};
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

const UNASSIGNED: u8 = 0;
const TRUE: u8 = 1;
const FALSE: u8 = 2;

/// `Nat`'s `Hashable` (`UInt64.ofNat`, the low 64 bits) and equality: the map's keys.
struct NatKeys;

impl KeyOps for NatKeys {
    fn hash(&self, k: &Obj) -> u64 {
        let n = Nat::cast_ref(k);
        match n.to_u64() {
            Some(v) => v,
            None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
        }
    }

    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        Nat::cast_ref(a) == Nat::cast_ref(b)
    }
}

/// `AssignValue.ofBool b`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.ofBool", boxed, ret_repr = u8)]
pub fn assign_value_of_bool(b: bool) -> AssignValue {
    if b {
        AssignValue::True
    } else {
        AssignValue::False
    }
}

/// The enumeration's index.
fn index(v: AssignValue) -> u8 {
    match v {
        AssignValue::Unassigned => UNASSIGNED,
        AssignValue::True => TRUE,
        AssignValue::False => FALSE,
    }
}

/// The value of an index.
fn of_index(i: u8) -> AssignValue {
    match i {
        TRUE => AssignValue::True,
        FALSE => AssignValue::False,
        _ => AssignValue::Unassigned,
    }
}

/// `AssignValue.toOption v`: `none`, `some true`, `some false`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.toOption", boxed, repr(x0 = u8))]
pub fn assign_value_to_option(v: AssignValue) -> LOption<Boxed<bool>> {
    match v {
        AssignValue::True => LOption::some(Boxed::new(true)),
        AssignValue::False => LOption::some(Boxed::new(false)),
        AssignValue::Unassigned => LOption::none(),
    }
}

/// `AssignValue.ctorElim`: compiled code's case on a known constructor, its minor premise.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.ctorElim", erased = [0, 3], boxed, repr(x2 = u8))]
pub fn assign_value_ctor_elim(_ctor_idx: &Nat, _t: AssignValue, k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.ctorElim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.AssignValue.ctorElim._redArg",
    boxed
)]
pub fn assign_value_ctor_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.unassigned.elim`: its minor premise.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.unassigned.elim", erased = [0, 2], boxed, repr(x1 = u8))]
pub fn unassigned_elim(_t: AssignValue, k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.true.elim`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.true.elim", erased = [0, 2], boxed, repr(x1 = u8))]
pub fn true_elim(_t: AssignValue, k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.false.elim`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.AssignValue.false.elim", erased = [0, 2], boxed, repr(x1 = u8))]
pub fn false_elim(_t: AssignValue, k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.unassigned.elim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.AssignValue.unassigned.elim._redArg",
    boxed
)]
pub fn unassigned_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.true.elim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.AssignValue.true.elim._redArg",
    boxed
)]
pub fn true_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `AssignValue.false.elim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.AssignValue.false.elim._redArg",
    boxed
)]
pub fn false_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// The atom's value in the map (`getD atom .unassigned`), as its index.
fn get_raw(a: &Obj, atom: &Obj) -> u8 {
    match raw::find_entry(&NatKeys, a, atom) {
        Some((_, v)) => v.unbox().expect("an AssignValue") as u8,
        None => UNASSIGNED,
    }
}

/// The map with the atom set to `ofBool b`.
fn insert_raw(a: Obj, atom: Obj, b: bool) -> Obj {
    raw::insert(
        &NatKeys,
        a,
        atom,
        Obj::boxed(index(assign_value_of_bool(b)) as usize),
        true,
    )
}

/// `Assignment.get a atom`: `a.assign.getD atom .unassigned`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.get", boxed, ret_repr = u8)]
pub fn get(a: &Assignment, atom: Nat) -> AssignValue {
    of_index(get_raw(a.as_obj(), atom.as_obj()))
}

/// `Assignment.get? a atom`: `(a.get atom).toOption`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.get?", boxed)]
pub fn get_q(a: &Assignment, atom: Nat) -> LOption<Boxed<bool>> {
    assign_value_to_option(get(a, atom))
}

/// `Assignment.insert a atom b`: the atom set to `ofBool b`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.insert", boxed)]
pub fn insert(a: Assignment, atom: Nat, b: bool) -> Assignment {
    Assignment::from_obj(insert_raw(a.into_obj(), atom.into_obj(), b))
}

/// `Assignment.erase a atom`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.erase")]
pub fn erase(a: Assignment, atom: Nat) -> Assignment {
    Assignment::from_obj(raw::erase(&NatKeys, a.into_obj(), atom.as_obj()))
}

/// A clause's literals, in order: each atom with its polarity (`polarities[i] = 1`).
fn literals(c: &Clause<Nat>) -> Vec<(Obj, bool)> {
    let pols = LByteArray::cast_ref(c.polarities().as_obj()).as_slice();
    c.atoms()
        .iter()
        .zip(pols)
        .map(|(a, &p)| (a.clone().into_obj(), p == 1))
        .collect()
}

/// `Assignment.toCNF a`: a unit clause `atom ↦ pol` for each assigned atom, in the map's order
/// (`toList`, its buckets in turn, each from its head), on `CNF.empty`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.toCNF", boxed)]
pub fn to_cnf(a: &Assignment) -> CNF<Nat> {
    let clauses: Vec<Clause<Nat>> = raw::fold(a.as_obj(), Vec::new(), |mut acc, atom, v| {
        let pol = match v.unbox().expect("an AssignValue") as u8 {
            TRUE => Some(true),
            FALSE => Some(false),
            _ => None,
        };
        if let Some(pol) = pol {
            // `Clause.unit atom pol`: `Clause.empty.add atom pol`.
            acc.push(Clause::mk(
                LArray::from_vec(vec![Nat::cast_ref(atom).clone()]),
                ByteArray::from_obj(LByteArray::from_slice(&[u8::from(pol)]).into_obj()),
            ));
        }
        acc
    });
    CNF::mk(LArray::from_vec(clauses))
}

/// The loop `ofClause` and `extendOfClauseWithout` share: each literal but `skip` whose atom is
/// unassigned is assigned its negation; one already assigned its own polarity returns `none`.
fn extend(mut assign: Obj, c: &Clause<Nat>, skip: Option<(&Obj, bool)>) -> LOption<Assignment> {
    for (atom, pol) in literals(c) {
        if let Some((s_atom, s_pol)) = skip
            && Nat::cast_ref(s_atom) == Nat::cast_ref(&atom)
            && s_pol == pol
        {
            continue;
        }
        match get_raw(&assign, &atom) {
            UNASSIGNED => assign = insert_raw(assign, atom, !pol),
            v if (v == TRUE) == pol => return LOption::none(),
            _ => {}
        }
    }
    LOption::some(Assignment::from_obj(assign))
}

/// `Assignment.ofClause clause`: the assignment falsifying every literal, or `none` when an atom
/// occurs in both polarities.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.ofClause", boxed)]
pub fn of_clause(c: &Clause<Nat>) -> LOption<Assignment> {
    extend(raw::empty(8), c, None)
}

/// `Assignment.extendOfClauseWithout assign c lit`: `assign` extended to falsify every literal of
/// `c` but `lit` (a `Literal Nat`, an atom and its polarity), or `none` when that is impossible.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.extendOfClauseWithout",
    boxed
)]
pub fn extend_of_clause_without(
    assign: Assignment,
    c: &Clause<Nat>,
    lit: &Obj,
) -> LOption<Assignment> {
    let l = lit.ctor().expect("a Literal (a pair)");
    let pol = l.field(1).unbox().expect("a Bool") != 0;
    extend(assign.into_obj(), c, Some((l.field(0), pol)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clause(lits: &[(u64, bool)]) -> Clause<Nat> {
        let atoms: Vec<Nat> = lits.iter().map(|&(a, _)| Nat::from_u64(a)).collect();
        let pols: Vec<u8> = lits.iter().map(|&(_, p)| u8::from(p)).collect();
        Clause::mk(
            LArray::from_vec(atoms),
            ByteArray::from_obj(LByteArray::from_slice(&pols).into_obj()),
        )
    }

    fn n(k: u64) -> Nat {
        Nat::from_u64(k)
    }

    fn index_of(v: AssignValue) -> u8 {
        index(v)
    }

    /// spec 002 FR29: `Assignment.ofClause` falsifies every literal and fails on an atom in both
    /// polarities; `extendOfClauseWithout` skips its literal and fails on a satisfied one; `get`,
    /// `get?`, `insert`, `erase` and `toCNF` read and write the map as Assignment.lean's do.
    #[test]
    fn assignments_falsify_clauses_as_lean_s_do() {
        let a = of_clause(&clause(&[(1, true), (2, false)]))
            .get()
            .expect("some assignment")
            .clone();
        assert_eq!(index_of(get(&a, n(1))), FALSE);
        assert_eq!(index_of(get(&a, n(2))), TRUE);
        assert_eq!(index_of(get(&a, n(3))), UNASSIGNED);
        assert!(of_clause(&clause(&[(1, true), (1, false)])).get().is_none());
        // Repeating a literal is fine (its atom is already assigned the other polarity).
        assert!(of_clause(&clause(&[(4, true), (4, true)])).get().is_some());
        let lit = Obj::new_ctor(0, [n(2).into_obj(), Obj::boxed(0)], 0).finish();
        let e = extend_of_clause_without(a.clone(), &clause(&[(2, false), (5, true)]), &lit)
            .get()
            .expect("some assignment")
            .clone();
        assert_eq!(index_of(get(&e, n(5))), FALSE);
        // 1 is assigned false: a clause with the literal `1 ↦ false` is satisfied.
        assert!(
            extend_of_clause_without(a.clone(), &clause(&[(1, false)]), &lit)
                .get()
                .is_none()
        );
        let b = insert(erase(a, n(1)), n(7), true);
        assert_eq!(index_of(get(&b, n(1))), UNASSIGNED);
        assert_eq!(index_of(get(&b, n(7))), TRUE);
        assert!(get_q(&b, n(1)).get().is_none());
        assert_eq!(to_cnf(&b).clauses().len(), 2);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.empty", module = "Std.Tactic.BVDecide.LRAT.Internal.Assignment")] pub c_l_std_tactic_bvdecide_lrat_internal_assignment_empty "Std.Tactic.BVDecide.LRAT.Internal.Assignment.empty" = {
        let v6964_x_1 = boxed(0);
        let v6964_x_2 = nat(16);
        let v6965_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v6964_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v6964_x_1.clone(); n])) };
        let v6965_x_2 = nat(0);
        ctor(0, [v6965_x_2.clone(), v6965_x_1.clone()], 0).finish()
    } }
}
