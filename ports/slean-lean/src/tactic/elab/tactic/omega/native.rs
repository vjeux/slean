//! `Problem.elimination` by slean-omega, over flat integers, when it can: the same run as the
//! port's (spec 001 FR2: its hash maps' order, its justifications), so the same proof. A run it
//! gives up (an integer past `i128`, a hard equality) is the port's.

use super::core::{constraints_entries, insert_constraint};
use lean_obj::{Int, Nat};
use lean_types::init::omega::constraint::{Constraint, ConstraintApi};
use lean_types::lean::elab::tactic::omega::core::{
    Fact, FactApi, Justification, JustificationApi, Problem, ProblemApi,
};
use lean_types::prelude::*;
use slean_omega as so;

type Coeffs = lean_types::List<Int>;

/// The value of `i` when it fits an `i128`: a small integer, or a big one of one or two limbs
/// (`2^64` and the like, `UInt64` and `BitVec 64` bounds, run natively too).
fn flat_int(i: &Int) -> Option<i128> {
    if let Some(v) = i.to_small() {
        return Some(i128::from(v));
    }
    let (neg, mag) = i.parts()?;
    let m: u128 = match mag {
        [a] => u128::from(*a),
        [a, b] => u128::from(*a) | (u128::from(*b) << 64),
        _ => return None,
    };
    if neg {
        0i128.checked_sub_unsigned(m)
    } else {
        i128::try_from(m).ok()
    }
}

fn flat_coeffs(c: &Coeffs) -> Option<so::Coeffs> {
    let v: Option<Vec<i128>> = c.iter().map(flat_int).collect();
    v.map(Into::into)
}

fn flat_bound(b: &lean_types::Option<Int>) -> Option<Option<i128>> {
    match b.get() {
        None => Some(None),
        Some(i) => flat_int(i).map(Some),
    }
}

fn flat_constraint(s: &Constraint) -> Option<so::Constraint> {
    Some(so::Constraint {
        lower: flat_bound(s.lower_bound())?,
        upper: flat_bound(s.upper_bound())?,
    })
}

fn lean_int(v: i128) -> Int {
    if let Ok(v) = i64::try_from(v) {
        return Int::from_i64(v);
    }
    let a = v.unsigned_abs();
    let two64 = Nat::from_u64(u64::MAX).add(&Nat::small(1));
    let n = Nat::from_u64((a >> 64) as u64)
        .mul(&two64)
        .add(&Nat::from_u64(a as u64));
    let i = Int::of_nat(&n);
    if v < 0 { i.neg() } else { i }
}

fn lean_coeffs(c: &[i128]) -> Coeffs {
    lean_types::List::from_vec(c.iter().map(|&a| lean_int(a)).collect())
}

fn lean_bound(b: Option<i128>) -> lean_types::Option<Int> {
    match b {
        None => lean_types::Option::none(),
        Some(v) => lean_types::Option::some(lean_int(v)),
    }
}

fn lean_constraint(s: &so::Constraint) -> Constraint {
    Constraint::mk(lean_bound(s.lower), lean_bound(s.upper))
}

/// The Lean justification of node `id` (each node built once: the DAG stays shared).
fn lean_just(
    justs: &so::Justs,
    id: so::JustId,
    inputs: &[Justification],
    built: &mut Vec<Option<Justification>>,
) -> Justification {
    if let Some(j) = &built[id] {
        return j.clone();
    }
    let j = match &justs.nodes[id] {
        so::Just::Input(i) => inputs[*i].clone(),
        so::Just::Tidy { s, x, j } => Justification::tidy(
            lean_constraint(s),
            lean_coeffs(x),
            lean_just(justs, *j, inputs, built),
        ),
        so::Just::Combine { s, t, x, j, k } => {
            let (j, k) = (
                lean_just(justs, *j, inputs, built),
                lean_just(justs, *k, inputs, built),
            );
            Justification::combine(lean_constraint(s), lean_constraint(t), lean_coeffs(x), j, k)
        }
        so::Just::Combo {
            s,
            t,
            x,
            y,
            a,
            j,
            b,
            k,
        } => {
            let (j, k) = (
                lean_just(justs, *j, inputs, built),
                lean_just(justs, *k, inputs, built),
            );
            Justification::combo(
                lean_constraint(s),
                lean_constraint(t),
                lean_coeffs(x),
                lean_coeffs(y),
                lean_int(*a),
                j,
                lean_int(*b),
                k,
            )
        }
    };
    built[id] = Some(j.clone());
    j
}

/// `p.elimination` for a possible `p`, by slean-omega; `None` when it gives up. A possible result
/// is `p` itself (`omegaImpl` reads only whether it is possible); an impossible one carries the
/// proof of `False` and the explanation Lean's would.
pub fn elimination(p: &Problem) -> Option<Problem> {
    let entries = constraints_entries(p.constraints());
    let mut justs = so::Justs::default();
    let mut facts = Vec::with_capacity(entries.len());
    let mut inputs = Vec::with_capacity(entries.len());
    for (i, (_, f)) in entries.iter().enumerate() {
        facts.push(so::Fact {
            coeffs: flat_coeffs(f.coeffs())?,
            constraint: flat_constraint(f.constraint())?,
            just: justs.push(so::Just::Input(i)),
        });
        inputs.push(f.justification().clone());
    }
    let num_vars = usize::try_from(p.num_vars().to_small()?).ok()?;
    match so::elimination(&facts, num_vars, &mut justs).ok()? {
        so::Outcome::Possible => Some(p.clone()),
        so::Outcome::Impossible(f) => {
            let mut built = vec![None; justs.nodes.len()];
            let j = lean_just(&justs, f.just, &inputs, &mut built);
            let fact = Fact::mk(lean_coeffs(&f.coeffs), lean_constraint(&f.constraint), j);
            Some(insert_constraint(
                super::core::fresh_problem(p.assumptions().clone(), p.eliminations().clone()),
                fact,
            ))
        }
    }
}
