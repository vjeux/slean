//! Port of Lean v4.36.0's `src/Init/Grind/AC.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): `grind`'s associative-commutative solver's expressions and their normal forms,
//! sequences of variables (`Seq`), sorted, deduplicated or with the unit `0` erased.

use lean_obj::Nat;
use lean_types::init::grind::ac::{Expr, ExprView, Seq, SeqApi as _, SeqView};
use slean_base::number::Cut;

/// `hugeFuel`: `Seq.union`'s recursion budget (never reached in practice).
const HUGE_FUEL: usize = 1_000_000;

/// The variables of `s`, the last one included.
fn vars(s: &Seq) -> Vec<Nat> {
    let mut out = Vec::new();
    let mut cur = s.clone();
    loop {
        match cur.view() {
            SeqView::Var { x } => {
                out.push(x.clone());
                return out;
            }
            SeqView::Cons { x, s } => {
                out.push(x.clone());
                let next = s.clone();
                cur = next;
            }
        }
    }
}

/// The sequence of `xs` (not empty), `tail` after it: `x₁ :: … :: xₙ :: tail`.
fn cons_all(xs: Vec<Nat>, tail: Seq) -> Seq {
    xs.into_iter().rev().fold(tail, |acc, x| Seq::cons(x, acc))
}

/// The sequence of `xs` (not empty).
fn of_vars(mut xs: Vec<Nat>) -> Seq {
    let last = xs.pop().expect("a sequence has a variable");
    cons_all(xs, Seq::var(last))
}

/// `Expr.toSeq' e s`: the variables of `e`, left to right, in front of `s`.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.toSeq'", boxed)]
pub fn expr_to_seq_prime(e: &Expr, s: Seq) -> Seq {
    match e.view() {
        ExprView::Var { x } => Seq::cons(x.clone(), s),
        ExprView::Op { lhs, rhs } => expr_to_seq_prime(lhs, expr_to_seq_prime(rhs, s)),
    }
}

/// `Expr.toSeq e`: the variables of `e`, left to right.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.toSeq")]
pub fn to_seq(e: Expr) -> Seq {
    match e.view() {
        ExprView::Var { x } => Seq::var(x.clone()),
        ExprView::Op { lhs, rhs } => {
            let rest = to_seq(rhs.clone());
            expr_to_seq_prime(lhs, rest)
        }
    }
}

/// `Seq.erase0 s`: the unit `0` erased, unless it is all that is left.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.erase0")]
pub fn erase0(s: Seq) -> Seq {
    match s.view() {
        SeqView::Var { .. } => s,
        SeqView::Cons { x, s: rest } => {
            let (x, rest) = (x.clone(), rest.clone());
            let s2 = erase0(rest);
            if x.is_zero() {
                s2
            } else if matches!(s2.view(), SeqView::Var { x } if x.is_zero()) {
                Seq::var(x)
            } else {
                Seq::cons(x, s2)
            }
        }
    }
}

/// `Seq.insert x s`: `x` inserted before the first variable it is less than (the sorted insertion
/// when `s` is sorted).
#[lean_obj::lean_export("Lean.Grind.AC.Seq.insert")]
pub fn insert(x: Nat, s: Seq) -> Seq {
    let xs = vars(&s);
    let mut out = Vec::with_capacity(xs.len() + 1);
    let mut placed = false;
    let n = xs.len();
    for (i, y) in xs.into_iter().enumerate() {
        if !placed && (x < y || i + 1 == n) {
            if x < y {
                out.push(x.clone());
                out.push(y);
            } else {
                out.push(y);
                out.push(x.clone());
            }
            placed = true;
        } else {
            out.push(y);
        }
    }
    of_vars(out)
}

/// `Seq.sort' s acc`: the variables of `s` inserted into `acc` one at a time.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.sort'")]
pub fn sort_prime(s: Seq, acc: Seq) -> Seq {
    vars(&s).into_iter().fold(acc, |acc, x| insert(x, acc))
}

/// `Seq.sort s`: insertion sort.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.sort")]
pub fn sort(s: Seq) -> Seq {
    match s.view() {
        SeqView::Var { .. } => s,
        SeqView::Cons { x, s: rest } => {
            let (x, rest) = (x.clone(), rest.clone());
            sort_prime(rest, Seq::var(x))
        }
    }
}

/// `Seq.eraseDup s`: adjacent duplicates erased (all duplicates when `s` is sorted).
#[lean_obj::lean_export("Lean.Grind.AC.Seq.eraseDup")]
pub fn erase_dup(s: Seq) -> Seq {
    let mut xs = vars(&s);
    // From the right, as Lean's recursion: each variable is compared with the head of the
    // deduplicated rest.
    let mut out: Vec<Nat> = Vec::with_capacity(xs.len());
    while let Some(x) = xs.pop() {
        match out.last() {
            Some(y) if *y == x => {}
            _ => out.push(x),
        }
    }
    out.reverse();
    of_vars(out)
}

/// `Seq.concat s₁ s₂`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.concat")]
pub fn concat(s1: Seq, s2: Seq) -> Seq {
    cons_all(vars(&s1), s2)
}

/// `Seq.unionFuel fuel s₁ s₂`: the merge of two sorted sequences (duplicates kept).
fn union_fuel(fuel: Cut, s1: Seq, s2: Seq) -> Seq {
    let mut out: Vec<Nat> = Vec::new();
    let (mut fuel, mut s1, mut s2) = (fuel, s1, s2);
    let tail = loop {
        if fuel == 0 {
            break concat(s1, s2);
        }
        fuel = fuel - 1;
        match (s1.view(), s2.view()) {
            (SeqView::Var { x: x1 }, SeqView::Var { x: x2 }) => {
                break if x1 < x2 {
                    Seq::cons(x1.clone(), Seq::var(x2.clone()))
                } else {
                    Seq::cons(x2.clone(), Seq::var(x1.clone()))
                };
            }
            (SeqView::Var { x: x1 }, SeqView::Cons { .. }) => {
                let x1 = x1.clone();
                break insert(x1, s2);
            }
            (SeqView::Cons { .. }, SeqView::Var { x: x2 }) => {
                let x2 = x2.clone();
                break insert(x2, s1);
            }
            (SeqView::Cons { x: x1, s: r1 }, SeqView::Cons { x: x2, s: r2 }) => {
                if x1 < x2 {
                    out.push(x1.clone());
                    let r1 = r1.clone();
                    s1 = r1;
                } else {
                    out.push(x2.clone());
                    let r2 = r2.clone();
                    s2 = r2;
                }
            }
        }
    };
    cons_all(out, tail)
}

/// `Seq.unionFuel`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.unionFuel", boxed)]
pub fn union_fuel_entry(fuel: &Nat, s1: Seq, s2: Seq) -> Seq {
    union_fuel(fuel.cut(), s1, s2)
}

/// `Seq.union s₁ s₂`: `unionFuel hugeFuel s₁ s₂`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.union")]
pub fn union(s1: Seq, s2: Seq) -> Seq {
    union_fuel(HUGE_FUEL.into(), s1, s2)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::nat;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.AC.hugeFuel", module = "Init.Grind.AC")] pub c_l_lean_grind_ac_hugefuel "Lean.Grind.AC.hugeFuel" = { nat(1000000) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ac/derived.rs"]
pub mod derived;
