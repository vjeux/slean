//! Port of Lean v4.36.0's `src/Init/Grind/AC.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): `grind`'s associative-commutative solver's expressions and their normal forms,
//! sequences of variables (`Seq`), sorted, deduplicated or with the unit `0` erased.

use lean_obj::Nat;
use lean_types::init::grind::ac::{Expr, ExprView, Seq, SeqApi as _, SeqView};
use slean_base::ac::Seq as Block;
use slean_base::number::Natural;

/// The variables of `s` in one block, on which each of the functions below works.
pub fn block(s: &Seq) -> Block {
    let (mut xs, mut s) = (Vec::new(), s);
    loop {
        let (x, rest) = match s.view() {
            SeqView::Var { x } => (x, None),
            SeqView::Cons { x, s } => (x, Some(s)),
        };
        xs.push(Natural::from(x));
        match rest {
            Some(rest) => s = rest,
            None => return Block::new(&xs).expect("a variable"),
        }
    }
}

/// How many variables `s` has.
pub fn count(mut s: &Seq) -> usize {
    let mut n = 1;
    while let SeqView::Cons { s: rest, .. } = s.view() {
        (n, s) = (n + 1, rest);
    }
    n
}

/// `s` as Lean has it.
pub fn lean_seq(s: &Block) -> Seq {
    let mut xs = s.numbers().into_iter().rev().map(|x| Nat::from(&x));
    let last = Seq::var(xs.next().expect("a variable"));
    xs.fold(last, |s, x| Seq::cons(x, s))
}

/// The variables of `e`, left to right.
fn vars_of(e: &Expr) -> Vec<Natural> {
    let (mut xs, mut todo) = (Vec::new(), vec![e]);
    while let Some(e) = todo.pop() {
        match e.view() {
            ExprView::Var { x } => xs.push(Natural::from(x)),
            ExprView::Op { lhs, rhs } => todo.extend([rhs, lhs]),
        }
    }
    xs
}

/// `e.toSeq`
pub fn block_of(e: &Expr) -> Block {
    Block::new(&vars_of(e)).expect("a variable")
}

/// `Expr.toSeq' e s`: the variables of `e`, left to right, in front of `s`.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.toSeq'", boxed)]
pub fn expr_to_seq_prime(e: &Expr, s: Seq) -> Seq {
    let xs = vars_of(e).into_iter().rev().map(|x| Nat::from(&x));
    xs.fold(s, |s, x| Seq::cons(x, s))
}

/// `Expr.toSeq e`: the variables of `e`, left to right.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.toSeq", lends = [0])]
pub fn to_seq(e: &Expr) -> Seq {
    lean_seq(&block_of(e))
}

/// `Seq.erase0 s`: the unit `0` erased, unless it is all that is left.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.erase0", lends = [0])]
pub fn erase0(s: &Seq) -> Seq {
    lean_seq(&block(s).erase0())
}

/// `Seq.insert x s`: `x` in front of the first variable that's greater.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.insert", lends = [0, 1])]
pub fn insert(x: &Nat, s: &Seq) -> Seq {
    lean_seq(&block(s).insert(&Block::var(&x.into())))
}

/// `Seq.sort' s acc`: the variables of `s` inserted into `acc` one at a time.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.sort'", lends = [0, 1])]
pub fn sort_prime(s: &Seq, acc: &Seq) -> Seq {
    let xs = block(s).numbers();
    let insert = |acc: Block, x: &Natural| acc.insert(&Block::var(x));
    lean_seq(&xs.iter().fold(block(acc), insert))
}

/// `Seq.sort s`: insertion sort.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.sort", lends = [0])]
pub fn sort(s: &Seq) -> Seq {
    lean_seq(&block(s).sort())
}

/// `Seq.eraseDup s`: adjacent duplicates erased (all duplicates when `s` is sorted).
#[lean_obj::lean_export("Lean.Grind.AC.Seq.eraseDup", lends = [0])]
pub fn erase_dup(s: &Seq) -> Seq {
    lean_seq(&block(s).erase_dup())
}

/// `Seq.concat s₁ s₂`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.concat", lends = [0])]
pub fn concat(s1: &Seq, s2: Seq) -> Seq {
    let xs = block(s1).numbers().into_iter().rev();
    xs.fold(s2, |s, x| Seq::cons(Nat::from(&x), s))
}

/// `Seq.unionFuel fuel s₁ s₂`: the merge of two sorted sequences (duplicates kept).
#[lean_obj::lean_export("Lean.Grind.AC.Seq.unionFuel", lends = [1, 2], boxed)]
pub fn union_fuel(fuel: &Nat, s1: &Seq, s2: &Seq) -> Seq {
    lean_seq(&block(s1).union_fuel(&block(s2), fuel.cut()))
}

/// `Seq.union s₁ s₂`: `unionFuel hugeFuel s₁ s₂`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.union", lends = [0, 1])]
pub fn union(s1: &Seq, s2: &Seq) -> Seq {
    lean_seq(&block(s1).union(&block(s2)))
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
