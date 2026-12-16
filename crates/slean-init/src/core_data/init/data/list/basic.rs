//! Init/Data/List/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{BEq, BEqApi};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

type LOption<T> = lean_types::Option<T>;

/// `List.isSuffixOf? l₁ l₂`: the front of `l₂` when `l₁` ends it
/// (`(isPrefixOf? l₁.reverse l₂.reverse).map reverse`).
pub fn list_is_suffix_of_q(inst: BEq<Obj>, l1: List<Obj>, l2: List<Obj>) -> LOption<List<Obj>> {
    let beq = Closure::cast_ref(inst.beq());
    let a: Vec<Obj> = l1.iter().cloned().collect();
    let b: Vec<Obj> = l2.iter().cloned().collect();
    // `isPrefixOf?` over the reversed lists: each of `a`'s elements, last first, equals `b`'s
    // in the same position from the end.
    let mut j = b.len();
    for x in a.iter().rev() {
        if j == 0 {
            return LOption::none();
        }
        j -= 1;
        if beq.apply2(x.clone(), b[j].clone()).unbox() != Some(1) {
            return LOption::none();
        }
    }
    LOption::some(List::from_vec(b[..j].to_vec()))
}

/// `List.reverseAux l acc`: `l` reversed onto `acc`.
pub fn list_reverse_aux(l: List<Obj>, acc: List<Obj>) -> List<Obj> {
    l.iter().fold(acc, |acc, a| List::cons(a.clone(), acc))
}

/// `List.reverse l`.
pub fn list_reverse(l: List<Obj>) -> List<Obj> {
    list_reverse_aux(l, List::nil())
}

/// `List.appendTR as bs`: `reverseAux as.reverse bs`.
pub fn list_append_tr(as_: List<Obj>, bs: List<Obj>) -> List<Obj> {
    list_reverse_aux(list_reverse(as_), bs)
}

/// `List.isEmpty l`.
pub fn list_is_empty(l: &List<Obj>) -> bool {
    l.iter().next().is_none()
}

/// `List.range.loop n acc`: `[0, …, n-1]` before `acc`.
pub fn list_range_loop(n: Nat, acc: List<Nat>) -> List<Nat> {
    let mut acc = acc;
    let mut n = n;
    while !n.is_zero() {
        n = n.sub(&Nat::small(1));
        acc = List::cons(n.clone(), acc);
    }
    acc
}

/// `List.range n`: `[0, …, n-1]`.
pub fn list_range(n: Nat) -> List<Nat> {
    list_range_loop(n, List::nil())
}

/// `List.mapTR.loop f as acc`: `acc.reverse ++ as.map f`, `f` applied in order.
pub fn list_map_tr_loop(f: Obj, xs: List<Obj>, acc: List<Obj>) -> List<Obj> {
    let f = Closure::cast_ref(&f);
    let mut out: Vec<Obj> = acc.iter().cloned().collect();
    out.reverse();
    out.extend(xs.iter().map(|x| f.apply1(x.clone())));
    List::from_vec(out)
}

/// `List.mapTR f as` (`List.map`'s tail-recursive implementation): `as.map f`.
pub fn list_map_tr(f: Obj, xs: List<Obj>) -> List<Obj> {
    let f = Closure::cast_ref(&f);
    List::from_vec(xs.iter().map(|x| f.apply1(x.clone())).collect())
}

/// `List.filterTR.loop p as acc` (`_redArg`): `acc.reverse ++ as.filter p`.
pub fn list_filter_tr_loop_red_arg(p: Obj, xs: Obj, acc: Obj) -> Obj {
    let p = Closure::cast_ref(&p);
    let mut out: Vec<Obj> = List::<Obj>::cast_ref(&acc).iter().cloned().collect();
    out.reverse();
    out.extend(
        List::<Obj>::cast_ref(&xs)
            .iter()
            .filter(|x| p.apply1((*x).clone()).unbox() == Some(1))
            .cloned(),
    );
    List::from_vec(out).into_obj()
}
