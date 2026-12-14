//! Init/Data/List/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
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
