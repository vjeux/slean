//! Init/Data/Array/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use crate::core_data::init::data::format::basic::bracket_fill;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::data::repr::{Repr, ReprApi};

/// `Array.append as bs`: `bs` pushed onto `as`.
pub fn array_append(xs: LArray<Obj>, ys: &LArray<Obj>) -> LArray<Obj> {
    ys.iter().fold(xs, |acc, y| acc.push(y.clone()))
}

/// `Array.eraseIdxIfInBounds xs i`: `xs` without its `i`th element, when it has one.
pub fn array_erase_idx_if_in_bounds(xs: LArray<Obj>, i: Nat) -> LArray<Obj> {
    match i.to_small() {
        Some(i) if i < xs.len() => {
            let mut v: Vec<Obj> = xs.iter().cloned().collect();
            v.remove(i);
            LArray::from_vec(v)
        }
        _ => xs,
    }
}

/// `Array.repr xs`: `#[]`, or `#[a, b, ...]` in a fill group.
pub fn array_repr(inst: Repr<Obj>, xs: LArray<Obj>) -> Format {
    if xs.is_empty() {
        return Format::text(LString::new("#[]"));
    }
    let f = Closure::cast_ref(inst.repr_prec());
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let mut it = xs
        .iter()
        .map(|a| Format::from_obj(f.apply2(a.clone(), Nat::small(0).into_obj())));
    let first = it.next().expect("a non-empty array");
    let body = it.fold(first, |acc, x| {
        Format::append(Format::append(acc, sep.clone()), x)
    });
    bracket_fill(LString::new("#["), body, LString::new("]"))
}
