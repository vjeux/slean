//! In-place structure updates (perf): `{ s with f := g s.f }` with the field taken out of `s`
//! first, so that when `s` holds the only reference the update neither copies `s` nor the field
//! (a `Std.HashMap` inserted into while shared copies its whole bucket array; a persistent map
//! path-copies). Lean's compiled code gets this from reset/reuse; ported code that writes
//! `s.f().clone().insert(…)` then `s.with_f(…)` keeps the field shared and pays for the copy.

use lean_obj::{Obj, Value};

/// `{ s with f := g s.f }`, `f` being object field `i` of `s`'s constructor (as the generated
/// `with_f` setter numbers it). `accessor` reads the same field: debug builds check that it
/// does.
pub fn modify_field<S: Value>(
    s: S,
    i: usize,
    accessor: fn(&S) -> &Obj,
    g: impl FnOnce(Obj) -> Obj,
) -> S {
    debug_assert!(
        accessor(&s).ptr_eq(s.as_obj().ctor().expect("a structure").field(i)),
        "structure field {i}"
    );
    let mut o = s.into_obj();
    let v = o.make_mut().expect("a structure").take(i);
    let v = g(v);
    o.make_mut().expect("a structure").set(i, v);
    S::from_obj(o)
}
