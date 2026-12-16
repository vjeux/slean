//! Positive controls of spec 003 FR6/FR7's compile_fail doctests: the same code without the
//! violation compiles, so the doctests fail for the violation alone.

// The runtime functions on the safe API, whose C entries the inline arithmetic calls.
use lean_obj::Obj;
use lean_obj::closure::Closure;
use lean_obj::monad::{Io, Layer};
use slean_rt_full as _;

#[allow(dead_code)]
fn call_into_lean(_m: &mut Layer<'_, Obj, Obj, Io<'_>>) {}

/// spec 003 FR6: with the guard dropped first, the call compiles.
#[allow(dead_code)]
fn guard_then_call(m: &mut Layer<'_, Obj, Obj, Io<'_>>) {
    let guard = m.state();
    drop(guard);
    call_into_lean(m);
}

/// spec 003 FR7: a closure capturing no handle compiles.
#[allow(dead_code)]
fn closure_without_handle(_m: &mut Layer<'_, Obj, Obj, Io<'_>>) -> Closure {
    Closure::from_fn(1, move |args| args[0].clone())
}

#[test]
fn positive_controls_compile() {}
