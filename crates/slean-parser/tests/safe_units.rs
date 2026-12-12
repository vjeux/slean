//! Unit tests of the safe parser port's pure helpers, on slean-rt's own runtime.

use lean_obj::{LArray, Nat, Value};
use lean_types::lean::parser::types::{SyntaxStack, SyntaxStackApi};
use slean_parser::safe::{entries, entries2};
use slean_rt as _;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

/// spec 024 FR4: the safe port's `SyntaxStack.toSubarray` clamps `drop` to the stack's size as
/// `Array.toSubarray` does.
#[test]
fn to_subarray_clamps_its_start() {
    let st = SyntaxStack::mk(LArray::new(), Nat::small(3));
    let sub = entries::syntax_stack_to_subarray(st);
    let c = sub.as_obj().ctor().expect("a Subarray");
    assert_eq!(c.field(1).unbox(), Some(0));
    assert_eq!(c.field(2).unbox(), Some(0));
}

/// spec 024 FR1: `{` is quotable in interpolated strings, as are the default escapes.
#[test]
fn interpolant_quotable_chars() {
    for c in ['{', '\\', '"', '\'', 'r', 'n', 't'] {
        assert!(entries2::is_quotable_char_for_str_interpolant(c), "{c}");
    }
    assert!(!entries2::is_quotable_char_for_str_interpolant('}'));
}
