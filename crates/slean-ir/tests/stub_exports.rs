//! spec 003 FR14 (spec 011 FR11): the interpreter's stub closures point at exported functions
//! under Lean C names, the only code an import image may name.

use std::ffi::c_void;

use slean_ir::abi::lookup_symbol;
use slean_ir::interp::{
    l_slean_ir_stub_4, l_slean_ir_stub_5, l_slean_ir_stub_6, l_slean_ir_stub_7, l_slean_ir_stub_8,
    l_slean_ir_stub_9, l_slean_ir_stub_10, l_slean_ir_stub_11, l_slean_ir_stub_12,
    l_slean_ir_stub_13, l_slean_ir_stub_14, l_slean_ir_stub_15, l_slean_ir_stub_16,
    l_slean_ir_stub_n,
};

/// spec 003 FR14 (spec 011 FR11): every stub closure's code (`l_slean_ir_stub_4` to `_16`, then
/// `_n`) is exported under that name, so that an import image can hold closures over interpreted
/// functions: Mathlib's environment holds ~500k, and with the stubs local symbols no Mathlib image
/// could be saved (Dec 12).
#[test]
fn stub_closures_point_at_exported_lean_named_functions() {
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_4"),
        l_slean_ir_stub_4 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_5"),
        l_slean_ir_stub_5 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_6"),
        l_slean_ir_stub_6 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_7"),
        l_slean_ir_stub_7 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_8"),
        l_slean_ir_stub_8 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_9"),
        l_slean_ir_stub_9 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_10"),
        l_slean_ir_stub_10 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_11"),
        l_slean_ir_stub_11 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_12"),
        l_slean_ir_stub_12 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_13"),
        l_slean_ir_stub_13 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_14"),
        l_slean_ir_stub_14 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_15"),
        l_slean_ir_stub_15 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_16"),
        l_slean_ir_stub_16 as *mut c_void
    );
    assert_eq!(
        lookup_symbol("l_slean_ir_stub_n"),
        l_slean_ir_stub_n as *mut c_void
    );
}
