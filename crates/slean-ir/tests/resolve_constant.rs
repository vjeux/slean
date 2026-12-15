//! spec 002 FR30: a constant B0 computes from the IR (a lazily filled global, read by any thread),
//! published multi-threaded. In a test binary of its own: the resolver is one per process.

use slean_ir::abi;
use slean_ir::jit::resolve::{resolve_for_original, resolve_symbol_in};

/// spec 002 FR30: the value of a constant B0 computes from the IR is marked multi-threaded and
/// kept, never marked persistent at run time (marking a graph persistent writes the reference
/// counts of objects other threads share non-atomically: elaborator core's parallel B0 build of
/// Dec 15 read a freed object), and a second request returns the same value.
#[test]
fn a_constant_from_the_ir_is_published_multi_threaded() {
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    abi::load_toolchain(&tc).expect("load libleanshared");
    let search = vec![tc.join("lib/lean")];
    // The process's resolver, over the toolchain's IR.
    resolve_symbol_in(&search, "l_Nat_lcm").expect("the resolver opens");
    let v = resolve_for_original("l_Nat_instMax", true).expect("Nat.instMax");
    assert_eq!(v & 1, 0, "an object, not a scalar");
    // SAFETY: `v` is a live object (the resolver keeps a reference for good); its header's first
    // field is the reference count.
    let rc = unsafe { *(v as *const i32) };
    assert!(
        rc < 0,
        "multi-threaded (negative count), not persistent (0) or single-threaded: {rc}"
    );
    assert_eq!(resolve_for_original("l_Nat_instMax", true).unwrap(), v);
}
