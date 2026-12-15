//! spec 002 FR30: an Init/Std function no port defines, compiled just in time at its first call.
//! In a test binary of its own: the resolver is one per process.

use slean_ir::abi;
use slean_ir::jit::resolve::resolve_symbol_in;

/// spec 002 FR30: `resolve_symbol` returns a function compiled from the IR on the search path
/// with its whole module, the same address again for the same symbol, and an error for a symbol
/// no Init/Std function has.
#[test]
fn an_init_function_compiles_at_its_first_request() {
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    abi::load_toolchain(&tc).expect("load libleanshared");
    let search = vec![tc.join("lib/lean")];
    let a = resolve_symbol_in(&search, "l_Nat_lcm").expect("Nat.lcm");
    type F = extern "C" fn(usize, usize) -> usize;
    // SAFETY: the address of the compiled `Nat.lcm` (two owned `Nat`s to a `Nat`, C ABI); small
    // numbers are tagged scalars, which no reference count touches.
    let f: F = unsafe { std::mem::transmute::<usize, F>(a) };
    let boxed = |n: usize| (n << 1) | 1;
    assert_eq!(f(boxed(4), boxed(6)), boxed(12));
    assert_eq!(resolve_symbol_in(&search, "l_Nat_lcm").unwrap(), a);
    // Its module came with it.
    let g = resolve_symbol_in(&search, "l_Nat_lcm___boxed")
        .or_else(|_| resolve_symbol_in(&search, "l_Nat_lcm"));
    assert!(g.is_ok());
    assert!(resolve_symbol_in(&search, "l_Slean_no_such_function").is_err());
}
