//! spec 015 FR28: whatever a process asks of the interpreter first, the runtime's functions are bound. (A process of its own:
//! once one test has bound them, they are.)

use slean_base::toolchain::Toolchain;
use slean_ir::abi;

/// Red first: "the Lean runtime is not loaded", from a name that was made before any entry point had come by.
#[test]
fn the_first_call_binds_the_runtime() {
    let stock = slean_test_env::stock_toolchain().expect("stock Lean");
    abi::load_library(&Toolchain::at(&stock).library("leanshared")).expect("libleanshared");
    let s = abi::mk_string("the first");
    // SAFETY: a string that nobody else holds.
    unsafe {
        assert_eq!(abi::lean_string_size(s), "the first".len() + 1);
        abi::lean_dec(s);
    }
}
