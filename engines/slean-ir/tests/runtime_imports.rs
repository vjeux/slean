//! spec 015 FR15: the C functions just-in-time and object code imports by name exist where
//! compiled code runs.

use slean_base::toolchain::Toolchain;
use slean_ir::abi;

/// spec 015 FR15: every function of slean-ir's list is an entry of Lean's runtime (it resolves once Lean's shared runtime is loaded, as the JIT
/// resolves it), but for the one that slean's own has besides, without which heartbeats are added one by one; and `slean_ir_throw`, which object code
/// reaches, is exported by slean-ir's binary (its dynamic symbols).
#[test]
fn runtime_imports_resolve() {
    let dir = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    abi::load_toolchain(&Toolchain::at(&dir)).expect("load libleanshared");
    let bin = std::fs::read(env!("CARGO_BIN_EXE_slean-ir")).expect("the slean-ir binary");
    let exported: std::collections::HashSet<String> = {
        use cranelift_object::object::read::{Object, ObjectSymbol};
        let f = cranelift_object::object::File::parse(&*bin).expect("an object file");
        if cfg!(target_vendor = "apple") {
            // Mach-O has no dynamic symbol table: its exports, whose C names carry a `_`.
            f.exports()
                .expect("the exports")
                .filter_map(|e| e.ok())
                .filter_map(|e| match e.name() {
                    cranelift_object::object::read::NameOrOrdinal::Name(n) => {
                        std::str::from_utf8(n).ok().map(str::to_string)
                    }
                    _ => None,
                })
                .map(|n| n.strip_prefix('_').map(str::to_string).unwrap_or(n))
                .collect()
        } else {
            f.dynamic_symbols()
                .filter(|s| s.is_definition())
                .filter_map(|s| s.name().ok().map(str::to_string))
                .collect()
        }
    };
    assert!(exported.contains(slean_ir::interp::THROW));
    for f in abi::Runtime::ALL {
        let is_there = !abi::lookup_symbol(f.name()).is_null();
        assert_eq!(is_there, *f != abi::Runtime::lean_add_heartbeats, "{f:?}");
    }
}
