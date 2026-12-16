//! spec 002 FR30: a swapped module's constant that Rust defines is read, by the module's own object
//! code, from Rust's variable once that is set, as the C original's code reads it (its
//! zero-initialized global weak, bound to Rust's): Rust's init steps set Rust's variable, not the
//! module's renamed storage (Dec 15: on v4.37 with every package compiled from its IR,
//! `Lean.ResolveName`'s `reservedNamePredsExt` initializer read the renamed storage of
//! `reservedNamePredsRef`, never set, and computed its unreachable body at startup).

use std::collections::HashMap;
use std::sync::Arc;

use cranelift_object::object::{Object, ObjectSymbol};

/// spec 002 FR30: compiled with `l_Lean_reservedNamePredicatesRef` renamed (Rust defining it),
/// `Lean.ResolveName`'s object defines the renamed storage and refers to Rust's variable of the
/// plain name, which `reservedNamePredicatesExt`'s initializer reads.
#[test]
fn a_constant_rust_defines_is_read_from_rust_s_variable() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let lib = sysroot.join("lib/lean");
    let m = slean_ir::Name::from_dotted("Lean.ResolveName");
    let env = slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&m), &[lib]).unwrap();
    let infos: Vec<Arc<slean_ir::fileenv::ModuleInfo>> = env
        .module_infos()
        .into_iter()
        .filter(|i| i.name == m)
        .map(Arc::new)
        .collect();
    let sym = "l_Lean_reservedNamePredicatesRef";
    let renamed = format!("slean_lean_{sym}");
    let opts = slean_ir::jit::aot::CompileOptions {
        renamed: HashMap::from([(
            m.clone(),
            HashMap::from([(sym.to_string(), renamed.clone())]),
        )]),
        function_sections: true,
        native: false,
    };
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-rust-data-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    slean_ir::abi::set_compile_only();
    let (objs, _) =
        slean_ir::jit::aot::compile_modules_with(Arc::new(env), &infos, &dir, 1, &opts).unwrap();
    let data = std::fs::read(&objs[0]).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    let defined = |n: &str| {
        file.symbols()
            .any(|s| s.is_definition() && s.is_global() && s.name() == Ok(n))
    };
    let undefined = |n: &str| {
        file.symbols()
            .any(|s| s.is_undefined() && s.name() == Ok(n))
    };
    assert!(defined(&renamed), "the renamed storage is the module's");
    assert!(!defined(sym), "the plain name is Rust's");
    assert!(undefined(sym), "the module's code reads Rust's variable");
    let _ = std::fs::remove_dir_all(&dir);
}
