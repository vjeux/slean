//! spec 002 FR30: modules the reference runs natively (Lean's own code, compiled as the cold tail)
//! charge no interpreter heartbeats. The charges stand for the allocations the reference's
//! interpreter makes boxing arguments and results on calls into native code, which native code
//! does not make. Charged, v4.35's Lean package compiled from its IR timed out at 200,000
//! heartbeats in `tests/elab_bench/bv_decide_mul.lean`, which stock Lean passes (Dec 15).

use std::sync::Arc;

use cranelift_object::object::{Object, ObjectSymbol};

/// Compiles `Init.Data.UInt.Basic` (fixed-width arithmetic, whose `UInt64` operands the interpreter
/// boxes) with `native` as given, and whether its object refers to the heartbeat-charging switch.
fn charges(native: bool) -> bool {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let m = slean_ir::Name::from_dotted("Init.Data.UInt.Basic");
    let env = slean_ir::fileenv::FileEnv::open_modules(
        std::slice::from_ref(&m),
        &[sysroot.join("lib/lean")],
    )
    .unwrap();
    let infos: Vec<Arc<slean_ir::fileenv::ModuleInfo>> = env
        .module_infos()
        .into_iter()
        .filter(|i| i.name == m)
        .map(Arc::new)
        .collect();
    let dir = std::env::temp_dir().join(format!(
        "slean-ir-aot-native-{}-{native}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    slean_ir::abi::set_compile_only();
    let opts = slean_ir::jit::aot::CompileOptions {
        native,
        ..Default::default()
    };
    let (objs, _) =
        slean_ir::jit::aot::compile_modules_with(Arc::new(env), &infos, &dir, 1, &opts).unwrap();
    let data = std::fs::read(&objs[0]).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    let r = file
        .symbols()
        .any(|s| s.name() == Ok("slean_aot_charge_heartbeats"));
    let _ = std::fs::remove_dir_all(&dir);
    r
}

/// spec 002 FR30: compiled for a package the reference interprets, the module charges heartbeats;
/// compiled as Lean's own code (`native`), it charges none.
#[test]
fn native_modules_charge_no_interpreter_heartbeats() {
    assert!(
        charges(false),
        "a package's code charges the interpreter's boxing"
    );
    assert!(!charges(true), "Lean's own code charges nothing");
}
