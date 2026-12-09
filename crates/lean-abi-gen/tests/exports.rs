//! The export entries generated from `ports.txt` lines, over the toolchain's .olean files
//! (`LEAN_SYSROOT`).

use lean_abi_gen::calls::exports::{Port, port_items};
use lean_abi_gen::types::TypeDb;

/// spec 016 FR16: a `ports.txt` line naming an `@[extern]` declaration (no compiled body) becomes
/// a `native` entry under the extern's C symbol, typed and owned as its IR says, and needs no
/// swap; an `@[export]` definition (it has a body) stays a port, under its export symbol.
#[test]
fn extern_declarations_become_native_entries() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0]).expect("the toolchain's .olean files load");
    // The views' names, as `abi-gen --exports` computes them (collisions get their namespace).
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean"].map(slean_ir::name::Name::from_dotted),
        &search,
    )
    .expect("the environment opens");
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Environment").expect("its IR loads");
    let mut st = slean_term::Local::new(tdb.db.terms());
    let port = |lean: &str, rust: &str| Port {
        lean: lean.into(),
        rust: rust.into(),
        unchecked: false,
    };
    let only_externs = port_items(
        &tdb,
        &env,
        &mut st,
        "Lean.Environment",
        &ir.decls,
        &[
            port(
                "Lean.Kernel.Environment.addDeclWithoutChecking",
                "kernel::add_decl_without_checking",
            ),
            port("Lean.updateEnvAttributes", "env::update_env_attributes"),
        ],
    )
    .expect("the entries generate");
    assert!(only_externs.code.is_empty(), "{}", only_externs.code);
    let n = &only_externs.natives;
    assert!(
        n.contains("native fn lean_add_decl_without_checking(x0: lean_types::lean::environment::KernelEnvironment, x1: &")
            && n.contains("= crate::kernel::add_decl_without_checking;"),
        "{n}"
    );
    assert!(
        n.contains("native fn lean_update_env_attributes(x0: lean_types::lean::environment::LeanEnvironment, x1: void) -> eio lean_types::lean::environment::LeanEnvironment = crate::env::update_env_attributes;"),
        "{n}"
    );
    let exported = port_items(
        &tdb,
        &env,
        &mut st,
        "Lean.Environment",
        &ir.decls,
        &[port("Lean.Kernel.Environment.find?", "kernel::find")],
    )
    .expect("the entry generates");
    assert!(exported.natives.is_empty(), "{}", exported.natives);
    assert!(
        exported.code.contains("fn lean_environment_find("),
        "{}",
        exported.code
    );
}
