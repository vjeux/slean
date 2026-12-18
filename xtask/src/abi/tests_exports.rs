//! The export entries generated from `ports.txt` lines, over the toolchain's .olean files
//! (`LEAN_SYSROOT`).

use crate::abi::calls::exports::{Port, port_items};
use crate::abi::types::TypeDb;

/// spec 016: a `ports.txt` line naming an `@[extern]` declaration (no compiled body) becomes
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
    let ir = crate::abi::calls::module_ir(&search, "Lean.Environment").expect("its IR loads");
    let mut st = slean_term::Local::new(tdb.db.terms());
    let port = |lean: &str, rust: &str| Port {
        lean: lean.into(),
        rust: rust.into(),
        unchecked: false,
        value_only: false,
        via: None,
        ir: false,
        pending: false,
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
            && n.contains(
                "= crate::kernel::add_decl_without_checking boxed l_Lean_Kernel_Environment_addDeclWithoutChecking___boxed;"
            ),
        "{n}"
    );
    assert!(
        n.contains("native fn lean_update_env_attributes(x0: lean_types::lean::environment::LeanEnvironment, x1: void) -> eio lean_types::lean::environment::LeanEnvironment = crate::env::update_env_attributes boxed l_Lean_updateEnvAttributes___boxed;"),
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

/// spec 016: a `_redArg` whose full form no longer calls it (the simplifier inlined the
/// call back) keeps the full form's used parameters, in order: `Grind.getRoot._redArg` takes
/// `getRoot`'s expression, goal cell and Meta/Core slots (parameters 0, 1, 7–10).
#[test]
fn red_args_read_the_used_parameters_when_the_call_was_inlined() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let ir = crate::abi::calls::module_ir(&search, "Lean.Meta.Tactic.Grind.Types")
        .expect("its IR loads");
    let reds = crate::abi::calls::skeleton::red_args(&ir.decls);
    let red = reds
        .iter()
        .find(|r| r.name.to_string() == "Lean.Meta.Grind.getRoot._redArg")
        .expect("getRoot's reduced form is read");
    assert_eq!(
        red.kept,
        [
            Some((0, false)),
            Some((1, true)),
            Some((7, true)),
            Some((8, true)),
            Some((9, true)),
            Some((10, true)),
            None
        ]
    );
}

/// spec 016: a scalar constant ported in Rust is a `global` of its C type
/// (`Lean.Compiler.LCNF.instInhabitedPurity`, a `UInt8`).
#[test]
fn scalar_constants_are_global_ports_of_their_c_type() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0]).expect("the toolchain's .olean files load");
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean"].map(slean_ir::name::Name::from_dotted),
        &search,
    )
    .expect("the environment opens");
    let ir =
        crate::abi::calls::module_ir(&search, "Lean.Compiler.LCNF.Basic").expect("its IR loads");
    let mut st = slean_term::Local::new(tdb.db.terms());
    let items = port_items(
        &tdb,
        &env,
        &mut st,
        "Lean.Compiler.LCNF.Basic",
        &ir.decls,
        &[Port {
            lean: "Lean.Compiler.LCNF.instInhabitedPurity".into(),
            rust: "lcnf::basic::inst_inhabited_purity".into(),
            unchecked: false,
            value_only: false,
            via: None,
            ir: false,
            pending: false,
        }],
    )
    .expect("the entry generates");
    assert!(
        items.code.contains(
            "global l_Lean_Compiler_LCNF_instInhabitedPurity: u8 = crate::lcnf::basic::inst_inhabited_purity;"
        ),
        "{}",
        items.code
    );
}

/// spec 016: an `@[export]` declaration's boxed entry is its `._boxed` declaration's mangled
/// C name (`Lean.mkBoolDataValueEx`, exported as `lean_mk_bool_data_value`, boxes as
/// `l_Lean_mkBoolDataValueEx___boxed`), the symbol compiled callers use.
#[test]
fn export_names_box_under_the_mangled_name() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0]).expect("the toolchain's .olean files load");
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean"].map(slean_ir::name::Name::from_dotted),
        &search,
    )
    .expect("the environment opens");
    let ir = crate::abi::calls::module_ir(&search, "Lean.Data.KVMap").expect("its IR loads");
    let mut st = slean_term::Local::new(tdb.db.terms());
    let items = port_items(
        &tdb,
        &env,
        &mut st,
        "Lean.Data.KVMap",
        &ir.decls,
        &[Port {
            lean: "Lean.mkBoolDataValueEx".into(),
            rust: "kv::mk_bool_data_value".into(),
            unchecked: false,
            value_only: false,
            via: None,
            ir: false,
            pending: false,
        }],
    )
    .expect("the entry generates");
    assert!(
        items.code.contains("fn lean_mk_bool_data_value(")
            && items
                .code
                .contains("boxed l_Lean_mkBoolDataValueEx___boxed;"),
        "{}",
        items.code
    );
}

/// spec 016 FR15 (`abi-verify --keep-going`): a port refused before any of its items is written (here a
/// lambda whose `(via …)` monad has more handle slots than its IR arguments) is recorded and
/// skipped, and the module's other ports still get their entries; without `--keep-going` the
/// refusal is the check's error. Before, the refusal ended the crate's whole check, hiding every
/// other attribute result (multi-version bug log row 117).
#[test]
fn a_refused_port_is_deferred_under_keep_going() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the branch's Lean toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let mut tdb = TypeDb::load(&search[0]).expect("the toolchain's .olean files load");
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean"].map(slean_ir::name::Name::from_dotted),
        &search,
    )
    .expect("the environment opens");
    let ir = crate::abi::calls::module_ir(&search, "Lean.Environment").expect("its IR loads");
    // a lambda with one (void) parameter: no room for `CommandElabM`'s handle slots
    let lam = ir
        .decls
        .iter()
        .map(|d| d.name().to_string())
        .find(|n| {
            n.starts_with("Lean.instInhabitedEnvExtension.default.") && n.ends_with("._lam_0")
        })
        .expect("instInhabitedEnvExtension.default's lambda");
    let port = |lean: &str, rust: &str, via: Option<&str>| Port {
        lean: lean.into(),
        rust: rust.into(),
        unchecked: false,
        value_only: false,
        via: via.map(Into::into),
        ir: false,
        pending: false,
    };
    let ports = [
        port(
            &lam,
            "env::default_lam",
            Some("Lean.Elab.Command.CommandElabM"),
        ),
        port(
            "Lean.updateEnvAttributes",
            "env::update_env_attributes",
            None,
        ),
    ];
    let mut st = slean_term::Local::new(tdb.db.terms());
    // without `--keep-going`: the check's error, naming the lambda
    let Err(err) = port_items(&tdb, &env, &mut st, "Lean.Environment", &ir.decls, &ports) else {
        panic!("a lambda with fewer arguments than its monad's slots is refused");
    };
    assert!(err.contains(&lam) && err.contains("slots"), "{err}");
    // with it: recorded, and the other port's entry written
    crate::lean_export::defer_failures();
    let items = port_items(&tdb, &env, &mut st, "Lean.Environment", &ir.decls, &ports)
        .expect("the refused port is deferred");
    let deferred = crate::lean_export::take_deferred();
    assert_eq!(deferred.len(), 1, "{deferred:?}");
    assert!(deferred[0].contains(&lam), "{deferred:?}");
    assert!(
        items.natives.contains("lean_update_env_attributes"),
        "{}",
        items.natives
    );
    assert!(!items.code.contains(&lam), "{}", items.code);
}

/// spec 016 FR16: an `import!` item whose symbol is Lean's mangling of no declaration (here a
/// `_redArg` form, as a version step leaves behind) is refused, naming its file and symbol; one of
/// a declaration is checked, and a runtime C function's (`lean_…`) is not a Lean declaration's.
/// Before, the stale symbol was skipped and only the link of a test binary failed (multi-version
/// bug log row 107).
#[test]
fn an_import_of_no_declaration_is_refused() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the branch's Lean toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean"].map(slean_ir::name::Name::from_dotted),
        &search,
    )
    .expect("the environment opens");
    let root = std::env::temp_dir().join(format!("slean-stale-import-{}", std::process::id()));
    let src = root.join("ports").join("stale").join("src");
    std::fs::create_dir_all(&src).expect("a temporary crate");
    std::fs::write(
        src.join("lib.rs"),
        r#"lean_obj::import! {
    fn stale() -> lean_obj::Obj = "l_Lean_Name_mkStr1___redArg";
    fn real(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    fn runtime(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_string";
}
"#,
    )
    .expect("its source");
    let checked = crate::lean_export::check_imports(&root, &env, &search);
    let _ = std::fs::remove_dir_all(&root);
    let (n, errors) = checked.expect("the imports are read");
    assert_eq!(
        n, 1,
        "only `l_Lean_Name_mkStr1` is a declaration's: {errors:?}"
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("lib.rs:2: import of l_Lean_Name_mkStr1___redArg")
            && errors[0].contains("no Lean module declares it"),
        "{errors:?}"
    );
}
