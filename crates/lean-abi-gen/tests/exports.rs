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
        value_only: false,
        via: None,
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

/// spec 016 FR24: a monad transformer adding no binders over a known monad (`OptionT MetaM`), and
/// an abbreviation of a function type into one (`Tactic := Syntax → TacticM Unit`), get that
/// monad's handle form, with the transformed result.
#[test]
fn transformers_and_abbreviations_get_handles() {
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
    let mut st = slean_term::Local::new(tdb.db.terms());
    let inline = Default::default();
    let imports = |m: &str, st: &mut slean_term::Local| {
        let ir = lean_abi_gen::calls::module_ir(&search, m).expect("its IR loads");
        lean_abi_gen::calls::skeleton::module_imports(&tdb, &env, st, &ir.decls, &inline).code
    };
    let offset = imports("Lean.Meta.Offset", &mut st);
    assert!(
        offset.contains("pub fn eval_nat(m: &mut lean_types::monad::MetaM<'_>, e0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::Option<lean_obj::Nat>, lean_types::lean::exception::Exception> = \"l_Lean_Meta_evalNat\"(e0, m..4);"),
        "{offset}"
    );
    let tactic = imports("Lean.Elab.Tactic.Basic", &mut st);
    assert!(
        tactic.contains("pub fn eval_tactic(m: &mut lean_types::monad::TacticM<'_>, stx0: lean_types::init::prelude::Syntax)"),
        "{tactic}"
    );
    // `AttrM := CoreM`, an abbreviation of a monad's application.
    let ext = imports("Lean.Parser.Extension", &mut st);
    assert!(
        ext.contains("pub fn add_token(m: &mut lean_types::monad::CoreM<'_>, tk0: lean_obj::LString, kind1: u8)"),
        "{ext}"
    );
}

/// spec 016 FR24: an export whose codomain is `StateT σ m α` over a monad with a handle
/// (`Lean.Doc.takeFlag : Name → Bool → StateT (Array (TSyntax `doc_arg)) DocM Bool`) takes the
/// state as its own argument and has `m`'s handle, with the result `α × σ`.
#[test]
fn state_t_exports_take_the_state_as_an_argument() {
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
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Elab.DocString").expect("its IR loads");
    let mut st = slean_term::Local::new(tdb.db.terms());
    let port = |lean: &str, rust: &str| Port {
        lean: lean.into(),
        rust: rust.into(),
        unchecked: false,
        value_only: false,
        via: None,
    };
    let items = port_items(
        &tdb,
        &env,
        &mut st,
        "Lean.Elab.DocString",
        &ir.decls,
        &[port("Lean.Doc.takeFlag", "take_flag")],
    )
    .expect("the entry generates");
    assert!(
        items.code.contains("fn l_Lean_Doc_takeFlag(x0: &lean_types::init::prelude::Name, x1: bool, x2: lean_obj::LArray<lean_types::init::prelude::TSyntax>, x3: slot scalar u8,"),
        "{}",
        items.code
    );
    assert!(
        items.code.contains("-> eio lean_types::Prod<lean_types::Boxed<bool>, lean_obj::LArray<lean_types::init::prelude::TSyntax>> via lean_types::monad::DocM<'_>;"),
        "{}",
        items.code
    );
}
