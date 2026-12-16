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
    // spec 016 FR41: the unnamed `StateRefT CollectMVars.State MetaM` is keyed
    // `StateRefT Lean.CollectMVars.State Lean.Meta.MetaM`, a row of import-handles.txt, so its
    // functions take the CollectMVarsM handle (5 slots) instead of a raw state cell.
    let mvars = imports("Lean.Meta.CollectMVars", &mut st);
    assert!(
        mvars.contains("pub fn collect_m_vars(m: &mut lean_types::monad::CollectMVarsM<'_>, e0: lean_types::lean::expr::Expr) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = \"l_Lean_Meta_collectMVars\"(e0, m..5);"),
        "{mvars}"
    );
    // spec 016 FR42: an unnamed `ReaderT ρ m` is keyed with ρ spelled (`ReaderT Lean.FVarIdSet
    // Lean.Compiler.LCNF.CompilerM`), so CompilerM.codeBind.go takes the CodeBindM handle.
    let bind = imports("Lean.Compiler.LCNF.Bind", &mut st);
    assert!(
        bind.contains("pub fn code_bind_go(m: &mut lean_types::monad::CodeBindM<'_>, pu0: u8, f1: lean_obj::Obj, c2: lean_types::lean::compiler::lcnf::basic::Code) -> core::result::Result<lean_types::lean::compiler::lcnf::basic::Code, lean_types::lean::exception::Exception> = \"l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go\"(pu0, f1, c2, m..5);"),
        "{bind}"
    );
    // An abbreviation naming another first (`InlineMdRenderer := InlineMdRendererOf Dynamic`, the
    // function type ending in `MarkdownM`): the chain is followed, so mkInlineMdRenderer takes the
    // MarkdownM handle (tactics' request, Dec 11).
    let md = imports("Lean.DocString.Markdown", &mut st);
    assert!(
        md.contains(
            "pub fn mk_inline_md_renderer<T0: lean_obj::Value>(m: &mut lean_types::monad::MarkdownM<'_>"
        ),
        "{md}"
    );
}

/// spec 016 FR32: a `_redArg` whose full form no longer calls it (the simplifier inlined the
/// call back) keeps the full form's used parameters, in order: `Grind.getRoot._redArg` takes
/// `getRoot`'s expression, goal cell and Meta/Core slots (parameters 0, 1, 7–10).
#[test]
fn red_args_read_the_used_parameters_when_the_call_was_inlined() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Meta.Tactic.Grind.Types")
        .expect("its IR loads");
    let reds = lean_abi_gen::calls::skeleton::red_args(&ir.decls);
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

/// spec 016 FR36: a scalar constant ported in Rust is a `global` of its C type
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
        lean_abi_gen::calls::module_ir(&search, "Lean.Compiler.LCNF.Basic").expect("its IR loads");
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

/// spec 016 FR34: an `@[export]` declaration's boxed entry is its `._boxed` declaration's mangled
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
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Data.KVMap").expect("its IR loads");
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

/// spec 016 FR33: a `MacroM` declaration keeps its raw import (the context and the state as its
/// last arguments) and gets `<name>_m` over a `MacroM` handle, threading the handle's state
/// through it (`Lean.Elab.mkUnusedBaseName`).
#[test]
fn macro_m_imports_thread_the_state() {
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
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Elab.Util").expect("its IR loads");
    let code =
        lean_abi_gen::calls::skeleton::module_imports(&tdb, &env, &mut st, &ir.decls, &inline).code;
    assert!(
        code.contains("pub fn mk_unused_base_name(base_name0: lean_types::init::prelude::Name, a1: &lean_types::init::prelude::Context, a2: lean_types::init::prelude::State) -> lean_types::init::prelude::Result<lean_types::init::prelude::Exception, lean_types::init::prelude::State, lean_types::init::prelude::Name> = \"l_Lean_Elab_mkUnusedBaseName\";"),
        "{code}"
    );
    assert!(
        code.contains("pub fn mk_unused_base_name_m(m: &mut lean_types::monad::MacroM<'_>, base_name0: lean_types::init::prelude::Name) -> core::result::Result<lean_types::init::prelude::Name, lean_types::init::prelude::Exception> = \"l_Lean_Elab_mkUnusedBaseName\"(base_name0, m..2 value);"),
        "{code}"
    );
}

/// spec 016 FR30: a declaration in `StateT σ m` with `m` a monad with a handle takes `m`'s handle
/// and the state as its last own argument, and returns `α × σ` (`GuessLex.measureHeader`, in
/// `StateT (Nat × String) MetaM String`).
#[test]
fn state_t_over_a_handle_gets_the_handle() {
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
    let ir = lean_abi_gen::calls::module_ir(&search, "Lean.Elab.PreDefinition.WF.GuessLex")
        .expect("its IR loads");
    let code =
        lean_abi_gen::calls::skeleton::module_imports(&tdb, &env, &mut st, &ir.decls, &inline).code;
    assert!(
        code.contains("pub fn measure_header(m: &mut lean_types::monad::MetaM<'_>, measure0: lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure, a1: lean_types::Prod<lean_obj::Nat, lean_obj::LString>) -> core::result::Result<lean_types::Prod<lean_obj::LString, lean_types::Prod<lean_obj::Nat, lean_obj::LString>>, lean_types::lean::exception::Exception>"),
        "{code}"
    );
}

/// spec 016 FR46: an instance named like a derived one is the closed-constant generator's when
/// an `instance` command wrote it (`Lean.KVMap.instBEq`, `instance : BEq KVMap where`) or its
/// `deriving` clause sits on a `def` (`Lean.Meta.Tactic.TryThis.instToJsonSuggestionStyle`,
/// `def SuggestionStyle := Json deriving Inhabited, ToJson`; Std.Time's units, their clause at column
/// 0 under the `def`); one a structure's or inductive type's clause made (`Lean.IR.instBEqArg`)
/// stays lean-derive's.
#[test]
fn hand_written_instances_are_told_from_derived_ones_by_their_source() {
    let sysroot =
        std::env::var_os("LEAN_SYSROOT").expect("LEAN_SYSROOT names the Lean v4.36.0 toolchain");
    let search = vec![std::path::Path::new(&sysroot).join("lib").join("lean")];
    let name = slean_ir::name::Name::from_dotted;
    let kv = lean_abi_gen::calls::hand_written(
        &search,
        "Lean.Data.KVMap",
        &[name("Lean.KVMap.instBEq")],
    )
    .expect("Lean.Data.KVMap's ranges and source read");
    assert!(kv.contains(&name("Lean.KVMap.instBEq")), "{kv:?}");
    let try_this = lean_abi_gen::calls::hand_written(
        &search,
        "Lean.Meta.TryThis",
        &[name("Lean.Meta.Tactic.TryThis.instToJsonSuggestionStyle")],
    )
    .expect("Lean.Meta.TryThis's ranges and source read");
    assert_eq!(try_this.len(), 1, "{try_this:?}");
    let ir = lean_abi_gen::calls::hand_written(
        &search,
        "Lean.Compiler.IR.Basic",
        &[name("Lean.IR.instBEqArg")],
    )
    .expect("Lean.Compiler.IR.Basic's ranges and source read");
    assert!(ir.is_empty(), "{ir:?}");
    // A deriving clause on a line of its own under a `def` is delta deriving (this generator's);
    // one under an inductive is lean-derive's.
    let level = lean_abi_gen::calls::hand_written(
        &search,
        "Lean.Level",
        &[
            name("Lean.instInhabitedLMVarIdSet"),
            name("Lean.instInhabitedLevel"),
        ],
    )
    .expect("Lean.Level's ranges and source read");
    assert!(
        level.contains(&name("Lean.instInhabitedLMVarIdSet")),
        "{level:?}"
    );
    assert!(
        !level.contains(&name("Lean.instInhabitedLevel")),
        "{level:?}"
    );
    // At column 0 too (Std.Time's units: `def Offset : Type := UnitVal 86400` then `deriving Repr,
    // Inhabited, …`); a structure's column-0 clause (`PlainTime`) stays lean-derive's.
    let day = lean_abi_gen::calls::hand_written(
        &search,
        "Std.Time.Date.Unit.Day",
        &[
            name("Std.Time.Day.instReprOrdinal"),
            name("Std.Time.Day.instReprOffset"),
            name("Std.Time.Day.instInhabitedOffset"),
        ],
    )
    .expect("Std.Time.Date.Unit.Day's ranges and source read");
    assert_eq!(day.len(), 3, "{day:?}");
    let plain_time = lean_abi_gen::calls::hand_written(
        &search,
        "Std.Time.Time.PlainTime",
        &[name("Std.Time.instReprPlainTime")],
    )
    .expect("Std.Time.Time.PlainTime's ranges and source read");
    assert!(plain_time.is_empty(), "{plain_time:?}");
}
