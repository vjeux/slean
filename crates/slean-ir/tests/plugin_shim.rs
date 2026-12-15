//! spec 015 FR18: a plugin's shim, compiled for a process that lacks functions the plugin imports.
//! ELF shared objects (Lake's `.so` plugins) and their `SONAME`s: Linux only.
#![cfg(target_os = "linux")]

use std::collections::HashSet;

use slean_ir::abi;
use slean_ir::jit::{seal, shim};

/// The tests' seal key (never the user's).
const KEY: seal::Key = [0x5e; 32];

/// The names of the dynamic symbols the ELF shared object `path` defines and those it imports.
fn dynamic_symbols(path: &std::path::Path) -> (HashSet<String>, HashSet<String>) {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    let data = std::fs::read(path).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    let (mut defined, mut imported) = (HashSet::new(), HashSet::new());
    for s in file.dynamic_symbols() {
        let name = s.name().unwrap().to_string();
        if s.is_undefined() {
            imported.insert(name);
        } else {
            defined.insert(name);
        }
    }
    (defined, imported)
}

/// spec 015 FR18: for a process with Lean's runtime but neither Lake nor the specializations
/// Lean's prebuilt Beam plugin imports, the shim defines every function and module initializer
/// the plugin imports and the process lacks (Lake.Util.NativeLib compiled whole, the
/// specializations closed over their callees), imports only what the process has, loads
/// (`RTLD_NOW`), and is built once per symbol set.
#[test]
fn a_shim_defines_what_the_process_lacks_and_imports_what_it_has() {
    // Object code calls these, which build.rs exports from this test binary.
    std::hint::black_box(slean_ir::interp::slean_ir_throw as *const ());
    std::hint::black_box(slean_ir::jit::aot::slean_aot_resolve as *const ());
    let dir = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    abi::load_toolchain(&dir).expect("load libleanshared");
    let plugin = dir.join("lib/lean-beam/libbeam_Beam_LSP.so");
    let lacked: HashSet<String> = shim::undefined_symbols(&plugin)
        .unwrap()
        .into_iter()
        .filter(|s| {
            s.contains("_spec_") || s.starts_with("l_Lake") || s.starts_with("initialize_Lake")
        })
        .collect();
    assert!(lacked.contains("initialize_Lake_Util_NativeLib"));
    let has = |s: &str| !lacked.contains(s) && !abi::lookup_symbol(s).is_null();
    let out = std::env::temp_dir().join(format!("slean-shim-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out);
    let search = [dir.join("lib/lean")];
    let (lib, name) = shim::build(&plugin, &search, &out, &has, &KEY)
        .expect("the shim")
        .expect("a shim is needed");
    let (defined, imported) = dynamic_symbols(&lib);
    for s in &lacked {
        assert!(defined.contains(s), "{s}: not defined by the shim");
    }
    for s in imported
        .iter()
        .filter(|s| s.starts_with("l_") || s.starts_with("initialize_"))
    {
        assert!(has(s), "{s}: imported, but the process lacks it");
    }
    seal::load_with(&KEY, &lib).expect("the sealed shim loads");
    // spec 003 FR14 (gap 6): a loaded shim's functions may implement declarations.
    let some = defined
        .iter()
        .find(|s| s.starts_with("l_"))
        .expect("a function");
    assert!(!abi::lookup_native(some).is_null(), "{some}");
    // Cached: the same symbols give the same library, not rebuilt.
    let modified = std::fs::metadata(&lib).unwrap().modified().unwrap();
    let (again, again_name) = shim::build(&plugin, &search, &out, &has, &KEY)
        .unwrap()
        .unwrap();
    assert_eq!((&again, &again_name), (&lib, &name));
    assert_eq!(
        std::fs::metadata(&again).unwrap().modified().unwrap(),
        modified
    );
    // spec 003 FR14: a cached shim that changed after it was sealed is refused, and rebuilt
    // over (sealed again).
    let mut bytes = std::fs::read(&lib).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    // A new file renamed over it: the loaded library's pages stay as they were.
    let edited = out.join("edited.so");
    std::fs::write(&edited, &bytes).unwrap();
    std::fs::rename(&edited, &lib).unwrap();
    assert!(
        seal::verify_with(&KEY, &lib)
            .unwrap_err()
            .contains("does not match")
    );
    let (rebuilt, _) = shim::build(&plugin, &search, &out, &has, &KEY)
        .unwrap()
        .unwrap();
    assert_eq!(rebuilt, lib);
    seal::verify_with(&KEY, &rebuilt).expect("rebuilt and sealed");
    let _ = std::fs::remove_dir_all(&out);
}

/// spec 015 FR13 with FR18: an ahead-of-time library calling a function of Lean's own libraries
/// that this slean lacks natively (as it lacks those it ported to Rust and dropped from its
/// binary: the library would not load) gets that function's shim, named by the library's note,
/// which the loader loads and initializes first; with every function there, no shim and no note.
/// (Iris's library, Dec 13: `l_Lean_Expr_getMVarDependencies` and
/// `l_Lean_Meta_SynthInstance_tryResolve`, "undefined symbol", no ahead-of-time code at all.)
#[test]
fn an_aot_library_calling_functions_slean_lacks_gets_their_shim() {
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    std::hint::black_box(slean_ir::interp::slean_ir_throw as *const ());
    std::hint::black_box(slean_ir::jit::aot::slean_aot_resolve as *const ());
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    abi::load_toolchain(&tc).expect("load libleanshared");
    let dir = std::env::temp_dir().join(format!("slean-aot-shim-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Use.lean"),
        "def Use.f (n : Nat) : String := toString (List.range n)\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Use.olean", "Use.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let search = [dir.clone(), tc.join("lib/lean")];
    let env = FileEnv::open_modules(&[slean_ir::Name::from_dotted("Use")], &search).unwrap();
    let info = env
        .module_infos()
        .into_iter()
        .find(|m| m.name.to_string() == "Use")
        .expect("Use");
    let (objs, _) =
        aot::compile_modules(Arc::new(env), &[Arc::new(info)], &dir.join("o"), 1).unwrap();
    let lib = dir.join("libuse.slean.so");
    aot::link_shared_sealed(&objs, &lib, &KEY).unwrap();
    let gone = shim::undefined_symbols(&lib)
        .unwrap()
        .into_iter()
        .find(|s| s.starts_with("l_"))
        .expect("a function of Lean's libraries");
    let has = |s: &str| *s != *gone && !abi::lookup_symbol(s).is_null();
    let cache = dir.join("cache");
    let made = shim::note_library_shim(&lib, &search, &cache, &has, &KEY)
        .unwrap()
        .expect("a shim");
    let (defined, _) = dynamic_symbols(&made);
    assert!(defined.contains(&gone), "{gone}: not defined by the shim");
    let note = std::fs::read_to_string(shim::library_note(&lib)).unwrap();
    assert!(note.trim().starts_with("SleanPluginShim_"), "{note}");
    shim::load_library_shim(&lib, &search, &cache, &has, &KEY)
        .expect("the shim loads and initializes");
    seal::load_with(&KEY, &lib).expect("the library loads");
    // spec 003 FR14: a shim changed after it was sealed is never loaded: it is built again (and
    // sealed) first, here for a process that still lacks the function.
    let mut bytes = std::fs::read(&made).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    let edited = cache.join("edited.so");
    std::fs::write(&edited, &bytes).unwrap();
    std::fs::rename(&edited, &made).unwrap();
    assert!(
        seal::verify_with(&KEY, &made).is_err(),
        "the change breaks its seal"
    );
    shim::load_library_shim(&lib, &search, &cache, &has, &KEY).expect("rebuilt, then loaded");
    seal::verify_with(&KEY, &made).expect("rebuilt and sealed");
    // Lost from the cache, for a process that lacks nothing: nothing to build or load.
    std::fs::remove_file(&made).unwrap();
    let all = |s: &str| !abi::lookup_symbol(s).is_null();
    shim::load_library_shim(&lib, &search, &cache, &all, &KEY).expect("nothing to load");
    assert!(!made.exists(), "nothing built");
    assert_eq!(
        shim::note_library_shim(&lib, &search, &cache, &all, &KEY),
        Ok(None)
    );
    assert!(!shim::library_note(&lib).exists(), "the note is removed");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The names of the global symbols the object file `path` defines and those it references.
fn object_symbols(path: &std::path::Path) -> (HashSet<String>, HashSet<String>) {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    let data = std::fs::read(path).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    let (mut defined, mut imported) = (HashSet::new(), HashSet::new());
    for s in file.symbols() {
        let Ok(name) = s.name() else { continue };
        if s.is_undefined() {
            imported.insert(name.to_string());
        } else if s.is_global() {
            defined.insert(name.to_string());
        }
    }
    (defined, imported)
}

/// spec 002 FR30: compiling a ported module whole for the Init/Std archive, a symbol Rust defines is
/// defined as `slean_lean_<symbol>` (the forwarders' target, as the C original's alias), the
/// module's own calls still reach `<symbol>` (Rust's), its initializer is
/// `slean_lean_initialize_<Module>`, and every other function keeps its name; functions get
/// sections of their own; a constant Rust defines is stored under its renamed name.
#[test]
fn forwarder_targets_are_named_slean_lean() {
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-cold-tail-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Ported.lean"),
        "def Ported.f (n : Nat) : Nat := n * 3 + 1\ndef Ported.g (n : Nat) : Nat := Ported.f (n + 2)\ndef Ported.k : Nat := Ported.g 5\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Ported.olean", "Ported.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let search = [dir.clone(), tc.join("lib/lean")];
    let name = slean_ir::Name::from_dotted("Ported");
    let env = FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env
        .module_infos()
        .into_iter()
        .find(|m| m.name == name)
        .expect("Ported");
    let mut opts = aot::CompileOptions {
        function_sections: true,
        ..Default::default()
    };
    opts.renamed.insert(
        name.clone(),
        [
            (
                "l_Ported_f".to_string(),
                "slean_lean_l_Ported_f".to_string(),
            ),
            (
                "l_Ported_k".to_string(),
                "slean_lean_l_Ported_k".to_string(),
            ),
            (
                "initialize_Ported".to_string(),
                "slean_lean_initialize_Ported".to_string(),
            ),
        ]
        .into_iter()
        .collect(),
    );
    let (objs, _) =
        aot::compile_modules_with(Arc::new(env), &[Arc::new(info)], &dir.join("o"), 1, &opts)
            .unwrap();
    let (defined, imported) = object_symbols(&objs[0]);
    assert!(defined.contains("slean_lean_l_Ported_f"), "{defined:?}");
    assert!(!defined.contains("l_Ported_f"), "{defined:?}");
    assert!(defined.contains("l_Ported_g"), "{defined:?}");
    // A constant Rust defines keeps its own storage under the renamed name, which the module's
    // initializer and code use (`objcopy --redefine-syms` on the C original): Rust's variable of
    // the plain name is the glue's, neither defined nor referred to here.
    assert!(defined.contains("slean_lean_l_Ported_k"), "{defined:?}");
    assert!(!defined.contains("l_Ported_k"), "{defined:?}");
    assert!(!imported.contains("l_Ported_k"), "{imported:?}");
    // Its literals and the constants C keeps as static data, which the port's Rust steps (run in place
    // of its initializers) leave to it.
    assert!(
        defined.contains("slean_lean_static_initialize_Ported"),
        "{defined:?}"
    );
    assert!(
        imported.contains("l_Ported_f"),
        "g calls Rust's f: {imported:?}"
    );
    assert!(
        defined.contains("slean_lean_initialize_Ported"),
        "{defined:?}"
    );
    assert!(!defined.contains("initialize_Ported"), "{defined:?}");
    // Each function in a section of its own (`.text.<symbol>`), for the link's --gc-sections.
    let data = std::fs::read(&objs[0]).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    use cranelift_object::object::read::{Object, ObjectSection};
    let text_sections = file
        .sections()
        .filter(|s| s.name().is_ok_and(|n| n.starts_with(".text.")))
        .count();
    assert!(text_sections >= 3, "{text_sections} function sections");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 002 FR30: a function of a module compiled for the IR archive builds the module's literals
/// at its first use of one when the module's initializers have not run (C emits string literals
/// as static data, so `lake` runs Lake's code without initializing every Lake module): its code
/// calls the literals' builder.
#[test]
fn literals_are_built_at_first_use() {
    use cranelift_object::object::read::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-cold-lits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Lits.lean"),
        "def Lits.greet (n : Nat) : String := \"hello \" ++ toString n\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Lits.olean", "Lits.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let search = [dir.clone(), tc.join("lib/lean")];
    let name = slean_ir::Name::from_dotted("Lits");
    let env = FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env
        .module_infos()
        .into_iter()
        .find(|m| m.name == name)
        .expect("Lits");
    let opts = aot::CompileOptions {
        function_sections: true,
        ..Default::default()
    };
    let (objs, _) =
        aot::compile_modules_with(Arc::new(env), &[Arc::new(info)], &dir.join("o"), 1, &opts)
            .unwrap();
    let data = std::fs::read(&objs[0]).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    // The functions (initializers aside) whose code calls the builder: the literal's users,
    // found by the function symbol each relocation falls in.
    let funcs: Vec<(
        Option<cranelift_object::object::SectionIndex>,
        u64,
        u64,
        String,
    )> = file
        .symbols()
        .filter(|y| y.kind() == cranelift_object::object::SymbolKind::Text)
        .filter_map(|y| {
            Some((
                y.section_index(),
                y.address(),
                y.size(),
                y.name().ok()?.to_string(),
            ))
        })
        .collect();
    let mut users = vec![];
    for s in file.sections() {
        for (off, r) in s.relocations() {
            let RelocationTarget::Symbol(i) = r.target() else {
                continue;
            };
            if !file
                .symbol_by_index(i)
                .is_ok_and(|y| y.name() == Ok("_slean_init_literals_initialize_Lits"))
            {
                continue;
            }
            let at = s.address() + off;
            if let Some((_, _, _, f)) = funcs
                .iter()
                .find(|(si, a, n, _)| *si == Some(s.index()) && *a <= at && at < a + n)
                && !f.contains("initialize_")
                && !f.starts_with("_slean_init_literals_")
            {
                users.push(f.clone());
            }
        }
    }
    assert!(!users.is_empty(), "no literal user calls the builder");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR18: a shim compiling a function with a scalar parameter compiles its boxed wrapper
/// too, so a call through the boxed ABI (the interpreter's, a closure's) stays native.
#[test]
fn a_shim_compiles_the_boxed_wrapper_of_what_it_compiles() {
    use slean_ir::fileenv::FileEnv;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-shim-boxed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Bx.lean"),
        "def Bx.f (x : UInt8) : UInt8 := x * 3 + 1\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Bx.olean", "Bx.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let name = slean_ir::Name::from_dotted("Bx");
    let env = FileEnv::open_modules(
        std::slice::from_ref(&name),
        &[dir.clone(), tc.join("lib/lean")],
    )
    .unwrap();
    let wanted: std::collections::BTreeSet<String> = ["l_Bx_f".to_string()].into();
    let decls = shim::shim_decls(&env, &wanted, &Default::default(), &|_| false).unwrap();
    let names: Vec<String> = decls.iter().map(|d| d.to_string()).collect();
    assert!(names.contains(&"Bx.f".to_string()), "{names:?}");
    assert!(names.contains(&"Bx.f._boxed".to_string()), "{names:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR26: compiled code applies a closure to up to 16 arguments through `lean_apply_<n>`,
/// as the C backend does, not `lean_apply_n` over a spilled array.
#[test]
fn closure_calls_use_lean_apply_n_direct() {
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-apply-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Ap.lean"),
        "def Ap.twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Ap.olean", "Ap.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let name = slean_ir::Name::from_dotted("Ap");
    let env = FileEnv::open_modules(
        std::slice::from_ref(&name),
        &[dir.clone(), tc.join("lib/lean")],
    )
    .unwrap();
    let info = env
        .module_infos()
        .into_iter()
        .find(|m| m.name == name)
        .expect("Ap");
    let (objs, _) = aot::compile_modules_with(
        Arc::new(env),
        &[Arc::new(info)],
        &dir.join("o"),
        1,
        &aot::CompileOptions::default(),
    )
    .unwrap();
    let (_, imported) = object_symbols(&objs[0]);
    assert!(imported.contains("lean_apply_1"), "{imported:?}");
    assert!(!imported.contains("lean_apply_n"), "{imported:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR27: a module's function calling another of its functions in tail position compiles
/// to `tail` twins (local `<symbol>$t`) jumping to each other, the C symbols forwarding to them.
#[test]
fn tail_calls_are_jumps_between_twins() {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    use slean_ir::fileenv::FileEnv;
    use slean_ir::jit::aot;
    use std::sync::Arc;
    let tc = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-tail-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Tc.lean"),
        "def Tc.g (n : Nat) : Nat := n * 5 + 2\n@[noinline] def Tc.h (n : Nat) : Nat := Tc.g (n + 3) * 7 + Tc.g n\ndef Tc.f (n : Nat) : Nat := Tc.h (n + 1)\n",
    )
    .unwrap();
    let out = std::process::Command::new(tc.join("bin").join("lean"))
        .args(["-o", "Tc.olean", "Tc.lean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let name = slean_ir::Name::from_dotted("Tc");
    let env = FileEnv::open_modules(
        std::slice::from_ref(&name),
        &[dir.clone(), tc.join("lib/lean")],
    )
    .unwrap();
    let info = env
        .module_infos()
        .into_iter()
        .find(|m| m.name == name)
        .expect("Tc");
    let (objs, _) = aot::compile_modules_with(
        Arc::new(env),
        &[Arc::new(info)],
        &dir.join("o"),
        1,
        &aot::CompileOptions::default(),
    )
    .unwrap();
    let data = std::fs::read(&objs[0]).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    let names: std::collections::HashSet<String> = file
        .symbols()
        .filter_map(|s| s.name().ok().map(String::from))
        .collect();
    assert!(names.contains("l_Tc_f"), "the C symbol stays: {names:?}");
    assert!(names.contains("l_Tc_f$t"), "its tail twin: {names:?}");
    assert!(names.contains("l_Tc_h$t"), "{names:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
