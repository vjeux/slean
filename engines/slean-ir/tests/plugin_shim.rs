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

/// spec 015 FR18: what a library calls and the process lacks, when its shim could not be made: the
/// functions of the toolchain's modules, not another library's, nor those the process has.
#[test]
fn the_functions_no_shim_provides_are_the_toolchains() {
    let dir = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let undefined = [
        "initialize_Init",
        "initialize_lm_H",
        "l_Array_ofFn_go___redArg",
        "l_help",
        "l_List_length___redArg",
        "lp_lm_help",
    ]
    .map(String::from);
    let has = |s: &str| s == "l_List_length___redArg" || s == "initialize_Init";
    let missing = shim::of_the_toolchain(&undefined, &[dir.join("lib/lean")], &has);
    assert_eq!(missing, ["l_Array_ofFn_go___redArg"]);
}

/// spec 015 FR13 with FR18: an ahead-of-time library calling a function of Lean's own libraries
/// that this slean lacks natively (as it lacks those it ported to Rust and dropped from its
/// binary: the library would not load) gets that function's shim, named by the library's note,
/// which the loader loads and initializes first; with every function there, no shim and no note;
/// and what the loading process lacks decides, not the note: a library noted without a shim gets
/// one as it loads in a process that lacks a function. (Iris's library, Dec 13:
/// `l_Lean_Expr_getMVarDependencies` and `l_Lean_Meta_SynthInstance_tryResolve`, "undefined
/// symbol", no ahead-of-time code at all.)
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
        .unwrap()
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
    // A library noted without a shim (a process that lacked nothing linked it) loads in a process
    // that lacks a function: what this process lacks decides, and its shim is built then
    // (bsd-further's library, Dec 20: `undefined symbol: l_System_SearchPath_toString`).
    shim::load_library_shim(&lib, &search, &cache, &has, &KEY).expect("built, then loaded");
    let note = std::fs::read_to_string(shim::library_note(&lib)).expect("the note names a shim");
    let built = cache.join(format!("{}{}", note.trim(), std::env::consts::DLL_SUFFIX));
    let (defined, _) = dynamic_symbols(&built);
    assert!(
        defined.contains(&gone),
        "{gone}: defined by the shim built as the library loads"
    );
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
        .unwrap()
        .into_iter()
        .find(|m| m.name == name)
        .expect("Ap");
    let (objs, _) =
        aot::compile_modules(Arc::new(env), &[Arc::new(info)], &dir.join("o"), 1).unwrap();
    let (_, imported) = object_symbols(&objs[0]);
    assert!(imported.contains("lean_apply_1"), "{imported:?}");
    assert!(!imported.contains("lean_apply_n"), "{imported:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR18: a library whose missing functions are a user's module's, on `LEAN_PATH`, gets no
/// shim, as it does not load in Lean's binary (`undefined symbol: initialize_A`). (They were
/// compiled from that module's IR and kept under a name that did not say which: after an edit of
/// the module the old code ran, and `native_decide` proved `False`.) What it also lacks of the
/// toolchain's is compiled, the user's left missing.
#[test]
fn a_shim_takes_only_the_toolchains_modules() {
    let sysroot = abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-shim-user-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |f: &str, s: &str| std::fs::write(dir.join(f), s).unwrap();
    write(
        "A.lean",
        "@[noinline] def limit (n : Nat) : Nat := n + 10\n",
    );
    write(
        "B.lean",
        "import A\n@[noinline] def viaB (n : Nat) : Nat := limit n + 0\n",
    );
    let run = |program: &std::path::Path, args: &[&str]| {
        let out = std::process::Command::new(program)
            .args(args)
            .current_dir(&dir)
            .env("LEAN_PATH", &dir)
            .env("LEAN_SYSROOT", &sysroot)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        (out.status.success(), text.into_owned())
    };
    let bin = |p: &str| sysroot.join("bin").join(p);
    for (program, args) in [
        ("lean", vec!["-o", "A.olean", "-i", "A.ilean", "A.lean"]),
        (
            "lean",
            vec!["-o", "B.olean", "-i", "B.ilean", "-c", "B.c", "B.lean"],
        ),
        (
            "leanc",
            vec!["-shared", "-fPIC", "-DLEAN_EXPORTING", "-o", "B.so", "B.c"],
        ),
    ] {
        let (ok, text) = run(&bin(program), &args);
        assert!(ok, "{program} {args:?}: {text}");
    }
    let slean_ir = std::path::Path::new(env!("CARGO_BIN_EXE_slean-ir"));
    let undefined = shim::undefined_symbols(&dir.join("B.so")).unwrap();
    assert!(undefined.contains(&"initialize_A".to_string()));
    let (ok, text) = run(slean_ir, &["shim", "B.so", "--out", "out"]);
    assert!(
        !ok && text.contains("none of them the toolchain's"),
        "{text}"
    );
    assert!(!dir.join("out").exists(), "nothing is kept");
    // with a function of the toolchain's lacking too, that one alone is compiled
    let search = [sysroot.join("lib").join("lean")];
    abi::load_toolchain(&sysroot).expect("load libleanshared");
    let lacks = [
        "initialize_A",
        "l_limit",
        "initialize_Init",
        "l_List_reverse___redArg",
    ];
    let has = |s: &str| !lacks.contains(&s) && !abi::lookup_symbol(s).is_null();
    let undefined: Vec<String> = lacks.iter().map(|s| s.to_string()).collect();
    let (lib, _) = {
        let name = shim::shim_name(&undefined, &search, &has, "T")
            .unwrap()
            .unwrap();
        let objs = dir.join("objs");
        (
            shim::compile_objects(&undefined, "t", &search, &has, &name, &objs).unwrap(),
            name,
        )
    };
    let defined: HashSet<String> = lib.iter().flat_map(|o| object_symbols(o).0).collect();
    assert!(defined.contains("l_List_reverse___redArg"));
    assert!(!defined.contains("l_limit") && !defined.contains("initialize_A"));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR18: a shim's name says which IR it was compiled from: the same symbols of a module
/// whose IR changed are another shim, and the same IR elsewhere is the same one.
#[test]
fn a_shims_name_changes_with_the_ir_it_is_compiled_from() {
    let lib = abi::toolchain_dir()
        .expect("Lean v4.36.0 toolchain")
        .join("lib/lean");
    let root = std::env::temp_dir().join(format!("slean-shim-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let copy = |to: &str, edited: &str| {
        let dir = root.join(to);
        std::fs::create_dir_all(dir.join("Init")).unwrap();
        for ext in ["ir", "ir.sig", "olean"] {
            let file = std::path::Path::new("Init")
                .join("Prelude")
                .with_extension(ext);
            let mut bytes = std::fs::read(lib.join(&file)).unwrap();
            if ext == edited {
                bytes.extend([0; 8]);
            }
            std::fs::write(dir.join(&file), bytes).unwrap();
        }
        dir
    };
    let name = |dir: std::path::PathBuf| {
        let undefined = ["initialize_Init_Prelude".to_string()];
        shim::shim_name(&undefined, &[dir], &|_| false, "T")
            .unwrap()
            .unwrap()
    };
    let one = name(copy("one", ""));
    assert_eq!(one, name(copy("same", "")));
    assert_ne!(one, name(copy("code", "ir")));
    assert_ne!(one, name(copy("signatures", "ir.sig")));
    let _ = std::fs::remove_dir_all(&root);
}
