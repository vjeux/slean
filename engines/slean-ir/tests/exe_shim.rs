//! spec 035 FR10: the shim of a program: what it holds of Lean's own library, and its name; and what else object code says.
#![cfg(target_os = "linux")]

use std::collections::HashSet;

use slean_ir::jit::shim;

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

/// spec 035 FR10: a program's shim that another link of the program makes again stays the file that it is, and nothing else is left
/// beside the program: Windows lets nobody replace the library of a program that runs.
#[test]
fn a_shim_that_is_made_again_stays() {
    let tc = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-shim-stays-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let undefined = ["l_List_reverse___redArg".to_string()];
    let has = |s: &str| !s.starts_with("l_");
    let make = || {
        let lib = [tc.join("lib/lean")];
        let shim = shim::build_exe_shim(&undefined, "a program", &lib, &dir, &has, &[]);
        shim.unwrap().expect("a shim")
    };
    let shim = make();
    let is = || slean_base::file::FileId::at(&shim, true).unwrap();
    let first = is();
    assert_eq!(make(), shim);
    assert!(is() == first);
    let there = std::fs::read_dir(&dir).unwrap();
    let there: Vec<_> = there.map(|e| e.unwrap().path()).collect();
    assert_eq!(there, [shim]);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 035 FR10: a shim compiling a function with a scalar parameter compiles its boxed wrapper
/// too, so a call through the boxed ABI (the interpreter's, a closure's) stays native.
#[test]
fn a_shim_compiles_the_boxed_wrapper_of_what_it_compiles() {
    use slean_ir::fileenv::FileEnv;
    let tc = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    let tc = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
        aot::compile_modules(Arc::new(env), &[Arc::new(info)], &dir.join("o"), false).unwrap();
    let (_, imported) = object_symbols(&objs[0]);
    assert!(imported.contains("lean_apply_1"), "{imported:?}");
    assert!(!imported.contains("lean_apply_n"), "{imported:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 035 FR10: a shim holds functions of the toolchain's modules alone, and there's none where the program lacks none of those. What else its objects lack is a user's module's, which a
/// library of the link has, or the linker names, as with stock Lean.
#[test]
fn a_shim_takes_only_the_toolchains_modules() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-shim-user-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let search = [sysroot.join("lib").join("lean")];
    let lacks = |of: &[&str]| -> Vec<String> { of.iter().map(|s| s.to_string()).collect() };
    let users = lacks(&["initialize_A", "l_limit"]);
    let has = |s: &str| s != "l_List_reverse___redArg" && !users.iter().any(|u| u == s);
    let name = slean_ir::Name::from_dotted("T");
    let compile =
        |undefined: &[String]| shim::compile_objects(undefined, "t", &search, &has, &name, &dir);
    assert_eq!(compile(&users), Ok(Vec::new()));
    let beside = |undefined: &[String]| {
        shim::build_exe_shim(undefined, "a program", &search, &dir, &has, &[])
    };
    assert_eq!(beside(&users), Ok(None));
    // (where nothing is Lean's, it says each name, the initializers', too)
    let nowhere = [dir.join("none")];
    let why = shim::compile_objects(&users, "t", &nowhere, &has, &name, &dir).unwrap_err();
    assert!(users.iter().all(|u| why.contains(u)), "{why}");
    let objs = compile(&[users.clone(), lacks(&["l_List_reverse___redArg"])].concat());
    let defined: HashSet<String> = objs
        .unwrap()
        .iter()
        .flat_map(|o| object_symbols(o).0)
        .collect();
    assert!(defined.contains("l_List_reverse___redArg"));
    assert!(!users.iter().any(|u| defined.contains(u)));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 035 FR10: a shim's name says which IR it was compiled from: the same symbols of a module
/// whose IR changed are another shim, and the same IR elsewhere is the same one.
#[test]
fn a_shims_name_changes_with_the_ir_it_is_compiled_from() {
    let lib = slean_test_env::stock_toolchain()
        .expect("stock Lean's toolchain")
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

/// spec 035 FR10: a constant of a program's shim has its value before anything of the program runs, whichever constants of other modules of
/// Lean's it's made of: nothing initializes a shim. Each link makes the same bytes.
#[test]
fn a_shims_constants_are_data() {
    use cranelift_object::object::read::{Object, ObjectSection, ObjectSymbol};
    use cranelift_object::object::{RelocationTarget, SectionKind};
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let toolchain = slean_base::toolchain::Toolchain::at(&sysroot);
    slean_ir::abi::load_toolchain(&toolchain).expect("load libleanshared");
    let search = [sysroot.join("lib/lean")];
    let dir = std::env::temp_dir().join(format!("slean-shim-data-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let make = |at: &str, lacks: &str| {
        // (no library has a closed term under its name)
        let has = |s: &str| s != lacks && !s.contains("___closed__");
        let undefined = [lacks.to_string()];
        let shim = shim::within_a_program(&undefined, "a program", &search, &has, &dir.join(at));
        let [object] = &shim?[..] else {
            panic!("one object")
        };
        Ok::<_, String>(std::fs::read(object).unwrap())
    };
    // the first has other constants of its own module in it, the second one of another module
    for constant in [
        "l_Lean_Grind_instCommRingUInt8",
        "l_Lean_Elab_Tactic_Do_Internal_VCGen_builtinLatticeOps",
    ] {
        let Ok(bytes) = make("one", constant) else {
            panic!("{constant}: {:?}", make("one", constant))
        };
        let file = cranelift_object::object::File::parse(&*bytes).unwrap();
        let symbol = file.symbols().find(|s| s.name() == Ok(constant));
        let symbol = symbol.unwrap_or_else(|| panic!("{constant} isn't there"));
        let section = file.section_by_index(symbol.section_index().unwrap());
        let section = section.unwrap();
        assert_eq!(section.kind(), SectionKind::Data, "{constant}");
        let points = |r: &(u64, cranelift_object::object::Relocation)| {
            r.0 == symbol.address() && !matches!(r.1.target(), RelocationTarget::Absolute)
        };
        assert_eq!(
            section.relocations().filter(points).count(),
            1,
            "{constant}"
        );
        assert!(file.section_by_name(".preinit_array").is_none());
        assert!(bytes == make("two", constant).unwrap(), "{constant}");
    }
    // (a map: slean's library has it, and nobody would compute one in a shim)
    let why = make("map", "l_Lean_Server_FileWorker_keywordSemanticTokenMap").unwrap_err();
    assert!(why.contains("has to be computed"), "{why}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 035 FR10: what Rust lacks of `Init` and `Std` is in an object for each module: the functions, and the constants. Where Rust has the
/// module's initializers, each constant has its value from the start, and the object initializes nothing. None defines what Rust has.
#[test]
fn the_rest_of_a_module_has_nothing_of_rusts() {
    use cranelift_object::object::read::{Object, ObjectSection, ObjectSymbol};
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let toolchain = slean_base::toolchain::Toolchain::at(&sysroot);
    slean_ir::abi::load_toolchain(&toolchain).expect("load libleanshared");
    let dir = std::env::temp_dir().join(format!("slean-rest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let there = [
        "runtime_initialize_Init_Conv",
        "l_Lean_Parser_Tactic_Conv_conv",
    ];
    let there = there.map(str::to_string).into_iter().collect();
    let search = [sysroot.join("lib/lean")];
    let made = slean_ir::jit::rest::objects(&there, &search, &dir).unwrap();
    let of = |module: &str| {
        let file = dir.join(format!("{module}.o"));
        assert!(made.contains(&file));
        (object_symbols(&file).0, std::fs::read(&file).unwrap())
    };
    let (defined, bytes) = of("Init.Conv");
    assert!(
        !defined
            .iter()
            .any(|s| there.contains(s) || s.contains("initialize_"))
    );
    let file = cranelift_object::object::File::parse(&*bytes).unwrap();
    let conv = "l_Lean_Parser_Tactic_Conv_convSeq";
    let symbol = file.symbols().find(|s| s.name() == Ok(conv)).expect(conv);
    let section = file.section_by_index(symbol.section_index().unwrap());
    assert_eq!(
        section.unwrap().kind(),
        cranelift_object::object::SectionKind::Data
    );
    let (defined, _) = of("Init.Data.Array.Basic");
    let whole = [
        "l_Array_range",
        "initialize_Init_Data_Array_Basic",
        "runtime_initialize_Init_Data_Array_Basic",
        "meta_initialize_Init_Data_Array_Basic",
    ];
    assert!(whole.iter().all(|s| defined.contains(*s)));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 035 FR10: a constant of `Lean`'s or `Lake`'s that Rust lacks is in an object besides, with its value and with what that is made of; nothing that Rust has is in there, no
/// constant of `Init` or `Std` (which is in the object of its module), and no function that nobody needs.
#[test]
fn the_constants_that_rust_lacks_are_in_one_object() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let toolchain = slean_base::toolchain::Toolchain::at(&sysroot);
    slean_ir::abi::load_toolchain(&toolchain).expect("load libleanshared");
    let dir = std::env::temp_dir().join(format!("slean-constants-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let search = [sysroot.join("lib/lean")];
    // (Rust has all but two of them here)
    let lacked = ["l_Lean_NameSet_empty", "l_Lake_BuildType_instToString"];
    let all = slean_ir::jit::leans::exported(&search).unwrap();
    let mut there: slean_ir::code::FxSet<String> = all.into_iter().map(|e| e.symbol).collect();
    assert!(lacked.iter().all(|s| there.remove(*s)));
    there.remove("l_Array_range");
    let made = slean_ir::jit::rest::constants(&there, &search, &dir).unwrap();
    let defined: HashSet<String> = made.iter().flat_map(|o| object_symbols(o).0).collect();
    assert!(lacked.iter().all(|s| defined.contains(*s)), "{defined:?}");
    assert!(
        !defined
            .iter()
            .any(|s| there.contains(s) || s == "l_Array_range")
    );
    // (and where it has all, nothing's made)
    there.extend(lacked.map(str::to_string));
    assert!(
        slean_ir::jit::rest::constants(&there, &search, &dir)
            .unwrap()
            .is_empty()
    );
    let _ = std::fs::remove_dir_all(&dir);
}
