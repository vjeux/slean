//! spec 017 DEC-10: an executable's modules compiled from their IR to native objects by the
//! Cranelift AOT compiler (`slean_ir::exe_object::module_object`), linked into a program that
//! behaves as the one Lean's C backend and cc build: a package of four modules (two of the module
//! system, whose initializers have phases, one importing the other) built by the reference Lake,
//! its executables rebuilt from the objects alone and linked by the toolchain's `leanc`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Runs `cmd`, failing the test with its output unless it succeeds; returns its stdout.
fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The exit code, stdout and stderr of the program `exe` run with `args`.
fn outcome(exe: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let Output {
        status,
        stdout,
        stderr,
    } = Command::new(exe)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    (
        status.code(),
        String::from_utf8_lossy(&stdout).into_owned(),
        String::from_utf8_lossy(&stderr).into_owned(),
    )
}

/// spec 017 DEC-10: `lean_exe`'s objects made from the modules' IR, no C file and no C compiler:
/// the program runs as the reference build's, its command line's arguments passed to `main`, its
/// `UInt32` the exit code, and an uncaught error reported with exit code 1 (Lean's C backend's
/// `main`).
#[test]
fn an_executable_linked_from_ir_objects_runs_as_the_c_built_one() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-object-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Tpkg")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"tpkg\"\ndefaultTargets = [\"tmain\", \"terr\"]\n\n[[lean_lib]]\nname = \"Tpkg\"\nglobs = [\"Tpkg.+\"]\n\n[[lean_exe]]\nname = \"tmain\"\nroot = \"Main\"\n\n[[lean_exe]]\nname = \"terr\"\nroot = \"Err\"\n",
    );
    // A module-system file importing another of the package: its initializer calls the
    // import's, which the linker binds.
    write(
        "Tpkg/Base.lean",
        "module\n\npublic def Tpkg.base : Nat := 1\n",
    );
    write(
        "Tpkg/A.lean",
        "module\n\npublic import Tpkg.Base\n@[noinline] public def Tpkg.f (n : Nat) : Nat := n + Tpkg.base\npublic def Tpkg.c : String := String.join (List.replicate 3 \"ab\")\n",
    );
    write(
        "Tpkg/B.lean",
        "import Tpkg.A\n@[noinline] def Tpkg.g (n : Nat) : String := s!\"{Tpkg.f n} {Tpkg.c}\"\n",
    );
    write(
        "Main.lean",
        "import Tpkg.B\ndef main (args : List String) : IO UInt32 := do\n  IO.println s!\"{Tpkg.g args.length} {args}\"\n  return 7\n",
    );
    write(
        "Err.lean",
        "import Tpkg.B\ndef main : IO Unit := do\n  IO.println (Tpkg.g 0)\n  throw (IO.userError \"boom\")\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib.clone(), sysroot.join("lib").join("lean")];
    // The runtime the compiler asks which externs are C functions.
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let objects = dir.join("o");
    std::fs::create_dir_all(&objects).unwrap();
    let object = |m: &str| -> PathBuf {
        let out = objects.join(format!("{m}.o"));
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &out)
            .unwrap_or_else(|e| panic!("{m}: {e}"));
        out
    };
    let shared = [object("Tpkg.Base"), object("Tpkg.A"), object("Tpkg.B")];
    let link = |root: &str, exe: &str| -> PathBuf {
        let out = dir.join(exe);
        run(Command::new(sysroot.join("bin").join("leanc"))
            .arg("-o")
            .arg(&out)
            .arg(object(root))
            .args(&shared)
            .env("PATH", &path));
        out
    };
    let bin = dir.join(".lake").join("build").join("bin");
    let (tmain, terr) = (link("Main", "tmain"), link("Err", "terr"));
    // The reference build's programs (C files compiled by cc), and the IR objects' programs.
    let want = outcome(&bin.join("tmain"), &["x", "yz"]);
    assert_eq!(want.0, Some(7), "the reference program: {want:?}");
    assert_eq!(want.1, "3 ababab [x, yz]\n");
    assert_eq!(outcome(&tmain, &["x", "yz"]), want);
    assert_eq!(outcome(&tmain, &[]), outcome(&bin.join("tmain"), &[]));
    let want = outcome(&bin.join("terr"), &[]);
    assert_eq!(want.0, Some(1), "the reference program: {want:?}");
    assert_eq!(outcome(&terr, &[]), want);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR3: functions returning a constructor (an `Option`, an `Except` whose error is a
/// constant; recursive, so never inlined) return its tag and fields in registers from internal
/// entries, which their callers in the module call when they only take the result apart; `tick`,
/// whose caller reuses its pair's cell, and `rot`, which reuses its argument's, keep their objects:
/// the program prints what the reference build's (C files compiled by cc) prints, and the object
/// defines the internal entries.
#[test]
fn results_returned_in_registers_run_as_the_c_built_ones() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-mv-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"mvpkg\"\ndefaultTargets = [\"tmv\"]\n\n[[lean_exe]]\nname = \"tmv\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "def next (x : Nat) : Nat → Option Nat\n  \
           | 0 => none\n  \
           | k + 1 => if x % (k + 2) == 0 then some (x / (k + 2)) else next x k\n\
         def check (x : Nat) : Nat → Except String Nat\n  \
           | 0 => .ok (x * 2 + 1)\n  \
           | k + 1 => if x % 1000 == 999 then .error \"bad\" else check (x + 1) k\n\
         @[noinline] def tick (k : Nat) : StateM (Nat × Nat) Nat := do\n  \
           let (a, b) ← get\n  set (b, (a + b + k) % 1000003)\n  return a\n\
         @[noinline] def rot (p : Nat × String × Nat) : String × Nat × Nat := (p.2.1, p.2.2, p.1)\n\
         def run (n : Nat) : Nat × Nat × Nat × String := Id.run do\n  \
           let mut acc := 0\n  let mut errs := 0\n  let mut st : Nat × Nat := (1, 1)\n  \
           for i in [0:n] do\n    \
             match next i 5 with\n    | some y => acc := acc + y % 1000\n    | none => acc := acc + 1\n    \
             match check i 3 with\n    | .ok y => acc := acc + y % 997\n    | .error e => errs := errs + e.length\n    \
             let (r, st') := (tick i).run st\n    st := st'\n    acc := acc + r % 13\n  \
           let (s, b, c) := rot (n, toString errs, acc)\n  \
           return (acc, errs, b + c + st.1 + st.2, s)\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 5000\n  IO.println s!\"{run n}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
    )
    .unwrap();
    #[cfg(target_arch = "x86_64")]
    for f in ["lp_mvpkg_next", "lp_mvpkg_check"] {
        assert!(
            names_symbol(&object, &format!("{f}$mv")),
            "{f}'s internal entry returning in registers"
        );
    }
    let exe = dir.join("tmv");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tmv");
    for args in [&[][..], &["2999"][..], &["0"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 DEC-10: an `@[extern]` whose C function the program links (an `extern_lib`'s) is
/// called from the IR objects as Lean's C backend calls it, the linker binding it: directly, and
/// through the boxed wrapper its module defines (a partial application).
#[test]
fn an_extern_libs_c_function_is_called_from_ir_objects() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-extern-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"ffipkg\"\ndefaultTargets = [\"Ffi\", \"Main\"]\n\n[[lean_lib]]\nname = \"Ffi\"\n\n[[lean_lib]]\nname = \"Main\"\n",
    );
    write(
        "Ffi.lean",
        "@[extern \"slean_test_my_add\"] opaque myAdd : UInt32 → UInt32 → UInt32\ndef Ffi.twice (n : UInt32) : UInt32 := myAdd n n\n",
    );
    write(
        "Main.lean",
        "import Ffi\ndef main : IO Unit := IO.println s!\"{Ffi.twice 21} {myAdd 1 2} {[1, 2, 3].map (myAdd 10)}\"\n",
    );
    write(
        "ffi.c",
        "#include <stdint.h>\nuint32_t slean_test_my_add(uint32_t a, uint32_t b) { return a + b + 1000; }\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    run(Command::new(sysroot.join("bin").join("clang"))
        .args(["-c", "-fPIC", "-o"])
        .arg(dir.join("ffi.o"))
        .arg(dir.join("ffi.c")));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let object = |m: &str| -> PathBuf {
        let out = dir.join(format!("{m}.o"));
        slean_ir::exe_object::module_object(&slean_ir::name::Name::from_dotted(m), &search, &out)
            .unwrap_or_else(|e| panic!("{m}: {e}"));
        out
    };
    let exe = dir.join("tffi");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(object("Main"))
        .arg(object("Ffi"))
        .arg(dir.join("ffi.o"))
        .env("PATH", &path));
    assert_eq!(
        outcome(&exe, &[]),
        (
            Some(0),
            "1042 1003 [1011, 1012, 1013]\n".to_string(),
            String::new()
        )
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 DEC-10: an executable's link as the toolchain's `ld.lld` runs it itself
/// (`exe_link::lld_link`) is the one its clang runs for the same driver arguments (the command
/// `clang -###` prints): the same start files, runtime, search directories and inputs, in order.
#[test]
fn ld_lld_runs_the_link_clang_would_run() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let cc = sysroot.join("bin").join("clang");
    let s = |p: &Path| p.to_string_lossy().into_owned();
    // Inputs the driver finds (it leaves out those it does not).
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-lld-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (main_o, a_o) = (dir.join("Main.o"), dir.join("A.o"));
    std::fs::write(&main_o, b"").unwrap();
    std::fs::write(&a_o, b"").unwrap();
    let args: Vec<String> = [
        "-o",
        "/nonexistent/prog",
        &s(&main_o),
        &s(&a_o),
        "-L",
        &s(&sysroot.join("lib").join("lean")),
        "--sysroot",
        &s(&sysroot),
        "-L",
        &s(&sysroot.join("lib").join("glibc")),
        "-lc",
        "-Wl,--as-needed",
        "-l:ld.so",
        "-Wl,--no-as-needed",
        "-fuse-ld=lld",
        "-lStd",
        "-Wl,--start-group",
        "-lInit",
        "-lleanrt",
        "-Wl,--end-group",
        "-Wl,-rpath,/nonexistent/rpath",
        "-rdynamic",
        "-lm",
        "-pthread",
    ]
    .iter()
    .map(|a| a.to_string())
    .collect();
    let ours = slean_ir::exe_link::lld_link(&cc, &args).expect("a link ld.lld runs");
    let out = Command::new(&cc)
        .arg("-###")
        .args(&args)
        .output()
        .unwrap_or_else(|e| panic!("{}: {e}", cc.display()));
    // The commands, one a line, each argument quoted; the link is the last.
    let text = String::from_utf8_lossy(&out.stderr);
    let line = text
        .lines()
        .last()
        .expect("clang printed its commands")
        .trim();
    let theirs: Vec<String> = line
        .trim_matches('"')
        .split("\" \"")
        .map(str::to_string)
        .collect();
    assert_eq!(ours, theirs);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Whether the object file at `path` names the symbol `name` (defined or not).
fn names_symbol(path: &Path, name: &str) -> bool {
    use object::{Object, ObjectSymbol};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    file.symbols().any(|s| s.name() == Ok(name))
}

/// spec 015 FR2, spec 017 DEC-10: an executable's object charges none of the heartbeats of the
/// reference interpreter's boxing at its calls into native code (its reference is the program
/// compiled from C, which boxes nothing there), where a library's object, which `lean` loads while
/// the reference interprets the package, charges them: of one module calling native code on
/// `UInt64`s, the library's object charges them (spec 015 FR2: each straight-line run's sum in one
/// call of its helper, which calls the runtime's `lean_add_heartbeats`) and the executable's names
/// no heartbeat entry, nor for
/// the allocations its code removes (`Tpkg.twice`'s two pairs, on its stack frame: spec 015 FR25,
/// which a library charges): an executable links no slean-ir entry (a program of the core's
/// archives once failed to link, `undefined reference to slean_ir_add_heartbeats`). And the
/// executable's object calls the runtime directly, the library's through the GOT.
#[test]
fn an_executables_object_charges_no_interpreter_boxing() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-boxing-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Tpkg")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"tpkg\"\ndefaultTargets = [\"Tpkg\"]\n\n[[lean_lib]]\nname = \"Tpkg\"\nglobs = [\"Tpkg.+\"]\n",
    );
    write(
        "Tpkg/H.lean",
        "@[noinline] def Tpkg.h (n : Nat) : UInt64 := n.toUInt64 * 3\n@[noinline] def Tpkg.k (x : UInt64) : Nat := (x + 1).toNat\n\
         @[noinline] def Tpkg.sum (p : Nat × Nat) : Nat := p.1 + p.2\n\
         @[noinline] def Tpkg.twice (n : Nat) : Nat := Tpkg.sum (n, n + 1) + Tpkg.sum (n + 2, n)\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib.clone(), sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Tpkg.H");
    let exe = dir.join("H.exe.o");
    slean_ir::exe_object::module_object(&name, &search, &exe).unwrap();
    let env =
        slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env.module_infos().unwrap().pop().unwrap();
    let library = dir.join("H.lib.o");
    slean_ir::jit::aot::compile_module(
        std::sync::Arc::new(env),
        std::sync::Arc::new(info),
        &library,
    )
    .unwrap();
    assert!(
        names_symbol(&library, "lean_add_heartbeats")
            && !names_symbol(&library, "slean_ir_add_heartbeats"),
        "the library's object charges the interpreter's boxing, naming no slean-ir entry"
    );
    assert!(
        !names_symbol(&exe, "lean_inc_heartbeat") && !names_symbol(&exe, "slean_ir_add_heartbeats"),
        "the executable's object charges no heartbeat"
    );
    // spec 017 DEC-10: the executable's object calls the runtime directly, where the library's
    // loads each function's address from the GOT (x86-64 ELF).
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        let (exe_kinds, lib_kinds) = (
            runtime_call_relocations(&exe),
            runtime_call_relocations(&library),
        );
        assert!(!exe_kinds.is_empty() && !lib_kinds.is_empty());
        assert!(
            exe_kinds.iter().all(|&k| k == object::elf::R_X86_64_PLT32),
            "the executable's runtime calls: {exe_kinds:?}"
        );
        assert!(
            lib_kinds.contains(&object::elf::R_X86_64_GOTPCREL),
            "the library's runtime calls: {lib_kinds:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The ELF relocation types of the object file at `path` against the runtime's functions
/// (`lean_*` symbols it does not define).
fn runtime_call_relocations(path: &Path) -> Vec<object::elf::RelocationType> {
    use object::{Object, ObjectSection, ObjectSymbol};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let mut kinds = Vec::new();
    for section in file.sections() {
        for (_, r) in section.relocations() {
            let object::RelocationTarget::Symbol(i) = r.target() else {
                continue;
            };
            let Ok(sym) = file.symbol_by_index(i) else {
                continue;
            };
            if sym.is_undefined()
                && sym.name().is_ok_and(|n| n.starts_with("lean_"))
                && let object::RelocationFlags::Elf { r_type } = r.flags()
            {
                kinds.push(r_type);
            }
        }
    }
    kinds
}

/// The executable object of the module `Tpkg.T` of a package built in a fresh directory named
/// for `tag` with Lean's toolchain: `left` returns a field of the tree it owns, a complete case on
/// two constructors, the node's constructor known in its alternative.
fn tree_module_object(tag: &str) -> (PathBuf, PathBuf) {
    module_object_of(
        tag,
        "inductive Tpkg.T where\n  | leaf\n  | node (l r : Tpkg.T) (n : Nat)\n\n@[noinline] def Tpkg.left : Tpkg.T → Tpkg.T\n  | .leaf => .leaf\n  | .node l _ _ => l\n",
    )
}

/// The executable object of the module `Tpkg.T`, whose source is `src`, of a package built in a
/// fresh directory named for `tag` with Lean's toolchain.
fn module_object_of(tag: &str, src: &str) -> (PathBuf, PathBuf) {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Tpkg")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"tpkg\"\ndefaultTargets = [\"Tpkg\"]\n\n[[lean_lib]]\nname = \"Tpkg\"\nglobs = [\"Tpkg.+\"]\n",
    );
    write("Tpkg/T.lean", src);
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let exe = dir.join("T.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Tpkg.T"),
        &search,
        &exe,
    )
    .unwrap();
    (dir, exe)
}

/// spec 015 FR46: versioning duplicates at most 400 instructions of a function. A function of
/// twelve nested bounds checks, each on another position as a parser's are, compiles to an object
/// of a few kilobytes: versioning every check doubled the code at each depth, 4096 copies of the
/// innermost body (Std.Http's parser took minutes to compile).
#[test]
fn nested_versions_stay_within_their_budget() {
    let depth = 12;
    let mut body = String::from("a.size");
    for i in (0..depth).rev() {
        body = format!("if p{i} + 1 ≤ a.size then ({body}) + p{i} else {i}");
    }
    let params: String = (0..depth).map(|i| format!(" (p{i} : Nat)")).collect();
    let src = format!("@[noinline] def Tpkg.nest (a : ByteArray){params} : Nat :=\n  {body}\n");
    let (dir, exe) = module_object_of("nest", &src);
    let size = std::fs::metadata(&exe).unwrap().len();
    assert!(size < 64 * 1024, "the object is {size} bytes");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR49: a box of a small number made before a `case` unboxes to what it boxed in the
/// case's alternatives too: `Tpkg.step`'s index `i.toNat`, boxed before its comparison and swapped
/// in its alternative (qsort's `partitionAux`), is never shifted back from its box (`(i << 1 | 1)
/// >> 1`, x86-64's `shl`, `or` and `shr` of one register). Read in the alternative, the variable
/// was another value (the block's parameter until it is sealed), which the box's fact missed.
#[cfg(target_arch = "x86_64")]
#[test]
fn a_box_made_before_a_case_unboxes_in_its_alternatives() {
    use object::{Object, ObjectSection, ObjectSymbol};
    let src = "@[noinline] def Tpkg.step (a : Array UInt32) (i j p : UInt32) : Array UInt32 :=\n  let k := i.toNat\n  if a[k]! < p then a.swapIfInBounds k j.toNat else a\n";
    let (dir, exe) = module_object_of("unbox", src);
    let bytes = std::fs::read(&exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let sym = file
        .symbols()
        .find(|s| s.name().is_ok_and(|n| n.ends_with("Tpkg_step")))
        .expect("Tpkg.step's symbol");
    let section = file.section_by_index(sym.section_index().unwrap()).unwrap();
    let data = section.data().unwrap();
    let code = &data[sym.address() as usize..(sym.address() + sym.size()) as usize];
    // `shl $1, r; or $1, r; shr $1, r` of one 64-bit register `r`.
    let round_trip = code.windows(10).any(|w| {
        let r = w[2] & 7;
        matches!(w[0], 0x48 | 0x49)
            && w[1] == 0xd1
            && w[2] & 0xf8 == 0xe0
            && w[3] == w[0]
            && w[4] == 0x83
            && w[5] == 0xc8 | r
            && w[6] == 1
            && w[7] == w[0]
            && w[8] == 0xd1
            && w[9] == 0xe8 | r
    });
    assert!(!round_trip, "Tpkg.step shifts its index back from its box");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR54: a library's object with an error path (here an `unreachable`, `nomatch` on
/// `Empty`) raises it through its own helper, which names `slean_ir_throw` weakly and falls back on
/// the runtime's `lean_internal_panic`: an executable's shim, built as a library, links with
/// slean's static runtime alone, which has no `slean_ir_throw` (the reference was strong, an
/// undefined symbol there).
#[test]
fn a_librarys_object_raises_through_a_weak_reference() {
    use object::{Object, ObjectSymbol};
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-throw-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Tpkg")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"tpkg\"\ndefaultTargets = [\"Tpkg\"]\n\n[[lean_lib]]\nname = \"Tpkg\"\nglobs = [\"Tpkg.+\"]\n",
    );
    write(
        "Tpkg/U.lean",
        "@[noinline] def Tpkg.absurd (e : Empty) : Nat := nomatch e\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Tpkg.U");
    let env =
        slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env.module_infos().unwrap().pop().unwrap();
    let library = dir.join("U.lib.o");
    slean_ir::jit::aot::compile_module(
        std::sync::Arc::new(env),
        std::sync::Arc::new(info),
        &library,
    )
    .unwrap();
    let bytes = std::fs::read(&library).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let throw: Vec<_> = file
        .symbols()
        .filter(|s| s.name() == Ok("slean_ir_throw"))
        .collect();
    assert!(
        !throw.is_empty(),
        "the object raises its unreachable's error"
    );
    assert!(
        throw.iter().all(|s| s.is_undefined() && s.is_weak()),
        "slean_ir_throw is named weakly"
    );
    assert!(
        names_symbol(&library, "lean_internal_panic"),
        "the object falls back on the runtime's panic"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR40: a case is lowered as Lean's C code has it, trusting the IR's tags: a complete
/// case on two constructors is one branch, with no check of a tag beyond its alternatives (whose
/// failure was a panic, `lean_internal_panic_unreachable` in an executable) and no jump table.
#[test]
fn a_complete_case_has_no_check_of_its_tag() {
    let (dir, exe) = tree_module_object("case");
    assert!(
        !names_symbol(&exe, "lean_internal_panic_unreachable"),
        "a complete case checks no tag"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR42: a `dec` of a variable whose constructor the code knows (here a `case`'s
/// discriminant in its constructor's alternative: `left` returns a field of the tree it owns and
/// frees the node) frees the object in place when it is exclusive, its fields decremented, as
/// `lean.h`'s `lean_dec_ref_known` does: the object names `lean_free_object`, which the generic
/// `lean_dec_ref_cold` path would leave to the runtime.
#[test]
fn a_known_constructors_dec_frees_it_in_place() {
    let (dir, exe) = tree_module_object("known");
    assert!(
        names_symbol(&exe, "lean_free_object"),
        "the known node is freed in place"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The outcomes of the program whose only module is `src`, built by the reference (its C file,
/// compiled by cc) and from its IR by the AOT compiler.
fn reference_and_ir_outcomes(tag: &str, src: &str) -> [(Option<i32>, String, String); 2] {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-program-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lakefile.toml"),
        "name = \"tpkg\"\ndefaultTargets = [\"tmain\"]\n\n[[lean_exe]]\nname = \"tmain\"\nroot = \"Main\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("Main.lean"), src).unwrap();
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let build = dir.join(".lake").join("build");
    let search = vec![
        build.join("lib").join("lean"),
        sysroot.join("lib").join("lean"),
    ];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let (obj, exe) = (dir.join("Main.o"), dir.join("tmain"));
    slean_ir::exe_object::module_object(&slean_ir::name::Name::from_dotted("Main"), &search, &obj)
        .unwrap();
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&obj)
        .env("PATH", &path));
    let outcomes = [
        outcome(&build.join("bin").join("tmain"), &[]),
        outcome(&exe, &[]),
    ];
    let _ = std::fs::remove_dir_all(&dir);
    outcomes
}

/// Ten branches, so that a function holding them is not inlined away.
fn branches(result: &dyn Fn(usize) -> String) -> String {
    (1..=10)
        .map(|b| format!("  if k == {} then {} else\n", 100 * b, result(b)))
        .collect()
}

/// spec 015 FR68: a value still used is never updated in place because the analysis of who owns
/// it stopped early: `a01`, …, `a12` pass their argument on, so what `a01` returns is `p` itself,
/// which `run` still holds when it updates the result. With the analysis cut after 8 rounds,
/// `a01`'s result was still taken as unshared, and the program printed `(999, 999)`.
#[test]
fn a_shared_value_returned_through_a_long_chain_is_not_updated_in_place() {
    let mut src = String::from(
        "inductive P where\n  | empty\n  | mk (a b : Nat)\n\
         @[noinline] def mkP (n : Nat) : P := .mk n (n + 10)\nmutual\n",
    );
    for i in 1..=12 {
        src += &format!("def a{i:02} (k : Nat) (p : P) : P :=\n");
        src += &branches(&|b| format!(".mk (k + {b}) {i}"));
        src += &if i == 12 {
            "  p\n".to_string()
        } else {
            format!("  a{:02} k p\n", i + 1)
        };
    }
    src += "end\n\
            @[noinline] def run (n : Nat) : P × P :=\n\
            \x20 let p := mkP n\n\
            \x20 let q := match a01 0 p with\n\
            \x20   | .empty => P.empty\n\
            \x20   | .mk _ b => P.mk 999 b\n\
            \x20 (p, q)\n\
            def fst : P → Nat | .mk a _ => a | .empty => 0\n\
            def main (args : List String) : IO Unit := do\n\
            \x20 let (p, q) := run (42 + args.length)\n\
            \x20 IO.println s!\"{(fst p, fst q)}\"\n";
    let [want, got] = reference_and_ir_outcomes("chain", &src);
    assert_eq!(want.1, "(42, 999)\n", "the reference program: {want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR69: an array of structures nested in pairs, one more made by each of a chain of
/// functions, has one layout wherever it is named, however deep the nest: the functions that make
/// it and the one that reads it agree. The names of one array were matched for 6 rounds only: from
/// 7 pairs on, the reader took a flat array for a Lean one, and the program printed 0. With 2 to 6
/// pairs, the module was refused: a function holding the array only inside a pair was left calling a
/// copy of itself that was never made.
#[test]
fn an_array_deep_in_pairs_has_one_layout() {
    for depth in [1, 2, 5, 6, 7, 9, 14] {
        let ty = |n: usize| (0..n).fold("Array V".to_string(), |t, _| format!("({t} × Nat)"));
        let mut src = String::from(
            "structure V where\n  x : Float\n  y : Float\n  deriving Inhabited\n\
             @[noinline] def build (n : Nat) : Array V := Id.run do\n\
             \x20 let mut a := Array.mkEmpty n\n\
             \x20 for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩\n\
             \x20 return a\nmutual\n",
        );
        for i in 1..=depth {
            let inner = if i == depth {
                "build (k + 3)".to_string()
            } else {
                format!("w{:02} k", i + 1)
            };
            src += &format!("def w{i:02} (k : Nat) : {} :=\n", ty(depth + 1 - i));
            src += &branches(&|b| format!("({inner}, {b})"));
            src += &format!("  ({inner}, k + {i})\n");
        }
        src += &format!(
            "end\n\
             @[noinline] def read (t : {t}) : Float := t{p}[2]!.x + t{p}[1]!.y\n\
             def main (args : List String) : IO Unit :=\n\
             \x20 IO.println (toString (read (w01 args.length)))\n",
            t = ty(depth),
            p = ".1".repeat(depth),
        );
        let [want, got] = reference_and_ir_outcomes(&format!("nest{depth}"), &src);
        assert_eq!(want.1, "2.500000\n", "the reference program: {want:?}");
        assert_eq!(got, want, "{depth} pairs");
    }
}

/// spec 015 FR69: an array of structures nested in nine pairs, made by nine functions, the
/// outermost first, whose whole nest a closure reads: the closure's code takes a Lean array, so
/// the array is not laid out flat. Its escape was looked for 6 pairs deep only, and the
/// program printed 0.
#[test]
fn an_array_escaping_deep_in_pairs_keeps_leans_layout() {
    let ty = |depth: usize| (0..depth).fold("Array V".to_string(), |t, _| format!("({t} × Nat)"));
    let mut src = String::from(
        "structure V where\n  x : Float\n  y : Float\n  deriving Inhabited\n\
         @[noinline] def build (n : Nat) : Array V := Id.run do\n\
         \x20 let mut a := Array.mkEmpty n\n\
         \x20 for i in [0:n] do a := a.push ⟨i.toFloat, 0.5⟩\n\
         \x20 return a\nmutual\n",
    );
    for i in 1..=9 {
        let inner = if i == 9 {
            "build (k + 3)".to_string()
        } else {
            format!("w{} k", i + 1)
        };
        src += &format!("def w{i} (k : Nat) : {} :=\n", ty(10 - i));
        src += &branches(&|b| format!("({inner}, {b})"));
        src += &format!("  ({inner}, k + {i})\n");
    }
    src += &format!(
        "end\n\
         @[noinline] def read (t : {t}) : Float := t{p}[2]!.x + t{p}[1]!.y\n\
         @[noinline] def size (t : {t}) : Float := t{p}.size.toFloat\n\
         @[noinline] def pick (n : Nat) : {t} → Float := if n == 0 then read else size\n\
         def main (args : List String) : IO Unit :=\n\
         \x20 IO.println (toString (pick args.length (w1 args.length)))\n",
        t = ty(9),
        p = ".1".repeat(9),
    );
    let [want, got] = reference_and_ir_outcomes("nest", &src);
    assert_eq!(want.1, "2.500000\n", "the reference program: {want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR25: an object in a function's stack frame is not passed to the function's next turn:
/// `f` builds a pair each turn and reads the one it was passed. `g` is inlined, so `f` calls itself,
/// and nothing is left to do after the call once the pair's two `Bool`s need no release. As a jump,
/// the next turn built its pair where the parameter pointed, and the program printed 13423502.
#[test]
fn a_stack_object_is_not_passed_to_the_next_turn_of_its_loop() {
    let src = "@[noinline] def val (x : @& (Bool × Bool)) : UInt64 :=\n\
               \x20 (if x.1 then 100 else 200) + (if x.2 then 1 else 2)\n\
               mutual\n\
               @[noinline] partial def f (n : UInt64) (k : Bool) (x : @& (Bool × Bool)) (acc : UInt64) : UInt64 :=\n\
               \x20 if n == 0 then acc\n\
               \x20 else\n\
               \x20   let y := (n % 3 == 0, k)\n\
               \x20   g n (!k) y (acc * 7 + val y * 5 + val x)\n\
               partial def g (n : UInt64) (k : Bool) (x : @& (Bool × Bool)) (acc : UInt64) : UInt64 := f (n - 1) k x acc\n\
               end\n\
               def main (args : List String) : IO Unit := do\n\
               \x20 IO.println s!\"{f (6 + args.length.toUInt64) true (args.length == 0, true) 1}\"\n";
    let [want, got] = reference_and_ir_outcomes("turn", src);
    assert_eq!(want.1, "13428002\n", "the reference program: {want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR25: every way an object can outlive the call of the function that makes it: returned,
/// stored in another object, captured by a closure, handed to a join point that returns it, and kept
/// by the function it is lent to. `use` reads each after calls that overwrite the stack below. (Each
/// function calls itself, which keeps it from being inlined into `use`.)
#[test]
fn an_object_that_outlives_its_call_is_not_on_the_stack() {
    let src = "abbrev P := Nat × Nat\n\
               @[noinline] def lend (d : Nat) (x : @& P) : Nat := match d with\n\
               \x20 | d + 1 => lend d x\n\
               \x20 | 0 => x.1 * 10 + x.2\n\
               abbrev val (x : P) : Nat := lend 1 x\n\
               @[noinline] def busy (n a b c d e f g h : Nat) : Nat := match n with\n\
               \x20 | 0 => a + b * c + d * e + f * g + h\n\
               \x20 | n + 1 => busy n b (c + n) d (e + a) f (g + b) h (a + n) + n\n\
               @[noinline] def ret (d n : Nat) : P := match d with\n\
               \x20 | d + 1 => ret d (n + 1)\n\
               \x20 | 0 => let y := (n, n + 1); if val y > 5 then y else (0, 0)\n\
               @[noinline] def stored (d n : Nat) : P × Nat := match d with\n\
               \x20 | d + 1 => stored d (n + 1)\n\
               \x20 | 0 => let y := (n, n + 1); (y, val y)\n\
               @[noinline] def closure (d n : Nat) : List (Nat → Nat) := match d with\n\
               \x20 | d + 1 => closure d (n + 1)\n\
               \x20 | 0 => let y := (n, n + 1); let v := val y; [fun k => k + v + lend k y]\n\
               @[noinline] def join (d n : Nat) (o : P) : P := match d with\n\
               \x20 | d + 1 => join d (n + 1) o\n\
               \x20 | 0 =>\n\
               \x20   let y := (n, n + 1)\n\
               \x20   let z := if val y % 2 == 0 then o else if val y % 5 == 0 then y else if n > 90 then (n, 2) else y\n\
               \x20   if lend (busy n 1 2 3 4 5 6 7 8 % 3) z > 7 then z else (val z + busy n 2 3 4 5 6 7 8 9, 1)\n\
               @[noinline] def keep (d : Nat) (x : @& P) : List P := match d with\n\
               \x20 | d + 1 => keep d x\n\
               \x20 | 0 => [x, x]\n\
               @[noinline] def lent (d n : Nat) : List P := match d with\n\
               \x20 | d + 1 => lent d (n + 1)\n\
               \x20 | 0 => let y := (n, n + 1); if val y > 5 then keep n y else []\n\
               def use (n : Nat) : List Nat :=\n\
               \x20 let a := ret 2 n; let b := stored 2 n; let c := closure 2 n; let d := join 2 n (n + 3, 4); let e := lent 2 n\n\
               \x20 let k := busy 5 n 2 3 4 5 6 7 8\n\
               \x20 [k, val a, val b.1, b.2, c.foldl (fun s f => s + f 1) 0, val d, e.foldl (fun s x => s + val x) 0]\n\
               def main (args : List String) : IO Unit := do\n\
               \x20 for i in [1:6] do IO.println s!\"{use (i + args.length)}\"\n";
    let [want, got] = reference_and_ir_outcomes("outlives", src);
    assert_eq!(want.0, Some(0), "the reference program: {want:?}");
    assert_eq!(got, want);
}

/// [`outcome`], `None` when the program is still running after `limit` (it is killed).
fn outcome_within(
    exe: &Path,
    args: &[&str],
    limit: std::time::Duration,
) -> Option<(Option<i32>, String, String)> {
    let mut child = Command::new(exe)
        .args(args)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > limit {
            child.kill().unwrap();
            child.wait().unwrap();
            return None;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let out = child.wait_with_output().unwrap();
    Some((
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

/// spec 015 FR1: a call a loop makes only on a path it does not take never runs: a power and a shift
/// whose exponents abort the program, a closed term computing one when it is first read, and a safe
/// function of 2^62 steps. The program prints what the C-built one prints, with no iteration and
/// with some. (A pass that moved a loop's calls of invariant arguments to its entry ran them all.)
#[test]
fn calls_a_loop_does_not_reach_never_run() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-reach-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"reachpkg\"\ndefaultTargets = [\"treach\"]\n\n[[lean_exe]]\nname = \"treach\"\nroot = \"Main\"\n",
    );
    // Large enough that no call of it is inlined into the loop.
    let test = |name: &str, last: &str| {
        let cases: String = (1..14)
            .map(|k| format!("  if b == {k} then b * {k} == {} else\n", k * 3))
            .collect();
        format!("@[noinline] def {name} (b : UInt64) : Bool :=\n{cases}  {last}\n")
    };
    let looped = |name: &str, f: &str| {
        format!(
            "@[noinline] def {name} (b : UInt64) (acc n : Nat) : Nat :=\n  match n with\n  \
             | 0 => acc\n  \
             | n+1 => if acc == 12345 then (if {f} b then 7 else {name} b (acc+1) n)\n    \
               else {name} b (acc+1) n\n"
        )
    };
    let src = [
        test("pow", "2 ^ b.toNat % 3 == 0"),
        test("shl", "(1 <<< b.toNat) % 3 == 0"),
        test("closed", "(b.toNat + 2 ^ 8589934592 % 7) % 3 == 0"),
        looped("loopPow", "pow"),
        looped("loopShl", "shl"),
        looped("loopClosed", "closed"),
        "def slow (n h : UInt64) : UInt64 := if h0 : n = 0 then h else slow (n - 1) (h * 31 + n)\n\
         termination_by n.toNat\n\
         decreasing_by\n  \
           have : n.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)\n  \
           have : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le n 1 (by\n    \
             rw [UInt64.le_iff_toNat_le]; show 1 ≤ n.toNat; omega)\n  \
           omega\n\
         @[noinline] def guarded (k : Nat) (n acc : UInt64) : UInt64 :=\n  \
           match k with\n  \
           | 0 => acc\n  \
           | k + 1 => if n > 1000 then guarded k n (acc + 1) else guarded k n (acc + slow n 1)\n\
         def main (args : List String) : IO Unit := do\n  \
           let e := ((args[1]? >>= String.toNat?).getD 0).toUInt64\n  \
           match args.head? with\n  \
           | some \"pow\" => IO.println s!\"{loopPow e 0 0} {loopPow e 0 5}\"\n  \
           | some \"shl\" => IO.println s!\"{loopShl e 0 0} {loopShl e 0 5}\"\n  \
           | some \"closed\" => IO.println s!\"{loopClosed e 0 0} {loopClosed e 0 5}\"\n  \
           | _ => IO.println s!\"{guarded 10 100 0} {guarded 10 e 0} {guarded 0 e 5}\"\n"
            .to_owned(),
    ]
    .concat();
    write("Main.lean", &src);
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
    )
    .unwrap();
    let exe = dir.join("treach");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("treach");
    let limit = std::time::Duration::from_secs(20);
    let mut wrong = Vec::new();
    for (f, arg, out) in [
        ("pow", "8589934592", "0 5\n"),
        ("shl", "8589934592", "0 5\n"),
        ("closed", "8589934592", "0 5\n"),
        (
            "guarded",
            "4611686018427387904",
            "3355074816082490134 10 5\n",
        ),
    ] {
        let want = Some((Some(0), out.to_owned(), String::new()));
        assert_eq!(
            outcome_within(&reference, &[f, arg], limit),
            want,
            "the reference: {f}"
        );
        let got = outcome_within(&exe, &[f, arg], limit);
        if got != want {
            wrong.push((f, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR1: a loop keeps its state whatever its type is: a structure of three fields of which
/// the loop reads two (while it builds pairs) comes back whole, and a state that is a machine word
/// or a pair for one value of a flag, and a number or a string for the other, is read as what it
/// is. The program prints what the C-built one prints. (A pass that kept a loop's state in
/// registers took its shape from the reads on any path of the loop: the third field was lost, and
/// a number was read as an object.)
#[test]
fn a_loops_state_is_read_as_what_it_is() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-state-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"statepkg\"\ndefaultTargets = [\"tstate\"]\n\n[[lean_exe]]\nname = \"tstate\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        r#"structure P3 where
  a : Nat
  b : Nat
  c : Nat

@[noinline] def whole (p : P3) (n : Nat) (acc : List (Nat × Nat)) : P3 × List (Nat × Nat) :=
  match n with
  | 0 => (p, acc)
  | n+1 => whole p n ((p.a + n, p.b) :: acc)

def many (k : Nat) : List (P3 × List (Nat × Nat)) :=
  (List.range k).map fun i => whole ⟨i, i + 1, 42⟩ 2 []

def Word : Bool → Type
  | true => UInt64
  | false => Nat

@[noinline] def word (f : Bool) (x : Word f) (n : Nat) : Nat :=
  match f, x with
  | true, (x : UInt64) => match n with
    | 0 => x.toNat
    | n+1 => word true (show UInt64 from x * 3 + 1) n
  | false, (x : Nat) => x + n

def Text : Bool → Type
  | true => UInt64
  | false => String

@[noinline] def text (f : Bool) (x : Text f) (n : Nat) : String :=
  match f, x with
  | true, (x : UInt64) => match n with
    | 0 => toString x
    | n+1 => text true (show UInt64 from x * 3 + 1) n
  | false, (x : String) => x ++ "!"

def Two : Bool → Type
  | true => Nat × Nat
  | false => Nat

@[noinline] def two (f : Bool) (x : Two f) (n : Nat) : Nat :=
  match f, x with
  | true, ((a, b) : Nat × Nat) => match n with
    | 0 => a * 1000 + b
    | n+1 => two true (show Nat × Nat from (a + 1, b + 2)) n
  | false, (x : Nat) => x + n

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  match args.head? with
  | some "lost" => out.putStrLn s!"{(many 6).all fun (p, _) => p.c == 42}"
  | some "print" => out.putStrLn s!"{(many 3).map fun (p, l) => (p.a, p.b, p.c, l)}"
  | some "word" =>
    out.putStrLn s!"{word true (show UInt64 from 5) 3} {word false (show Nat from 5) 3} {word false (show Nat from 2 ^ 100) 3}"
  | some "text" => out.putStrLn s!"{text true (show UInt64 from 5) 3} {text false (show String from "hello") 3}"
  | _ => out.putStrLn s!"{two true (show Nat × Nat from (7, 7)) 3} {two false (show Nat from 7) 3}"
"#,
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
    )
    .unwrap();
    let exe = dir.join("tstate");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tstate");
    let limit = std::time::Duration::from_secs(20);
    let mut wrong = Vec::new();
    for (f, out) in [
        ("lost", "true\n"),
        (
            "print",
            "[(0, (1, (42, [(0, 1), (1, 1)]))), (1, (2, (42, [(1, 2), (2, 2)]))), (2, (3, (42, [(2, 3), (3, 3)])))]\n",
        ),
        ("word", "148 8 1267650600228229401496703205379\n"),
        ("text", "148 hello!\n"),
        ("two", "10013 10\n"),
    ] {
        let want = Some((Some(0), out.to_owned(), String::new()));
        assert_eq!(
            outcome_within(&reference, &[f], limit),
            want,
            "the reference: {f}"
        );
        let got = outcome_within(&exe, &[f], limit);
        if got != want {
            wrong.push((f, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The outcomes of the program whose modules are `Other` and, importing it, `Main`, as
/// [`reference_and_ir_outcomes`] gives them; both modules are compiled from their IR.
fn two_module_outcomes(
    tag: &str,
    other: &str,
    main: &str,
) -> [Option<(Option<i32>, String, String)>; 2] {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-two-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"twopkg\"\ndefaultTargets = [\"tmain\"]\n\n[[lean_lib]]\nname = \"Other\"\n\n[[lean_exe]]\nname = \"tmain\"\nroot = \"Main\"\n",
    );
    write("Other.lean", other);
    write("Main.lean", main);
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(Command::new(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let build = dir.join(".lake").join("build");
    let search = vec![
        build.join("lib").join("lean"),
        sysroot.join("lib").join("lean"),
    ];
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    let exe = dir.join("tmain");
    let mut link = Command::new(sysroot.join("bin").join("leanc"));
    link.arg("-o").arg(&exe).env("PATH", &path);
    for m in ["Main", "Other"] {
        let object = dir.join(format!("{m}.o"));
        slean_ir::exe_object::module_object(
            &slean_ir::name::Name::from_dotted(m),
            &search,
            &object,
        )
        .unwrap();
        link.arg(&object);
    }
    run(&mut link);
    let limit = std::time::Duration::from_secs(20);
    let outcomes = [
        outcome_within(&build.join("bin").join("tmain"), &[], limit),
        outcome_within(&exe, &[], limit),
    ];
    let _ = std::fs::remove_dir_all(&dir);
    outcomes
}

/// spec 015 FR69: an array of structures that another module made has Lean's layout, whatever
/// default the module reading it names. (A pass that stored a structure's inner structure in place
/// took the array's layout from that default, built here: both programs printed `false`.)
#[test]
fn an_array_of_nested_structures_from_another_module_has_leans_layout() {
    let other = "structure V where\n  x : UInt64\n  y : UInt64\n\
        structure H where\n  v : V\n  n : Nat\n\
        def mkGo : Nat → Array H → Array H\n  | 0, a => a\n  | i+1, a => mkGo i (a.push ⟨⟨7, 8⟩, 10⟩)\n\
        @[noinline] def mkHs (k : Nat) : Array H := mkGo k #[]\n";
    let mut wrong = Vec::new();
    for (tag, read, want) in [
        ("fields", "(a[n]!).v.x == 7 && (a[n]!).v.y == 8", "true\n"),
        ("count", "(a[n]!).v.x == 7 && (a[n]!).n == 10", "true\n"),
    ] {
        let main = format!(
            "import Other\ninstance : Inhabited H := ⟨⟨⟨7, 8⟩, 10⟩⟩\n\
             def all (k n : Nat) (acc : Bool) : Bool :=\n  match n with\n  | 0 => acc\n\
             \x20 | n+1 => let a := mkHs k; all k n (acc && {read})\n\
             def main (args : List String) : IO Unit := do\n\
             \x20 let k := args.length + 3\n\x20 (← IO.getStdout).putStrLn (toString (all k k true))\n"
        );
        let [reference, got] = two_module_outcomes(tag, other, &main);
        let want = Some((Some(0), want.to_owned(), String::new()));
        assert_eq!(reference, want, "the reference: {tag}");
        if got != want {
            wrong.push((tag, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// spec 015 FR69: an array inside a value that another module made, a pair or a structure's first
/// or third field, has Lean's layout when it goes to a function that also takes an array made
/// here. (A pass that stored an array's structures in place took both for its own: the first three
/// programs printed `false`.) An array the other module returns itself, or its closure does, too.
#[test]
fn an_array_inside_another_modules_value_has_leans_layout() {
    let pick = |result: &str| branches(&|_| result.to_owned());
    let other = format!(
        "structure V where\n  x : UInt64\n  y : UInt64\n\
         def mkGo : Nat → Array V → Array V\n  | 0, a => a\n  | i+1, a => mkGo i (a.push ⟨7, 8⟩)\n\
         @[noinline] def mkVs (k : Nat) : Array V := mkGo k #[]\n\
         structure First where\n  vs : Array V\n  n : Nat\n\
         structure Third where\n  a : Nat\n  b : Nat\n  vs : Array V\n\
         @[noinline] def mkPair (k : Nat) : Array V × Nat :=\n{}  (mkVs k, k)\n\
         @[noinline] def mkFirst (k : Nat) : First :=\n{}  ⟨mkVs k, k⟩\n\
         @[noinline] def mkThird (k : Nat) : Third :=\n{}  ⟨k, k, mkVs k⟩\n\
         @[noinline] def mkFun (k : Nat) : Nat → Array V :=\n{}  mkVs\n",
        pick("(mkVs (k + 1), 1)"),
        pick("⟨mkVs (k + 1), 1⟩"),
        pick("⟨1, 2, mkVs (k + 1)⟩"),
        pick("fun n => mkVs (n + k)"),
    );
    let mut wrong = Vec::new();
    for (tag, theirs) in [
        ("pair", "(mkPair k).1"),
        ("first", "(mkFirst k).vs"),
        ("third", "(mkThird k).vs"),
        ("itself", "(mkVs k)"),
        ("closure", "(mkFun k k)"),
    ] {
        let main = format!(
            "import Other\ninstance : Inhabited V := ⟨⟨7, 8⟩⟩\n\
             def own : Nat → Array V → Array V\n  | 0, a => a\n  | i+1, a => own i (a.push ⟨7, 8⟩)\n\
             def all (a : Array V) (n : Nat) (acc : Bool) : Bool :=\n  match n with\n  | 0 => acc\n\
             \x20 | n+1 => all a n (acc && (a[n]!).x == 7 && (a[n]!).y == 8)\n\
             def main (args : List String) : IO Unit := do\n  let k := args.length + 3\n\
             \x20 let mine := all (own k #[]) 3 true\n  let theirs := all {theirs} 3 true\n\
             \x20 (← IO.getStdout).putStrLn s!\"{{mine}} {{theirs}}\"\n"
        );
        let [reference, got] = two_module_outcomes(tag, &other, &main);
        let want = Some((Some(0), "true true\n".to_owned(), String::new()));
        assert_eq!(reference, want, "the reference: {tag}");
        if got != want {
            wrong.push((tag, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// spec 046 FR3: a function whose result's type depends on a flag, a pair for one value and a
/// structure of three fields for the other, does not return in registers, whichever it builds
/// first: both constructors have tag 0. (Only the first of a tag was kept: the structure came back
/// as a pair, its third field read past the object's end; and a caller taking the structure apart
/// failed to compile.) One that returns the pair alone, and never returns for the other value,
/// does, and its caller's code for the structure compiles.
#[test]
fn constructors_of_two_types_are_not_returned_in_registers() {
    let mut wrong = Vec::new();
    for pair_first in [true, false] {
        let (pair, three) = if pair_first {
            ("false", "true")
        } else {
            ("true", "false")
        };
        let src = format!(
            "structure T3 where\n  a : Nat\n  b : Nat\n  c : Nat\n\
             abbrev Ty : Bool → Type\n  | {pair} => Nat × Nat\n  | {three} => T3\n\
             instance (f : Bool) : Inhabited (Ty f) := ⟨match f with\n  | {pair} => ((0, 0) : Nat × Nat)\n  | {three} => (⟨0, 0, 0⟩ : T3)⟩\n\
             @[noinline] def mk (f : Bool) (k : Nat) : Ty f :=\n  match f with\n\
             \x20 | {pair} =>\n{}  ((k, k + 1) : Nat × Nat)\n\
             \x20 | {three} =>\n{}  (⟨k, k + 1, k + 2⟩ : T3)\n\
             @[noinline] partial def one (f : Bool) (k : Nat) : Ty f :=\n  match f with\n\
             \x20 | {pair} =>\n{}  ((k, k + 1) : Nat × Nat)\n\
             \x20 | {three} => one {three} (k + 1)\n\
             @[noinline] def ofPair (k : Nat) : Nat := match (mk {pair} k : Nat × Nat) with | (a, b) => a * 10 + b\n\
             @[noinline] def ofThree (k : Nat) : Nat := match (mk {three} k : T3) with | ⟨a, b, c⟩ => a * 100 + b * 10 + c\n\
             @[noinline] def keep (k : Nat) : List T3 := [mk {three} k, mk {three} (k + 1)]\n\
             @[noinline] def ofOne (f : Bool) (k : Nat) : Nat :=\n  let r := one f k\n  match f, r with\n\
             \x20 | {pair}, ((a, b) : Nat × Nat) => a * 10 + b\n\
             \x20 | {three}, (t : T3) => t.a * 100 + t.b * 10 + t.c\n\
             def main (args : List String) : IO Unit := do\n  let k := args.length + 4\n\
             \x20 (← IO.getStdout).putStrLn s!\"{{ofPair k}} {{ofThree k}} {{(keep k).map (·.c)}} {{ofOne {pair} k}}\"\n",
            branches(&|b| format!("((1, k + {b}) : Nat × Nat)")),
            branches(&|b| format!("(⟨1, k, {b}⟩ : T3)")),
            branches(&|b| format!("((1, k + {b}) : Nat × Nat)")),
        );
        let [reference, got] = reference_and_ir_outcomes(&format!("types{pair_first}"), &src);
        assert_eq!(
            reference.1, "45 456 [6, 7] 45\n",
            "the reference: {reference:?}"
        );
        if got != reference {
            wrong.push((pair_first, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// spec 046 FR3: a function returning any of one type's three constructors, without fields, with
/// two and with five, gives its callers what the C-built program does, in the module and in
/// another one; so does one whose type has a constructor holding a machine word, or that may
/// return its argument, a closure's result or a constant.
#[test]
fn every_constructor_of_a_result_reaches_its_callers() {
    let other = format!(
        "inductive S where\n  | none\n  | two (a b : Nat)\n  | five (a b c d e : Nat)\n\
         inductive W where\n  | none\n  | word (n : Nat) (w : UInt64)\n\
         def S.sum : S → Nat\n  | .none => 0\n  | .two a b => a * 10 + b\n\
         \x20 | .five a b c d e => (((a * 10 + b) * 10 + c) * 10 + d) * 10 + e\n\
         def W.sum : W → Nat\n  | .none => 0\n  | .word n w => n * 10 + w.toNat\n\
         def fixed : S := .five 5 4 3 2 1\n\
         @[noinline] def mk (k : Nat) : S :=\n{}  if k % 3 == 0 then .none else if k % 3 == 1 then .two 1 2 else .five 1 2 3 4 5\n\
         @[noinline] def mkW (k : Nat) : W :=\n{}  if k % 2 == 0 then .none else .word k 7\n\
         @[noinline] def near (k : Nat) : Nat := match mk k with\n  | .none => 1\n  | .two a b => a + b\n  | .five a _ _ _ e => a * e\n",
        branches(&|b| format!(".two {b} k")),
        branches(&|b| format!(".word {b} 1")),
    );
    let main = format!(
        "import Other\n\
         @[noinline] def may (f : Nat → S) (s : S) (k : Nat) : S :=\n{}\
         \x20 if k == 0 then s else if k == 1 then f k else if k == 2 then fixed else .two k k\n\
         @[noinline] def ofMay (f : Nat → S) (s : S) (k : Nat) : Nat := match may f s k with\n\
         \x20 | .none => 1\n  | .two a b => a + b\n  | .five a _ _ _ e => a * 10 + e\n\
         def main (args : List String) : IO Unit := do\n  let k := args.length\n\
         \x20 let ks := [k, k + 1, k + 2]\n\
         \x20 (← IO.getStdout).putStrLn s!\"{{ks.map fun k => (mk k).sum}} {{ks.map near}} {{ks.map fun k => (mkW k).sum}} {{(ks ++ [3]).map (ofMay (fun k => .two k 8) (.five 9 0 0 0 9))}}\"\n",
        branches(&|b| format!(".two {b} k")),
    );
    let want = "[0, 12, 12345] [1, 3, 5] [0, 17, 0] [99, 9, 51, 6]\n";
    let [reference, got] = two_module_outcomes("ctors", &other, &main);
    assert_eq!(
        reference,
        Some((Some(0), want.to_owned(), String::new())),
        "the reference"
    );
    assert_eq!(got, reference);
}

/// spec 046 FR8: a function with more parameters than its caller has variables, put into the caller.
/// (The callee's own variables were given fresh numbers first and its parameters replaced after: the
/// first fresh number was a parameter's too, and `(a + b) * c` was computed as `(a + b) * (a + b)`.)
#[test]
fn a_callee_with_more_parameters_than_its_caller_has_variables_keeps_them_apart() {
    let src = r#"@[noinline] def area (a b c : Nat) : Nat := (a + b) * c
@[noinline] def cube (x : Nat) : Nat := area x x x
@[noinline] def five (a b c d e : Nat) : Nat := (a + b) * c + d - e
@[noinline] def fives (x : Nat) : Nat := five x x x x x
@[noinline] def turned (x y z : Nat) : Nat := area z x y
@[noinline] def cons (a b c : Nat) (l : List Nat) : List Nat := match l with
  | [] => [a + b, c]
  | x :: l => (a * x) :: c :: b :: l
@[noinline] def conses (l : List Nat) : List Nat := cons l.length l.length l.length l
@[noinline] def bits (a b c d : UInt64) : UInt64 := ((a ^^^ b) + c) * d
@[noinline] def bitses (x : UInt64) : UInt64 := bits x 1 x x
def main (args : List String) : IO Unit := do
  let n := args.length + 3
  IO.println s!"{cube n} {fives n} {turned n (n + 1) (n + 2)}"
  IO.println s!"{conses []} {conses [n, n + 1]} {bitses n.toUInt64}"
"#;
    let [want, got] = reference_and_ir_outcomes("fewvars", src);
    assert_eq!(want.1, "18 18 32\n[0, 0] [6, 2, 2, 4] 15\n");
    assert_eq!(got, want);
}

/// spec 015 FR68: a list still in use is not updated in place, whoever says it is not shared. `f`
/// matches a type of ten constructors, whose last two alternatives are one, and hands the list it
/// holds to `upd`, which writes its first cell where it has the only reference; `go` still holds
/// that list. An analysis of which values have one reference knew the fields of eight constructors,
/// took "all eight are ruled out" for "true of every constructor", and `upd` did not ask: the
/// program printed `[100, 1]` for `[0, 1]`.
#[test]
fn a_list_from_a_wide_type_still_in_use_is_not_updated_in_place() {
    let ctors: String = (0..10)
        .map(|c| format!("  | c{c} (a : List Nat) (n : Nat)\n"))
        .collect();
    let alts: String = (0..8)
        .map(|c| format!("  | .c{c} a n => (a, n + {c})\n"))
        .collect();
    let src = format!(
        "inductive T where\n{ctors}\
         @[noinline] def upd (d : Nat) (a : List Nat) (n : Nat) : List Nat := match d with\n\
         \x20 | 0 => match a with\n\
         \x20   | [] => []\n\
         \x20   | x :: xs => (x + n) :: xs\n\
         \x20 | d + 1 => upd d a n\n\
         @[noinline] def f (x : T) : List Nat × Nat := match x with\n{alts}\
         \x20 | .c8 a n => (upd 2 a n, n)\n\
         \x20 | .c9 a n => (upd 2 a n, n)\n\
         @[noinline] def both (d : Nat) (p : List Nat) (r : List Nat × Nat) : String := match d with\n\
         \x20 | 0 => s!\"{{p}} {{r}}\"\n\
         \x20 | d + 1 => both d p r\n\
         @[noinline] def go (k : Nat) : String :=\n\
         \x20 let p := [k, k + 1]\n\
         \x20 let r := f (T.c8 p 100)\n\
         \x20 both 2 p r\n\
         def main (args : List String) : IO Unit := IO.println (go args.length)\n"
    );
    let [want, got] = reference_and_ir_outcomes("wide", &src);
    assert_eq!(
        want.1, "[0, 1] ([100, 1], 100)\n",
        "the reference program: {want:?}"
    );
    assert_eq!(got, want);
}
