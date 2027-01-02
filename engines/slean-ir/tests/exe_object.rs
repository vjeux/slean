//! spec 017 DEC-10: an executable's modules compiled from their IR to native objects by the
//! Cranelift AOT compiler (`slean_ir::exe_object::module_object`), linked into a program that
//! behaves as the one Lean's C backend and cc build: a package of four modules (two of the module
//! system, whose initializers have phases, one importing the other) built by the reference Lake,
//! its executables rebuilt from the objects alone and linked by the toolchain's `leanc`.

use slean_base::toolchain::Toolchain;
use slean_test_env::tools::users_command;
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

/// spec 015 FR81: no object is made from the IR of a module where two modules among its own and those it
/// imports declare one name, which the IR does not tell apart: `A`'s helper for `A.f`, and `B`'s
/// function of that name. Each of the two alone has an object. Red first: `Main`'s object called `B`'s
/// for `A`'s.
#[test]
fn a_module_whose_imports_share_a_name_is_compiled_from_its_c() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-one-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (m, text) in [
        (
            "A",
            "@[noinline] def A.f {α : Type} (x : α) (n : Nat) : Nat := if n = 0 then 1 else (fun (_ : α) => n * 2) x\n",
        ),
        ("B", "def A.f._redArg (n : Nat) : Nat := 700 + n\n"),
        (
            "Main",
            "import A\nimport B\ndef main : IO Unit := IO.println s!\"{A.f \"x\" 3}\"\n",
        ),
    ] {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
    }
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = |m: &str| {
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &dir.join(format!("{m}.o")), None)
    };
    assert!(object("A").is_ok() && object("B").is_ok());
    let refused = object("Main")
        .map(|_| ())
        .expect_err("two modules declare A.f._redArg");
    assert!(refused.starts_with("A.f._redArg"), "{refused}");
    assert!(refused.ends_with("is declared by A and B"), "{refused}");
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 015 FR81: nor from the IR of a module that declares a name twice: a function of its own under the name that Lean's
/// compiler gives to one that it makes. Red first: the object called the module's own for the compiler's.
#[test]
fn a_module_that_declares_a_name_twice_is_compiled_from_its_c() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-twice-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let text = "@[noinline] def f (n : UInt8) : UInt8 := n + 1\n@[noinline] def f._boxed (n : UInt8) : UInt8 := n + 9\n";
    std::fs::write(dir.join("Twice.lean"), text).unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .args(["-o", "Twice.olean", "Twice.lean"])
        .current_dir(&dir));
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Twice");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let made = slean_ir::exe_object::module_object(&name, &search, &dir.join("Twice.o"), None);
    let refused = made.map(|_| ()).expect_err("Twice declares f._boxed twice");
    assert_eq!(refused, "f._boxed is declared by Twice and Twice");
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 015 FR97: nor from the IR of a module with a function in which one number stands for two variables, which only a
/// metaprogram can add. Red first: an object was written, in which `scaled 20 300` was 5120, for 5800.
#[test]
fn a_function_with_one_number_for_two_variables_is_not_compiled() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-numbers-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    // `if x < 10 then x * 256 else x * (y - 10)`, where x_7 is the number 256 in the one alternative and `y - 10` in the other
    let text = r#"import Lean
open Lean IR
noncomputable def scaled (x y : Nat) : Nat := if x < 10 then x * 256 else x * (y - 10)
def call (f : Name) (xs : Array Nat) : IR.Expr := .fap f (xs.map fun i => .var ⟨i⟩)
def code (large : Nat) : Decl :=
  let n := IRType.tobject
  let alt (c : Name) (i : Nat) := Alt.ctor { name := c, cidx := i, size := 0, usize := 0, ssize := 0 }
  let gives (x a b : Nat) : FnBody := .vdecl ⟨x⟩ n (call ``Nat.mul #[a, b]) (.ret (.var ⟨x⟩))
  .fdecl ``scaled #[{ x := ⟨1⟩, borrow := false, ty := n }, { x := ⟨2⟩, borrow := false, ty := n }] n
    (.vdecl ⟨3⟩ .tagged (.lit (.num 10)) <| .vdecl ⟨4⟩ .uint8 (call ``Nat.decLt #[1, 3]) <| .case ``Bool ⟨4⟩ .uint8 #[
      alt ``Bool.false 0 (.vdecl ⟨large⟩ n (call ``Nat.sub #[2, 3]) (gives 8 1 large)),
      alt ``Bool.true 1 (.vdecl ⟨7⟩ .tagged (.lit (.num 256)) (gives 9 1 7))]) { maxJp := 0, maxVar := 9 }
"#;
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let object = |m: &str, large: u32| {
        let text = format!("{text}run_meta modifyEnv (declMapExt.addEntry · (code {large}))\n");
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir));
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &dir.join(format!("{m}.o")), None)
            .map(|_| ())
    };
    assert_eq!(object("Apart", 6), Ok(()));
    let refused = object("Alike", 7);
    assert_eq!(refused, Err("scaled: x_7 is bound twice".to_string()));
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 015 FR82: a constant that the source declares under a closed term's name is the module's as any other: its
/// object has the symbol, and another module's object reads it. Red first: `Reads` had no object, and the one from its C
/// found no symbol to link with. A closed term, which the compiler took out of a function, stays its module's own.
#[test]
fn a_constant_with_the_name_of_a_closed_term_is_read_by_other_modules() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-closed-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let own = "@[noinline] def made (n : Nat) : List Nat := List.range n
@[noinline] def own._closed_7 : List Nat := [5, 2]
@[noinline] def own._closed_8 : List Nat := made 3
@[noinline] def f (xs : List Nat) : List Nat := made 2 ++ xs
";
    let reads = "import Own\ndef reads : List Nat := own._closed_7 ++ own._closed_8 ++ f []\n";
    for (m, text) in [("Own", own), ("Reads", reads)] {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
        let (name, out) = (
            slean_ir::name::Name::from_dotted(m),
            dir.join(format!("{m}.o")),
        );
        slean_ir::exe_object::module_object(&name, &search, &out, None).unwrap();
    }
    let of = |m: &str, symbol: &str| {
        use object::{Object, ObjectSymbol};
        let bytes = std::fs::read(dir.join(format!("{m}.o"))).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let symbol = file.symbols().find(|s| s.name() == Ok(symbol));
        symbol.map(|s| (s.is_definition(), s.is_global()))
    };
    for own in ["l_own___closed__7", "l_own___closed__8"] {
        assert_eq!(
            (of("Own", own), of("Reads", own)),
            (Some((true, true)), Some((false, true)))
        );
    }
    assert_eq!(
        (of("Own", "l_f___closed__0"), of("Reads", "l_f___closed__0")),
        (Some((true, false)), None)
    );
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 015 FR80: a module's object is not written, so that its C file is compiled, where it exports a
/// function under a name that any code calls, or one symbol means a function of Lean's in it and one of its
/// own. One exported under another name has it, the C library's (`getpagesize`) or a function's of Lean's
/// that this module does not call.
#[test]
fn an_object_in_which_a_symbol_is_two_functions_is_not_written() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exported-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let own = "@[noinline, export lean_string_is_valid_pos] def own (s : String) (p : Nat) : Bool := s.length == p
";
    let object = |m: &str, text: &str| {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
        let name = slean_ir::name::Name::from_dotted(m);
        let object = dir.join(format!("{m}.o"));
        slean_ir::exe_object::module_object(&name, &search, &object, None).map(|_| ())
    };
    let refused = |m, text| object(m, text).expect_err(m);
    assert_eq!(
        refused(
            "Inline",
            "@[export lean_nat_lxor] def own (a b : Nat) : Nat := a + b + 100\n"
        ),
        "own is exported as the C function `lean_nat_lxor`"
    );
    assert_eq!(
        refused(
            "Sine",
            "@[export sin] def own (x : Float) : Float := x + 1\n"
        ),
        "own is exported as the C function `sin`"
    );
    let both = format!(
        "{own}@[noinline] def leans (s : String) (p : String.Pos.Raw) : Bool := p.isValid s\n"
    );
    assert_eq!(
        refused("Both", &both),
        "`lean_string_is_valid_pos` is a function of Lean's here and the one a declaration is exported as"
    );
    // (the module's own initializer calls it, with other parameters)
    assert_eq!(
        refused(
            "Starts",
            "@[export initialize_Init] def own (a b : Nat) : Nat := a + b\n"
        ),
        "`initialize_Init` is a function of Lean's here and the one a declaration is exported as"
    );
    assert_eq!(object("Alone", own), Ok(()));
    assert_eq!(
        object(
            "Page",
            "@[export getpagesize] def own (n : UInt32) : UInt32 := n + 2\n"
        ),
        Ok(())
    );
    // A module that exports a function under a name any code calls, and an importing one's.
    let floor = "@[noinline, export floor] def own (x : Float) : Float := x + 1\n";
    assert_eq!(
        refused("Floor", floor),
        "own is exported as the C function `floor`"
    );
    assert_eq!(
        object(
            "Calls",
            "import Floor\ndef calls (x : Float) : Float := own x + x.sqrt\n"
        ),
        Ok(())
    );
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 017 DEC-10: `lean_exe`'s objects made from the modules' IR, no C file and no C compiler:
/// the program runs as the reference build's, its command line's arguments passed to `main`, its
/// `UInt32` the exit code, and an uncaught error reported with exit code 1 (Lean's C backend's
/// `main`).
#[test]
fn an_executable_linked_from_ir_objects_runs_as_the_c_built_one() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib.clone(), sysroot.join("lib").join("lean")];
    // The runtime the compiler asks which externs are C functions.
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let objects = dir.join("o");
    std::fs::create_dir_all(&objects).unwrap();
    let object = |m: &str| -> PathBuf {
        let out = objects.join(format!("{m}.o"));
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &out, None)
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
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
         structure S7 where\n  (a b c d e f g : Nat)\n\
         structure S8 where\n  (a b c d e f g h : Nat)\n\
         def seven (k : Nat) : Nat → S7\n  \
           | 0 => ⟨k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6⟩\n  \
           | n + 1 => seven (k + n) n\n\
         def eight (k : Nat) : Nat → S8\n  \
           | 0 => ⟨k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7⟩\n  \
           | n + 1 => eight (k + n) n\n\
         def run (n : Nat) : Nat × Nat × Nat × String := Id.run do\n  \
           let mut acc := 0\n  let mut errs := 0\n  let mut st : Nat × Nat := (1, 1)\n  \
           for i in [0:n] do\n    \
             match next i 5 with\n    | some y => acc := acc + y % 1000\n    | none => acc := acc + 1\n    \
             match check i 3 with\n    | .ok y => acc := acc + y % 997\n    | .error e => errs := errs + e.length\n    \
             let (r, st') := (tick i).run st\n    st := st'\n    acc := acc + r % 13\n    \
             let ⟨a, _, c, _, _, _, g⟩ := seven i 2\n    acc := acc + (a * c + g) % 11\n    \
             let ⟨a, _, c, _, _, _, _, h⟩ := eight i 2\n    acc := acc + (a * c + h) % 7\n  \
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    // (seven fields come back in registers, eight don't: with one more than there is room for, the module would be compiled
    // from its C)
    #[cfg(target_arch = "x86_64")]
    for (f, in_registers) in [
        ("lp_mvpkg_next", true),
        ("lp_mvpkg_check", true),
        ("lp_mvpkg_seven", true),
        ("lp_mvpkg_eight", false),
    ] {
        assert_eq!(
            names_symbol(&object, &format!("{f}$mv")),
            in_registers,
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

/// spec 046 FR7: a closure capturing nothing (`pap instDecidableEqString._boxed`, which a derived
/// `DecidableEq` passes to `List`'s at every comparison) is one persistent object of the module
/// rather than an allocation per run: the program prints what the reference build's prints, and
/// the object holds the closure in its data.
#[test]
fn closures_capturing_nothing_are_static_and_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-cls-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"clspkg\"\ndefaultTargets = [\"tcls\"]\n\n[[lean_exe]]\nname = \"tcls\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "structure Key where\n  id : String\n  path : List String\nderiving DecidableEq\n\
         def count (ks : Array Key) (k : Key) : Nat := ks.foldl (fun n x => if x = k then n + 1 else n) 0\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 2000\n  \
           let ks := (Array.range n).map fun i => { id := toString (i % 7), path := [\"a\", toString (i % 3)] : Key }\n  \
           let mut total := 0\n  \
           for i in [0:n] do\n    \
             total := total + count ks { id := toString (i % 7), path := [\"a\", toString (i % 5)] }\n  \
           IO.println s!\"{total}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    {
        use object::{Object, ObjectSymbol};
        let bytes = std::fs::read(&object).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        assert!(
            file.symbols()
                .any(|s| s.name().is_ok_and(|n| n.starts_with("_slean_closure_"))),
            "the module's persistent closure"
        );
    }
    let exe = dir.join("tcls");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tcls");
    for args in [&[][..], &["300"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR7: a call passing a closure capturing nothing (`allEq strEq`, `strEq` another
/// module's) calls a copy of the callee specialized on it, whose applications of the closure are
/// direct calls of `strEq` (its `_boxed` wrapper inlined) and whose recursive call calls the copy:
/// the program prints what the reference build's prints, and the object defines the copy.
#[test]
fn a_known_closure_specializes_its_callee_and_runs_as_the_c_built_one() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-spec-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"specpkg\"\ndefaultTargets = [\"tspec\"]\n\n[[lean_lib]]\nname = \"Strs\"\n\n[[lean_exe]]\nname = \"tspec\"\nroot = \"Main\"\n",
    );
    write("Strs.lean", "def strEq (a b : String) : Bool := a == b\n");
    write(
        "Main.lean",
        "import Strs\n\
         def allEq (f : String → String → Bool) : List String → List String → Bool\n  \
           | [], [] => true\n  \
           | a :: as, b :: bs => f a b && allEq f as bs\n  \
           | _, _ => false\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 2000\n  \
           let xs := (List.range 20).map toString\n  \
           let mut c := 0\n  \
           for i in [0:n] do\n    \
             let ys := (List.range 20).map fun j => toString (if j == 19 then j + i % 2 else j)\n    \
             if allEq strEq xs ys then c := c + 1\n  \
           IO.println s!\"{c}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    let strs = dir.join("Strs.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Strs"),
        &search,
        &strs,
        None,
    )
    .unwrap();
    {
        use object::{Object, ObjectSymbol};
        let bytes = std::fs::read(&object).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let names: Vec<String> = file
            .symbols()
            .filter_map(|s| s.name().ok().map(str::to_string))
            .filter(|n| n.contains("slean__spec"))
            .collect();
        assert!(
            names.iter().any(|n| n.contains("allEq")),
            "allEq specialized on strEq: {names:?}"
        );
        // The copy calls `strEq` itself: the `_boxed` wrapper of the other module's `strEq` is
        // inlined.
        use object::{ObjectSection, RelocationTarget};
        let wrapper_callers: Vec<String> = file
            .sections()
            .flat_map(|s| s.relocations().map(move |(at, r)| (s.index(), at, r)))
            .filter_map(|(section, at, r)| {
                let RelocationTarget::Symbol(i) = r.target() else {
                    return None;
                };
                let target = file.symbol_by_index(i).ok()?.name().ok()?.to_string();
                if !target.contains("strEq___boxed") {
                    return None;
                }
                let from = function_at(&file, section, at)?;
                let from = from.name().ok()?.to_string();
                from.contains("slean__spec").then_some(from)
            })
            .collect();
        assert!(
            wrapper_callers.is_empty(),
            "copies calling strEq's boxed wrapper: {wrapper_callers:?}"
        );
    }
    let exe = dir.join("tspec");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .arg(&strs)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tspec");
    for args in [&[][..], &["301"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR11: `classify`'s matches on `0` and `1` read the closed terms `Int.ofNat 0` and
/// `Int.ofNat 1`; those reads are the literals: no code of the object refers to the constants'
/// variables or cells but their own initializers, and the program prints what the C-built one
/// prints.
#[test]
fn scalar_constants_are_read_as_literals_and_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-scalar-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"scpkg\"\ndefaultTargets = [\"tsc\"]\n\n[[lean_exe]]\nname = \"tsc\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "def classify : Int → Nat\n  \
           | 0 => 10\n  \
           | 1 => 20\n  \
           | _ => 30\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 2000\n  \
           let mut c := 0\n  \
           for i in [0:n] do\n    \
             c := c + classify ((Int.ofNat i) % 3 - 1)\n  \
           IO.println s!\"{c}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    {
        use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
        let bytes = std::fs::read(&object).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let readers: Vec<String> = file
            .sections()
            .flat_map(|s| s.relocations().map(move |(at, r)| (s.index(), at, r)))
            .filter_map(|(section, at, r)| {
                let RelocationTarget::Symbol(i) = r.target() else {
                    return None;
                };
                let target = file.symbol_by_index(i).ok()?.name().ok()?.to_string();
                if !target.contains("classify___closed__") {
                    return None;
                }
                let from = function_at(&file, section, at)?;
                Some(format!("{} -> {target}", from.name().ok()?))
            })
            .filter(|r| !r.starts_with("_init_") && !r.starts_with("_slean_cold_"))
            .collect();
        assert!(
            readers.is_empty(),
            "reads of classify's constants: {readers:?}"
        );
    }
    let exe = dir.join("tsc");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tsc");
    for args in [&[][..], &["301"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR12: matches whose arms are the same code (`count`'s `add`, `mul` and `pow`; `a`
/// and `b`) share their blocks and dispatch on runs of tags; an arm that differs only in which
/// field it reads (`sub`) stays its own; the program prints what the C-built one prints.
#[test]
fn matches_with_arms_of_the_same_code_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-arms-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"armpkg\"\ndefaultTargets = [\"tarm\"]\n\n[[lean_exe]]\nname = \"tarm\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "inductive E where\n  \
           | a (n : Nat) | b (s : String) | add (x y : E) | mul (x y : E) | pow (x y : E)\n  \
           | sub (x y : E) | ln (x : E)\n\
         def E.count : E → UInt32\n  \
           | .a _ => 1 | .b _ => 1\n  \
           | .add f g => f.count + g.count | .mul f g => f.count + g.count\n  \
           | .pow f g => f.count + g.count | .sub f g => g.count + f.count + 1\n  \
           | .ln f => f.count\n\
         def E.depth : E → Nat\n  \
           | .add f _ => f.depth + 1 | .mul f _ => f.depth + 1 | .pow _ g => g.depth + 1\n  \
           | _ => 0\n\
         def build : Nat → E\n  \
           | 0 => .a 0\n  \
           | n + 1 => match n % 5 with\n    \
             | 0 => .add (build n) (.b \"x\")\n    \
             | 1 => .mul (.a n) (build n)\n    \
             | 2 => .pow (build n) (.a 2)\n    \
             | 3 => .sub (build n) (.ln (.a n))\n    \
             | _ => .ln (build n)\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 200\n  \
           let mut c : UInt32 := 0\n  \
           let mut d := 0\n  \
           for i in [0:n] do\n    \
             let e := build (i % 40)\n    \
             c := c + e.count\n    \
             d := d + e.depth\n  \
           IO.println s!\"{c} {d}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    let exe = dir.join("tarm");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tarm");
    for args in [&[][..], &["1001"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR14: a case on an object tests whether it is a scalar first, then among the
/// constructors of its kind: `Shape.area`'s two fieldless shapes by their value, its three others
/// by their tag; with a default, the constructors it names of each kind (`Shape.sides`,
/// `Shape.isDot`, `Op.isAdd`), the rest going to the default; the program prints what the C-built one
/// prints.
#[test]
fn cases_test_for_a_scalar_before_a_tag_and_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-kinds-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"kindpkg\"\ndefaultTargets = [\"tkind\"]\n\n[[lean_exe]]\nname = \"tkind\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "inductive Shape where\n  \
           | dot | tri (a : Nat) | line | quad (a b : Nat) | poly (n : Nat) (s : List Nat)\n\
         def Shape.area : Shape → Nat\n  \
           | .dot => 0 | .line => 1 | .tri a => a | .quad a b => a * b\n  \
           | .poly n s => n + s.length\n\
         def Shape.sides : Shape → Nat\n  \
           | .tri _ => 3 | .quad .. => 4 | _ => 0\n\
         def Shape.isDot : Shape → Bool\n  \
           | .dot => true | _ => false\n\
         inductive Op where\n  \
           | add (a b : Nat) | mul (a b : Nat) | neg (a : Nat)\n\
         def Op.isAdd : Op → Bool\n  \
           | .add .. => true | _ => false\n\
         @[noinline] def count : List Nat → Nat → Nat\n  \
           | [], n => n\n  \
           | _ :: t, n => count t (n + 1)\n\
         def shape (i : Nat) : Shape :=\n  \
           match i % 5 with\n  \
           | 0 => .dot | 1 => .tri i | 2 => .line | 3 => .quad i 3 | _ => .poly i [i, 1]\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 200\n  \
           let mut a := 0\n  \
           let mut d := 0\n  \
           for i in [0:n] do\n    \
             let s := shape i\n    \
             a := a + s.area + s.sides\n    \
             if s.isDot then d := d + 1\n    \
             let o : Op := match i % 3 with | 0 => .add i 1 | 1 => .mul i 2 | _ => .neg i\n    \
             if o.isAdd then d := d + 2\n  \
           IO.println s!\"{a} {d} {count (List.range n) 0}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    let exe = dir.join("tkind");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tkind");
    for args in [&[][..], &["1001"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR15: `classify`'s membership tests of characters (`Array.contains`, `Array.any`:
/// specializations of `Array.anyMUnsafe.any`, loops calling themselves only in tail position) run
/// as loops inside it, as clang inlines the `goto` loops of Lean's C: its code calls none of them,
/// and the program prints what the C-built one prints.
#[test]
fn loops_inlined_into_their_callers_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-loops-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"looppkg\"\ndefaultTargets = [\"tloop\"]\n\n[[lean_exe]]\nname = \"tloop\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "def vowels : Array Char := #['a', 'e', 'i', 'o', 'u']\n\
         def blanks : Array Char := #[' ', '\\t', '\\n']\n\
         @[noinline] def classify (c : Char) : Nat :=\n  \
           (if vowels.contains c then 1 else 0) + (if blanks.contains c then 2 else 0)\n  \
           + (if #['x', 'y', 'z'].any (· == c) then 4 else 0)\n\
         @[noinline] def has (xs : Array UInt64) (x : UInt64) : Bool := xs.contains x\n\
         structure Entry where\n  key : UInt64\n  name : String\n\
         def named (k : UInt64) (none : String) : List Entry → String\n  \
           | [] => none\n  | e :: es => if e.key == k then e.name else named k none es\n\
         @[noinline] def names (n : Nat) : String × String := Id.run do\n  \
           let es := [Entry.mk 3 s!\"three {n}\", .mk 70 s!\"seventy {n}\", .mk 2 s!\"two {n}\"]\n  \
           let other := s!\"no name {n}\"\n  \
           return (named (n % 80).toUInt64 other es, named 5 other es)\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 1000\n  \
           let mut t := 0\n  \
           let mut kept := #[]\n  \
           for i in [0:n] do\n    \
             t := t + classify (Char.ofNat (9 + i % 120)) + (if has #[3, 70, 2] i.toUInt64 then 8 else 0)\n    \
             if i % 80 < 4 || i % 80 == 70 then kept := kept.push (names i)\n  \
           IO.println s!\"{t} {(Array.range n).foldl (· + ·) 0} {kept.size} {kept}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    {
        use object::{Object, ObjectSection, ObjectSymbol};
        let bytes = std::fs::read(&object).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let calls = |f: &str| named_by(&file, f);
        let called = calls("lp_looppkg_classify");
        assert!(
            !called.iter().any(|n| n.contains("anyMUnsafe")),
            "classify calls no loop: {called:?}"
        );
        // a loop that returns an object it found, counted once more, runs inside its caller, too: found or not, the string is there
        // when the list is gone
        assert!(
            calls("lp_looppkg_names")
                .iter()
                .all(|n| !n.contains("named")),
            "names calls no loop: {:?}",
            calls("lp_looppkg_names")
        );
        // spec 046 FR16: each turn of the loop compares once, and jumps on that: `==`'s answer isn't made as a number (`sete`).
        let has = (file.symbols())
            .find(|s| s.name() == Ok("lp_looppkg_has"))
            .expect("has");
        let section = file.section_by_index(has.section_index().unwrap()).unwrap();
        let start = (has.address() - section.address()) as usize;
        let code = &section.data().unwrap()[start..start + has.size() as usize];
        let sete = |w: &[u8]| matches!(w, [0x0f, 0x94, r] if *r >= 0xc0);
        if cfg!(target_arch = "x86_64") {
            assert!(!code.windows(3).any(sete), "has: {code:02x?}");
        }
    }
    let exe = dir.join("tloop");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tloop");
    for args in [&[][..], &["4099"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR13: a program whose trees share one constant leaf (`make'`'s `.node .nil .nil`, a
/// closed term) builds, walks and drops millions of references to it with the constant's
/// counting dropped: it prints what the C-built one prints.
#[test]
fn constants_shared_without_counting_run_as_the_c_built_ones() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-pers-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"perspkg\"\ndefaultTargets = [\"tpers\"]\n\n[[lean_exe]]\nname = \"tpers\"\nroot = \"Main\"\n",
    );
    write(
        "Main.lean",
        "inductive Tree where\n  | nil\n  | node (l r : Tree)\nderiving Inhabited\n\
         partial def make' (n d : UInt32) : Tree :=\n  \
           if d = 0 then .node .nil .nil\n  \
           else .node (make' n (d - 1)) (make' (n + 1) (d - 1))\n\
         def check : Tree → UInt32\n  | .nil => 0\n  | .node l r => 1 + check l + check r\n\
         def leaves : Tree → List Tree → List Tree\n  \
           | t@(.node .nil .nil), acc => t :: acc\n  \
           | .node l r, acc => leaves l (leaves r acc)\n  \
           | .nil, acc => acc\n\
         def main (args : List String) : IO Unit := do\n  \
           let n := (args.head? >>= String.toNat?).getD 12\n  \
           let mut c : UInt32 := 0\n  \
           for i in [0:n] do\n    \
             let t := make' i.toUInt32 (i % 14).toUInt32\n    \
             c := c + check t + (leaves t []).length.toUInt32\n  \
           IO.println s!\"{c}\"\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
    )
    .unwrap();
    let exe = dir.join("tpers");
    run(Command::new(sysroot.join("bin").join("leanc"))
        .arg("-o")
        .arg(&exe)
        .arg(&object)
        .env("PATH", &path));
    let reference = dir.join(".lake").join("build").join("bin").join("tpers");
    for args in [&[][..], &["40"][..]] {
        let want = outcome(&reference, args);
        assert_eq!(want.0, Some(0), "the reference program: {want:?}");
        assert_eq!(outcome(&exe, args), want, "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR26: a module that calls a package's C function has a call of that name in its object, once somebody has said that the name
/// means nothing else to the module's C. One that calls a function of `lean.h` under a name of its own is compiled from its C, by the
/// C compiler, which knows the types the function has: `lean_uint16_to_nat` on a `UInt32`, compiled here, answered 70000 for a number
/// that the definition says is 4464.
#[test]
fn a_packages_c_function_is_called_by_its_name() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-own-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Lean")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"ownpkg\"\ndefaultTargets = [\"All\"]\n\n[[lean_lib]]\nname = \"All\"\nroots = [\"Own\", \"Lean.Own\", \"Calls\", \"Linked\", \"Both\", \"Imports\"]\n",
    );
    let own = |f: &str| {
        format!("@[extern \"lean_uint16_to_nat\"] def {f} (n : UInt32) : Nat := n.toUInt16.toNat\n")
    };
    write("Own.lean", &own("wide"));
    // A module of the package's, whatever it is called.
    write("Lean/Own.lean", &own("Lean.wide"));
    write("Calls.lean", "import Own\ndef calls := wide 70000\n");
    write(
        "Linked.lean",
        "@[extern \"own_add\"] opaque Linked.add : UInt32 → UInt32\ndef Linked.two (n : UInt32) : UInt32 := Linked.add (Linked.add n)\n",
    );
    // (one symbol for a definition of the module and for an extern: the C compiler holds the one's type against the other's)
    write(
        "Both.lean",
        "@[extern \"own_both\"] opaque Both.add : UInt32 → UInt32\n@[export own_both] def Both.defined (n : UInt32) : UInt32 := n + 1\n",
    );
    write(
        "Imports.lean",
        "import Own\ndef imports := UInt16.toNat 7\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let out = dir.join("m.o");
    // the object of the module `m`, and what was asked about it, by somebody who says `says`
    let object = |m: &str, says: Result<(), String>| {
        let name = slean_ir::name::Name::from_dotted(m);
        let asked = std::cell::RefCell::new(Vec::new());
        let asks = |of: &slean_ir::c_types::OfPackages| {
            asked.borrow_mut().push(of.question());
            says.clone()
        };
        let modules = std::sync::Arc::default();
        let made =
            slean_ir::exe_object::module_object_among(&modules, &name, &search, &out, None, &asks);
        (made.map(|_| ()), asked.into_inner())
    };
    let refused = |f: &str| (Err(format!("the extern {f} is C code")), vec![]);
    assert_eq!(object("Own", Ok(())), refused("wide"));
    assert_eq!(object("Lean.Own", Ok(())), refused("Lean.wide"));
    assert_eq!(object("Calls", Ok(())), refused("wide"));
    let (made, _) = object("Both", Ok(()));
    let why = "Both.defined is exported under the name of a C function that an extern has";
    assert_eq!(made, Err(why.to_string()));
    assert_eq!(object("Imports", Err("asked".into())), (Ok(()), vec![]));
    let (made, asked) = object("Linked", Ok(()));
    let [question] = &asked[..] else {
        panic!("asked {asked:?}")
    };
    assert!(made.is_ok() && question.contains("\n#ifdef own_add\n"));
    {
        use object::{Object, ObjectSymbol};
        let bytes = std::fs::read(&out).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let mut called = file.symbols().filter(|s| s.is_undefined());
        assert!(called.any(|s| s.name() == Ok("own_add")));
    }
    let (made, _) = object("Linked", Err("own_add is a macro".into()));
    assert_eq!(made, Err("own_add is a macro".to_string()));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 DEC-10: an executable's link as the toolchain's `ld.lld` runs it itself
/// (`exe_link::lld_link`) is the one its clang runs for the same driver arguments (the command
/// `clang -###` prints): the same start files, runtime, search directories and inputs, in order,
/// with the user's `LIBRARY_PATH` too.
#[test]
fn ld_lld_runs_the_link_clang_would_run() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    // (one that the process has counts for neither: an xtask is run with it where a toolchain is built)
    for theirs in [None, Some(""), Some("/a:/b"), Some(":/a::/a:")] {
        let env = |name: &str| {
            theirs
                .filter(|_| name == "LIBRARY_PATH")
                .map(str::to_string)
        };
        let ours = slean_ir::exe_link::lld_link(&cc, &args, &env).expect("a link ld.lld runs");
        let mut clang = Command::new(&cc);
        clang.arg("-###").args(&args).env_remove("LIBRARY_PATH");
        clang.envs(theirs.map(|dirs| ("LIBRARY_PATH", dirs)));
        let out = clang.output();
        let out = out.unwrap_or_else(|e| panic!("{}: {e}", cc.display()));
        // The commands, one a line, each argument quoted; the link is the last.
        let text = String::from_utf8_lossy(&out.stderr);
        let line = text.lines().last().expect("clang printed its commands");
        let line = line.trim().trim_matches('"');
        let clangs: Vec<String> = line.split("\" \"").map(str::to_string).collect();
        assert_eq!(ours, clangs, "with {theirs:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Whether the object file at `path` names the symbol `name` (defined or not).
fn names_symbol(path: &Path, name: &str) -> bool {
    use object::{Object, ObjectSymbol};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    file.symbols().any(|s| s.name() == Ok(name))
}

/// spec 015 FR2, spec 017 DEC-10: an executable's object charges no heartbeat, nor for the
/// allocations its code removes (`Tpkg.twice`'s two pairs, on its stack frame: spec 015 FR25),
/// which a shim's charges (each straight-line run's sum in one call of its helper, which calls the
/// runtime's `lean_add_heartbeats`): an executable links no slean-ir entry (a program of the core's
/// archives once failed to link, `undefined reference to slean_ir_add_heartbeats`). And the
/// executable's object calls the runtime directly, the shim's through the GOT.
#[test]
fn an_executables_object_charges_no_heartbeat() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    write(
        "Tpkg/Shim.lean",
        "@[noinline] def Tpkg.three (n : Nat) : UInt64 := n.toUInt64 * 3\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib.clone(), sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Tpkg.H");
    let exe = dir.join("H.exe.o");
    slean_ir::exe_object::module_object(&name, &search, &exe, None).unwrap();
    let env =
        slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env.module_infos().unwrap().pop().unwrap();
    let library = shims_object(env, info, &dir);
    assert!(
        names_symbol(&library, "lean_add_heartbeats")
            && !names_symbol(&library, "slean_ir_add_heartbeats"),
        "the shim's object charges its pairs, naming no slean-ir entry"
    );
    assert!(
        !names_symbol(&exe, "lean_inc_heartbeat") && !names_symbol(&exe, "slean_ir_add_heartbeats"),
        "the executable's object charges no heartbeat"
    );
    // spec 017 DEC-10: the executable's object calls the runtime directly, where the shim's
    // loads each function's address from the GOT, by an instruction that the linker may change into one that
    // computes it (x86-64 ELF).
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
            lib_kinds.contains(&object::elf::R_X86_64_REX_GOTPCRELX)
                && !lib_kinds.contains(&object::elf::R_X86_64_GOTPCREL),
            "the shim's runtime calls: {lib_kinds:?}"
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

/// The function of `file` whose code is at `at` of the section `section`.
fn function_at<'d, 'f>(
    file: &'f object::File<'d>,
    section: object::SectionIndex,
    at: u64,
) -> Option<object::Symbol<'d, 'f>> {
    use object::{Object, ObjectSymbol};
    let before = |s: &object::Symbol| s.section_index() == Some(section) && s.address() <= at;
    file.symbols()
        .filter(|s| s.kind() == object::SymbolKind::Text && before(s))
        .max_by_key(|s| s.address())
}

/// spec 015 FR103: a program's object code for Linux puts each function and data object in its own section, so a linker can drop
/// what a program does not use; a shim's is in one piece.
#[test]
#[cfg(target_os = "linux")]
fn object_sections_are_per_function_and_per_data_object() {
    use object::{Object, ObjectSection};
    let src = "@[noinline] def Sec.f (n : Nat) : Nat := n + 1\n\
               @[noinline] def Sec.g (n : Nat) : Nat := n * 2\n\
               def Sec.s : String := \"hello\"\n";
    let sections = |path: &Path| {
        let data = std::fs::read(path).unwrap();
        let file = object::File::parse(&*data).unwrap();
        let named = |with: &[&str]| {
            let is = |s: &object::Section| {
                s.name()
                    .is_ok_and(|n| with.iter().any(|w| n.starts_with(w)))
            };
            file.sections().filter(is).count()
        };
        (named(&[".text"]), named(&[".data", ".rodata"]))
    };
    let (dir, object) = module_object_of("sections", src);
    let (text, data) = sections(&object);
    assert!(text >= 2, "functions share a .text section: {text}");
    assert!(data >= 2, "data objects share a section: {data}");
    let (shims_dir, shims) = shims_object_of("sections", src);
    assert_eq!(sections(&shims).0, 1);
    for d in [dir, shims_dir] {
        let _ = std::fs::remove_dir_all(&d);
    }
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
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let exe = dir.join("T.o");
    let c = std::fs::read_to_string(dir.join(".lake/build/ir/Tpkg/T.c")).unwrap();
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Tpkg.T"),
        &search,
        &exe,
        Some(&c),
    )
    .unwrap();
    (dir, exe)
}

/// spec 015 FR46: versions duplicate at most 120 instructions of a function. A function of twelve
/// nested bounds checks, each on another position as a parser's are, compiles to an object of tens
/// of kilobytes: a version of every check doubled the code at each depth, 4096 copies of the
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

/// spec 015 FR54: a shim's object with an error path (here an `unreachable`, `nomatch` on
/// `Empty`) raises it through its own helper, which names `slean_ir_throw` weakly and falls back on
/// the runtime's `lean_internal_panic`: an executable's shim links with slean's static runtime
/// alone, which has no `slean_ir_throw` (the reference was strong, an undefined symbol there).
#[test]
fn a_shims_object_raises_through_a_weak_reference() {
    use object::{Object, ObjectSymbol};
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Tpkg.U");
    let env =
        slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env.module_infos().unwrap().pop().unwrap();
    let library = shims_object(env, info, &dir);
    let bytes = std::fs::read(&library).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let throw: Vec<_> = file
        .symbols()
        .filter(|s| s.name() == Ok(slean_ir::interp::THROW))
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

/// What the code of the function `f` in the object `file` names.
fn named_by(file: &object::File<'_>, f: &str) -> Vec<String> {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    let f = file.symbols().find(|s| s.name() == Ok(f)).expect(f);
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let range = f.address()..f.address() + f.size();
    let there = section.relocations().filter(|(at, _)| range.contains(at));
    let symbols = there.filter_map(|(_, r)| match r.target() {
        RelocationTarget::Symbol(i) => file.symbol_by_index(i).ok(),
        _ => None,
    });
    let names = symbols.filter_map(|s| s.name().ok().map(str::to_owned));
    names.collect()
}

/// spec 046 FR15: a small loop that calls nothing runs inside its callers in a shim's object, too. (A program that imports Lean has its
/// lookups in a hash map of numbers there, since Lean's compiler takes the function that one of Lean's own modules has made for them. Each was a
/// call, and another one behind it for the bucket: 635 ns for 100 where stock Lean's C takes 495; 490 in one function.)
#[test]
fn a_shims_loops_run_inside_their_callers() {
    let src = "structure Tpkg.Entry where\n  key : UInt64\n  name : String\n\
               def Tpkg.named (k : UInt64) (none : String) : List Tpkg.Entry → String\n  \
                 | [] => none\n  | e :: es => if e.key == k then e.name else Tpkg.named k none es\n\
               @[noinline] def Tpkg.names (n : Nat) (es : List Tpkg.Entry) : String :=\n  \
                 Tpkg.named n.toUInt64 \"no name\" es\n";
    let (dir, object) = shims_object_of("loops", src);
    let names = symbol_names(&object);
    let of = |f: &str| names.iter().find(|n| n.ends_with(f)).expect(f);
    let bytes = std::fs::read(&object).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let called = named_by(&file, of("Tpkg_names"));
    let the_loop = of("Tpkg_named");
    assert!(!called.contains(the_loop), "{called:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR15: heartbeats for objects that a function in a shim doesn't make any more (spec 015 FR23) are counted, whichever of the two has
/// them: a loop (`count`, for whoever calls it), or a function that a loop runs inside of (`asks`) and that goes on by what it gave.
/// (All that these objects have is a type, which isn't there at run time: so there's nothing to free, and the loop calls nothing.)
#[test]
fn a_shims_loops_and_their_callers_count_their_heartbeats() {
    let src = "set_option compiler.extract_closed false\n\
               @[noinline] def Tpkg.kind (_ : UInt64) : Option Type := some Nat\n\
               partial def Tpkg.count (i n k : UInt64) : UInt64 :=\n  \
                 if i < n then\n    match Tpkg.kind i with\n    \
                   | some _ => Tpkg.count (i + 1) n (k + 1)\n    | none => k\n  else k\n\
               @[noinline] def Tpkg.counted (n : @& Nat) : UInt64 := Tpkg.count 0 n.toUInt64 0\n\
               partial def Tpkg.any (i n k : UInt64) : Bool :=\n  \
                 if i < n then if i * i == k then true else Tpkg.any (i + 1) n k else false\n\
               @[noinline] def Tpkg.asks (n k : UInt64) : UInt64 :=\n  \
                 match Tpkg.kind n with\n  \
                 | some _ => if Tpkg.any 0 n k then k + 5 else n * 3\n  | none => 0\n";
    let (dir, object) = shims_object_of("heartbeats", src);
    let names = symbol_names(&object);
    let of = |f: &str| names.iter().find(|n| n.ends_with(f)).expect(f);
    let bytes = std::fs::read(&object).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let named = |f: &str| named_by(&file, of(f));
    let counts = |f: &str| named(f).iter().any(|n| n == "lean_inc_heartbeat");
    assert!(counts("Tpkg_count") && counts("Tpkg_asks"), "{names:?}");
    let loop_there = named("Tpkg_counted").contains(of("Tpkg_count"));
    assert!(loop_there || counts("Tpkg_counted"));
    assert!(!named("Tpkg_asks").contains(of("Tpkg_any")));
    let _ = std::fs::remove_dir_all(&dir);
}

/// The object of module `info` for a shim (`aot::compile_modules`).
fn shims_object(
    env: slean_ir::fileenv::FileEnv,
    info: slean_ir::fileenv::ModuleInfo,
    dir: &Path,
) -> PathBuf {
    use std::sync::Arc;
    let out = dir.join("shim");
    let (mut objs, _) =
        slean_ir::jit::aot::compile_modules(Arc::new(env), &[Arc::new(info)], &out, false).unwrap();
    objs.remove(0)
}

/// The object of module `Tpkg.T` (source `src`) for a shim, built in a fresh Lake package; the
/// package's directory and the object.
fn shims_object_of(tag: &str, src: &str) -> (PathBuf, PathBuf) {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-lib-{tag}-{}", std::process::id()));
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let name = slean_ir::name::Name::from_dotted("Tpkg.T");
    let env =
        slean_ir::fileenv::FileEnv::open_modules(std::slice::from_ref(&name), &search).unwrap();
    let info = env.module_infos().unwrap().pop().unwrap();
    let object = shims_object(env, info, &dir);
    (dir, object)
}

/// The names of the symbols of the object file at `path`.
fn symbol_names(path: &Path) -> Vec<String> {
    use object::{Object, ObjectSymbol};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    file.symbols()
        .filter_map(|s| s.name().ok().map(str::to_string))
        .collect()
}

/// The names that the object file at `path` asks for, in their order.
fn asked_names(path: &Path) -> Vec<String> {
    use object::{Object, ObjectSymbol};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let asked = file.symbols().filter(|s| s.is_undefined());
    let mut asked: Vec<String> = asked.map(|s| s.name().unwrap().to_string()).collect();
    asked.sort_unstable();
    asked
}

/// Whether the object file at `path` initializes the variable `sym` with the address of a data
/// object whose name starts with `prefix`: a relocation at the variable, in a section with
/// contents (zero-filled `.bss` holds no relocation).
fn holds_address_of(path: &Path, sym: &str, prefix: &str) -> bool {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind};
    let bytes = std::fs::read(path).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let Some(s) = file.symbols().find(|s| s.name() == Ok(sym)) else {
        return false;
    };
    let Some(index) = s.section_index() else {
        return false;
    };
    let section = file.section_by_index(index).unwrap();
    if section.kind() == SectionKind::UninitializedData {
        return false;
    }
    section.relocations().any(|(off, r)| {
        off == s.address()
            && matches!(r.target(), RelocationTarget::Symbol(i)
                if file.symbol_by_index(i).ok().and_then(|t| t.name().ok())
                    .is_some_and(|n| n.starts_with(prefix)))
    })
}

/// spec 015 FR56: a constant built from literals alone is static data, read as its address, in a
/// shim's object and in an executable's: the object lays out what `Tpkg.small` and the others are
/// (`_slean_ground_…`), their variables, which other modules read, hold the objects' addresses from
/// the start, and they have no cold functions, where a constant a call computes (`Tpkg.computed`)
/// keeps its own. Its variable was zero-filled, which dropped the address' relocation: another module
/// read null (perf-jit's Cedar, cb-select and cb-sigma-iterator crashed at startup, Std reading
/// Init's `stdRange`).
#[test]
fn a_ground_constant_is_static_data() {
    let src = "inductive Tpkg.T where\n  | leaf\n  | node (l r : Tpkg.T)\n\n\
               def Tpkg.small : Tpkg.T := .node .leaf .leaf\n\
               def Tpkg.name : Lean.Name := `a.b\n\
               def Tpkg.numbers : Array Nat := #[1, 2]\n\
               def Tpkg.bytes : ByteArray := ⟨#[1, 2]⟩\n\
               structure Tpkg.S where\n  s : String\n  n : UInt64\n  b : Bool\n\
               def Tpkg.mixed : Tpkg.S := ⟨\"s\", 1, true⟩\n\
               @[noinline] def Tpkg.f (n : Nat) : Nat := n + 1\n\
               @[noinline] def Tpkg.g (s : String) (n : Nat) : Nat := s.length + n\n\
               def Tpkg.closed : Option (Nat → Nat) := some (Tpkg.g \"s\")\n\
               def Tpkg.computed : Nat := Tpkg.f 41\n\
               def Tpkg.held : List Nat := [Tpkg.computed]\n\
               @[noinline] def Tpkg.pick (b : Bool) : Tpkg.T := if b then Tpkg.small else .leaf\n";
    let has = |names: &[String], prefix: &str, of: &str| {
        names
            .iter()
            .any(|n| n.starts_with(prefix) && n.ends_with(of))
    };
    for (kind, (dir, object)) in [
        ("shim", shims_object_of("ground", src)),
        ("executable", module_object_of("ground", src)),
    ] {
        let names = symbol_names(&object);
        for of in ["small", "name", "numbers", "bytes", "mixed", "closed"] {
            let of = format!("lp_tpkg_Tpkg_{of}");
            assert!(
                holds_address_of(&object, &of, "_slean_ground_lp_tpkg_Tpkg_"),
                "{kind}: {of} holds its object's address"
            );
            assert!(
                !has(&names, "_slean_cold_", &of),
                "{kind}: no cold function for {of}"
            );
        }
        for of in ["computed", "held"] {
            assert!(
                has(&names, "_slean_cold_", &format!("Tpkg_{of}")),
                "{kind}: Tpkg.{of} keeps its cold function"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// What an object's data at the symbol `at` says of the object of Lean's there, by its header, its words and what these refer to.
fn shown(
    file: &object::File<'_>,
    at: &object::Symbol<'_, '_>,
    plus: u64,
    name: &dyn Fn(&str) -> String,
) -> String {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind};
    let section = file.section_by_index(at.section_index().unwrap()).unwrap();
    let from = at.address() + plus;
    let bytes = &section.data().unwrap()[(from - section.address()) as usize..];
    let referred = |offset: u64| {
        let relocations = section.relocations();
        let mut there = relocations.filter(|(off, _)| *off == from + offset);
        there.next().map(|(_, r)| {
            let RelocationTarget::Symbol(s) = r.target() else {
                panic!("a relocation of no symbol");
            };
            let s = file.symbol_by_index(s).unwrap();
            let addend = match r.has_implicit_addend() {
                true => 0,
                false => r.addend(),
            };
            (s, addend as u64)
        })
    };
    // (a field: a small number, or the object that it refers to)
    let word = |offset: usize| u64::from_le_bytes(bytes[offset..][..8].try_into().unwrap());
    let field = |offset: usize| match referred(offset as u64) {
        Some((s, plus)) => shown(file, &s, plus, name),
        None => format!("{}", word(offset) as i64 >> 1),
    };
    let fields = |from: usize, n: usize| {
        let all = (0..n).map(|i| field(from + 8 * i)).collect::<Vec<_>>();
        all.join(" ")
    };
    assert_eq!(bytes[..4], [0; 4], "a count");
    let size = u16::from_le_bytes([bytes[4], bytes[5]]) as usize;
    let (other, tag) = (bytes[6] as usize, bytes[7]);
    let said = |what: String| format!("[{size} {what}]");
    match tag {
        249 => {
            let (n, room, length) = (word(8) as usize, word(16), word(24));
            assert_eq!(room as usize, n);
            said(format!(
                "{length} {:?}",
                std::str::from_utf8(&bytes[32..32 + n]).unwrap()
            ))
        }
        246 => said(format!(
            "{} of {}: {}",
            word(8),
            word(16),
            fields(24, word(8) as usize)
        )),
        248 => said(format!(
            "{} of {}, {other}: {:?}",
            word(8),
            word(16),
            &bytes[24..24 + word(8) as usize]
        )),
        245 => {
            let of = referred(8).map(|(s, plus)| {
                let code = |t: &object::Symbol<'_, '_>| {
                    t.section_index() == s.section_index() && t.address() == s.address() + plus
                };
                let is_section = s.kind() == object::SymbolKind::Section;
                let mut functions = file
                    .symbols()
                    .filter(|t| t.kind() == object::SymbolKind::Text);
                let s = if is_section {
                    functions.find(code).unwrap()
                } else {
                    s
                };
                name(s.name().unwrap())
            });
            let (arity, fixed) = (bytes[16], bytes[18] as usize);
            said(format!(
                "{} takes {arity}: {}",
                of.unwrap(),
                fields(24, fixed)
            ))
        }
        _ => {
            let numbers = &bytes[8 + 8 * other..size];
            assert!(section.kind() != SectionKind::UninitializedData && tag < 244);
            said(format!("C{tag} {} {numbers:?}", fields(8, other)))
        }
    }
}

/// spec 015 FR56: a constant that's data in the C that Lean's compiler makes of a module is data in ours, and the same: each object's
/// header, its fields, its numbers, and the function of a closure.
#[test]
fn a_ground_constant_is_what_it_is_in_c() {
    use object::{Object, ObjectSymbol};
    let of = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean/adversarial/ir/ground_constants.lean");
    let text = std::fs::read_to_string(of).unwrap();
    let text = text.replace("#eval main", "");
    let (dir, ours) = module_object_of("groundc", &text);
    let sysroot = slean_test_env::stock_toolchain().unwrap();
    let c = dir.join("c.o");
    run(users_command(sysroot.join("bin").join("leanc"))
        .args(["-c", "-o"])
        .arg(&c)
        .arg(dir.join(".lake/build/ir/Tpkg/T.c")));
    let [ours, stock] = [&ours, &c].map(|f| std::fs::read(f).unwrap());
    let [ours, stock] = [&ours, &stock].map(|b| object::File::parse(&**b).unwrap());
    let plain = |n: &str| n.to_string();
    let mut kinds = std::collections::BTreeMap::new();
    let mut wrong = Vec::new();
    for s in stock.symbols() {
        let Some(of) = s.name().ok().and_then(|n| n.strip_suffix("_value")) else {
            continue;
        };
        let theirs = shown(&stock, &s, 0, &plain);
        // (the variable of the constant, which holds the object's address)
        let variable = ours.symbols().find(|t| t.name() == Ok(of));
        let held = variable.and_then(|t| holds(&ours, &t));
        let mine = held.map(|(o, plus)| shown(&ours, &o, plus, &plain));
        let kind = theirs.split_whitespace().nth(1).unwrap().to_string();
        *kinds.entry(kind).or_insert(0) += 1;
        if mine.as_ref() != Some(&theirs) {
            wrong.push(format!("{of}:\n  C:    {theirs}\n  ours: {mine:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(
        kinds.values().sum::<usize>() > 90 && kinds.len() > 15,
        "{kinds:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// What the variable `at` of an object file refers to.
fn holds<'d, 'f>(
    file: &'f object::File<'d>,
    at: &object::Symbol<'d, 'f>,
) -> Option<(object::Symbol<'d, 'f>, u64)> {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    let section = file.section_by_index(at.section_index()?).ok()?;
    let mut there = section
        .relocations()
        .filter(|(off, _)| *off == at.address());
    let (_, r) = there.next()?;
    let RelocationTarget::Symbol(s) = r.target() else {
        return None;
    };
    Some((file.symbol_by_index(s).ok()?, r.addend() as u64))
}

/// spec 015 FR57: a function refers to each symbol once, and to one per constant it reads.
/// `Tpkg.zero` is computed once by a call (no literal folds it). `Tpkg.count` reads it three times
/// in a row (each use a read, spec 015 FR48), and its code loads the address of `Tpkg.zero`'s
/// variable once, where a reference per read loaded it three times. `Expr.mul` (compile_bench
/// deriv's, comparing with constants: a loop, its tail calls jumps) loads that address at most once
/// in each branch that reads it, and never its initializer's, which the constant's cold function
/// calls: the initializer passed to `lean_obj_once_cold` by the reading code was one more address
/// per read, hoisted out of the loop and kept, spilled, across it in the linked program (18
/// addresses at deriv's `Expr.mul` entry, which took 7% more instructions).
#[test]
fn a_function_refers_to_each_symbol_once() {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    let src = "@[noinline] def Tpkg.mk (n : Nat) : Int := n\ndef Tpkg.zero : Int := Tpkg.mk 0\ndef Tpkg.one : Int := Tpkg.mk 1\n@[noinline] def Tpkg.count (a b c : Int) : Nat :=\n  (if a == Tpkg.zero then 1 else 0) + (if b == Tpkg.zero then 1 else 0) + (if c == Tpkg.zero then 1 else 0)\ninductive Expr where\n  | Val : Int → Expr\n  | Var : String → Expr\n  | Add : Expr → Expr → Expr\n  | Mul : Expr → Expr → Expr\npartial def Expr.mul : Expr → Expr → Expr\n  | .Val n, .Val m => .Val (n * m)\n  | .Val n, f => if n == Tpkg.zero then .Val Tpkg.zero else if n == Tpkg.one then f else Expr.mul f (.Val n)\n  | f, .Val n => if n == Tpkg.zero then .Val Tpkg.zero else if n == Tpkg.one then f else .Mul (.Val n) f\n  | .Mul f g, h => Expr.mul f (Expr.mul g h)\n  | f, g => .Mul f g\n";
    let (dir, exe) = module_object_of("onceref", src);
    let bytes = std::fs::read(&exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let f = file
        .symbols()
        .find(|s| s.name() == Ok("lp_tpkg_Expr_mul"))
        .expect("Expr.mul");
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let (start, end) = (f.address(), f.address() + f.size());
    let loads = |sym: &str| {
        section
            .relocations()
            .filter(|(off, r)| {
                (start..end).contains(off)
                    && matches!(r.target(), RelocationTarget::Symbol(i)
                        if file.symbol_by_index(i).ok().and_then(|s| s.name().ok()) == Some(sym))
            })
            .count()
    };
    let variable = loads("lp_tpkg_Tpkg_zero");
    let init = loads("_init_lp_tpkg_Tpkg_zero");
    let g = file
        .symbols()
        .find(|s| s.name() == Ok("lp_tpkg_Tpkg_count"))
        .expect("Tpkg.count");
    let (gs, ge) = (g.address(), g.address() + g.size());
    let in_count = section
        .relocations()
        .filter(|(off, r)| {
            (gs..ge).contains(off)
                && matches!(r.target(), RelocationTarget::Symbol(i)
                    if file.symbol_by_index(i).ok().and_then(|s| s.name().ok()) == Some("lp_tpkg_Tpkg_zero"))
        })
        .count();
    assert_eq!(in_count, 1, "Tpkg.count loads Tpkg.zero's address once");
    assert!(
        (1..=2).contains(&variable),
        "{variable} loads of the address of Tpkg.zero's variable in Expr.mul"
    );
    assert_eq!(
        init, 0,
        "Expr.mul refers to Tpkg.zero's cold function, not to its initializer"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR59: a constructor up to slean-rt's small-object bound (4 KiB) is allocated by the
/// small-object allocator (`lean_alloc_small_object_core`, which counts its heartbeat), as `lean.h`
/// allocates small objects: a 200-field structure (1,608 bytes) went through `lean_alloc_object`, a
/// call, a heartbeat counted apart and its size stored, past mimalloc's 1 KiB.
#[test]
fn a_constructor_up_to_four_kib_is_a_small_object() {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    let fields: Vec<String> = (0..200).map(|i| format!("f{i}")).collect();
    let src = format!(
        "structure Tpkg.Big where\n  ({} : Nat)\n\n\
         @[noinline] def Tpkg.big (n : Nat) : Tpkg.Big := ⟨{}⟩\n",
        fields.join(" "),
        vec!["n"; 200].join(", ")
    );
    let (dir, exe) = module_object_of("small4k", &src);
    let bytes = std::fs::read(&exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let f = file
        .symbols()
        .find(|s| s.name() == Ok("lp_tpkg_Tpkg_big"))
        .expect("Tpkg.big");
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let (start, end) = (f.address(), f.address() + f.size());
    let calls = |sym: &str| {
        section
            .relocations()
            .filter(|(off, r)| {
                (start..end).contains(off)
                    && matches!(r.target(), RelocationTarget::Symbol(i)
                        if file.symbol_by_index(i).ok().and_then(|s| s.name().ok()) == Some(sym))
            })
            .count()
    };
    assert_eq!(
        calls("lean_alloc_small_object_core"),
        1,
        "the small-object allocator"
    );
    assert_eq!(calls("lean_alloc_object"), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR61: a constructor's header is written in two stores of immediates, `m_rc` 1 and
/// then `m_cs_sz` its size, `m_other` its fields and `m_tag` its tag as one 32-bit immediate: a
/// pair's, 24 bytes with two fields of tag 0, is `0x0002_0018` in the function's code. Three stores
/// wrote it (`m_rc`, `m_other`, `m_tag`).
#[test]
fn a_constructors_header_takes_two_stores() {
    use object::{Object, ObjectSection, ObjectSymbol};
    let src = "@[noinline] def Tpkg.pair (a b : Nat) : Nat × Nat := (a + 1, b + 1)\n";
    let (dir, exe) = module_object_of("hdr", src);
    let bytes = std::fs::read(&exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let f = file
        .symbols()
        .find(|s| s.name() == Ok("lp_tpkg_Tpkg_pair"))
        .expect("Tpkg.pair");
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let data = section.data().unwrap();
    let start = (f.address() - section.address()) as usize;
    let code = &data[start..start + f.size() as usize];
    let rest = 0x0002_0018u32.to_le_bytes();
    let n = code.windows(4).filter(|w| *w == rest).count();
    assert_eq!(
        n, 1,
        "the pair's header's size, fields and tag, one immediate"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The code of the function `sym` in the object `exe` (an executable's module object).
fn function_code(exe: &std::path::Path, sym: &str) -> Vec<u8> {
    use object::{Object, ObjectSection, ObjectSymbol};
    let bytes = std::fs::read(exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let f = file
        .symbols()
        .find(|s| s.name() == Ok(sym))
        .unwrap_or_else(|| panic!("{sym}"));
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let data = section.data().unwrap();
    let start = (f.address() - section.address()) as usize;
    data[start..start + f.size() as usize].to_vec()
}

/// Whether x86-64 `code` holds an unsigned widening multiply: `mul r/m64` (REX.W, `F7 /4`) or
/// BMI2's `mulx` (a three-byte VEX prefix, map 0F38, prefix F2, opcode `F6`).
fn has_widening_multiply(code: &[u8]) -> bool {
    code.windows(3)
        .any(|w| w[0] & 0xf8 == 0x48 && w[1] == 0xf7 && (w[2] >> 3) & 7 == 4)
        || code
            .windows(4)
            .any(|w| w[0] == 0xc4 && w[1] & 0x1f == 2 && w[2] & 3 == 3 && w[3] == 0xf6)
}

/// spec 047 FR13: a natural number multiplied by a literal (3) is tested against `MAX_SMALL / 3`,
/// with no widening multiply for the product's high half, and still gives big numbers past it.
#[test]
fn a_multiplication_by_a_literal_has_no_high_half() {
    let src = "@[noinline] def Tpkg.mul3 (x : Nat) : Nat := x * 3\n";
    let (dir, exe) = module_object_of("mul3", src);
    let code = function_code(&exe, "lp_tpkg_Tpkg_mul3");
    assert!(!has_widening_multiply(&code), "no high half of the product");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 047 FR14: an addition of natural numbers branches on the carry of its `add`, the flag
/// itself: no `setb` (`0F 92`) materializing it to combine it with the tag test.
#[test]
fn an_addition_branches_on_its_carry() {
    let src = "@[noinline] def Tpkg.add (a b : Nat) : Nat := a + b\n";
    let (dir, exe) = module_object_of("addc", src);
    let code = function_code(&exe, "lp_tpkg_Tpkg_add");
    assert!(
        !code.windows(2).any(|w| w == [0x0f, 0x92]),
        "no setb: the carry branched on"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The offsets, in the function `sym` of the object `exe`, of its relocations against `target`.
fn relocation_offsets(exe: &std::path::Path, sym: &str, target: &str) -> Vec<u64> {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    let bytes = std::fs::read(exe).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let f = file
        .symbols()
        .find(|s| s.name() == Ok(sym))
        .unwrap_or_else(|| panic!("{sym}"));
    let section = file.section_by_index(f.section_index().unwrap()).unwrap();
    let (start, end) = (f.address(), f.address() + f.size());
    section
        .relocations()
        .filter(|(off, r)| {
            (start..end).contains(off)
                && matches!(r.target(), RelocationTarget::Symbol(i)
                    if file.symbol_by_index(i).ok().and_then(|s| s.name().ok()) == Some(target))
        })
        .map(|(off, _)| off - start)
        .collect()
}

/// spec 015 FR63: an array read's out-of-bounds path is laid out after the function's hot code,
/// its call of `lean_array_get_panic` after the call the hot path makes next, whether the default
/// value is a constant scalar (`Nat`'s 0, whose `lean_inc` goes) or an object (`String`'s "", whose
/// `lean_inc` is cold too): the default's `lean_inc` made blocks that were not cold, and the panic
/// call was laid out before the rest of the hot path.
#[test]
fn an_array_reads_panic_path_is_cold() {
    let src = "@[noinline] def Tpkg.showAt (a : Array Nat) (i : Nat) : String := toString a[i]!\n\
               @[noinline] def Tpkg.appendAt (a : Array String) (i : Nat) : String := a[i]! ++ \"x\"\n";
    let (dir, exe) = module_object_of("coldpanic", src);
    for (f, hot) in [
        ("lp_tpkg_Tpkg_showAt", "l_Nat_reprFast"),
        ("lp_tpkg_Tpkg_appendAt", "lean_string_append"),
    ] {
        let hot = relocation_offsets(&exe, f, hot);
        let panic = relocation_offsets(&exe, f, "lean_array_get_panic");
        assert!(
            !hot.is_empty() && !panic.is_empty(),
            "{f}: {hot:?} {panic:?}"
        );
        assert!(
            hot.iter().max() < panic.iter().min(),
            "{f}: the panic call ({panic:?}) after the hot path's ({hot:?})"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 047 FR15, FR16: a hash's slot (`(h &&& 31).toNat`, as `PersistentHashMap.insertAux`
/// computes it) is boxed without the test of its top bit (FR15: no call of
/// `lean_big_usize_to_nat`), and compared with an array's size as the two numbers, the comparison
/// branched on its flags (FR16: no `setb`, `0F 92`, materializing it after boxing both).
#[test]
fn a_masked_index_is_small_and_compared_with_a_size_as_numbers() {
    let src = "@[noinline] def Tpkg.slot (es : Array Nat) (h : USize) : Nat :=\n\
               \x20 let j := (h &&& 31).toNat\n\
               \x20 if j < es.size then j else 0\n";
    let (dir, exe) = module_object_of("natfacts", src);
    let f = "lp_tpkg_Tpkg_slot";
    for slow in ["lean_big_usize_to_nat", "lean_nat_big_lt"] {
        assert!(
            relocation_offsets(&exe, f, slow).is_empty(),
            "{f}: a call of {slow}"
        );
    }
    let code = function_code(&exe, f);
    assert!(
        !code.windows(2).any(|w| w == [0x0f, 0x92]),
        "{f}: the comparison's flag materialized"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR116: a change of an array that nothing else holds doesn't ask for its count, so the function calls the runtime's copy once
/// for each change that has to ask, and for no other. The first change of an array that a function is given asks; those behind it don't,
/// where the function only reads the array in between.
#[test]
fn an_array_that_nothing_else_holds_is_changed_without_asking() {
    let src = "@[noinline] def Tpkg.other (a : Array Nat) : Nat := a.size + 1\n\
               @[noinline] def Tpkg.quarter (s : Vector UInt32 4) : Vector UInt32 4 :=\n\
               \x20 let s := s.set 0 (s[0] + s[1])\n\
               \x20 let s := s.set 1 (s[2] ^^^ s[0])\n\
               \x20 s.set 2 (s[1] + s[3])\n\
               @[noinline] def Tpkg.fresh (n : Nat) : Array Nat :=\n\
               \x20 let a := (Array.emptyWithCapacity 3).push n |>.push n\n\
               \x20 (a.set! 1 (a[0]! + 1)).swapIfInBounds 0 1\n\
               @[noinline] def Tpkg.lent (n : Nat) (a : Array Nat) : Array Nat × Nat :=\n\
               \x20 let a := a.push n\n\
               \x20 let k := Tpkg.other a\n\
               \x20 (a.pop.set! 1 k, k)\n\
               @[noinline] def Tpkg.kept (n : Nat) (s : Vector Nat 4) : Vector Nat 4 × Vector Nat 4 :=\n\
               \x20 let s := s.set 0 n\n\
               \x20 (s.set 1 n, s)\n\
               @[noinline] def Tpkg.bytes (b : ByteArray) : ByteArray :=\n\
               \x20 let b := b.push 7\n\
               \x20 let b := b.set! 1 (b.get! 0 + 1)\n\
               \x20 b.push 3\n";
    let (dir, exe) = module_object_of("heldonce", src);
    let (objects, scalars) = (
        "lean_copy_expand_array_nonlinear",
        "lean_copy_sarray_nonlinear",
    );
    for (f, copy, asks) in [
        ("quarter", objects, 1),
        // (made here: no change asks)
        ("fresh", objects, 0),
        // (whoever borrowed it may have counted it, and `pop`, a call, gives one that nothing else holds)
        ("lent", objects, 0),
        // (it's returned as well)
        ("kept", objects, 2),
        // (a `push` gives one, too)
        ("bytes", scalars, 0),
    ] {
        let sym = format!("lp_tpkg_Tpkg_{f}");
        let copies = relocation_offsets(&exe, &sym, copy).len();
        assert_eq!(copies, asks, "{f}: how many changes ask");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// How many instructions of x86-64 `code` are `op r64, r64`, `op`'s first byte for a register to a register or memory: REX.W, the
/// opcode either way round, a ModRM byte with mod 11.
fn register_ops(code: &[u8], op: u8) -> usize {
    code.windows(3)
        .filter(|w| w[0] & 0xf8 == 0x48 && w[1] & 0xfd == op && w[2] >> 6 == 3)
        .count()
}

/// spec 015 FR66, FR67: a natural number subtraction is one instruction and a choice by its borrow (no `cmp` beside the `sub`), and a
/// `case` on a string position's end test branches on one comparison's flags (no `setcc`, `0F 9x`, materializing a condition).
#[cfg(target_arch = "x86_64")]
#[test]
fn a_subtraction_is_one_instruction_and_an_end_test_is_one_comparison() {
    let src = "@[noinline] def Tpkg.sub (a b : Nat) : Nat := a - b\n\
               @[noinline] def Tpkg.notAtEnd (s : String) (p : String.Pos.Raw) : Nat :=\n\
               \x20 if String.Pos.Raw.atEnd s p then 0 else 1\n";
    let (dir, exe) = module_object_of("subend", src);
    let sub = function_code(&exe, "lp_tpkg_Tpkg_sub");
    let (cmp, minus) = (register_ops(&sub, 0x39), register_ops(&sub, 0x29));
    assert_eq!((cmp, minus), (0, 1), "a - b: {sub:02x?}");
    let end = function_code(&exe, "lp_tpkg_Tpkg_notAtEnd");
    assert!(
        !end.windows(2).any(|w| w[0] == 0x0f && w[1] & 0xf0 == 0x90),
        "atEnd: a condition materialized"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR27: `Int` products and negations of small integers are compiled inline: their
/// functions call neither `lean_int_mul` nor `lean_int_neg`, only the big-integer fallbacks
/// (`lean_int_big_mul`, `lean_int_big_neg`) on their cold paths.
#[test]
fn small_integer_products_and_negations_are_inline() {
    let src = "@[noinline] def Tpkg.mul (a b : Int) : Int := a * b\n\
               @[noinline] def Tpkg.neg (a : Int) : Int := -a\n";
    let (dir, exe) = module_object_of("intmul", src);
    for (f, call, fallback) in [
        ("lp_tpkg_Tpkg_mul", "lean_int_mul", "lean_int_big_mul"),
        ("lp_tpkg_Tpkg_neg", "lean_int_neg", "lean_int_big_neg"),
    ] {
        assert!(
            relocation_offsets(&exe, f, call).is_empty(),
            "{f}: no call of {call}"
        );
        assert!(
            !relocation_offsets(&exe, f, fallback).is_empty(),
            "{f}: {fallback}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The outcomes of the program whose only module is `src`, built by the reference (its C file,
/// compiled by cc) and from its IR by the AOT compiler.
fn reference_and_ir_outcomes(tag: &str, src: &str) -> [(Option<i32>, String, String); 2] {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let build = dir.join(".lake").join("build");
    let search = vec![
        build.join("lib").join("lean"),
        sysroot.join("lib").join("lean"),
    ];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let (obj, exe) = (dir.join("Main.o"), dir.join("tmain"));
    let c = std::fs::read_to_string(build.join("ir").join("Main.c")).unwrap();
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &obj,
        Some(&c),
    )
    .unwrap();
    // spec 015 FR2: an executable's object charges no heartbeat, whatever its functions do
    for charges in [
        "lean_inc_heartbeat",
        "lean_add_heartbeats",
        "slean_ir_add_heartbeats",
    ] {
        assert!(!names_symbol(&obj, charges), "{tag}: {charges}");
    }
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

/// spec 015 FR82: an executable runs a module's `builtin_initialize` and `initialize` declarations and
/// computes its constants in the order they were written, as Lean's C does: both kinds in turn, by
/// name or not; those one macro makes, in the order it makes them, and those another puts in an
/// order they are not written in; declarations marked `[init]` after them, in another order; the
/// constants among them, which trace when they are computed, or read a reference unsafely; and the
/// declarations of a module file, which only its private part has places for. Every
/// `builtin_initialize` ran first (the first program printed 11), then the constants, by name.
#[test]
fn initializers_run_in_the_order_they_are_written() {
    let turns = "builtin_initialize r : IO.Ref Nat ← IO.mkRef 1\n\
                 initialize r.modify (· + 1)\n\
                 builtin_initialize r.modify (· * 10)\n";
    let main = |shown: &str| format!("def main : IO Unit := do IO.println s!\"{shown}\"\n");
    let cases = [
        ("turns", turns.to_string() + &main("{← r.get}"), "20"),
        (
            "needed",
            "initialize r : IO.Ref Nat ← IO.mkRef 1\n\
             builtin_initialize r.modify (· * 10)\n\
             initialize r.modify (· + 1)\n\
             builtin_initialize b : Nat ← do r.modify (· * 2); r.get\n\
             initialize c : UInt8 ← do r.modify (· + 3); return (← r.get).toUInt8\n"
                .to_string()
                + &main("{← r.get} {b} {c}"),
            "25 22 25",
        ),
        (
            "macros",
            "initialize r : IO.Ref Nat ← IO.mkRef 1\n\
             macro \"both \" : command => `(initialize r.modify (· + 1)\n\
             \x20 builtin_initialize r.modify (· * 10)\n\
             \x20 initialize r.modify (· + 1))\n\
             both\n\
             macro \"swap \" a:command b:command : command => return ⟨Lean.mkNullNode #[b.raw, a.raw]⟩\n\
             swap\n\
             initialize r.modify (· + 4)\n\
             builtin_initialize r.modify (· * 2)\n"
                .to_string()
                + &main("{← r.get}"),
            "46",
        ),
        (
            "marked",
            "initialize r : IO.Ref Nat ← IO.mkRef 1\n\
             def one : IO Unit := r.modify (· + 1)\n\
             def two : IO Unit := r.modify (· * 10)\n\
             attribute [init] two\n\
             attribute [init] one\n"
                .to_string()
                + &main("{← r.get}"),
            "20",
        ),
        (
            "constants",
            "initialize r : IO.Ref Nat ← IO.mkRef 1\n\
             unsafe def readNow (n : Nat) : Nat := unsafeBaseIO (r.modifyGet fun x => (x + n, x))\n\
             @[implemented_by readNow, noinline] opaque now : Nat → Nat\n\
             @[noinline] def say (s : String) (n : Nat) : Nat := dbgTrace s fun _ => n\n\
             def z : Nat := say \"z\" (now 0)\n\
             initialize r.set 5\n\
             def a : Nat := say \"a\" (now 1)\n\
             builtin_initialize r.set 7\n\
             def m : Nat := say \"m\" (now 2)\n"
                .to_string()
                + &main("{z} {a} {m}"),
            "1 6 9",
        ),
        (
            "modulefile",
            format!("module\n{turns}public {}", main("{← r.get}")),
            "20",
        ),
        // (a closed term of an `initialize`, read as it runs, not before the reference is made)
        (
            "closedterm",
            "initialize r : IO.Ref Nat ← IO.mkRef 1\n\
             def c : Nat := unsafe unsafeBaseIO r.get\n\
             initialize r.modify (· * 10)\n\
             initialize r.modify (· + 1000 * c)\n"
                .to_string()
                + &main("{← r.get}"),
            "1010",
        ),
        // (a closed term of a function specialized for an `initialize`, which panics: it is never used)
        (
            "specialized",
            "@[specialize] def each (f : Nat → IO Unit) : List Nat → IO Unit\n\
             \x20 | [] => pure ()\n\
             \x20 | x :: xs => do f x; each f xs\n\
             @[noinline] def boom (n : Nat) : Nat := if n > 0 then panic! \"boom\" else 1\n\
             initialize each (fun x => if x > 100 then IO.println (toString (boom 5))\n\
             \x20 else IO.println \"small\") [1, 2]\n"
                .to_string()
                + &main("main"),
            "small\nsmall\nmain",
        ),
    ];
    for (tag, src, shown) in cases {
        let [want, got] = reference_and_ir_outcomes(tag, &src);
        assert_eq!(
            want.1,
            format!("{shown}\n"),
            "{tag}, the reference program: {want:?}"
        );
        assert_eq!(got, want, "{tag}");
    }
}

/// spec 015 FR82: a module whose files do not say in which order its initializers were compiled (an
/// attribute applied to `late` registers it, at `late` or any time after it) is refused without its C,
/// naming the two.
#[test]
fn an_order_a_modules_files_leave_open_is_refused() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-order-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Late.lean"),
        "import Lean.Parser.Term\nopen Lean Parser\n\
         def late : Parser := leading_parser \"⊢⊢ \" >> termParser\n\
         initialize IO.println \"first\"\n\
         attribute [builtin_term_parser] late\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .args(["-o", "Late.olean", "Late.lean"])
        .current_dir(&dir)
        .env_remove("LEAN_PATH"));
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let late = slean_ir::name::Name::from_dotted("Late");
    let e =
        slean_ir::exe_object::module_object(&late, &search, &dir.join("Late.o"), None).unwrap_err();
    assert!(
        e.contains("`late._regBuiltin.late_1`") && e.contains("have different attributes"),
        "{e}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR82: a module's initializer runs what the one in its C runs, in its order, whether it is
/// called with `builtin` or without, as `lean --load-dynlib` calls it: Lean's C never asks
/// (`EmitC.emitDeclInit`). Without, the `builtin_initialize` declarations were left out.
#[test]
fn a_modules_initializer_runs_as_the_one_in_its_c() {
    let (dir, obj) = module_object_of(
        "builtin-init",
        "builtin_initialize Tpkg.table : IO.Ref Nat ← do\n  IO.println \"builtin\"\n  IO.mkRef 7\n\n\
         initialize Tpkg.other : IO.Ref Nat ← do\n  IO.println \"always\"\n  IO.mkRef 5\n\n\
         builtin_initialize IO.println \"builtin, no constant\"\n\n\
         initialize IO.println s!\"last {← Tpkg.other.get}\"\n",
    );
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let driver = dir.join("driver.c");
    std::fs::write(
        &driver,
        "#include <lean/lean.h>\n\
         void lean_initialize_runtime_module(void);\n\
         lean_object * initialize_tpkg_Tpkg_T(uint8_t builtin);\n\
         int main(int argc, char ** argv) {\n  \
           lean_initialize_runtime_module();\n  \
           lean_object * r = initialize_tpkg_Tpkg_T(argc > 1);\n  \
           int failed = !lean_io_result_is_ok(r);\n  \
           lean_dec_ref(r);\n  \
           return failed;\n}\n",
    )
    .unwrap();
    let c = dir.join(".lake/build/ir/Tpkg/T.c");
    let [reference, ir] = [("reference", &c), ("ir", &obj)].map(|(name, module)| {
        let exe = dir.join(name);
        run(Command::new(sysroot.join("bin").join("leanc"))
            .arg("-o")
            .arg(&exe)
            .arg(module)
            .arg(&driver));
        [outcome(&exe, &[]), outcome(&exe, &["builtin"])]
    });
    let said = "builtin\nalways\nbuiltin, no constant\nlast 5\n";
    assert_eq!(
        reference,
        [(); 2].map(|()| (Some(0), said.to_string(), String::new()))
    );
    assert_eq!(ir, reference);
    let _ = std::fs::remove_dir_all(&dir);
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

/// spec 015 FR25: an object made only for another function to read is gone when that has read it, wherever
/// the code that makes it is copied to: here `step`'s match, whose cell is used again unless `keep` holds
/// it too. (The copy for a shared cell left its object on the heap for good, 32 bytes a call.)
#[cfg(target_os = "linux")]
#[test]
fn an_object_made_to_be_read_leaves_no_memory_behind() {
    let src = r#"
structure P where (a b c : Nat)
inductive R | ok (n : Nat) (s : String) | err (n : Nat)
def look (p : P) : Nat → Nat
  | 0 => (p.a + p.b + p.c) % 1000003
  | k + 1 => look p k % 1000003 + 1
@[noinline] def step : R → R
  | .ok n s => .ok (look ⟨n, n + 1, n + 2⟩ 2) s
  | .err n => .err n
def turns (keep : Bool) (k : Nat) (r : R) : R := Id.run do
  let mut r := r
  for _ in [0:k] do
    let q := step r
    r := if keep then (match r, q with | .err n, _ => .err n | _, q => q) else q
  return r
def pages : IO Nat := return ((← IO.FS.readFile "/proc/self/statm").splitOn " ")[1]!.toNat!
def main : IO Unit := do
  for keep in [false, true] do
    let r := turns keep 100000 (.ok 1 "x")
    let before ← pages
    if let .ok n s := turns keep 1000000 r then IO.println s!"{keep} {n} {s}"
    let more := (← pages) - before
    IO.println (if more < 1000 then "no more memory" else s!"{more} pages more")
"#;
    let [want, got] = reference_and_ir_outcomes("read_only", src);
    assert_eq!(want.0, Some(0), "the reference program: {want:?}");
    assert_eq!(want.1.matches("no more memory\n").count(), 2, "{want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR25: objects that are made to be read on different ways of a function, or one after the other, are in one place of
/// its frame. So a function with eight of them takes no more of the stack than one with two, where each of the eight had a place; two that are there at once have two.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn objects_that_are_never_there_at_once_have_one_place() {
    let look = "structure Tpkg.P where (a b c d e f g h : Nat)\n\
                @[noinline] def Tpkg.look (p : @& Tpkg.P) : Nat → Nat\n\
                \x20 | 0 => p.a + p.b + p.c + p.d + p.e + p.f + p.g + p.h\n\
                \x20 | k + 1 => Tpkg.look p k + 1\n";
    let made = |k: usize| format!("⟨n, {k}, x, n, x, {k}, n, x⟩");
    // `ways`: on how many ways it makes one, and how many of them, one behind the other; or two of them that are there at once
    let function = |ways: usize, behind: usize, at_once: bool| {
        let one = |k: usize| match at_once {
            true => format!(
                "let p : Tpkg.P := {}; let q : Tpkg.P := {}; let y := Tpkg.look p 2; let z := Tpkg.look q y; Tpkg.look p z",
                made(k),
                made(k + 1)
            ),
            false => {
                let step = |i: usize| format!("let x := Tpkg.look {} x; ", made(k + i));
                (0..behind).map(step).collect::<String>() + "x"
            }
        };
        let ways: String = (0..ways)
            .map(|k| format!("  | {k}, n + 1, x => {} + Tpkg.f {k} n x\n", one(k)))
            .collect();
        format!(
            "{look}@[noinline] def Tpkg.f : Nat → Nat → Nat → Nat\n{ways}  | _, n, x => n + x\n"
        )
    };
    let frame = |tag: &str, src: &str| {
        let (dir, exe) = module_object_of(tag, src);
        let code = function_code(&exe, "lp_tpkg_Tpkg_f");
        let _ = std::fs::remove_dir_all(&dir);
        // `sub rsp, n`, of 32 bits or 8
        let long = code.windows(7).find(|w| w[..3] == [0x48, 0x81, 0xec]);
        let short = code.windows(4).find(|w| w[..3] == [0x48, 0x83, 0xec]);
        let long = long.map(|w| i32::from_le_bytes(w[3..].try_into().unwrap()));
        long.or(short.map(|w| w[3].into())).expect("it has a frame")
    };
    let of = |ways, behind, at_once| {
        let src = function(ways, behind, at_once);
        frame(&format!("places{ways}{behind}{at_once}"), &src)
    };
    // (an object of eight fields has 72 bytes)
    let two = of(2, 1, false);
    let (eight, behind, at_once) = (of(8, 1, false), of(2, 4, false), of(2, 1, true));
    assert!(eight < two + 72, "two ways: {two}, eight ways: {eight}");
    assert!(
        behind < two + 72,
        "one: {two}, four behind each other: {behind}"
    );
    assert!(at_once >= two + 64, "one: {two}, two at once: {at_once}");
}

/// spec 015 FR46, spec 047 FR17: the counts behind an operation on numbers, and behind a comparison, are left out only
/// where the numbers are small: big ones made to be added, compared or used as an index are gone afterwards.
#[cfg(target_os = "linux")]
#[test]
fn big_numbers_counted_behind_an_operation_leave_no_memory_behind() {
    let src = r#"
@[noinline] def sum (x y : Nat) : Nat := (x * x + y * y) % 7
@[noinline] def below (x y : Nat) : Nat := if x * x < y * y then x % 5 else if x + y = y * 3 then 1 else 2
@[noinline] def after (x : Nat) : Nat → Nat
  | 0 => x % 9
  | k + 1 => if x * 2 ≤ x + k then after (x + 1) k else after (x - 1) k
@[noinline] def at' (a : Array Nat) (x : Nat) : Nat := (a.set! (x % 3) (x * x)).size + a[x * x % 4]!
@[noinline] def signed (x : Int) : Int := if x * x < x + 1 then x * 3 else (x * x - x) % 11
def pages : IO Nat := return ((← IO.FS.readFile "/proc/self/statm").splitOn " ")[1]!.toNat!
def main : IO Unit := do
  for x in [5, 2 ^ 64 + 3] do
    let turn (n : Nat) := Id.run do
      let mut s := 0
      for i in [0:n] do
        s := (s + sum x (x + i % 2) + below x (x + i % 3) + after x 4 + at' #[1, 2, 3, 4] x + (signed (x + i % 2)).toNat) % 1000003
      return s
    let warm := turn 100000
    let before ← pages
    let s := turn 400000
    IO.println s!"{x} {warm} {s}"
    let more := (← pages) - before
    IO.println (if more < 1000 then "no more memory" else s!"{more} pages more")
"#;
    let [want, got] = reference_and_ir_outcomes("counted", src);
    assert_eq!(want.0, Some(0), "the reference program: {want:?}");
    assert_eq!(want.1.matches("no more memory\n").count(), 2, "{want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR40: a program ends with an error where a case doesn't name the value it gets. Lean's compiler
/// leaves out an alternative that a proof rules out, and one that a constant can't be as it's declared,
/// whatever its initializer sets it to: here an object among scalars, a scalar among objects, and one among
/// more of its own kind, the last alternative a scalar or an object; and a number of an enumeration. (Lean's C
/// goes on with the last one, even where that reads fields that aren't there; ours went on with the last of the
/// value's kind, and in an enumeration until Dec 23 2026.)
#[test]
fn a_value_that_no_alternative_names_ends_the_program() {
    let fields = "| a (n : Nat) | b (m n : Nat) | c | d (n : Nat) | e";
    let arms = "| .a n => n | .b m n => m + n | .c => 100 | .d n => 200 + n | .e => 300";
    let mixed = [
        (".e", "(.a 1)", ".c", ".e"),
        ("(.d 1)", ".c", "(.b 2 3)", "(.d 4)"),
        ("(.d 1)", "(.b 2 3)", "(.a 4)", "(.d 5)"),
        (".e", "(.a 1)", "(.b 2 3)", ".e"),
        ("(.d 1)", ".e", ".c", "(.d 2)"),
    ];
    let enumeration = "| a | b | c | d | e";
    let numbers = "| .a => 1 + n | .b => 2 + n | .c => 100 + n | .d => 200 + n | .e => 300 + n";
    let numbered = [
        (".a", ".c", ".b", ".e"),
        (".a", ".e", ".b", ".b"),
        (".c", ".a", ".b", ".d"),
    ];
    let programs = (mixed.map(|p| (fields, arms, p)).into_iter())
        .chain(numbered.map(|p| (enumeration, numbers, p)));
    let of = |ctors: &str, arms: &str, declared: &str, set: &str, other: &str, more: &str| {
        format!(
            "inductive K where\n  {ctors}\n\
             @[noinline] opaque k : K := {declared}\n\
             def given : IO K := return {set}\n\
             attribute [init given] k\n\
             @[noinline] def give (n : Nat) : K := match n with | 0 => k | 1 => {other} | _ => {more}\n\
             @[noinline] def use (n : Nat) : Nat := match give n with\n  {arms}\n\
             def main (args : List String) : IO Unit := do\n  \
               IO.println s!\"{{use (args.length + 1)}} {{use (args.length + 2)}}\"\n  \
               (← IO.getStdout).flush\n  \
               IO.println s!\"{{use args.length}}\"\n"
        )
    };
    for (i, (ctors, arms, (declared, set, other, more))) in programs.enumerate() {
        let src = of(ctors, arms, declared, set, other, more);
        let [want, got] = reference_and_ir_outcomes(&format!("left-out-{i}"), &src);
        let first = want.1.lines().next().expect("the values that are named");
        assert_ne!(got.0, Some(0), "{src}");
        assert_eq!(got.1, format!("{first}\n"), "{src}");
        assert!(got.2.contains("incomplete case"), "{got:?}\n{src}");
    }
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
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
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
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let search: Vec<PathBuf> = vec![lib, sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let object = dir.join("Main.o");
    slean_ir::exe_object::module_object(
        &slean_ir::name::Name::from_dotted("Main"),
        &search,
        &object,
        None,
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
    two_module_outcomes_and(tag, other, main, &|_, _| {})
}

/// [`two_module_outcomes`]; `look` is given `Main`'s C and its object.
fn two_module_outcomes_and(
    tag: &str,
    other: &str,
    main: &str,
    look: &dyn Fn(&str, &[u8]),
) -> [Option<(Option<i32>, String, String)>; 2] {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    run(users_command(sysroot.join("bin").join("lake"))
        .arg("build")
        .current_dir(&dir)
        .env("PATH", &path)
        .env_remove("LEAN_PATH"));
    let build = dir.join(".lake").join("build");
    let search = vec![
        build.join("lib").join("lean"),
        sysroot.join("lib").join("lean"),
    ];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let exe = dir.join("tmain");
    let mut link = Command::new(sysroot.join("bin").join("leanc"));
    link.arg("-o").arg(&exe).env("PATH", &path);
    for m in ["Main", "Other"] {
        let object = dir.join(format!("{m}.o"));
        slean_ir::exe_object::module_object(
            &slean_ir::name::Name::from_dotted(m),
            &search,
            &object,
            None,
        )
        .unwrap();
        link.arg(&object);
    }
    run(&mut link);
    let c = std::fs::read_to_string(build.join("ir").join("Main.c")).unwrap();
    look(&c, &std::fs::read(dir.join("Main.o")).unwrap());
    let limit = std::time::Duration::from_secs(20);
    let outcomes = [
        outcome_within(&build.join("bin").join("tmain"), &[], limit),
        outcome_within(&exe, &[], limit),
    ];
    let _ = std::fs::remove_dir_all(&dir);
    outcomes
}

/// spec 015 FR23: a program's function has the code of small functions of the modules that it imports in the place of its calls, and what those call in turn, too. Calls stay where the other
/// module's code, or that of what it calls, names what this object can't: a closed term, which is local to that one's, a constant, C code of a package's, and what the C library or Lean's own library gives by a name that C code can have. So do calls of `Lean`'s functions, in whose place slean's library has Rust,
/// of those that the library's own code asks the runtime for, and of one that calls itself. One that gives a closure to another function brings a copy of that one along (spec 046 FR7), where there's one to be made, or that one itself; and what the code needs besides comes along
/// by a name of this object's own, so that it asks for no function of another module that it wouldn't ask for without that code.
#[test]
fn the_code_of_imports_takes_the_place_of_calls() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-of-imports-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let deep = "@[noinline] def deep (n : Nat) : Nat := n * 3 + 1\n";
    let other = "import Deep
@[noinline] def small (n : Nat) : Nat := deep n + deep (n + 1)
@[noinline] def closed (xs : List Nat) : List Nat := xs ++ List.range 3
@[extern \"own_add\"] opaque add : UInt32 → UInt32
@[noinline] def calls_c (n : UInt32) : UInt32 := add n + 1
@[noinline] def calls_itself (n : Nat) : Nat := if n = 0 then 1 else calls_itself (n / 2) * 2
@[noinline, nospecialize] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] def closes (xs ys : List String) : Bool := decide (xs = ys)
@[noinline] def captures (n m : Nat) : Nat := twice (n + · * 2) m
@[noinline, nospecialize] def keeps (f : DecidableEq String) (n : Nat) : List (DecidableEq String) := List.replicate n f
@[noinline] def gives (n : Nat) : Nat := (keeps inferInstance n).length
@[noinline] def limit : Nat := 2 ^ 70
@[noinline] def limited (n : Nat) : Bool := n < limit
@[noinline] def below (n : Int) : Int := n - 7
@[noinline] partial def turns (n m : Nat) : Nat := if m = 0 then n else turns (m * 2) (n / 2)
@[noinline] def turned (n : Nat) : Nat := turns n 3 + 1
@[noinline] def sine (x : Float) : Float := Float.sin x * x
@[noinline] def root (x : Float) : Float := Float.sqrt x * x
@[noinline] def failed (s : String) : String := toString (IO.userError s)
";
    let main = "import Other
import Lean.LocalContext
@[noinline] def a (n : Nat) : Nat := small n
@[noinline] def b (xs : List Nat) : List Nat := closed xs
@[noinline] def c (n : UInt32) : UInt32 := calls_c n
@[noinline] def d (n : Nat) : Nat := calls_itself n
@[noinline] def e (d : Lean.LocalDecl) : Bool := d.isLet
@[noinline] def f (n : Nat) : String := n.repr
@[noinline] def g (n m : Nat) : Bool := n.testBit m
@[noinline] def h (n : Nat) (xs ys : List String) : Nat := if closes xs ys then captures n 3 else gives n
@[noinline] def i (n : Nat) : Bool := limited n
@[noinline] def j (n : Int) : Int := below n
@[noinline] def k (n : Nat) : Nat := turned n
@[noinline] def l (x : Float) (s : String) : Float × Float × String := (sine x, root x, failed s)
";
    for (m, text) in [("Deep", deep), ("Other", other), ("Main", main)] {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
    }
    let object = dir.join("Main.o");
    let name = slean_ir::name::Name::from_dotted("Main");
    slean_ir::exe_object::module_object(&name, &search, &object, None).unwrap();
    // (`turned` calls a function that calls itself: that one is here, too. `gives` hands a closure to one that keeps it. And `below` has the number that its closed term is.)
    for gone in [
        "l_small",
        "l_deep",
        "l_captures",
        "l_closes",
        "l_turned",
        "l_turns",
        "l_below",
        "l_gives",
        "l_keeps",
    ] {
        assert!(!names_symbol(&object, gone), "{gone}");
    }
    assert!(names_symbol(&object, "l_turns___slean__here$"));
    let stay = [
        "l_closed",
        "l_calls__c",
        "l_calls__itself",
        "l_Lean_LocalDecl_isLet",
        "l_Nat_reprFast",
        "l_Nat_testBit",
        "l_limited",
        "l_sine",
        "l_root",
        "l_failed",
    ];
    for stays in stay {
        assert!(names_symbol(&object, stays), "{stays}");
    }
    // (`d` calls the import's own, and so does whoever has `d`'s code: of the module's own functions there are no copies, which would call this object's `calls_itself`)
    assert!(!names_symbol(&object, "l_calls__itself___slean__here$"));
    // (what compares lists gets a closure that compares two strings: there's a copy for that one, and the closure itself stays what `gives` hands on. It's `List.beq` since Lean 4.35.0, and `List.hasDecEq` before)
    let symbols = symbol_names(&object);
    let compares = ["List_beq", "List_hasDecEq"];
    let of_lists = |s: &&String| compares.iter().any(|c| s.contains(c));
    let of_lists: Vec<&String> = symbols.iter().filter(of_lists).collect();
    assert!(!of_lists.is_empty(), "{symbols:?}");
    assert!(
        of_lists.iter().all(|s| s.contains("slean__spec")),
        "{of_lists:?}"
    );
    // (what it asks for of other modules is what its own code calls)
    let asked = asked_names(&object);
    let asked = asked.iter().filter(|s| s.starts_with("l_"));
    let asked: Vec<&str> = asked.map(String::as_str).collect();
    let mut may: Vec<&str> = stay.to_vec();
    may.sort_unstable();
    assert_eq!(asked, may);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR7, spec 015 FR23: an import's function that gives a closure to another one has its code in the place of a call, and the copy of that other one for the closure is this object's: the one
/// that it has already, where the module's own code gives the same closure to the same function; and none that nothing calls.
#[test]
fn the_code_of_imports_brings_copies_for_its_closures() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-brings-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let search = vec![dir.clone(), sysroot.join("lib").join("lean")];
    let other = "@[noinline, nospecialize] def count (d : DecidableEq String) : List String → String → Nat → Nat
  | [], _, n => n
  | x :: xs, y, n => count d xs y (match d x y with | isTrue _ => n + 1 | isFalse _ => n)
@[noinline] def both (xs : List String) (y : String) : Nat := count inferInstance xs y 0 + 1
@[noinline] def large (xs : List String) (y : String) : Nat :=
  let n := count inferInstance xs y 0
  (n * 3 + 1) * (n + 7) + (n * 5 + 2) * (n + 11) + (n * 13 + 3) * (n + 17) + (n * 19 + 4) * (n + 23)
";
    let calls = "@[noinline] def calls (xs : List String) (y : String) : Nat := both xs y * 3\n";
    let gives = "@[noinline] def gives (xs : List String) (y : String) : Nat := count inferInstance xs y 7\n";
    for (m, text) in [
        ("Other", other.to_string()),
        ("Calls", format!("import Other\n{calls}")),
        ("Two", format!("import Other\n{gives}{calls}")),
        // (`meta` code runs while others are compiled: it stays as small as it is)
        (
            "Meta",
            "import Other\nmeta def calls (xs : List String) (y : String) : Nat := both xs y * 3\n"
                .to_string(),
        ),
        // (what only calls another function gets small ones' code alone: `large` stays a call, and it's the import's own function that is called)
        (
            "Only",
            "import Other\n@[noinline] def only (xs : List String) (y : String) : Nat := large xs y\n"
                .to_string(),
        ),
    ] {
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &format!("{m}.olean"), &format!("{m}.lean")])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
    }
    for (m, n, gone) in [
        ("Calls", 1, &["l_both", "l_count"][..]),
        ("Two", 1, &["l_both", "l_count"]),
        ("Only", 0, &["l_count", "l_large___slean__here$"]),
        ("Meta", 0, &["l_count"]),
    ] {
        let object = dir.join(format!("{m}.o"));
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &object, None).unwrap();
        let symbols = symbol_names(&object);
        let copies: Vec<&String> = (symbols.iter())
            .filter(|s| s.contains("count") && s.contains("slean__spec"))
            .collect();
        assert_eq!(copies.len(), n, "{m}: {copies:?}");
        for gone in gone {
            assert!(!names_symbol(&object, gone), "{m}: {gone}: {symbols:?}");
        }
        assert_eq!(
            names_symbol(&object, "l_both"),
            m == "Meta",
            "{m}: {symbols:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR7, FR11: an import's function that the check refuses as it would be here stays a call, and the module is compiled from its IR all the same. Here it's one with a number that Lean's compiler
/// took out of it: more ways come to its last line than are gone through. (The function came along as it was, and read a closed term of the other module's, which no other object has.)
#[test]
fn an_imports_function_that_is_refused_as_it_would_be_here_stays_a_call() {
    let ways: String = (0..12)
        .map(|k| format!("  let x{k} := if b{k} then some a else none\n"))
        .collect();
    let list = |of: &str| (0..12).map(|k| format!("{of}{k}")).collect::<Vec<_>>();
    let (bs, xs) = (list("b").join(" "), list("x").join(", "));
    let given = ["(!b) b"; 6].join(" ");
    let other = format!(
        "@[noinline] def many ({bs} : Bool) (a : Array Nat) (n : Int) : List (Option (Array Nat)) × Int :=\n{ways}  ([{xs}], n - 7)
@[noinline] def small (b : Bool) (a : Array Nat) (n : Int) : Int :=
  let r := many {given} a n
  r.2 + r.1.length
"
    );
    let main = "import Other
def main (args : List String) : IO Unit := IO.println s!\"{small (args.length == 0) #[1, 2] (args.length + 3)}\"
";
    let [want, got] = two_module_outcomes("refused", &other, main);
    assert!(want.as_ref().is_some_and(|w| w.0 == Some(0)), "{want:?}");
    assert_eq!(got, want);
}

/// spec 015 FR23, FR126: an import's code in the place of a call copies no more than the call: it takes the row out of its slot before the row is changed. (It was put in as Lean's compiler gave it
/// at first, with the row's second count, and a program that goes through 20,000 rows of 20,000 numbers took 270 ms for 1.) Lean's own code finds the row shared.
#[test]
fn the_code_of_imports_copies_nothing_that_a_call_does_not() {
    let other = "@[noinline] def bumped (why : String) (a : Array (Array Nat)) (i : Nat) (h : i < a.size) : Array (Array Nat) :=
  a.set i ((dbgTraceIfShared why a[i]).push 1)
";
    let main = "import Other
@[noinline] def mine (why : String) (x : Array (Array Nat)) (i : Nat) : Array (Array Nat) := if h : i < x.size then bumped why x i h else x
def main (args : List String) : IO Unit := do
  let x := mine s!\"copied{args.length}\" #[Array.range (args.length + 3)] args.length
  IO.println s!\"{x}\"
";
    let [reference, got] = two_module_outcomes("copies", other, main).map(Option::unwrap);
    let said = "#[#[0, 1, 2, 1]]\n".to_string();
    assert_eq!((reference.0, &reference.1), (Some(0), &said));
    assert!(reference.2.contains("copied0"), "{}", reference.2);
    assert_eq!(got, (Some(0), said, String::new()));
}

/// spec 015 FR23: and a program with such code says what it says with stock Lean: what it takes apart of an import's objects, constants of the import that its code reads (one that an initializer
/// sets, too), two modules' private functions of one name, a loop behind a tail call into an import, and an error that the import's code throws.
#[test]
fn a_program_with_the_code_of_its_imports_runs_as_the_c_built_one() {
    let other = "structure State where
  n : Nat
  seen : List Nat
  isOdd : Bool
abbrev M := ExceptT String (StateM State)
initialize counter : IO.Ref Nat ← IO.mkRef 5
@[noinline] def table : Array Nat := (Array.range 10).map (· * 7)
private def step (s : State) (k : Nat) : State := { s with n := s.n + k, isOdd := !s.isOdd }
@[noinline] def tick (k : Nat) : M Unit := modify (step · k)
@[noinline] def look (i : Nat) : M Nat := do
  let s ← get
  if h : i < table.size then return table[i] + s.n else throw s!\"no {i} after {s.seen.length}\"
@[noinline] def see (k : Nat) : M Unit := modify fun s => { s with seen := k :: s.seen }
@[noinline] def count : IO Nat := counter.modifyGet fun n => (n, n + 1)
@[noinline] def next (n acc : Nat) (go : Nat → Nat → Nat) : Nat := if n = 0 then acc else go (n - 1) (acc + n % 3)
@[noinline] def half (x : Float) (c : Char) (b : UInt8) : Float × Char × UInt8 := (x / 2, c.toUpper, b * 3)
";
    let main = "import Other
private def step (s : State) (k : Nat) : State := { s with n := s.n * k }
def run1 (n : Nat) : M Nat := do
  for i in [0:n] do
    tick i; see (i * i)
    if i % 2 = 0 then modify (step · 2)
  let a ← look (n % 7)
  let b ← look (n - 3)
  return a + b
partial def loop (n acc : Nat) : Nat := next n acc loop
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [3, 7, 12, 16] do
    let (r, s) := (run1 (n + k)).run.run ⟨n, [], false⟩
    match r with
    | .ok v => IO.println s!\"{v} {s.n} {s.seen} {s.isOdd}\"
    | .error e => IO.println s!\"{e} {s.n} {s.isOdd}\"
  IO.println s!\"{loop (1000000 + k) 0} {← count} {← count}\"
  let (x, c, b) := half (3.5 + k.toFloat) 'q' 100
  IO.println s!\"{x} {c} {b}\"
";
    let [reference, got] = two_module_outcomes("imports", other, main);
    assert!(
        reference.as_ref().is_some_and(|r| r.0 == Some(0)),
        "{reference:?}"
    );
    assert_eq!(got, reference);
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

/// spec 048 FR5: new objects written into the cells a function frees: insertion into a red-black tree
/// (through join points), a list whose one branch rebuilds a node and whose other calls on, a value still
/// shared, cells with numbers, a loop that would overflow the stack were its call not its last act. Each
/// prints what the C-built program prints, but for `IO.getNumHeartbeats` (spec 015 FR2), which counts what is
/// allocated: no more than there, and for the tree, whose nodes Lean's compiler allocates anew, not a tenth of it.
#[test]
fn objects_written_into_freed_cells_run_as_the_c_built_ones() {
    const SRC: &str = r#"
inductive Color | red | black
inductive Tree
  | leaf
  | node (c : Color) (l : Tree) (k : Nat) (v : Bool) (r : Tree)
open Color Tree
@[inline] def balance1 (kv : Nat) (vv : Bool) (t : Tree) : Tree → Tree
  | node _ (node red l kx vx r₁) ky vy r₂ => node red (node black l kx vx r₁) ky vy (node black r₂ kv vv t)
  | node _ l₁ ky vy (node red l₂ kx vx r) => node red (node black l₁ ky vy l₂) kx vx (node black r kv vv t)
  | node _ l ky vy r => node black (node red l ky vy r) kv vv t
  | leaf => leaf
@[inline] def balance2 (t : Tree) (kv : Nat) (vv : Bool) : Tree → Tree
  | node _ (node red l kx₁ vx₁ r₁) ky vy r₂ => node red (node black t kv vv l) kx₁ vx₁ (node black r₁ ky vy r₂)
  | node _ l₁ ky vy (node red l₂ kx₂ vx₂ r₂) => node red (node black t kv vv l₁) ky vy (node black l₂ kx₂ vx₂ r₂)
  | node _ l ky vy r => node black t kv vv (node red l ky vy r)
  | leaf => leaf
def isRed : Tree → Bool | node red .. => true | _ => false
def ins : Tree → Nat → Bool → Tree
  | leaf, kx, vx => node red leaf kx vx leaf
  | node red a ky vy b, kx, vx =>
    if kx < ky then node red (ins a kx vx) ky vy b
    else if kx = ky then node red a kx vx b else node red a ky vy (ins b kx vx)
  | node black a ky vy b, kx, vx =>
    if kx < ky then (if isRed a then balance1 ky vy b (ins a kx vx) else node black (ins a kx vx) ky vy b)
    else if kx = ky then node black a kx vx b
    else if isRed b then balance2 a ky vy (ins b kx vx) else node black a ky vy (ins b kx vx)
def blacken : Tree → Tree | node _ l k v r => node black l k v r | t => t
def fill : Nat → Tree → Tree | 0, t => t | n + 1, t => fill n (blacken (ins t ((n * 7919) % 1000) (n % 3 == 0)))
def sum : Tree → Nat | leaf => 0 | node c l k v r => sum l + (if v then k else 1) + (if isRed (node c leaf k v leaf) then 7 else 0) + sum r

inductive Item | nil | plain (n : UInt64) (b : UInt8) (next : Item) | wide (n m : UInt64) (next : Item)
  deriving Inhabited
@[noinline] def skip (n : UInt64) : Item → Item | .plain _ b next => .plain (n + 1) b next | x => x
partial def walk : Item → Item
  | .plain n b (.plain m c next) =>
    match skip n next with
    | .plain k d rest => if k % 3 == 0 then .plain (n * 2) (b + d) (walk rest) else .plain m c (.plain (n + k) d (walk rest))
    | .wide k l rest => .wide l (k + n) (walk rest)
    | .nil => .plain n c .nil
  | .plain n b next => .plain (n + 1) b (walk next)
  | .wide n m next => .wide m n (walk next)
  | .nil => .nil
def items : Nat → Item | 0 => .nil | n + 1 => if n % 5 == 0 then .wide n.toUInt64 7 (items n) else .plain (3 * n.toUInt64) n.toUInt8 (items n)
def total : Item → UInt64 | .nil => 0 | .plain n b next => n + b.toUInt64 + 3 * total next | .wide n m next => n - m + 5 * total next

structure S where (a b : Nat) (n : UInt64)
def loop : Nat → S → S | 0, s => s | n + 1, ⟨a, b, k⟩ => loop n (if k % 2 == 0 then ⟨b, a + 1, k + 1⟩ else ⟨a, b, k + 3⟩)

def count (what : String) (f : Unit → Nat) : IO Unit := do
  let a ← IO.getNumHeartbeats
  let r := f ()
  if r == 1 then IO.println "one"
  let b ← IO.getNumHeartbeats
  IO.println s!"{what}: {r}, {b - a} heartbeats"

def main (args : List String) : IO Unit := do
  let n := args.length
  count "a tree" fun _ => sum (fill (3000 + n) .leaf)
  let t := fill (500 + n) .leaf
  count "a shared tree" fun _ => sum (ins t 1001 true) + 2 * sum t
  count "items" fun _ => (total (walk (items (400 + n)))).toNat
  let xs := items (40 + n)
  count "shared items" fun _ => (total (walk xs) + total xs).toNat
  count "a loop" fun _ => let s := loop (1000000 + n) ⟨n + 1, 2, 3⟩; s.a + s.b + s.n.toNat
"#;
    // (a process of its own, whose log is read)
    if std::env::var_os("SLEAN_LOG").is_none() {
        let out = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "--nocapture", "--test-threads=1"])
            .arg("objects_written_into_freed_cells_run_as_the_c_built_ones")
            .env("SLEAN_LOG", "jit")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{said}");
        for f in ["ins", "walk"] {
            let reuses = |l: &str| l.starts_with(&format!("reuse: {f}: ")) && l.ends_with(" cells");
            let log: Vec<&str> = said.lines().filter(|l| l.starts_with("reuse")).collect();
            assert!(log.iter().any(|l| reuses(l)), "{f} reuses no cell: {log:?}");
        }
        return;
    }
    let outcomes = reference_and_ir_outcomes("cells", SRC);
    let [want, got] = &outcomes;
    assert_eq!(want.0, Some(0), "the reference program: {want:?}");
    let [(said, counts), (ours, fewer)] = [want, got].map(|(code, out, err)| {
        let lines = out.lines().map(|l| l.rsplit_once(", ").expect(out));
        let (said, counts): (Vec<&str>, Vec<&str>) = lines.unzip();
        let count = |c: &str| c.strip_suffix(" heartbeats").unwrap().parse().unwrap();
        let counts: Vec<u64> = counts.into_iter().map(count).collect();
        ((code, said, err), counts)
    });
    assert_eq!(ours, said);
    assert!(counts.len() == 5 && fewer.len() == 5, "{outcomes:?}");
    assert!(
        fewer.iter().zip(&counts).all(|(f, c)| f <= c),
        "{outcomes:?}"
    );
    assert!(fewer[0] * 10 < counts[0], "{outcomes:?}");
}

/// spec 046 FR7: functions of 1 to 20 parameters after a function `g`, called with a known `g`, and handed on by
/// another one inside a closure that Lean's runtime calls: it passes more than 16 arguments as one array, and
/// the copy made for `g` must take them so exactly when it is a wrapper; and functions of as many parameters
/// that are the known one themselves. Each kind of parameter (owned, borrowed,
/// numbers of three sizes, erased) is in each position around the limit, `g` a function itself or a wrapper.
/// (A copy was named after `g`'s function: a wrapper's name for a function that was none ended the compiler,
/// and the other way round the program read memory that wasn't an argument.)
#[test]
fn copies_for_known_closures_take_their_parameters_as_what_they_copy() {
    // The type of a parameter, an argument that tells `k` and its position `#`, and how the parameter is shown.
    const KINDS: [(&str, &str, &str); 7] = [
        ("Nat", "(k + #)", "{x#}"),
        ("@& List Nat", "[k, #]", "{x#}"),
        ("Bool", "(k == #)", "{x#}"),
        ("UInt64", "(k.toUInt64 * 1000 + #)", "{x#}"),
        ("Float", "(k.toFloat + #)", "{x#}"),
        ("UInt8", "(k.toUInt8 + #)", "{x#}"),
        ("Type", "(Fin #)", ""),
    ];
    let mut src = String::from(
        r#"@[noinline] def owned (a b : List Nat) : List Nat := (1 :: a).reverseAux b
@[noinline] def borrowed (a : @& List Nat) (b : List Nat) : List Nat := a.length :: b
abbrev G := List Nat → List Nat → List Nat
"#,
    );
    let mut main =
        String::from("def main (args : List String) : IO Unit := do\n  let k := args.length + 1\n");
    let shapes = (1..=20).flat_map(|n| (0..KINDS.len()).map(move |s| (n, s)));
    let shapes = shapes.filter(|&(n, s)| (15..=18).contains(&n) || s == n % KINDS.len());
    for (n, s) in shapes {
        let kinds: Vec<(usize, _)> = (0..n).map(|i| (i, KINDS[(i + s) % KINDS.len()])).collect();
        let each = |f: &dyn Fn(usize, (&str, &str, &str)) -> String| -> Vec<String> {
            kinds.iter().map(|&(i, k)| f(i, k)).collect()
        };
        let of = |text: &str, i: usize| text.replace('#', &i.to_string());
        let params = each(&|i, k| format!("(x{i} : {})", k.0)).join(" ");
        let types = each(&|_, k| k.0.trim_start_matches("@& ").to_string()).join(" → ");
        let args = each(&|i, k| of(k.1, i)).join(" ");
        let shown = each(&|i, k| of(k.2, i)).join(" ");
        let f = format!("f{n}_{s}");
        src += &format!(
            "@[noinline] def {f} (g : G) {params} : String := s!\"{{g [7] [8]}} {shown}\"\n\
             @[noinline] def all_{f} (k : Nat) (l : List ({types} → String)) : List String := l.map fun h => h {args}\n\
             @[noinline] def on_{f} (g : G) (k : Nat) : List String := all_{f} k [{f} g, {f} g]\n\
             @[noinline] def alone_{f} {params} : String := s!\"{shown}\"\n\
             @[noinline] def twice_{f} (h : {types} → String) (k : Nat) : String := h {args} ++ h {args}\n"
        );
        src += &format!("def run_{f} (k : Nat) : IO Unit := do\n");
        main += &format!("  run_{f} k\n");
        for g in ["owned", "borrowed"] {
            src += &format!("  IO.println s!\"{f} {{{f} {g} {args}}} {{on_{f} {g} k}}\"\n");
        }
        src += &format!(
            "  IO.println s!\"{f} {{twice_{f} alone_{f} k}} {{(Task.spawn fun _ => twice_{f} alone_{f} k).get}}\"\n"
        );
    }
    let [want, got] = reference_and_ir_outcomes("copies", &(src + &main));
    assert!(
        want.0 == Some(0) && want.1.lines().count() == 132,
        "{want:?}"
    );
    assert_eq!(got, want);
}

/// spec 046 FR7: a file's own functions keep their names when the copies made for known closures would have them,
/// and two copies that would have one are not one: the calls of each go where they did. (A call of another module's
/// `use._slean_spec_0.owned` called the copy of that name: a program printed something else than stock Lean's.) And
/// another module's function that would have a copy's name in this object, as the last one here, stays a call.
#[test]
fn a_function_with_the_name_of_a_copy_is_still_called() {
    let other = r#"abbrev G := List Nat → List Nat → List Nat
@[noinline] def owned (a b : List Nat) : List Nat := (1 :: a).reverseAux b
@[noinline] def borrowed (a : @& List Nat) (b : List Nat) : List Nat := a.length :: b
@[noinline] def borrowed._boxed._copy (a b : List Nat) : List Nat := 77 :: a.reverseAux b
@[noinline] def use (f : G) (k : Nat) : List Nat := f [k] (f [k + 1] [])
@[noinline] def use._slean_spec_0.owned (k : Nat) : List Nat := [k, 99]
@[noinline] def both (f g : G) (k : Nat) : List Nat := f [k] (g [k + 1] [])
@[noinline] def both._slean_spec_0.owned (g : G) (k : Nat) : List Nat := g [k] [98]
@[noinline] def owned._slean_here (a b : List Nat) : List Nat := (2 :: a).reverseAux b
@[noinline] def last (k : Nat) (f : G) : List Nat := f [k] (f [k + 1] [])
@[noinline] def last._slean_here._slean_spec_1.owned (k : Nat) : List Nat := [k, k]
"#;
    let main = r#"import Other
def main (args : List String) : IO Unit := do
  let k := args.length + 3
  IO.println s!"{use owned k} {use._slean_spec_0.owned k}"
  IO.println s!"{use borrowed k} {use borrowed._boxed._copy k}"
  IO.println s!"{both owned borrowed k} {both._slean_spec_0.owned borrowed k}"
  IO.println s!"{last k owned._slean_here} {last._slean_here._slean_spec_1.owned k}"
"#;
    let [want, got] = two_module_outcomes("copynames", other, main);
    assert!(want.is_some());
    assert_eq!(got, want);
}

/// spec 046 FR7: the copies made for known closures are the object's own: another module's function that is exported as a
/// copy's symbol is called where it is meant. (A call of `other` ran the copy, and a program printed something else than
/// stock Lean's.) A copy has parameters: `only`, which takes the closure alone, has none, and its module's object is
/// written all the same.
#[test]
fn a_copy_is_not_another_modules_function() {
    let other = r#"@[noinline] def times3 (n : Nat) : Nat := n * 3
@[export l_twice___slean__spec__0_times3, noinline] def other (n : Nat) : Nat := n + 7
@[export l_twice___slean__spec__0_times3___boxed___copy, noinline] def another (n : Nat) : Nat := n + 8
"#;
    let main = r#"import Other
set_option compiler.extract_closed false
@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] def nine (n : Nat) : Nat := twice times3 n
@[noinline] def only (f : Nat → Nat) : Nat := f 3 + f 4
@[noinline] def usesOnly (n : Nat) : Nat := only times3 + n
def main (args : List String) : IO Unit := do
  let k := args.length + 3
  IO.println s!"{nine k} {other k} {another k} {usesOnly k}"
"#;
    let [want, got] = two_module_outcomes("copysymbols", other, main);
    assert!(want.is_some());
    assert_eq!(got, want);
}

/// spec 046 FR7: an object asks the linker for no function or constant of another module that the module's C doesn't ask for, whatever code of others is in it: C code that the object is linked with may have one of
/// that name, which the program has never called. What the copies of `twice` and `List.mergeSort` call is in the object, too. (They asked for `deep` and for Lean's `splitRevInTwo`, and a package with C functions of
/// these names had `native_decide` prove `False`.) One that reads a constant of its module's stays a call, as does one whose name here is taken. What only the module's initializer runs is asked for.
#[test]
fn an_object_asks_for_what_its_c_asks_for() {
    let other = r#"@[noinline] def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 2
@[noinline, nospecialize] def times (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => deep n
  | k + 1, n => f (times f k n)
initialize base : Nat ← return 40
@[noinline, nospecialize] def based (f : Nat → Nat) (n : Nat) : Nat := f (f (base + n))
@[noinline] def named (n : Nat) : Nat := n * 5 + 1
@[noinline] def named._slean_here (n : Nat) : Nat := n + 1000
@[noinline, nospecialize] def names (f : Nat → Nat) (n : Nat) : Nat := f (named n)
def mkCounter : IO (IO.Ref Nat) := IO.mkRef 5
"#;
    let main = r#"import Other
@[init mkCounter] opaque counter : IO.Ref Nat
@[noinline] def less (a b : Nat) : Bool := a % 5 < b % 5
@[noinline] def sorted (n : Nat) : List Nat := (List.range n).mergeSort less
@[noinline] def closed (n : Nat) : Nat := times (· + 1) 2 n
@[noinline] def read (n : Nat) : Nat := based (· + 2) n
@[noinline] def taken (n : Nat) : Nat := names (· + 3) n
def main (args : List String) : IO Unit := do
  let k := args.length + 3
  counter.modify (· + k)
  IO.println s!"{closed k} {read k} {taken k} {sorted (k * 3)} {← counter.get}"
"#;
    let asks_for_no_more = |c: &str, object: &[u8]| {
        use object::{Object, ObjectSymbol};
        let file = object::File::parse(object).unwrap();
        let name = |s: object::Symbol| s.name().unwrap().trim_start_matches('_').to_string();
        let of_c: std::collections::BTreeSet<&str> = c
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .collect();
        let asked = file.symbols().filter(|s| s.is_undefined()).map(name);
        // (this process is on stock Lean's library, which has a wrapper alone of each inline function of `lean.h`: slean's has the function)
        let asked =
            asked.filter(|s| slean_base::symbol::is_a_modules(s) && !s.ends_with("___boxed"));
        let more: Vec<String> = asked.filter(|s| !of_c.contains(&**s)).collect();
        assert_eq!(more, Vec::<String>::new());
        let has = |part: &str| file.symbols().any(|s| name(s).contains(part));
        assert!(has("times___slean__here___slean__spec__0") && has("deep___slean__here"));
        assert!(has("splitRevAt_go___redArg___slean__here") && !has("based___slean__here"));
        assert!(!has("names___slean__here"));
    };
    let [want, got] = two_module_outcomes_and("asks", other, main, &asks_for_no_more);
    let says = "8 47 19 [5, 0, 6, 1, 7, 2, 8, 3, 4] 8\n".to_string();
    assert_eq!(want, Some((Some(0), says, String::new())));
    assert_eq!(got, want);
}

/// spec 046 FR18: a closure that a function makes, holding something, and uses once isn't made, also where it's given to another module's function: that one and what it hands the closure on to are copied
/// for it. Where it's kept, or that function reads a constant of its module's, it's made as before. The function has the name that it's exported by.
#[test]
fn a_closure_used_once_is_not_made() {
    let other = r#"@[noinline, nospecialize] def pick (f : Nat → Nat) (n : Nat) : Nat := if n % 2 = 0 then f n else n
@[noinline, nospecialize] def on (f : Nat → Nat) (n : Nat) : Nat := pick f (n / 2) + 1
@[noinline, nospecialize] def keep (f : Nat → Nat) (n : Nat) : List (Nat → Nat) := [f, f, fun k => f (k + n)]
@[noinline] def mixed (a b n : Nat) : Nat := a * 100 + b * 10 + n
initialize base : Nat ← return 40
@[noinline, nospecialize] def based (f : Nat → Nat) (n : Nat) : Nat := f (base + n)
"#;
    let main = r#"import Other
@[noinline] def used (a b n : Nat) : Nat := on (mixed a b) n
@[noinline] def kept (a b n : Nat) : List Nat := (keep (mixed a b) n).map (· 5)
@[noinline] def read (a b n : Nat) : Nat := based (mixed a b) n
@[noinline, nospecialize] def own (n : Nat) (f : Nat → Nat) : Nat := if n = 0 then 1 else f n
@[export both_by_name, noinline] def both (a b n : Nat) : Nat := own n (mixed a b) + own (n + 1) (mixed b a)
def main (args : List String) : IO Unit := do
  let k := args.length + 2
  IO.println s!"{used k 1 (k + 2)} {used 1 k (k + 4)} {kept k 1 k} {read k 1 k} {both k 1 k}"
"#;
    let looks = |_: &str, object: &[u8]| {
        let file = object::File::parse(object).unwrap();
        // (none of them makes anything else)
        let makes_one = |f: &str| {
            let names = named_by(&file, f);
            names.iter().any(|s| s.starts_with("lean_alloc"))
        };
        let made = [
            "lp_twopkg_used",
            "both_by_name",
            "lp_twopkg_kept",
            "lp_twopkg_read",
        ];
        let made = made.map(makes_one);
        assert_eq!(made, [false, false, true, true]);
    };
    let [want, got] = two_module_outcomes_and("used-once", other, main, &looks);
    let says = "213 4 [215, 215, 217] 252 335\n".to_string();
    assert_eq!(want, Some((Some(0), says, String::new())));
    assert_eq!(got, want);
}

/// spec 046 FR7: a copy for a known closure changes a row of an array in the row's place, as the function does that it's a copy of: one of the module's own, one of an import's, and one that comes along with that.
/// Lean's own code finds each row shared.
#[test]
fn a_copy_copies_nothing_that_its_function_does_not() {
    let other = r#"@[noinline] def changed (why : String) (a : Array (Array Nat)) (i x : Nat) : Array (Array Nat) :=
  if h : i < a.size then a.set i ((dbgTraceIfShared why a[i]).push x) else a
@[noinline, nospecialize] def along (f : Nat → Nat) (why : String) : Nat → Array (Array Nat) → Array (Array Nat)
  | 0, a => a
  | i + 1, a => along f why i (changed why a i (f i))
@[noinline, nospecialize] def imports (f : Nat → Nat) (why : String) : Nat → Array (Array Nat) → Array (Array Nat)
  | 0, a => a
  | i + 1, a => let x := f i; imports f why i (if h : i < a.size then a.set i ((dbgTraceIfShared why a[i]).push x) else a)
"#;
    let main = r#"import Other
@[noinline, nospecialize] def own (f : Nat → Nat) : Nat → Array (Array Nat) → Array (Array Nat)
  | 0, a => a
  | i + 1, a => let x := f i; own f i (if h : i < a.size then a.set i ((dbgTraceIfShared "own" a[i]).push x) else a)
def rows (n : Nat) : Array (Array Nat) := #[Array.range (n + 2), Array.range n]
def main (args : List String) : IO Unit := do
  let k := args.length
  IO.println s!"{own (· + 7) (k + 2) (rows k)} {imports (· + 8) "imports" (k + 2) (rows (k + 1))} {along (· + 9) "along" (k + 2) (rows (k + 2))}"
"#;
    let has_the_copies = |_: &str, object: &[u8]| {
        use object::{Object, ObjectSymbol};
        let file = object::File::parse(object).unwrap();
        let has = |f: &str| {
            let mut names = file.symbols().filter_map(|s| s.name().ok());
            names.any(|s| s.contains(f) && s.contains("___slean__spec__0"))
        };
        let all: Vec<&str> = file.symbols().filter_map(|s| s.name().ok()).collect();
        assert!(
            has("l_own") && has("l_imports") && has("l_along"),
            "{all:?}"
        );
    };
    let [want, got] =
        two_module_outcomes_and("in-place", other, main, &has_the_copies).map(Option::unwrap);
    let says = "#[#[0, 1, 7], #[8]] #[#[0, 1, 2, 8], #[0, 9]] #[#[0, 1, 2, 3, 9], #[0, 1, 10]]\n"
        .to_string();
    assert_eq!((want.0, &want.1), (Some(0), &says));
    for f in ["own", "imports", "along"] {
        assert!(want.2.contains(f), "{}", want.2);
    }
    assert_eq!(got, (Some(0), says, String::new()));
}

/// spec 046 FR7: a call that hands on a known closure and whose result is returned at once stays a jump: 60 million of
/// them run on Lean's stack of 1 GiB, which holds half as many frames of the smallest kind. (The closure was released
/// behind the call, and the process ended with a stack overflow.) `pong` is too long to be put into `ping`.
#[test]
fn a_tail_call_that_hands_on_a_closure_is_a_jump() {
    let src = r#"set_option compiler.extract_closed false
@[noinline] def h3 (n : UInt64) : UInt64 := n * 3 % 1000
@[noinline] def mix (a b : UInt64) : UInt64 := a * 31 + b
mutual
@[noinline] partial def ping (n acc : UInt64) : UInt64 := if n == 0 then acc else pong h3 n acc
@[noinline] partial def pong (f : UInt64 → UInt64) (n acc : UInt64) : UInt64 :=
  if n == 77777777777 then
    let a := mix acc (f n); let a := mix a (f (n + 1)); let a := mix a (f (n + 2)); let a := mix a (f (n + 3))
    let a := mix a (f (n + 4)); let a := mix a (f (n + 5)); let a := mix a (f (n + 6)); let a := mix a (f (n + 7))
    a
  else ping (n - 1) (mix acc (f n))
end
def main (args : List String) : IO Unit :=
  IO.println s!"{ping (60000000 + args.length.toUInt64) 0}"
"#;
    let [want, got] = reference_and_ir_outcomes("handson", src);
    assert_eq!(want.0, Some(0), "{want:?}");
    assert_eq!(got, want);
}

/// spec 046 FR3: a wrapper of more than 16 parameters takes them as one array, and has no internal entry
/// that returns its constructor in registers. `f`'s is called by its name, as `g` is made for the known
/// `f`, and `g` takes its result apart. It is no small function, so it is not put into `g`, and `f` is, so its
/// constructor is made in the wrapper. (The wrapper got such an entry, `g` passed it 18 arguments where it
/// takes one, and the compiler ended.)
#[test]
fn a_wrapper_taking_an_array_returns_its_constructor_in_memory() {
    let words = 4..12;
    let ty = |i: usize| ["Nat", "UInt64"][usize::from(words.contains(&i))];
    let each =
        |f: &dyn Fn(usize) -> String, sep: &str| (0..18).map(f).collect::<Vec<_>>().join(sep);
    let params = each(&|i| format!("(a{i} : {})", ty(i)), " ");
    let types = each(&|i| ty(i).to_string(), " → ");
    let sum = each(
        &|i| {
            format!(
                "a{i}{} * {}",
                [".toNat", ""][usize::from(ty(i) == "Nat")],
                i + 1
            )
        },
        " + ",
    );
    let args = each(
        &|i| {
            format!(
                "(k{} + {i})",
                ["", ".toUInt64"][usize::from(ty(i) != "Nat")]
            )
        },
        " ",
    );
    let names = each(&|i| format!("a{i}"), " ");
    let src = format!(
        "@[noinline] def sum {params} : Nat := {sum}\n\
         @[noinline] def f {params} : Option Nat := some (sum {names})\n\
         @[noinline] def g (h : {types} → Option Nat) (k : Nat) : Nat :=\n  \
           match h {args} with | some s => s + 1 | none => 0\n\
         def main (args : List String) : IO Unit :=\n  \
           IO.println s!\"{{g f args.length}} {{g f (args.length + 5)}}\"\n"
    );
    let [want, got] = reference_and_ir_outcomes("array-entry", &src);
    assert_eq!(want.1, "1939 2794\n");
    assert_eq!(got, want);
}

/// spec 035 FR49: a program starts with all of `Lean` initialized where Lean's compiler has it so, and only there: the C and the IR
/// of a module ask for the same of the two functions, for each way that a module can import another one. `meta import Lean`, for a macro,
/// made a program take 60 ms to start where stock Lean's takes 2.
#[test]
fn a_program_initializes_lean_where_its_c_does() {
    let Ok(sysroot) = slean_test_env::stock_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-ir-exe-uses-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let json = "Lean.Data.Json.Basic";
    // Modules that import one of `Lean`'s, and ones that import these.
    let mut modules: Vec<(String, String)> = [
        ("Plain", format!("module\nimport {json}\n")),
        ("Public", format!("module\npublic import {json}\n")),
        ("Meta", format!("module\nmeta import {json}\n")),
        ("MetaPublic", format!("module\npublic meta import {json}\n")),
        ("Outside", format!("import {json}\n")),
        ("OutsideMeta", "import Meta\n".to_string()),
    ]
    .map(|(m, text)| (m.to_string(), text))
    .to_vec();
    for how in ["", "public ", "meta ", "public meta ", "all", "meta all"] {
        for m in ["Plain", "Public", "Meta", "MetaPublic"] {
            let (before, all) = match how.strip_suffix("all") {
                Some(before) => (before, "all "),
                None => (how, ""),
            };
            let name = format!("M_{}{m}", how.replace(' ', "_"));
            modules.push((name, format!("module\n{before}import {all}{m}\n")));
        }
    }
    let search: Vec<PathBuf> = vec![dir.clone(), sysroot.join("lib").join("lean")];
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    let mut all = 0;
    for (m, imports) in &modules {
        let public = match imports.starts_with("module") {
            true => "public ",
            false => "",
        };
        let text = format!("{imports}{public}def {m}.x : Nat := 1\n");
        std::fs::write(dir.join(format!("{m}.lean")), text).unwrap();
        let [olean, c, lean] = ["olean", "c", "lean"].map(|x| format!("{m}.{x}"));
        run(Command::new(sysroot.join("bin").join("lean"))
            .args(["-o", &olean, "-c", &c, &lean])
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
        let object = dir.join(format!("{m}.o"));
        let name = slean_ir::name::Name::from_dotted(m);
        slean_ir::exe_object::module_object(&name, &search, &object, None)
            .unwrap_or_else(|e| panic!("{m}: {e}"));
        let c = std::fs::read_to_string(dir.join(c)).unwrap();
        let in_c = c.contains("lean_initialize();");
        assert_ne!(in_c, c.contains("lean_initialize_runtime_module();"), "{m}");
        let in_object = names_symbol(&object, "lean_initialize");
        assert_eq!(in_object, in_c, "{m}: {imports}");
        all += usize::from(in_c);
    }
    assert!(
        (8..=modules.len() - 8).contains(&all),
        "{all} of {}",
        modules.len()
    );
    let _ = std::fs::remove_dir_all(&dir);
}
