//! Ahead-of-time libraries of several modules (spec 015 FR8, FR13): a package of three modules
//! built by the reference Lake, compiled by `slean-ir aot` into a base library, the main module's
//! own library, and an overlay of one edited module, then run by `slean-ir run` with the libraries
//! loaded in order.

use std::path::PathBuf;
use std::process::Command;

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

/// The dynamic relocations of the shared library `lib` that name a symbol `lib` itself defines.
#[cfg(target_os = "linux")]
fn relocations_against_own_symbols(lib: &std::path::Path) -> Vec<String> {
    use cranelift_object::object::Endianness;
    use cranelift_object::object::read::elf::ElfFile64;
    use cranelift_object::object::read::{Object, ObjectSymbol, RelocationTarget};
    let data = std::fs::read(lib).unwrap();
    let f = ElfFile64::<Endianness>::parse(&*data).unwrap();
    let defined: std::collections::HashMap<_, String> = f
        .dynamic_symbols()
        .filter(|s| s.is_definition())
        .map(|s| (s.index(), s.name().unwrap_or("?").to_string()))
        .collect();
    let mut own = Vec::new();
    for (_, r) in f.dynamic_relocations().into_iter().flatten() {
        if let RelocationTarget::Symbol(i) = r.target()
            && let Some(name) = defined.get(&i)
        {
            own.push(name.clone());
        }
    }
    own
}

/// spec 015 FR13: a module's references to another module of the library (a function, a variable,
/// its initializer) are bound lazily, at their first use, and a library binds each object's
/// references to its own definitions when it is linked: loading it looks up none of its own
/// symbols but the heartbeat switch every object defines (preemptible, as before). spec 015 FR8:
/// an overlay loaded before the base still interposes, for the base's modules too: `Tpkg.B`, in
/// the base, calls the overlay's edited `Tpkg.f`.
#[test]
fn aot_libraries_bind_lazily_and_interpose() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-link-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Tpkg")).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "lakefile.toml",
        "name = \"tpkg\"\ndefaultTargets = [\"Main\"]\n\n[[lean_lib]]\nname = \"Tpkg\"\nglobs = [\"Tpkg.+\"]\n\n[[lean_lib]]\nname = \"Main\"\n",
    );
    // Module-system files: their initializers have phases (`runtime_`, `meta_`), which the
    // module's own initializer calls.
    let a = |body: &str| {
        format!(
            "module\n\n@[noinline] public def Tpkg.f (n : Nat) : Nat := {body}\npublic def Tpkg.c : String := String.join (List.replicate 3 \"ab\")\n"
        )
    };
    write("Tpkg/A.lean", &a("n + 1"));
    write(
        "Tpkg/B.lean",
        "module\n\npublic import Tpkg.A\n@[noinline] public def Tpkg.g (n : Nat) : String := s!\"{Tpkg.f n} {Tpkg.c}\"\n",
    );
    write(
        "Main.lean",
        "import Tpkg.B\ndef main : IO Unit := IO.println (Tpkg.g 5)\n",
    );
    let path = format!(
        "{}:{}",
        sysroot.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let lake_build = || {
        run(Command::new(sysroot.join("bin").join("lake"))
            .arg("build")
            .current_dir(&dir)
            .env("PATH", &path)
            .env_remove("LEAN_PATH"))
    };
    let lib = dir.join(".lake").join("build").join("lib").join("lean");
    let aot = |out: &str, so: &str, what: &[&str]| {
        run(Command::new(&slean_ir)
            .arg("aot")
            .arg("--lean-path")
            .arg(&lib)
            .args(["--jobs", "1", "--out"])
            .arg(dir.join(out))
            .arg("--lib")
            .arg(dir.join(so))
            .args(what)
            .env("LEAN_SYSROOT", &sysroot))
    };
    let main_olean = lib.join("Main.olean");
    let exec = |libs: &[&str]| {
        let mut cmd = Command::new(&slean_ir);
        cmd.arg("run");
        for l in libs {
            cmd.arg("--dynlib").arg(dir.join(l));
        }
        run(cmd.arg(&main_olean).env("LEAN_SYSROOT", &sysroot))
    };
    lake_build();
    // The package's modules but the main one, and the main module (named as `run` names it).
    aot("base", "base.so", &["--package", "tpkg", "Tpkg.B"]);
    let main_olean_s = main_olean.to_string_lossy().into_owned();
    aot("main", "main.so", &["--file", &main_olean_s]);
    // ELF: the library binds its own symbols at load (Mach-O libraries bind them when linked).
    #[cfg(target_os = "linux")]
    {
        let own = relocations_against_own_symbols(&dir.join("base.so"));
        assert!(own.is_empty(), "{own:?}");
    }
    assert_eq!(exec(&["main.so", "base.so"]), "6 ababab\n");
    // `Tpkg.f` edited: only `Tpkg.A` goes to the overlay, loaded before the base.
    write("Tpkg/A.lean", &a("n * 100"));
    lake_build();
    aot("overlay", "overlay.so", &["--package", "tpkg", "Tpkg.A"]);
    assert_eq!(exec(&["main.so", "overlay.so", "base.so"]), "500 ababab\n");
    // Without the overlay, the base's `Tpkg.f` (positive control of the interposition).
    assert_eq!(exec(&["main.so", "base.so"]), "6 ababab\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR33: object code builds its module's literals at their first use when no initializer
/// of the module ran: a plain program (one importing no `Lean`) never runs the initializer of a
/// shim of the functions slean's libleanshared lacks (spec 035 FR10), and its string literals were
/// null there (tests/compile/hashmap_mark_linear.lean crashed in `lean_mark_persistent` on the
/// all-Rust binary, Dec 16). Here a library's exported function is called without its module's
/// initializer having run.
#[test]
fn literals_are_built_at_first_use_without_the_initializer() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-lits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Lit.lean"),
        "@[noinline, export slean_test_aot_greet] def Lit.greet (s : String) : String := \"hello \" ++ s\n\
         @[noinline, export slean_test_aot_big] def Lit.big (n : Nat) : Bool :=\n  \
         n + 18446744073709551616 == 18446744073709551621\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .arg("-o")
        .arg(dir.join("Lit.olean"))
        .arg("Lit.lean")
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let olean = dir.join("Lit.olean").to_string_lossy().into_owned();
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(dir.join("lit.so"))
        .args(["--file", &olean])
        .env("LEAN_SYSROOT", &sysroot));
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    slean_ir::abi::load_library(&dir.join("lit.so")).expect("load the library");
    // Only the runtime's functions run (no initializer of Lean's libraries ran either).
    let greet = slean_ir::abi::lookup_symbol("slean_test_aot_greet");
    let big = slean_ir::abi::lookup_symbol("slean_test_aot_big");
    assert!(!greet.is_null() && !big.is_null(), "the exported functions");
    // SAFETY: `Lit.greet` takes and returns a string (its argument owned), `Lit.big` takes a
    // `Nat` and returns a `Bool`.
    let (s, b) = unsafe {
        type Greet = extern "C" fn(slean_ir::abi::Obj) -> slean_ir::abi::Obj;
        type Big = extern "C" fn(slean_ir::abi::Obj) -> u8;
        let greet: Greet = std::mem::transmute(greet);
        let big: Big = std::mem::transmute(big);
        let r = greet(slean_ir::abi::mk_string("world"));
        let s = String::from_utf8(slean_ir::abi::lean_string_bytes(r).to_vec()).unwrap();
        (s, big(slean_ir::abi::lean_box(5)))
    };
    // A string literal, and two numbers past 64 bits.
    assert_eq!(s, "hello world");
    assert_eq!(b, 1);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR2: a library's object charges the reference interpreter's boxing heartbeats of a
/// straight-line run with one call. `Hb.mix` runs five `UInt64` operations, each boxing two
/// arguments and a result in the interpreter (3 heartbeats): one call of its object's helper
/// charges 15, through the runtime's `lean_add_heartbeats`, which the library imports weakly (no
/// slean-ir entry: a library linked into an executable or loaded by another process has none),
/// or `lean_inc_heartbeat` 15 times where the runtime lacks it (Lean's, which the test loads):
/// ten calls charge exactly 150 heartbeats.
#[test]
fn a_librarys_straight_line_run_charges_its_heartbeats_at_once() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-hb-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Hb.lean"),
        "@[noinline, export slean_test_aot_mix] def Hb.mix (x : UInt64) : UInt64 :=\n  \
         ((x * (3 : UInt64) + (7 : UInt64)) ^^^ (x >>> (2 : UInt64))) * (5 : UInt64)\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .arg("-o")
        .arg(dir.join("Hb.olean"))
        .arg("Hb.lean")
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let olean = dir.join("Hb.olean").to_string_lossy().into_owned();
    let lib = dir.join("hb.so");
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(&lib)
        .args(["--file", &olean])
        .env("LEAN_SYSROOT", &sysroot));
    #[cfg(target_os = "linux")]
    {
        use cranelift_object::object::read::{Object, ObjectSymbol};
        let data = std::fs::read(&lib).unwrap();
        let f = cranelift_object::object::File::parse(&*data).unwrap();
        let imports: Vec<(String, bool)> = f
            .dynamic_symbols()
            .filter(|s| s.is_undefined())
            .filter_map(|s| s.name().ok().map(|n| (n.to_string(), s.is_weak())))
            .collect();
        assert!(
            imports.contains(&("lean_add_heartbeats".to_string(), true)),
            "{imports:?}"
        );
        assert!(
            !imports.iter().any(|(s, _)| s.starts_with("slean_ir_")),
            "{imports:?}"
        );
    }
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    slean_ir::abi::load_library(&lib).expect("load the library");
    let mix = slean_ir::abi::lookup_symbol("slean_test_aot_mix");
    // The runtime's `lean::get_num_heartbeats()` (C++: Lean's and slean's runtimes both export it).
    let count = slean_ir::abi::lookup_symbol("_ZN4lean18get_num_heartbeatsEv");
    assert!(!mix.is_null() && !count.is_null());
    // SAFETY: `Hb.mix` takes and returns a `UInt64`; `lean::get_num_heartbeats` takes nothing and
    // returns the thread's count.
    let (before, after, r) = unsafe {
        type Mix = extern "C" fn(u64) -> u64;
        type Count = extern "C" fn() -> usize;
        let mix: Mix = std::mem::transmute(mix);
        let read: Count = std::mem::transmute(count);
        let before = read();
        let mut x = 1u64;
        for _ in 0..10 {
            x = mix(x);
        }
        (before, read(), x)
    };
    let mut want = 1u64;
    for _ in 0..10 {
        want = ((want.wrapping_mul(3).wrapping_add(7)) ^ (want >> 2)).wrapping_mul(5);
    }
    assert_eq!(r, want);
    assert_eq!(after - before, 150);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR10: a call in tail position is a jump, as Lean's C is under a C compiler: `ping` and
/// `pong` (owned parameters: their IR calls each other in tail position, `let r := f s; ret r`)
/// call each other a million times on a thread of 512 KiB of stack, which a frame per call would
/// overflow.
#[test]
fn mutual_tail_calls_run_in_constant_stack() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-tail-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Tail.lean"),
        "structure Tail.S where\n  n : Nat\n  acc : Nat\n\n\
         mutual\n\
         partial def Tail.ping (s : Tail.S) : Nat :=\n  \
         if s.n == 0 then s.acc else Tail.pong { s with n := s.n - 1, acc := s.acc + 1 }\n\
         partial def Tail.pong (s : Tail.S) : Nat :=\n  \
         if s.n == 0 then s.acc else Tail.ping { s with n := s.n - 1, acc := s.acc + 2 }\n\
         end\n\n\
         @[export slean_test_tail_run] def Tail.run (n : Nat) : Nat := Tail.ping { n, acc := 0 }\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .arg("-o")
        .arg(dir.join("Tail.olean"))
        .arg("Tail.lean")
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let olean = dir.join("Tail.olean").to_string_lossy().into_owned();
    let lib = dir.join("tail.so");
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(&lib)
        .args(["--file", &olean])
        .env("LEAN_SYSROOT", &sysroot));
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    slean_ir::abi::load_library(&lib).expect("load the library");
    let run = slean_ir::abi::lookup_symbol("slean_test_tail_run") as usize;
    assert_ne!(run, 0, "the exported function");
    let n = 1_000_000usize;
    let r = std::thread::Builder::new()
        .stack_size(512 << 10)
        .spawn(move || {
            // SAFETY: `Tail.run` takes a `Nat` (owned) and returns one; small ones are boxed
            // scalars.
            unsafe {
                type Run = extern "C" fn(slean_ir::abi::Obj) -> slean_ir::abi::Obj;
                let run: Run = std::mem::transmute(run);
                slean_ir::abi::lean_unbox(run(slean_ir::abi::lean_box(n)))
            }
        })
        .unwrap()
        .join()
        .unwrap();
    // `ping` adds 1 and `pong` 2, alternately, n times
    assert_eq!(r, n / 2 * 3);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR10: a call of a closure in tail position that saturates it is a jump to its code:
/// `cps` builds a chain of a million continuations, each calling the next in tail position
/// (`let r := app k t; ret r`, owned parameters), run on a thread of 512 KiB of stack, which a
/// frame per call would overflow.
#[test]
fn closure_tail_calls_run_in_constant_stack() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-cps-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Cps.lean"),
        "structure Cps.S where\n  n : Nat\n  acc : Nat\n\n\
         partial def Cps.go (s : Cps.S) (k : Cps.S → Nat) : Nat :=\n  \
         if s.n == 0 then k s\n  \
         else Cps.go { s with n := s.n - 1 } (fun t => k { t with acc := t.acc + 2 })\n\n\
         @[export slean_test_cps_run] def Cps.run (n : Nat) : Nat :=\n  \
         Cps.go { n, acc := 0 } (fun t => t.acc)\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .arg("-o")
        .arg(dir.join("Cps.olean"))
        .arg("Cps.lean")
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let olean = dir.join("Cps.olean").to_string_lossy().into_owned();
    let lib = dir.join("cps.so");
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(&lib)
        .args(["--file", &olean])
        .env("LEAN_SYSROOT", &sysroot));
    slean_ir::abi::load_toolchain(&sysroot).expect("load libleanshared");
    slean_ir::abi::load_library(&lib).expect("load the library");
    let run_fn = slean_ir::abi::lookup_symbol("slean_test_cps_run") as usize;
    assert_ne!(run_fn, 0, "the exported function");
    let n = 1_000_000usize;
    let r = std::thread::Builder::new()
        .stack_size(512 << 10)
        .spawn(move || {
            // SAFETY: `Cps.run` takes a `Nat` (owned) and returns one; small ones are boxed
            // scalars.
            unsafe {
                type Run = extern "C" fn(slean_ir::abi::Obj) -> slean_ir::abi::Obj;
                let run: Run = std::mem::transmute(run_fn);
                slean_ir::abi::lean_unbox(run(slean_ir::abi::lean_box(n)))
            }
        })
        .unwrap()
        .join()
        .unwrap();
    // each of the n continuations adds 2
    assert_eq!(r, 2 * n);
    let _ = std::fs::remove_dir_all(&dir);
}
