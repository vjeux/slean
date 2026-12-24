//! Object code in a shared library `slean-ir aot` made, loaded and called from here: its literals, its
//! heartbeats and its tail calls.

use slean_base::toolchain::Toolchain;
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

/// spec 015 FR33: object code builds its module's literals at their first use when no initializer
/// of the module ran: a plain program (one importing no `Lean`) never runs the initializer of a
/// shim of the functions slean's libleanshared lacks (spec 035 FR10), and its string literals were
/// null there (tests/compile/hashmap_mark_linear.lean crashed in `lean_mark_persistent` on the
/// all-Rust binary, Dec 16). Here a library's exported function is called without its module's
/// initializer having run.
#[test]
fn literals_are_built_at_first_use_without_the_initializer() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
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

/// spec 015 FR2, FR25: a shim's object charges the heartbeats of a straight-line run with one call.
/// `Hb.twice` makes four pairs on its frame, whose allocations count a heartbeat each: one call of
/// its object's helper charges 4, through the runtime's `lean_add_heartbeats`, which the library
/// imports weakly (no slean-ir entry: a library linked into an executable or loaded by another
/// process has none), or `lean_inc_heartbeat` 4 times where the runtime lacks it (Lean's, which the
/// test loads): ten calls charge exactly 40 heartbeats.
#[test]
fn a_straight_line_run_charges_its_heartbeats_at_once() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-hb-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Hb.lean"),
        "@[noinline] def Hb.sum (p : Nat × Nat) : Nat := p.1 + p.2\n\
         @[noinline, export slean_test_aot_twice] def Hb.twice (n : Nat) : Nat :=\n  \
         Hb.sum (n, n + 1) + Hb.sum (n + 2, n) + Hb.sum (n, 3) + Hb.sum (4, n)\n",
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
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    slean_ir::abi::load_library(&lib).expect("load the library");
    let twice = slean_ir::abi::lookup_symbol("slean_test_aot_twice");
    // The runtime's `lean::get_num_heartbeats()` (C++: Lean's and slean's runtimes both export it).
    let count = slean_ir::abi::lookup_symbol("_ZN4lean18get_num_heartbeatsEv");
    assert!(!twice.is_null() && !count.is_null());
    // SAFETY: `Hb.twice` takes a `Nat` and returns one; small ones are boxed scalars.
    // `lean::get_num_heartbeats` takes nothing and returns the thread's count.
    let (before, after, r) = unsafe {
        type Twice = extern "C" fn(slean_ir::abi::Obj) -> slean_ir::abi::Obj;
        type Count = extern "C" fn() -> usize;
        let twice: Twice = std::mem::transmute(twice);
        let read: Count = std::mem::transmute(count);
        let before = read();
        let mut x = 1;
        for _ in 0..10 {
            x = slean_ir::abi::lean_unbox(twice(slean_ir::abi::lean_box(x))) % 1000;
        }
        (before, read(), x)
    };
    let want = (0..10).fold(1, |x, _| (6 * x + 10) % 1000);
    assert_eq!(r, want);
    assert_eq!(after - before, 40);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 046 FR10: a call in tail position is a jump, as Lean's C is under a C compiler: `ping` and
/// `pong` (owned parameters: their IR calls each other in tail position, `let r := f s; ret r`)
/// call each other a million times on a thread of 512 KiB of stack, which a frame per call would
/// overflow.
#[test]
fn mutual_tail_calls_run_in_constant_stack() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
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
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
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
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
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

/// spec 015 FR101: object code puts each function and data object in its own section, so a
/// linker can drop what a program does not use.
#[test]
fn object_sections_are_per_function_and_per_data_object() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-aot-sections-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Sec.lean"),
        "@[noinline] def Sec.f (n : Nat) : Nat := n + 1\n\
         @[noinline] def Sec.g (n : Nat) : Nat := n * 2\n\
         def Sec.s : String := \"hello\"\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .args(["-o", "Sec.olean", "Sec.lean"])
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let olean = dir.join("Sec.olean").to_string_lossy().into_owned();
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(dir.join("sec.so"))
        .args(["--file", &olean])
        .env("LEAN_SYSROOT", &sysroot));
    let data = std::fs::read(dir.join("o").join("_main.o")).unwrap();
    let file = cranelift_object::object::File::parse(&*data).unwrap();
    use cranelift_object::object::read::{Object, ObjectSection};
    let text = file
        .sections()
        .filter(|s| s.name().map(|n| n.starts_with(".text")).unwrap_or(false))
        .count();
    let data_sections = file
        .sections()
        .filter(|s| {
            let n = s.name().unwrap_or_default();
            n.starts_with(".data") || n.starts_with(".rodata")
        })
        .count();
    assert!(text >= 2, "functions share a .text section: {text}");
    assert!(data_sections >= 1, "no per-data-object section");
    let _ = std::fs::remove_dir_all(&dir);
}
