//! Just-in-time calls of `extern` declarations (spec 015 FR1, FR3): the JIT calls an extern as
//! the interpreter does.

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

/// spec 015 FR3: an extern whose C function has the declaration's own symbol takes every
/// parameter, the irrelevant ones included, as the definitions Lean compiles do and as the
/// interpreter calls it; compiled code calls it so (it left the irrelevant ones out, Lean's C
/// convention for other extern functions, until Dec 12: slean-core's container selftests).
/// Here the C function is a definition of another module exported under the extern's symbol,
/// in a library `slean-ir aot` made, and the caller is compiled at its first run.
#[test]
fn jit_calls_an_extern_named_as_its_own_symbol_with_every_parameter() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-jit-extern-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    // The implementation takes a first parameter for the extern's type argument.
    write(
        "Impl.lean",
        "@[export l_Tpkg_pick] def pickImpl (_α : Unit) (a b : Nat) : Nat := a + 10 * b\n",
    );
    // A call that is no closed term (Lean would compute a closed one once, as a constant, in the
    // interpreter): its first argument comes from the program's arguments.
    write(
        "Main.lean",
        "@[extern \"l_Tpkg_pick\"] opaque Tpkg.pick {α : Type} : Nat → Nat → Nat\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (Tpkg.pick (α := Unit) (args.length + 1) 2)\n",
    );
    for m in ["Impl", "Main"] {
        run(Command::new(sysroot.join("bin").join("lean"))
            .arg("-o")
            .arg(dir.join(format!("{m}.olean")))
            .arg(format!("{m}.lean"))
            .current_dir(&dir)
            .env("LEAN_PATH", &dir));
    }
    let impl_olean = dir.join("Impl.olean").to_string_lossy().into_owned();
    run(Command::new(&slean_ir)
        .arg("aot")
        .arg("--lean-path")
        .arg(&dir)
        .args(["--jobs", "1", "--out"])
        .arg(dir.join("impl"))
        .arg("--lib")
        .arg(dir.join("impl.so"))
        .args(["--file", &impl_olean])
        .env("LEAN_SYSROOT", &sysroot));
    let exec = |env: &[(&str, &str)]| {
        run(Command::new(&slean_ir)
            .arg("run")
            .arg("--dynlib")
            .arg(dir.join("impl.so"))
            .arg(dir.join("Main.olean"))
            .envs(env.iter().copied())
            .env("LEAN_SYSROOT", &sysroot))
    };
    // The interpreter (the reference), then `main` compiled at its first run.
    assert_eq!(exec(&[("SLEAN_JIT", "0")]), "21\n");
    assert_eq!(exec(&[("SLEAN_TUNE", "jit-threshold=1")]), "21\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR1: an extern of a module outside Lean's libraries whose wrapper no native code
/// defines reports the missing native implementation, as Lean's interpreter does: only the
/// externs of Init, Std and Lean, whose wrappers stock Lean links, run their boxed version
/// compiled just in time when this process lacks the wrapper (spec 002 FR30's all-Rust binary).
#[test]
fn a_user_extern_without_its_wrapper_still_reports_it() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-user-extern-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("User.lean"),
        "@[extern \"lean_nat_gcd\"] opaque User.gcd : @& Nat → @& Nat → Nat\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (User.gcd (args.length + 12) 18)\n",
    )
    .unwrap();
    run(Command::new(sysroot.join("bin").join("lean"))
        .arg("-o")
        .arg(dir.join("User.olean"))
        .arg("User.lean")
        .current_dir(&dir)
        .env("LEAN_PATH", &dir));
    let out = Command::new(&slean_ir)
        .arg("run")
        .arg(dir.join("User.olean"))
        .env("LEAN_PATH", &dir)
        .env("LEAN_SYSROOT", &sysroot)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .contains("Could not find native implementation of external declaration 'User.gcd'"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}
