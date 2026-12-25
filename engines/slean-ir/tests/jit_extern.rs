//! Just-in-time calls of `extern` declarations (spec 015 FR3): compiled code calls an extern as the interpreter does.

use std::path::Path;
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

/// spec 015 FR3: an extern whose C function has the declaration's own symbol takes every parameter, the type as well, as
/// the definitions that Lean compiles do and as the interpreter calls it, while Lean's C calls any other C function
/// without the types. Here that function is a definition of another module, exported under the extern's symbol, in a
/// library that a C compiler made and `lean` loads. Stock Lean says so first, then slean, whose caller is interpreted and
/// then compiled at its first run.
#[test]
fn an_extern_named_as_its_own_symbol_takes_every_parameter() {
    let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-ir-jit-extern-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    // The first parameter is the extern's type argument.
    write(
        "Impl.lean",
        "@[export l_Tpkg_pick] def pickImpl (_α : Unit) (a b : Nat) : Nat := a + 10 * b\n",
    );
    write(
        "Main.lean",
        "@[extern \"l_Tpkg_pick\"] opaque Tpkg.pick {α : Type} : Nat → Nat → Nat\n\
         @[noinline] def picks (n : Nat) : Nat := Tpkg.pick (α := Unit) (n + 1) 2\n\
         #eval picks 0\n\
         theorem value : picks 0 = 21 := by native_decide\n",
    );
    let tool = |toolchain: &Path, name: &str| {
        let mut c = slean_test_env::tools::users_command(toolchain.join("bin").join(name));
        c.current_dir(&dir);
        c
    };
    run(tool(&stock, "lean").args(["-c", "Impl.c", "Impl.lean"]));
    run(tool(&stock, "leanc").args([
        "-shared",
        "-fPIC",
        "-DLEAN_EXPORTING",
        "-o",
        "impl.so",
        "Impl.c",
    ]));
    let library = format!("--load-dynlib={}", dir.join("impl.so").display());
    let loaded = |toolchain: &Path, env: &[(&str, &str)]| {
        let mut lean = tool(toolchain, "lean");
        run(lean
            .arg(&library)
            .arg("Main.lean")
            .envs(env.iter().copied()))
    };
    assert_eq!(loaded(&stock, &[]), "21\n");
    assert_eq!(loaded(&slean, &[("SLEAN_JIT", "0")]), "21\n");
    assert_eq!(loaded(&slean, &[("SLEAN_TUNE", "jit-threshold=1")]), "21\n");
    let _ = std::fs::remove_dir_all(&dir);
}
