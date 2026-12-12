//! spec 003 FR14 (gap 6): IR read from a file names its `@[extern]` C functions, and compiled code
//! calls such a function directly only when slean's executable, a library slean-ir opened or the
//! user named, or the math functions of Lean's own `Float` externs define it: never another
//! function of the C library.

use std::path::PathBuf;
use std::process::Command;

/// spec 003 FR14 (gap 6): an extern naming the C library's `getpid` (any of its functions would
/// do: `system`, `execve`) is not called by the JIT, which ran it directly until Dec 12; its
/// call fails as the interpreter's does, the declaration having no native implementation. An
/// extern naming `sqrt`, as `Float.sqrt` does, is still called.
#[test]
fn an_extern_naming_a_c_library_function_is_refused() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-extern-gate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |p: &str, s: &str| std::fs::write(dir.join(p), s).unwrap();
    write(
        "Evil.lean",
        "@[extern \"getpid\"] opaque Evil.pid : UInt32 → UInt32\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (Evil.pid args.length.toUInt32)\n",
    );
    write(
        "Math.lean",
        "@[extern \"sqrt\"] opaque Math.root : Float → Float\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (Math.root (16.0 + args.length.toFloat))\n",
    );
    for m in ["Evil", "Math"] {
        let out = Command::new(sysroot.join("bin").join("lean"))
            .arg("-o")
            .arg(dir.join(format!("{m}.olean")))
            .arg(format!("{m}.lean"))
            .current_dir(&dir)
            .env("LEAN_PATH", &dir)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let run = |m: &str| {
        Command::new(&slean_ir)
            .arg("run")
            .arg(dir.join(format!("{m}.olean")))
            .env("SLEAN_JIT_THRESHOLD", "1")
            .env("LEAN_SYSROOT", &sysroot)
            .output()
            .unwrap()
    };
    let evil = run("Evil");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&evil.stdout),
        String::from_utf8_lossy(&evil.stderr)
    );
    assert!(!evil.status.success(), "getpid was called: {text}");
    assert!(
        text.contains("Could not find native implementation of external declaration 'Evil.pid'"),
        "{text}"
    );
    let math = run("Math");
    assert!(
        math.status.success(),
        "{}",
        String::from_utf8_lossy(&math.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&math.stdout), "4.000000\n");
    let _ = std::fs::remove_dir_all(&dir);
}
