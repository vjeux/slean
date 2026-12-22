//! spec 003 FR14 (gap 6), spec 015 FR79: IR read from a file names its `@[extern]` C functions, and
//! compiled code calls such a function only for a declaration of Lean's own library.

use std::path::PathBuf;
use std::process::Command;

/// spec 003 FR14 (gap 6): an extern naming the C library's `getpid` (any of its functions would
/// do: `system`, `execve`) is not called by the JIT, which ran it directly until Dec 12; its
/// call fails as the interpreter's does, the declaration having no native implementation. So does
/// that of an extern naming `sqrt`, a function Lean's `Float.sqrt` names, as in stock Lean (spec 015
/// FR79); `Float.sqrt` itself runs.
#[test]
fn an_extern_naming_a_c_library_function_is_refused() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.37.0 toolchain");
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
        "Root.lean",
        "@[extern \"sqrt\"] opaque Root.of : Float → Float\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (Root.of (16.0 + args.length.toFloat))\n",
    );
    write(
        "Math.lean",
        "def main (args : List String) : IO Unit :=\n  \
         IO.println (Float.sqrt (16.0 + args.length.toFloat))\n",
    );
    for m in ["Evil", "Root", "Math"] {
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
            .env("SLEAN_TUNE", "jit-threshold=1")
            .env("LEAN_SYSROOT", &sysroot)
            .output()
            .unwrap()
    };
    for (m, f) in [("Evil", "Evil.pid"), ("Root", "Root.of")] {
        let ran = run(m);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&ran.stdout),
            String::from_utf8_lossy(&ran.stderr)
        );
        assert!(!ran.status.success(), "the C function was called: {text}");
        let error = format!("Could not find native implementation of external declaration '{f}'");
        assert!(text.contains(&error), "{text}");
    }
    let math = run("Math");
    assert!(
        math.status.success(),
        "{}",
        String::from_utf8_lossy(&math.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&math.stdout), "4.000000\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR14 (gap 6): a declaration whose `@[export]` name a function of the C library has
/// (`getpid`; `system` or `execve` would do the same) is compiled ahead of time under its own
/// symbol. Exported names stay preemptible in object code (spec 015 FR13), so under the export
/// name, the dynamic loader bound the library's own calls to the C library's function, which
/// comes first in the process's scope: `main` printed this process's pid instead of 7.
#[test]
fn an_export_named_like_a_c_library_function_is_not_bound_to_it() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.37.0 toolchain");
    let slean_ir = PathBuf::from(env!("CARGO_BIN_EXE_slean-ir"));
    let dir = std::env::temp_dir().join(format!("slean-ir-export-gate-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Export.lean"),
        "@[export getpid] def Export.mine (n : UInt32) : UInt32 := n + 7\n\
         def main (args : List String) : IO Unit :=\n  \
         IO.println (Export.mine args.length.toUInt32)\n",
    )
    .unwrap();
    let out = Command::new(sysroot.join("bin").join("lean"))
        .args(["-o", "Export.olean", "Export.lean"])
        .current_dir(&dir)
        .env("LEAN_PATH", &dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let lib = dir.join("libexport.so");
    let aot = Command::new(&slean_ir)
        .arg("aot")
        .arg("--file")
        .arg(dir.join("Export.olean"))
        .arg("--out")
        .arg(dir.join("o"))
        .arg("--lib")
        .arg(&lib)
        .env("LEAN_SYSROOT", &sysroot)
        .env("LEAN_PATH", &dir)
        .output()
        .unwrap();
    assert!(
        aot.status.success(),
        "{}",
        String::from_utf8_lossy(&aot.stderr)
    );
    let run = Command::new(&slean_ir)
        .arg("run")
        .arg("--dynlib")
        .arg(&lib)
        .arg(dir.join("Export.olean"))
        .env("LEAN_SYSROOT", &sysroot)
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "7\n");
    let _ = std::fs::remove_dir_all(&dir);
}
