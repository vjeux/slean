//! spec 015 FR21: the externs of built modules' IR that a precompiled library needs C code for.

use std::path::PathBuf;
use std::process::Command;

/// spec 015 FR21 (with spec 003 FR14's policy): a module's IR names the C functions its externs
/// call; a library needs C code for those slean may not call (a C library function), for
/// `inline` C and for C by mangled name, but not for a function slean defines, nor for an
/// `initialize` declaration (an opaque extern in IR) or an ordinary definition.
#[test]
fn built_modules_need_c_for_the_externs_slean_cannot_call() {
    let sysroot = slean_ir::abi::toolchain_dir().expect("Lean v4.36.0 toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-fr21-ir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let compile = |m: &str, src: &str| -> PathBuf {
        std::fs::write(dir.join(format!("{m}.lean")), src).unwrap();
        let olean = dir.join(format!("{m}.olean"));
        let out = Command::new(sysroot.join("bin").join("lean"))
            .arg("-o")
            .arg(&olean)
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
        olean
    };
    let pure = compile(
        "Pure",
        "@[extern \"slean_fr21_ir_defined\"] opaque Pure.g : Nat → Nat\n\
         initialize Pure.ref : IO.Ref Nat ← IO.mkRef 0\n\
         def Pure.f (x : Nat) : Nat := x + 1\n",
    );
    let ffi = compile(
        "Ffi",
        "@[extern \"getpid\"] opaque Ffi.pid : UInt32 → UInt32\n\
         @[extern c inline \"#1\"] opaque Ffi.inl : Nat → Nat\n\
         @[extern] opaque Ffi.adhoc : Nat → Nat\n",
    );
    slean_ir::abi::register_symbol("slean_fr21_ir_defined", 0x1000);
    let set = |all: &[&str]| all.iter().map(|s| s.to_string()).collect();
    assert_eq!(
        slean_ir::custom_externs(&[pure.clone()]),
        Ok(slean_ir::NeedsC::default())
    );
    assert_eq!(
        slean_ir::custom_externs(&[pure, ffi]),
        Ok(slean_ir::NeedsC {
            functions: set(&["getpid"]),
            code: set(&[
                "Ffi.adhoc (C code by its mangled name)",
                "Ffi.inl (inline C)",
            ]),
        })
    );
    let _ = std::fs::remove_dir_all(&dir);
}
