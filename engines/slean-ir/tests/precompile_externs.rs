//! spec 015 FR21: the externs of built modules' IR that a precompiled library needs C code for, and
//! those whose types its C compiler would refuse (spec 003 FR26).

use slean_base::toolchain::Toolchain;
use slean_ir::name::Name;
use std::process::Command;

/// spec 015 FR21 (with spec 003 FR14's policy): a module's IR names the C functions its externs
/// call; a library needs C code for those that stock Lean's process lacks (a C library function, one of
/// slean's own), for `inline` C and for C by mangled name, but not for the others, nor for an
/// `initialize` declaration (an opaque extern in IR) or an ordinary definition. One of `lean.h`'s has the
/// types the header gives it, or a C compiler refuses it (spec 003 FR26); any other, those it is
/// declared with.
#[test]
fn built_modules_need_c_for_the_externs_slean_cannot_call() {
    let sysroot = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    let dir = std::env::temp_dir().join(format!("slean-ir-fr21-ir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let compile = |m: &str, src: &str| {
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
        (dir.clone(), Name::from_dotted(m))
    };
    let pure = compile(
        "Pure",
        "@[extern \"lean_nat_add\"] opaque Pure.g : Nat → @& Nat → Nat\n\
         @[extern \"lean_uint32_to_nat\"] opaque Pure.code : Char → Nat\n\
         @[extern \"lean_string_isempty\"] opaque Pure.none : @& String → UInt32\n\
         @[extern \"sin\"] opaque Pure.sine : Float32 → Float32\n\
         initialize Pure.ref : IO.Ref Nat ← IO.mkRef 0\n\
         @[export pure_f] def Pure.f (x : Nat) : Nat := x + 1\n",
    );
    let ffi = compile(
        "Ffi",
        "@[extern \"getpid\"] opaque Ffi.pid : UInt32 → UInt32\n\
         @[extern c inline \"#1\"] opaque Ffi.inl : Nat → Nat\n\
         @[extern \"slean_fr21_ir_defined\"] opaque Ffi.own : Nat → Nat\n\
         @[extern] opaque Ffi.adhoc : Nat → Nat\n",
    );
    let wrong = compile(
        "Wrong",
        "@[extern \"lean_uint16_to_nat\"] opaque Wrong.low : UInt32 → Nat\n\
         @[extern \"lean_nat_dec_le\"] opaque Wrong.le : @& Nat → @& Nat → UInt32\n",
    );
    slean_ir::abi::load_toolchain(&Toolchain::at(&sysroot)).expect("load libleanshared");
    slean_ir::abi::register_symbol("slean_fr21_ir_defined", 0x1000);
    let in_c = |(dir, m): &(std::path::PathBuf, Name)| {
        let files = (vec![dir.join(format!("{m}.olean"))], Vec::new());
        let m = slean_ir::library::ModuleAt::by_files(m.clone(), files).unwrap();
        let mut in_c = m.in_c().unwrap();
        in_c.needs.sort();
        in_c.refused.sort();
        in_c
    };
    let (pure, ffi, wrong) = (in_c(&pure), in_c(&ffi), in_c(&wrong));
    assert!(pure.needs.is_empty() && wrong.needs.is_empty());
    assert_eq!(
        ffi.needs,
        [
            "Ffi.adhoc (C code by its mangled name)",
            "Ffi.inl (inline C)",
            "getpid",
            "slean_fr21_ir_defined",
        ]
    );
    assert_eq!(pure.exports, ["pure_f"]);
    assert!(ffi.exports.is_empty() && wrong.exports.is_empty());
    // spec 003 FR26: what the C compiler refuses, in stock Lean.
    assert!(pure.refused.is_empty() && ffi.refused.is_empty());
    let errors = wrong.refused;
    assert_eq!(
        errors,
        [
            "conflicting types for 'lean_nat_dec_le': it is 'uint8_t(lean_object*, lean_object*)', \
             and 'uint32_t(lean_object*, lean_object*)' where Wrong.le is declared",
            "conflicting types for 'lean_uint16_to_nat': it is 'lean_object*(uint16_t)', \
             and 'lean_object*(uint32_t)' where Wrong.low is declared",
        ]
    );
    let _ = std::fs::remove_dir_all(&dir);
}
