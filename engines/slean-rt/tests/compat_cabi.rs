//! Multi-version C-ABI shim tests (spec 036 FR3): verifies `lean_string_to_utf8` ownership
//! (`b_obj_arg` in <= v4.35 vs `obj_arg` in >= v4.36), `lean_string_push`
//! exports in <= v4.35, `lean_get_max_ctor_fields`, and runtime version constants.

use lean_obj::{LByteArray, LString};
use lean_types::lean::data::options::MonadOptionsApi as _;

#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void
}

#[test]
fn runtime_version_consts_match_v4_37() {
    assert_eq!(slean_rt_core::lean::LEAN_VERSION_MAJOR, 4);
    assert_eq!(slean_rt_core::lean::LEAN_VERSION_MINOR, 37);
    assert_eq!(slean_rt_core::lean::LEAN_VERSION_PATCH, 0);
    assert_eq!(
        slean_rt_core::lean::LEAN_MANUAL_ROOT,
        "https://lean-lang.org/doc/reference/4.37.0/"
    );
    let max_fields =
        slean_rt_core::lean::lean_get_max_ctor_fields(slean_rt_core::lean::lean_box(0));
    assert_eq!(slean_rt_core::lean::lean_unbox(max_fields), 256);
    let max_objs =
        slean_rt_core::lean::lean_get_max_ctor_num_objs(slean_rt_core::lean::lean_box(0));
    assert_eq!(slean_rt_core::lean::lean_unbox(max_objs), 255);
}

/// spec 036 FR3: `lean.h`'s other `Lean.IR.Checker` limits of <= v4.35, which slean-rt-std exports
/// there (v4.34's compiled checker calls them when its module initializes): the scalar area,
/// the largest constructor tag and the word size.
#[test]
fn checker_limits_match_lean_h() {
    use slean_rt::string as s;
    let n = |x: lean_obj::Nat| x.to_u64().unwrap();
    assert_eq!(
        n(s::get_max_ctor_scalars_size(lean_obj::Obj::boxed(0))),
        1024
    );
    assert_eq!(n(s::get_max_ctor_tag(lean_obj::Obj::boxed(0))), 243);
    assert_eq!(n(s::get_usize_size(lean_obj::Obj::boxed(0))), 8);
}

#[test]
fn c_abi_string_shims_match_lean() {
    lean_obj::import! {
        fn to_utf8_owned(s: LString) -> LByteArray = "lean_string_to_utf8";
    }
    let s = LString::new("hello λ");
    let b = to_utf8_owned(s);
    assert_eq!(b.as_slice(), "hello λ".as_bytes());
}

#[test]
fn monad_options_adapter_matches_leans_layout() {
    use lean_obj::Value as _;
    let a = LString::new("restricted").into_obj();
    let b = LString::new("unrestricted").into_obj();
    let inst = lean_types::lean::data::options::MonadOptions::<lean_obj::Obj>::mk(a, b);
    let got = LString::cast_ref(
        lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(&inst),
    );
    assert_eq!(got.as_str(), "unrestricted");
}

/// spec 010 FR57: in C, `lean.h` declares the C library's `malloc`, `free` and `free_sized` as
/// Lean v4.36.0's does. FFI code that includes only `lean.h` calls them (MD4Lean's wrapper), and
/// GCC 14 rejects a function declared implicitly.
#[test]
fn lean_h_declares_malloc_and_free_in_c() {
    let include = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("include");
    let dir = std::env::temp_dir().join(format!("slean-lean-h-c-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("probe.c");
    std::fs::write(
        &src,
        "#include <lean/lean.h>\nvoid probe(size_t n) { free(malloc(n)); free_sized(malloc(n), n); }\n",
    )
    .unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let out = std::process::Command::new(&cc)
        .args([
            "-std=gnu11",
            "-Werror=implicit-function-declaration",
            "-fsyntax-only",
            "-I",
        ])
        .arg(&include)
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("{cc}: {e}"));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
