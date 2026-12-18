//! Multi-version C-ABI shim tests (spec 036 FR3): verifies `lean_string_to_utf8` ownership
//! (`b_obj_arg` in <= v4.35 vs `obj_arg` in >= v4.36), `lean_string_data` / `lean_string_push`
//! exports in <= v4.35, `lean_get_max_ctor_fields`, and runtime version constants.

use lean_obj::{LByteArray, LString};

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

/// spec 036 FR3: `String.data` (`lean_string_data`) round-trips ASCII and multi-byte UTF-8 via `String.mk`.
#[test]
fn string_data_roundtrip_utf8() {
    for sample in ["", "a", "hello", "λx, x", "a😀b", "日本語"] {
        let s = LString::new(sample);
        let chars = slean_rt::string::data(s);
        let back = slean_rt::string::mk_list(chars);
        assert_eq!(back.as_str(), sample);
    }
}

#[test]
fn c_abi_string_shims_match_v4_36() {
    lean_obj::import! {
        fn to_utf8_owned(s: LString) -> LByteArray = "lean_string_to_utf8";
    }
    let s = LString::new("hello λ");
    let b = to_utf8_owned(s);
    assert_eq!(b.as_slice(), "hello λ".as_bytes());
}

#[test]
fn monad_options_adapter_matches_v4_36_layout() {
    use lean_obj::Value as _;
    let a = LString::new("restricted").into_obj();
    let b = LString::new("unrestricted").into_obj();
    let inst = lean_types::compat::monad_options_mk(a, b);
    let got = LString::cast_ref(lean_types::compat::monad_options_get_unrestricted(&inst));
    assert_eq!(got.as_str(), "unrestricted");
}
