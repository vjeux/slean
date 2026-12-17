//! Multi-version C-ABI shim tests (spec 036 FR3): verifies `lean_string_to_utf8` ownership
//! (`b_obj_arg` in <= v4.35 vs `obj_arg` in >= v4.36), `lean_string_data` / `lean_string_push`
//! exports in <= v4.35, `lean_get_max_ctor_fields`, and runtime version constants.

use lean_obj::{LByteArray, LString};
use slean_rt_full as _;

#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void
}

/// spec 036 FR3: runtime version constants and `lean_get_max_ctor_fields` match `slean-version`.
#[test]
fn runtime_version_consts_match_selected_minor() {
    assert_eq!(
        slean_rt::lean::LEAN_VERSION_MAJOR,
        slean_version::LEAN_MAJOR
    );
    assert_eq!(
        slean_rt::lean::LEAN_VERSION_MINOR,
        slean_version::LEAN_MINOR
    );
    assert_eq!(
        slean_rt::lean::LEAN_VERSION_PATCH,
        slean_version::LEAN_PATCH
    );
    assert_eq!(
        slean_rt::lean::LEAN_MANUAL_ROOT,
        slean_version::LEAN_MANUAL_ROOT
    );
    let max_fields = slean_rt::lean::lean_get_max_ctor_fields(slean_rt::lean::lean_box(0));
    assert_eq!(slean_rt::lean::lean_unbox(max_fields), 256);
    let max_objs = slean_rt::lean::lean_get_max_ctor_num_objs(slean_rt::lean::lean_box(0));
    assert_eq!(slean_rt::lean::lean_unbox(max_objs), 255);
}

/// spec 036 FR3: `lean.h`'s other `Lean.IR.Checker` limits of <= v4.35, which slean-rt-std exports
/// there (v4.34's compiled checker calls them when its module initializes): the scalar area,
/// the largest constructor tag and the word size.
#[test]
fn checker_limits_match_lean_h() {
    use slean_rt_std::string as s;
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
        let chars = slean_rt_std::string::data(s);
        let back = slean_rt_std::string::mk_list(chars);
        assert_eq!(back.as_str(), sample);
    }
}

/// spec 036 FR3: `lean_string_to_utf8` C-ABI ownership matches target version (borrowed in <= v4.35,
/// owned in >= v4.36), and `lean_string_push`/`lean_string_data` C symbols are callable in <= v4.35.
#[test]
fn c_abi_string_shims_match_target_version() {
    slean_version::if_else_ge_4_36!({
        // >= v4.36: `lean_string_to_utf8` takes owned `lean_obj_arg` and consumes it.
        lean_obj::import! {
            fn to_utf8_owned(s: LString) -> LByteArray = "lean_string_to_utf8";
        }
        let s = LString::new("hello λ");
        let b = to_utf8_owned(s);
        assert_eq!(b.as_slice(), "hello λ".as_bytes());
    } else {
        // <= v4.35: `lean_string_to_utf8` borrows `b_lean_obj_arg` (calling it twice on the same
        // live `LString` must leave `s` alive and valid), and `lean_string_push` + `lean_string_data`
        // are exported C symbols.
        lean_obj::import! {
            fn to_utf8_borrowed(s: &LString) -> LByteArray = "lean_string_to_utf8";
            fn push_c(s: LString, c: u32) -> LString = "lean_string_push";
            fn data_c(s: LString) -> lean_types::List<lean_types::Boxed<u32>> = "lean_string_data";
        }
        let s = LString::new("hello λ");
        let b1 = to_utf8_borrowed(&s);
        let b2 = to_utf8_borrowed(&s);
        assert_eq!(b1.as_slice(), "hello λ".as_bytes());
        assert_eq!(b2.as_slice(), "hello λ".as_bytes());
        assert_eq!(s.as_str(), "hello λ");

        let pushed = push_c(s, '😀' as u32);
        assert_eq!(pushed.as_str(), "hello λ😀");
        let chars = data_c(pushed);
        use lean_types::{BoxedApi as _, ListApi as _};
        let collected: String = chars
            .iter()
            .map(|c| char::from_u32(c.get()).unwrap())
            .collect();
        assert_eq!(collected, "hello λ😀");
    });
}

/// spec 036 FR4: `MonadOptions` adapter constructs and reads the unrestricted getter on both
/// unboxed (<= v4.35) and boxed (>= v4.36) representations.
#[test]
fn monad_options_adapter_matches_version_layout() {
    use lean_obj::Value as _;
    let a = LString::new("restricted").into_obj();
    let b = LString::new("unrestricted").into_obj();
    let inst = lean_types::compat::monad_options_mk(a, b);
    let got = LString::cast_ref(lean_types::compat::monad_options_get_unrestricted(&inst));
    if slean_version::HAS_BOXED_MONAD_OPTIONS {
        assert_eq!(got.as_str(), "unrestricted");
    } else {
        assert_eq!(got.as_str(), "restricted");
    }
}
