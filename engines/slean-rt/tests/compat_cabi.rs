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
fn the_checkers_limits_are_leans() {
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

/// spec 010 FR11: `String.Pos.Raw.extract` with a position that fits no word is what its definition says, as from v4.34 on. By hand:
/// "" if the first isn't below the second (or is no character's place), else the characters from the first one on until the second.
/// The C function that `Substring.Raw.toString`, `String.extract` and C code call is the same one.
#[test]
fn a_part_with_a_position_past_a_word_is_the_definition_s() {
    use lean_obj::Nat;
    // 2^63 - 1 is the last one that is no object
    let at = |high: u64, low: u64| match (high, low) {
        (0, low) => Nat::from_u64(low),
        _ => Nat::from_limbs(&[low, high]),
    };
    let half = 1 << 63;
    let text = LString::new("aé日");
    for (b, e, want) in [
        (at(0, 0), at(0, half), "aé日"),
        (at(0, 1), at(0, half - 1), "é日"),
        (at(0, 1), at(0, half), "é日"),
        (at(0, 3), at(0, u64::MAX), "日"),
        (at(0, 3), at(1, 0), "日"),
        // (its low word is 3, the place of `日`: all of it is still the end)
        (at(0, 1), at(1, 3), "é日"),
        (at(0, 6), at(0, half), ""),
        // (inside `é`)
        (at(0, 2), at(0, half), ""),
        (at(0, half), at(0, half + 1), ""),
        (at(0, half + 1), at(0, half), ""),
        (at(0, half), at(0, 3), ""),
        (at(1, 0), at(1, 1), ""),
        (at(1, 1), at(0, 3), ""),
        (at(1, 0), at(1, 0), ""),
    ] {
        let said = slean_rt::string::utf8_extract(&text, &b, &e);
        assert_eq!(said.as_str(), want, "{b:?}..{e:?}");
        assert_eq!(slean_rt::string::utf8_extract_str(&text, &b, &e), want);
        assert_eq!(said.utf8_len(), want.chars().count());
    }
    // the string itself isn't given back in its place, with a reference that nobody counts
    let whole = slean_rt::string::utf8_extract(&text, &at(0, 0), &at(1, 0));
    assert_ne!(whole.as_bytes().as_ptr(), text.as_bytes().as_ptr());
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

/// spec 003 FR27: C that uses a reference calls the runtime for it, as with stock Lean's `lean.h`: what slean keeps
/// of a cell, in a form of its own or for others to be told, only the runtime's functions see to. The
/// program has functions of its own in their place, which say who was called; an inline version in
/// `lean.h` of any of them takes the name away or goes past it.
#[test]
fn c_code_uses_a_reference_through_the_runtime() {
    let include = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("include");
    let dir = std::env::temp_dir().join(format!("slean-lean-h-ref-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (src, exe) = (dir.join("cell.c"), dir.join("cell"));
    std::fs::write(
        &src,
        r#"#include <lean/lean.h>
static int called = 0;
static lean_object * value(lean_object * r) { return lean_to_ref(r)->m_value; }
lean_obj_res lean_st_ref_get(b_lean_obj_arg r) { called |= 1; return value(r); }
lean_obj_res lean_st_ref_take(b_lean_obj_arg r) { called |= 2; return value(r); }
lean_obj_res lean_st_ref_put(b_lean_obj_arg r, lean_obj_arg a) { called |= 4; (void)r; return a; }
lean_obj_res lean_st_ref_swap(b_lean_obj_arg r, lean_obj_arg a) { called |= 8; (void)a; return value(r); }
int main(void) {
    lean_ref_object cell = {0};
    cell.m_header.m_rc = 1;
    cell.m_value = lean_box(7);
    lean_object * r = (lean_object *)&cell;
    lean_object * v = lean_st_ref_get(r);
    lean_st_ref_put(r, lean_st_ref_swap(r, lean_st_ref_take(r)));
    return v == lean_box(7) ? called : 0;
}
"#,
    )
    .unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let built = std::process::Command::new(&cc)
        .args(["-std=gnu11", "-DNDEBUG", "-O1", "-I"])
        .arg(&include)
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap_or_else(|e| panic!("{cc}: {e}"));
    let ran = built
        .status
        .success()
        .then(|| std::process::Command::new(&exe).status().unwrap().code());
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        ran,
        Some(Some(15)),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
}
