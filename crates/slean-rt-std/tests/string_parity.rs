//! slean-rt-std's string functions against the C entries still in slean-rt-core (`String.get?`),
//! on ASCII, multi-byte and empty strings, at every position, inside characters, past the end and
//! at positions too big for a `usize`. The entries that moved here are checked against their
//! recorded results (string_golden.rs).

use lean_obj::ffi::as_raw;
use lean_obj::{LString, Nat};
use slean_rt::lean::*;
use slean_rt_std::string as s;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

const STRINGS: &[&str] = &[
    "",
    "a",
    "hello",
    "héllo",
    "λx, x",
    "a😀b",
    "日本語",
    "\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}",
];

fn positions(st: &str) -> Vec<Nat> {
    let mut v: Vec<Nat> = (0..st.len() + 3).map(Nat::small).collect();
    // too big for a boxed scalar
    v.push(Nat::from_limbs(&[0, 1]));
    v
}

/// spec 010 FR11: `String.get?` gives the C entry's result at every position.
#[test]
fn get_opt_matches_the_runtime() {
    for st in STRINGS {
        let l = LString::new(st);
        for i in positions(st) {
            let (lr, ir) = (as_raw(&l), as_raw(&i));
            // SAFETY: borrowed string and position; the result is owned.
            let want = unsafe {
                let opt = lean_string_utf8_get_opt(lr, ir);
                let want = if lean_is_scalar(opt) {
                    None
                } else {
                    Some(lean_unbox_uint32(lean_ctor_get(opt, 0)))
                };
                lean_dec(opt);
                want
            };
            assert_eq!(s::utf8_get_opt(&l, &i), want, "get? {st:?} {i:?}");
        }
    }
}

/// spec 010 FR11: `String.set` of an ASCII character over an ASCII one writes in place when the
/// string is exclusive, as Lean's runtime does, and copies a shared one.
#[test]
fn set_writes_in_place_when_exclusive() {
    let l = LString::new("hello");
    let p = as_raw(&l);
    let r = s::utf8_set(l, &Nat::small(1), 'a' as u32);
    assert_eq!(as_raw(&r), p, "in place");
    assert_eq!(r.as_bytes(), b"hallo");
    let shared = r.clone();
    let r2 = s::utf8_set(r, &Nat::small(0), 'c' as u32);
    assert_ne!(as_raw(&r2), as_raw(&shared), "a shared string is copied");
    assert_eq!(
        (r2.as_bytes(), shared.as_bytes()),
        (&b"callo"[..], &b"hallo"[..])
    );
}
