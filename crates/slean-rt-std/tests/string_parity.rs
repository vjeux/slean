//! slean-rt-std's string functions against slean-rt's C entries (the code they replace), on
//! ASCII, multi-byte and empty strings, at every position, inside characters, past the end and
//! at positions too big for a `usize`.

use lean_obj::ffi::{as_raw, from_raw};
use lean_obj::{LByteArray, LString, Nat};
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

fn nat_eq(a: &Nat, raw: *mut lean_object) -> bool {
    // SAFETY: `raw` is an owned Nat the runtime returned.
    let b: Nat = unsafe { from_raw(raw) };
    *a == b
}

fn lstr_eq(a: &LString, raw: *mut lean_object) -> bool {
    // SAFETY: `raw` is an owned string the runtime returned.
    let b: LString = unsafe { from_raw(raw) };
    a.as_bytes() == b.as_bytes() && a.utf8_len() == b.utf8_len()
}

/// spec 010 FR11: the safe string functions give the C entries' results at every position.
#[test]
fn positions_match_the_runtime() {
    for st in STRINGS {
        let l = LString::new(st);
        for i in positions(st) {
            let (lr, ir) = (as_raw(&l), as_raw(&i));
            // SAFETY: borrowed string and position; results are owned or scalars.
            unsafe {
                assert_eq!(
                    s::utf8_get(&l, &i),
                    lean_string_utf8_get(lr, ir),
                    "get {st:?} {i:?}"
                );
                let opt = lean_string_utf8_get_opt(lr, ir);
                let want = if lean_is_scalar(opt) {
                    None
                } else {
                    Some(lean_unbox_uint32(lean_ctor_get(opt, 0)))
                };
                lean_dec(opt);
                assert_eq!(s::utf8_get_opt(&l, &i), want, "get? {st:?} {i:?}");
                assert!(
                    nat_eq(&s::utf8_next(&l, &i), lean_string_utf8_next(lr, ir)),
                    "next {st:?} {i:?}"
                );
                assert!(
                    nat_eq(&s::utf8_prev(&l, &i), lean_string_utf8_prev(lr, ir)),
                    "prev {st:?} {i:?}"
                );
                assert_eq!(
                    s::is_valid_pos(&l, &i),
                    lean_string_is_valid_pos(lr, ir) != 0,
                    "isValid {st:?} {i:?}"
                );
                for j in positions(st) {
                    let jr = as_raw(&j);
                    assert!(
                        lstr_eq(
                            &s::utf8_extract(&l, &i, &j),
                            lean_string_utf8_extract(lr, ir, jr)
                        ),
                        "extract {st:?} {i:?} {j:?}"
                    );
                }
                for c in ['z' as u32, 'é' as u32, '😀' as u32] {
                    lean_inc(lr);
                    let got = s::utf8_set(l.clone(), &i, c);
                    assert!(
                        lstr_eq(&got, lean_string_utf8_set(lr, ir, c)),
                        "set {st:?} {i:?} {c}"
                    );
                }
            }
        }
    }
}

/// spec 010 FR11: construction, comparison, hashing and conversion give the C entries'
/// results.
#[test]
fn operations_match_the_runtime() {
    for a in STRINGS {
        let la = LString::new(a);
        let ar = as_raw(&la);
        // SAFETY: borrowed strings; owned results.
        unsafe {
            assert_eq!(s::hash(&la), lean_string_hash(ar), "hash {a:?}");
            lean_inc(ar);
            let bytes = s::to_utf8(la.clone());
            let want = lean_string_to_utf8(ar);
            assert_eq!(
                bytes.as_slice(),
                std::slice::from_raw_parts(lean_sarray_cptr(want), lean_sarray_size(want))
            );
            assert_eq!(
                s::validate_utf8_array(&bytes),
                lean_string_validate_utf8(want) != 0
            );
            lean_dec(want);
            assert_eq!(s::from_utf8_unchecked(bytes).as_bytes(), la.as_bytes());
            for c in ['z' as u32, 'é' as u32, '😀' as u32] {
                lean_inc(ar);
                assert!(
                    lstr_eq(&s::push(la.clone(), c), lean_string_push(ar, c)),
                    "push {a:?} {c}"
                );
            }
            for b in STRINGS {
                let lb = LString::new(b);
                let br = as_raw(&lb);
                assert_eq!(
                    s::eq(&la, &lb),
                    lean_string_dec_eq(ar, br) != 0,
                    "eq {a:?} {b:?}"
                );
                assert_eq!(s::lt(&la, &lb), lean_string_lt(ar, br), "lt {a:?} {b:?}");
                assert_eq!(
                    s::compare(&la, &lb),
                    lean_string_compare(ar, br),
                    "compare {a:?} {b:?}"
                );
                lean_inc(ar);
                assert!(
                    lstr_eq(&s::append(la.clone(), &lb), lean_string_append(ar, br)),
                    "append {a:?} {b:?}"
                );
            }
        }
    }
    for n in [0, 7, 10, 12345, usize::MAX] {
        // SAFETY: an owned string.
        assert!(
            lstr_eq(&s::of_usize(n), unsafe { lean_string_of_usize(n) }),
            "of_usize {n}"
        );
    }
    for bad in [
        &[0xffu8][..],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[b'a', 0xe2, 0x82],
    ] {
        let ba = LByteArray::from_slice(bad);
        // SAFETY: a borrowed byte array.
        assert_eq!(
            s::validate_utf8_array(&ba),
            unsafe { lean_string_validate_utf8(as_raw(&ba)) } != 0,
            "validate {bad:?}"
        );
    }
}

/// spec 010 FR11: `String.set` of an ASCII character over an ASCII one writes in place when the
/// string is exclusive, as the runtime does, and copies a shared one.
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
    // the runtime agrees on both
    let l = LString::new("hello");
    let p = lean_obj::ffi::into_raw(l);
    // SAFETY: an owned exclusive string, then an owned result.
    unsafe {
        let q = lean_string_utf8_set(p, as_raw(&Nat::small(1)), 'a' as u32);
        assert_eq!(q, p);
        lean_dec(q);
    }
}
