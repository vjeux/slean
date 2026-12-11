//! slean-rt-std's string functions against their recorded results (tests/golden/strings.txt), on
//! ASCII, multi-byte and empty strings, at every position, inside characters, past the end and
//! at positions too big for a `usize`, and on every slice between character boundaries. The
//! results were recorded when these functions matched slean-rt's C entries, the code they
//! replaced (a parity test held that comparison until the entries moved here).
//! `SLEAN_BLESS=1` rewrites the file from the current functions.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{LByteArray, LString, Nat};
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos, StringPosApi};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_rt_full as _;
use slean_rt_std::string as s;
use std::fmt::Write;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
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

const CHARS: [char; 3] = ['z', 'é', '😀'];

fn positions(st: &str) -> Vec<(String, Nat)> {
    let mut v: Vec<(String, Nat)> = (0..st.len() + 3)
        .map(|i| (i.to_string(), Nat::small(i)))
        .collect();
    // too big for a boxed scalar
    v.push(("2^64".to_string(), Nat::from_limbs(&[0, 1])));
    v
}

fn show(l: &LString) -> String {
    format!(
        "{:?}/{}",
        String::from_utf8_lossy(l.as_bytes()),
        l.utf8_len()
    )
}

fn render() -> String {
    let mut out = String::new();
    for st in STRINGS {
        let l = LString::new(st);
        for (pi, i) in positions(st) {
            let _ = writeln!(
                out,
                "{st:?} @{pi}: get {} get? {:?} next {} prev {} valid {}",
                s::utf8_get(&l, &i),
                s::utf8_get_opt(&l, &i),
                s::utf8_next(&l, &i),
                s::utf8_prev(&l, &i),
                s::is_valid_pos(&l, &i)
            );
            for (pj, j) in positions(st) {
                let _ = writeln!(
                    out,
                    "{st:?} extract {pi}..{pj}: {}",
                    show(&s::utf8_extract(&l, &i, &j))
                );
            }
            for c in CHARS {
                let _ = writeln!(
                    out,
                    "{st:?} set @{pi} {c:?}: {}",
                    show(&s::utf8_set(l.clone(), &i, c as u32))
                );
            }
        }
        let bytes = s::to_utf8(l.clone());
        let _ = writeln!(
            out,
            "{st:?}: hash {} utf8 {:?} valid {} back {}",
            s::hash(&l),
            bytes.as_slice(),
            s::validate_utf8_array(&bytes),
            show(&s::from_utf8_unchecked(bytes.clone()))
        );
        for c in CHARS {
            let _ = writeln!(
                out,
                "{st:?} push {c:?}: {}",
                show(&s::push(l.clone(), c as u32))
            );
        }
        for b in STRINGS {
            let lb = LString::new(b);
            let _ = writeln!(
                out,
                "{st:?} {b:?}: eq {} lt {} compare {} append {}",
                s::eq(&l, &lb),
                s::lt(&l, &lb),
                s::compare(&l, &lb),
                show(&s::append(l.clone(), &lb))
            );
        }
    }
    for st in STRINGS {
        let cs: List<Boxed<u32>> =
            List::from_vec(st.chars().map(|c| Boxed::new(c as u32)).collect());
        let _ = writeln!(out, "mk {st:?}: {}", show(&s::mk_list(cs)));
        let l = LString::new(st);
        let sl = slices(st, &l);
        for (b, e, x) in &sl {
            let fast = s::utf8_extract_fast_nat(&l, &Nat::small(*b), &Nat::small(*e));
            let lt: String = sl
                .iter()
                .map(|(_, _, y)| if s::slice_dec_lt(x, y) { '1' } else { '0' })
                .collect();
            let _ = writeln!(
                out,
                "{st:?} {b}..{e}: extract_fast {} slice_hash {} slice_lt {lt}",
                show(&fast),
                s::slice_hash_obj(x)
            );
        }
    }
    for n in [0, 7, 10, 12345, usize::MAX] {
        let _ = writeln!(out, "of_usize {n}: {}", show(&s::of_usize(n)));
    }
    for bad in [
        &[0xffu8][..],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[b'a', 0xe2, 0x82],
    ] {
        let _ = writeln!(
            out,
            "validate {bad:?}: {}",
            s::validate_utf8_array(&LByteArray::from_slice(bad))
        );
    }
    out
}

/// spec 010 FR11: the safe string functions give the recorded results (Lean's, through slean-rt's
/// C entries when recorded) at every position.
#[test]
fn strings_match_the_recorded_results() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/strings.txt");
    let got = render();
    if std::env::var_os("SLEAN_BLESS").is_some() {
        std::fs::write(path, &got).unwrap();
    }
    let want = std::fs::read_to_string(path).unwrap();
    for (n, (g, w)) in got.lines().zip(want.lines()).enumerate() {
        assert_eq!(g, w, "line {}", n + 1);
    }
    assert_eq!(got.lines().count(), want.lines().count(), "line count");
}

/// The slices of `l` between character boundaries, with their byte ranges.
fn slices(st: &str, l: &LString) -> Vec<(usize, usize, Slice)> {
    let bounds: Vec<usize> = st
        .char_indices()
        .map(|(i, _)| i)
        .chain([st.len()])
        .collect();
    let mut v = Vec::new();
    for &b in &bounds {
        for &e in &bounds {
            if b <= e {
                let pos = |n: usize| StringPos::mk(PosRaw::mk(Nat::small(n)));
                v.push((b, e, Slice::mk(l.clone(), pos(b), pos(e))));
            }
        }
    }
    v
}

/// spec 010 FR11: `String.set` of an ASCII character over an ASCII one writes in place when the
/// string is exclusive, as Lean's runtime does, and copies a shared one.
#[test]
fn set_writes_in_place_when_exclusive() {
    use lean_obj::ffi::as_raw;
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
