//! slean-rt-std's string functions against their recorded results (tests/golden/strings.txt), on
//! ASCII, multi-byte and empty strings, at every position, inside characters, past the end and
//! at positions too big for a `usize`. The results were recorded when these functions matched
//! slean-rt's C entries, the code they replaced (string_parity.rs held that comparison).
//! `SLEAN_BLESS=1` rewrites the file from the current functions.

use lean_obj::{LByteArray, LString, Nat};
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
