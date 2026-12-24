//! slean-rt's string functions against stock Lean's (tests/stock/strings.lean, which prints the same
//! lines), on ASCII, multi-byte and empty strings, at every position, inside characters, past the end
//! and at positions too big for a `usize`, and on every slice between character boundaries.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{LByteArray, LString, Nat};
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos, StringPosApi};
use lean_types::init::prelude::{PosRaw, PosRawApi};
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_base::utf8;
use slean_rt::string as s;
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
                // (stock Lean v4.33.1 gives the string itself back there, and frees it while it's in use: values by hand in
                // compat_cabi.rs)
                if pi == "2^64" || pj == "2^64" {
                    continue;
                }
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
            let fast = s::utf8_extract(&l, &Nat::small(*b), &Nat::small(*e));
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
    no_text(&mut out);
    let mut sum = 0_u64;
    for n in 0..0x11_0000 {
        if char::from_u32(n).is_some() {
            let (bytes, len) = utf8::encode(n);
            let c = utf8::decode(&bytes[..len], 0).map_or(0, |(c, _)| c);
            let all = bytes[..len].iter().map(|&b| u64::from(b));
            sum = all
                .chain([u64::from(c)])
                .fold(sum, |sum, n| sum.wrapping_mul(31).wrapping_add(n));
        }
        if n % 4096 == 4095 {
            let _ = writeln!(out, "characters up to {n}: {sum}");
        }
    }
    let of = [
        0x41, 0x80, 0x90, 0x9F, 0xA0, 0xBF, 0xC1, 0xC3, 0xE0, 0xE2, 0xED, 0xF0, 0xF4, 0xF8, 0xFF,
    ];
    let longer = |l: &[Vec<u8>]| -> Vec<Vec<u8>> {
        let with = |s: &Vec<u8>| of.map(|b| [&s[..], &[b]].concat());
        l.iter().flat_map(with).collect()
    };
    let two = longer(&longer(&[vec![]]));
    let (three, four) = (longer(&two), longer(&longer(&two)));
    for s in [two, three, four].concat() {
        let line = [&s[..], b"\n"].concat();
        let _ = writeln!(out, "{s:?} reads {:?}", utf8::lossy(&line).as_bytes());
    }
    out
}

/// spec 010 FR84: strings whose bytes are no text, and numbers that are no characters: what a false proof makes.
fn no_text(out: &mut String) {
    let raw: [&[u8]; 10] = [
        &[0xff],
        &[97, 0xff, 98],
        &[0xc3],
        &[0xe2, 0x82],
        &[97, 0xf0, 0x90],
        &[0x80, 0x81, 98],
        &[97, 0xe2, 98, 99],
        &[0xf8, 1, 2, 3, 4, 5, 6],
        &[0xfc, 1, 2, 3, 4, 5, 6],
        &[0xed, 0xa0, 0x80, 122],
    ];
    let raw = raw.map(|b| s::from_utf8_unchecked(LByteArray::from_slice(b)));
    let show = |l: &LString| format!("{:?}/{}", l.as_bytes(), l.utf8_len());
    let wide = [122, 233, 0xd800, 0x11_0000, 0xffff_ffff];
    for l in &raw {
        let (name, valid) = (show(l), s::validate_utf8_array(&s::to_utf8(l.clone())));
        let _ = writeln!(out, "{name}: hash {} valid {valid}", s::hash(l));
        let size = l.as_bytes().len();
        for i in 0..size + 2 {
            let p = Nat::small(i);
            let _ = writeln!(
                out,
                "{name} @{i}: get {} get? {:?} next {} prev {} valid {}",
                s::utf8_get(l, &p),
                s::utf8_get_opt(l, &p),
                s::utf8_next(l, &p),
                s::utf8_prev(l, &p),
                s::is_valid_pos(l, &p)
            );
            for j in 0..size + 2 {
                let e = Nat::small(j);
                let x = show(&s::utf8_extract(l, &p, &e));
                let _ = writeln!(out, "{name} extract {i}..{j}: {x}");
                if i <= j && j <= size {
                    // (what `String.extract` calls in this version; from v4.34 on it's `utf8_extract_fast`)
                    let x = show(&s::utf8_extract(l, &p, &e));
                    let _ = writeln!(out, "{name} extract_fast {i}..{j}: {x}");
                }
            }
            for c in wide {
                let x = show(&s::utf8_set(l.clone(), &p, c));
                let _ = writeln!(out, "{name} set @{i} {c}: {x}");
            }
        }
        for t in std::iter::once(&LString::new("héllo")).chain(&raw) {
            let _ = writeln!(
                out,
                "{name} {}: eq {} lt {} compare {} append {} {}",
                show(t),
                s::eq(l, t),
                s::lt(l, t),
                s::compare(l, t),
                show(&s::append(l.clone(), t)),
                show(&s::append(t.clone(), l))
            );
        }
    }
    for c in wide {
        let x = u32::from(b'x');
        let mk = s::mk_list(List::from_vec([c, x, c].map(Boxed::new).to_vec()));
        let _ = writeln!(
            out,
            "push {c}: {} {} mk {}",
            show(&s::push(LString::new("héllo"), c)),
            show(&s::push(s::push(LString::new(""), c), x)),
            show(&mk)
        );
        for l in &raw {
            let _ = writeln!(
                out,
                "{} push {c}: {}",
                show(l),
                show(&s::push(l.clone(), c))
            );
        }
    }
}

/// spec 010 FR11, FR84: the safe string functions give what stock Lean's give, at every position, and of bytes that are
/// no text too.
#[test]
fn strings_are_as_in_stock_lean() {
    slean_test_env::as_in_stock("engines/slean-rt/tests/stock/strings.lean", &render());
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
