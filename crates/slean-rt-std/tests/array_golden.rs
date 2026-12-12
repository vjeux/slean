//! slean-rt-std's array functions against their recorded results (tests/golden/arrays.txt). The
//! results were recorded when these functions matched slean-rt's C entries, the code they replaced
//! (array_parity.rs held that comparison). `SLEAN_BLESS=1` rewrites the file from the current
//! functions.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{LArray, LByteArray, Nat, Obj};
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_rt_full as _;
use slean_rt_std::array as a;
use std::fmt::Write;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

fn objs(a: &LArray<Obj>) -> Vec<Option<usize>> {
    a.iter().map(|x| x.unbox()).collect()
}

fn render() -> String {
    let mut out = String::new();
    for n in [0usize, 1, 2, 5, 33] {
        let elems: Vec<Obj> = (0..n).map(|i| Obj::boxed(i * 7 % 256)).collect();
        let arr = LArray::from_vec(elems.clone());
        let list: List<Obj> = List::from_vec(elems.clone());
        let _ = writeln!(out, "{n}: array_mk {:?}", objs(&a::array_mk(list)));
        let l: Vec<Option<usize>> = a::array_to_list(arr.clone())
            .iter()
            .map(|x| x.unbox())
            .collect();
        let _ = writeln!(out, "{n}: array_to_list {l:?}");
        let _ = writeln!(
            out,
            "{n}: mk_array {:?}",
            objs(&a::mk_array(&Nat::small(n), Obj::boxed(42)))
        );
        let ba = a::byte_array_mk(arr.clone());
        let _ = writeln!(out, "{n}: byte_array_mk {:?}", ba.as_slice());
        let _ = writeln!(
            out,
            "{n}: byte_array_data {:?}",
            objs(&a::byte_array_data(ba.clone()))
        );
        let _ = writeln!(out, "{n}: byte_array_hash {}", a::byte_array_hash(&ba));
        let floats: LArray<Boxed<f64>> =
            LArray::from_vec((0..n).map(|i| Boxed::new(i as f64 * 1.5 - 3.0)).collect());
        let fa = a::float_array_mk(floats);
        let bits: Vec<u64> = fa.as_slice().iter().map(|x| x.to_bits()).collect();
        let _ = writeln!(out, "{n}: float_array_mk {bits:?}");
        let back: Vec<u64> = a::float_array_data(fa)
            .iter()
            .map(|x| x.get().to_bits())
            .collect();
        let _ = writeln!(out, "{n}: float_array_data {back:?}");
    }
    let arrays: Vec<LByteArray> = [&b""[..], b"a", b"ab", b"b", b"\xff", b"abc"]
        .iter()
        .map(|s| LByteArray::from_slice(s))
        .collect();
    for x in &arrays {
        for y in &arrays {
            let _ = writeln!(
                out,
                "{:?} {:?}: lt {} compare {}",
                x.as_slice(),
                y.as_slice(),
                a::byte_array_lt(x, y),
                a::byte_array_compare(x, y)
            );
        }
    }
    out
}

/// spec 010 FR1: the safe array functions give the recorded results (Lean's, through slean-rt's
/// C entries when recorded).
#[test]
fn arrays_match_the_recorded_results() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/arrays.txt");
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
