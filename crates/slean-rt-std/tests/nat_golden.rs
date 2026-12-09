//! slean-rt-std's `Nat` and `Int` functions against their recorded results
//! (tests/golden/nats.txt), on boxed and big numbers around every boundary: 0, 1, the largest
//! boxed number, one limb, two limbs and many. Each result shows whether it is boxed, and `mod`
//! whether it returns its argument itself. The results were recorded when these functions matched
//! slean-rt's C entries, the code they replaced (nat_parity.rs held that comparison).
//! `SLEAN_BLESS=1` rewrites the file from the current functions.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::ffi::as_raw;
use lean_obj::{Int, Nat};
use slean_rt_full as _;
use slean_rt_std::nat as n;
use std::fmt::Write;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

const MAX_SMALL_NAT: u64 = usize::MAX as u64 >> 1;
const MAX_SMALL_INT: i64 = i32::MAX as i64;
const MIN_SMALL_INT: i64 = i32::MIN as i64;

fn values() -> Vec<Nat> {
    let mut v: Vec<Nat> = [
        0u64,
        1,
        2,
        3,
        7,
        1 << 32,
        MAX_SMALL_NAT - 1,
        MAX_SMALL_NAT,
        MAX_SMALL_NAT + 1,
        u64::MAX,
    ]
    .iter()
    .map(|&x| Nat::from_u64(x))
    .collect();
    v.push(Nat::from_limbs(&[0, 1]));
    v.push(Nat::from_limbs(&[3, 0, 1]));
    v.push(Nat::from_limbs(&[u64::MAX, u64::MAX]));
    v.push(Nat::from_limbs(&[
        0x1234_5678_9abc_def0,
        0xfedc_ba98_7654_3210,
        42,
    ]));
    v.push(Nat::from_limbs(
        &(1..=9)
            .map(|i: u64| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect::<Vec<_>>(),
    ));
    v
}

fn ints() -> Vec<Int> {
    let mut v: Vec<Int> = [
        0i64,
        1,
        -1,
        2,
        -7,
        MAX_SMALL_INT,
        MIN_SMALL_INT,
        MAX_SMALL_INT + 1,
        MIN_SMALL_INT - 1,
        i64::MAX,
        i64::MIN,
    ]
    .iter()
    .map(|&x| Int::from_i64(x))
    .collect();
    for (neg, mag) in [
        (false, vec![0, 1]),
        (true, vec![0, 1]),
        (true, vec![u64::MAX, u64::MAX]),
        (false, vec![5, 6, 7]),
        (true, vec![9, 8, 7, 6, 5]),
    ] {
        v.push(Int::from_parts(neg, &mag));
    }
    v
}

/// A number with whether it is big.
fn sn(a: &Nat) -> String {
    format!("{a}{}", if a.limbs().is_some() { "b" } else { "" })
}

/// An integer with whether it is big.
fn si(a: &Int) -> String {
    match a.parts() {
        Some((neg, mag)) => format!("{}{:x?}b", if neg { "-" } else { "" }, mag),
        None => format!("{}", a.to_i64().expect("a boxed integer")),
    }
}

fn render() -> String {
    let mut out = String::new();
    let vs = values();
    for a in &vs {
        let big = a.limbs().is_some();
        let _ = writeln!(
            out,
            "{}: succ {} log2 {} size {}",
            sn(a),
            if big { sn(&n::big_succ(a)) } else { "-".into() },
            sn(&n::log2(a)),
            n::size_in_bytes(a)
        );
        if big {
            let _ = writeln!(
                out,
                "{}: u8 {} u16 {} u32 {} u64 {} usize {}",
                sn(a),
                n::uint8_of_big_nat(a),
                n::uint16_of_big_nat(a),
                n::uint32_of_big_nat(a),
                n::uint64_of_big_nat(a),
                n::usize_of_big_nat(a)
            );
        }
        for b in &vs {
            let mut line = format!(
                "{} {}: add {} mul {} div {} land {} lor {} xor {} gcd {}",
                sn(a),
                sn(b),
                sn(&n::big_add(a, b)),
                sn(&n::big_mul(a, b)),
                sn(&n::big_div(a, b)),
                sn(&n::big_land(a, b)),
                sn(&n::big_lor(a, b)),
                sn(&n::big_xor(a, b)),
                sn(&n::gcd(a, b))
            );
            if big || b.limbs().is_some() {
                let _ = write!(
                    line,
                    " sub {} eq {} le {} lt {}",
                    sn(&n::big_sub(a, b)),
                    n::big_eq(a, b),
                    n::big_le(a, b),
                    n::big_lt(a, b)
                );
            }
            if big {
                let r = n::big_mod(a, b);
                let _ = write!(line, " mod {} same {}", sn(&r), as_raw(&r) == as_raw(a));
                if b.to_small() != Some(0) {
                    let _ = write!(line, " divExact {}", sn(&n::big_div_exact(a, b)));
                }
            }
            let _ = writeln!(out, "{line}");
        }
        for s in [0usize, 1, 5, 63, 64, 65, 130] {
            let s_ = Nat::small(s);
            let _ = writeln!(
                out,
                "{} shift {s}: left {} right {}",
                sn(a),
                sn(&n::shiftl(a, &s_)),
                sn(&n::big_shiftr(a, &s_))
            );
        }
        for e in [0usize, 1, 2, 3, 17] {
            let e_ = Nat::small(e);
            let pm: Vec<String> = vs.iter().map(|m| sn(&n::powmod(a, &e_, m))).collect();
            let _ = writeln!(
                out,
                "{} ^ {e}: {} powmod {}",
                sn(a),
                sn(&n::pow(a, &e_)),
                pm.join(",")
            );
        }
    }
    for (x, y) in [
        (usize::MAX, 2usize),
        (1 << 40, 1 << 40),
        (usize::MAX, usize::MAX),
    ] {
        let _ = writeln!(out, "overflow_mul {x} {y}: {}", sn(&n::overflow_mul(x, y)));
    }
    for x in [MAX_SMALL_NAT + 1, u64::MAX] {
        let _ = writeln!(
            out,
            "of_u64 {x}: {} of_usize: {}",
            sn(&n::big_u64_to_nat(x)),
            sn(&n::big_usize_to_nat(x as usize))
        );
    }
    let is = ints();
    for a in &is {
        if a.parts().is_some() {
            let _ = writeln!(
                out,
                "{}: neg {} nonneg {} i8 {} i16 {} i32 {} i64 {} isize {} toNat {}",
                si(a),
                si(&n::int_big_neg(a)),
                n::int_big_nonneg(a),
                n::int8_of_big_int(a),
                n::int16_of_big_int(a),
                n::int32_of_big_int(a),
                n::int64_of_big_int(a),
                n::isize_of_big_int(a),
                if n::int_big_nonneg(a) {
                    sn(&n::big_int_to_nat(a))
                } else {
                    "-".into()
                }
            );
        }
        for b in &is {
            if a.parts().is_none() && b.parts().is_none() {
                continue;
            }
            let (m, e) = (n::int_big_mod(a, b), n::int_big_emod(a, b));
            let mut line = format!(
                "{} {}: add {} sub {} mul {} div {} ediv {} mod {} same {} emod {} same {} eq {} le {} lt {}",
                si(a),
                si(b),
                si(&n::int_big_add(a, b)),
                si(&n::int_big_sub(a, b)),
                si(&n::int_big_mul(a, b)),
                si(&n::int_big_div(a, b)),
                si(&n::int_big_ediv(a, b)),
                si(&m),
                as_raw(&m) == as_raw(a),
                si(&e),
                as_raw(&e) == as_raw(a),
                n::int_big_eq(a, b),
                n::int_big_le(a, b),
                n::int_big_lt(a, b)
            );
            if b.to_i64() != Some(0) {
                let _ = write!(line, " divExact {}", si(&n::int_big_div_exact(a, b)));
            }
            let _ = writeln!(out, "{line}");
        }
    }
    for x in [MAX_SMALL_INT + 1, i64::MAX, MIN_SMALL_INT - 1, i64::MIN] {
        let _ = writeln!(out, "of_i64 {x}: {}", si(&n::big_int64_to_int(x)));
    }
    for x in [MAX_SMALL_INT as usize + 1, usize::MAX] {
        let _ = writeln!(out, "of_size_t {x}: {}", si(&n::big_size_t_to_int(x)));
    }
    out
}

/// spec 010 FR2: the safe `Nat` and `Int` functions give the recorded results (Lean's, through
/// slean-rt's C entries when recorded), boxed where they box.
#[test]
fn nats_match_the_recorded_results() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/nats.txt");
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
