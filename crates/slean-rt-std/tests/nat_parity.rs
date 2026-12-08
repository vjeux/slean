//! slean-rt-std's `Nat` entries against slean-rt's C entries (the code they replace), on boxed
//! and big numbers around every boundary: 0, 1, the largest boxed number, one limb, two limbs and
//! many.

use lean_obj::Nat;
use lean_obj::ffi::{as_raw, from_raw};
use slean_rt::lean::*;

use slean_rt_std::nat as n;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

fn values() -> Vec<Nat> {
    let max_small = LEAN_MAX_SMALL_NAT as u64;
    let mut v: Vec<Nat> = [
        0u64,
        1,
        2,
        3,
        7,
        1 << 32,
        max_small - 1,
        max_small,
        max_small + 1,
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

/// `a` and the runtime's owned result `raw` are the same number, both boxed or both big.
fn same(a: &Nat, raw: *mut lean_object) -> bool {
    // SAFETY: `raw` is an owned Nat the runtime returned.
    let b: Nat = unsafe { from_raw(raw) };
    *a == b && a.limbs().is_some() == b.limbs().is_some()
}

/// spec 010 FR2: the safe `Nat` entries give the C entries' results, boxed where they box.
#[test]
fn nat_entries_match_the_runtime() {
    let vs = values();
    for a in &vs {
        let ar = as_raw(a);
        // SAFETY: borrowed numbers; owned results.
        unsafe {
            if a.limbs().is_some() {
                assert!(same(&n::big_succ(a), lean_nat_big_succ(ar)), "succ {a:?}");
            }
            assert!(same(&n::log2(a), lean_nat_log2(ar)), "log2 {a:?}");
            assert_eq!(
                n::size_in_bytes(a),
                lean_nat_size_in_bytes(ar),
                "size {a:?}"
            );
            for b in &vs {
                let br = as_raw(b);
                assert!(
                    same(&n::big_add(a, b), lean_nat_big_add(ar, br)),
                    "add {a:?} {b:?}"
                );
                assert!(
                    same(&n::big_mul(a, b), lean_nat_big_mul(ar, br)),
                    "mul {a:?} {b:?}"
                );
                assert!(
                    same(&n::big_div(a, b), lean_nat_big_div(ar, br)),
                    "div {a:?} {b:?}"
                );
                assert!(
                    same(&n::big_land(a, b), lean_nat_big_land(ar, br)),
                    "land {a:?} {b:?}"
                );
                assert!(
                    same(&n::big_lor(a, b), lean_nat_big_lor(ar, br)),
                    "lor {a:?} {b:?}"
                );
                assert!(
                    same(&n::big_xor(a, b), lean_nat_big_xor(ar, br)),
                    "xor {a:?} {b:?}"
                );
                assert!(same(&n::gcd(a, b), lean_nat_gcd(ar, br)), "gcd {a:?} {b:?}");
                if a.limbs().is_some() || b.limbs().is_some() {
                    // the big entries' contract: lean.h calls them when an argument is big
                    assert!(
                        same(&n::big_sub(a, b), lean_nat_big_sub(ar, br)),
                        "sub {a:?} {b:?}"
                    );
                    assert_eq!(n::big_eq(a, b), lean_nat_big_eq(ar, br), "eq {a:?} {b:?}");
                    assert_eq!(n::big_le(a, b), lean_nat_big_le(ar, br), "le {a:?} {b:?}");
                    assert_eq!(n::big_lt(a, b), lean_nat_big_lt(ar, br), "lt {a:?} {b:?}");
                }
                if a.limbs().is_some() {
                    let r = n::big_mod(a, b);
                    let want = lean_nat_big_mod(ar, br);
                    // a smaller big number gives a new object; `b = 0` gives `a` itself
                    assert_eq!(as_raw(&r) == ar, want == ar, "mod identity {a:?} {b:?}");
                    assert!(same(&r, want), "mod {a:?} {b:?}");
                }
            }
            for s in [0usize, 1, 5, 63, 64, 65, 130] {
                let sn = Nat::small(s);
                let sr = as_raw(&sn);
                assert!(
                    same(&n::shiftl(a, &sn), lean_nat_shiftl(ar, sr)),
                    "shiftl {a:?} {s}"
                );
                assert!(
                    same(&n::big_shiftr(a, &sn), lean_nat_big_shiftr(ar, sr)),
                    "shiftr {a:?} {s}"
                );
            }
            for e in [0usize, 1, 2, 3, 17] {
                let en = Nat::small(e);
                let er = as_raw(&en);
                assert!(same(&n::pow(a, &en), lean_nat_pow(ar, er)), "pow {a:?} {e}");
                for m in &vs {
                    let mr = as_raw(m);
                    assert!(
                        same(&n::powmod(a, &en, m), lean_nat_powmod(ar, er, mr)),
                        "powmod {a:?} {e} {m:?}"
                    );
                }
            }
        }
    }
    for (x, y) in [
        (usize::MAX, 2usize),
        (1 << 40, 1 << 40),
        (usize::MAX, usize::MAX),
    ] {
        // SAFETY: an owned result.
        assert!(
            same(&n::overflow_mul(x, y), unsafe {
                lean_nat_overflow_mul(x, y)
            }),
            "overflow_mul {x} {y}"
        );
    }
    for x in [LEAN_MAX_SMALL_NAT as u64 + 1, u64::MAX] {
        // SAFETY: an owned result.
        assert!(
            same(&n::big_u64_to_nat(x), unsafe { lean_big_uint64_to_nat(x) }),
            "uint64 {x}"
        );
    }
}

fn ints() -> Vec<lean_obj::Int> {
    use lean_obj::Int;
    let mut v: Vec<Int> = [
        0i64,
        1,
        -1,
        2,
        -7,
        i32::MAX as i64,
        i32::MIN as i64,
        i32::MAX as i64 + 1,
        i32::MIN as i64 - 1,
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

/// `a` and the runtime's owned result `raw` are the same integer, both boxed or both big.
fn same_int(a: &lean_obj::Int, raw: *mut lean_object) -> bool {
    // SAFETY: `raw` is an owned Int the runtime returned.
    let b: lean_obj::Int = unsafe { from_raw(raw) };
    a.to_i64() == b.to_i64() && a.parts() == b.parts()
}

/// spec 010 FR2: the safe `Int` entries give the C entries' results, boxed where they box.
#[test]
fn int_entries_match_the_runtime() {
    let vs = ints();
    for a in &vs {
        let ar = as_raw(a);
        // SAFETY: borrowed integers; owned results.
        unsafe {
            if a.parts().is_some() {
                assert!(
                    same_int(&n::int_big_neg(a), lean_int_big_neg(ar)),
                    "neg {a:?}"
                );
                assert_eq!(
                    n::int_big_nonneg(a),
                    lean_int_big_nonneg(ar),
                    "nonneg {a:?}"
                );
                assert_eq!(
                    n::int64_of_big_int(a),
                    lean_int64_of_big_int(ar),
                    "int64_of {a:?}"
                );
                if n::int_big_nonneg(a) {
                    lean_inc(ar);
                    assert!(
                        same(&n::big_int_to_nat(a), lean_big_int_to_nat(ar)),
                        "toNat {a:?}"
                    );
                }
            }
            for b in &vs {
                if a.parts().is_none() && b.parts().is_none() {
                    continue;
                }
                let br = as_raw(b);
                assert!(
                    same_int(&n::int_big_add(a, b), lean_int_big_add(ar, br)),
                    "add {a:?} {b:?}"
                );
                assert!(
                    same_int(&n::int_big_sub(a, b), lean_int_big_sub(ar, br)),
                    "sub {a:?} {b:?}"
                );
                assert!(
                    same_int(&n::int_big_mul(a, b), lean_int_big_mul(ar, br)),
                    "mul {a:?} {b:?}"
                );
                assert!(
                    same_int(&n::int_big_div(a, b), lean_int_big_div(ar, br)),
                    "div {a:?} {b:?}"
                );
                assert!(
                    same_int(&n::int_big_ediv(a, b), lean_int_big_ediv(ar, br)),
                    "ediv {a:?} {b:?}"
                );
                let (r, want) = (n::int_big_mod(a, b), lean_int_big_mod(ar, br));
                assert_eq!(as_raw(&r) == ar, want == ar, "mod identity {a:?} {b:?}");
                assert!(same_int(&r, want), "mod {a:?} {b:?}");
                let (r, want) = (n::int_big_emod(a, b), lean_int_big_emod(ar, br));
                assert_eq!(as_raw(&r) == ar, want == ar, "emod identity {a:?} {b:?}");
                assert!(same_int(&r, want), "emod {a:?} {b:?}");
                assert_eq!(
                    n::int_big_eq(a, b),
                    lean_int_big_eq(ar, br),
                    "eq {a:?} {b:?}"
                );
                assert_eq!(
                    n::int_big_le(a, b),
                    lean_int_big_le(ar, br),
                    "le {a:?} {b:?}"
                );
                assert_eq!(
                    n::int_big_lt(a, b),
                    lean_int_big_lt(ar, br),
                    "lt {a:?} {b:?}"
                );
            }
        }
    }
    for x in [
        LEAN_MAX_SMALL_INT as i64 + 1,
        i64::MAX,
        LEAN_MIN_SMALL_INT as i64 - 1,
        i64::MIN,
    ] {
        // SAFETY: an owned result.
        assert!(
            same_int(&n::big_int64_to_int(x), unsafe { lean_big_int64_to_int(x) }),
            "int64 {x}"
        );
    }
    for x in [LEAN_MAX_SMALL_INT as usize + 1, usize::MAX] {
        // SAFETY: an owned result.
        assert!(
            same_int(&n::big_size_t_to_int(x), unsafe {
                lean_big_size_t_to_int(x)
            }),
            "size_t {x}"
        );
    }
    for a in values().iter().filter(|a| a.limbs().is_some()) {
        // SAFETY: a borrowed number.
        unsafe {
            assert_eq!(
                n::uint64_of_big_nat(a),
                lean_uint64_of_big_nat(as_raw(a)),
                "uint64_of {a:?}"
            );
            assert_eq!(
                n::usize_of_big_nat(a),
                lean_usize_of_big_nat(as_raw(a)),
                "usize_of {a:?}"
            );
        }
    }
}
