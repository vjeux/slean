//! slean-rt's `Nat` and `Int` functions against stock Lean's (tests/stock/nats.lean, which prints the
//! same lines), on boxed and big numbers around every boundary: 0, 1, the largest boxed number, one
//! limb, two limbs and many. Each result shows whether it is boxed.

// This crate's C entries, which the core's inline arithmetic calls.
use lean_obj::{Int, Nat};
use slean_base::number::{Integer, Natural};
use slean_base::random::Random;
use slean_rt::nat as n;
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

/// Shifts to the right by more than 2^32 - 1 bits, past which the runtime asks no limbs, and by a big number.
fn far() -> [Nat; 3] {
    [
        Nat::small(1 << 32),
        Nat::small(MAX_SMALL_NAT as usize),
        Nat::from_limbs(&[0, 1]),
    ]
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

/// A number of either sign, with whether it is an object.
fn signed(a: &Nat) -> String {
    let i = Integer::new(a.is_below_zero(), a.into());
    format!("{i}{}", if a.limbs().is_some() { "b" } else { "" })
}

/// spec 010 FR87: what the operations make of numbers of which one is below zero, or an object although it's small, as
/// `unsafe` code can make them.
fn below_zero(out: &mut String) {
    let small = [5, 7, (1 << 63) - 1].map(|n: u64| Nat::object_of(&Natural::from(n).into()));
    let numbers = [
        vec![(1 << 31) + 5],
        vec![1 << 63],
        vec![(1 << 63) + 1],
        vec![0, 1],
        vec![3, 64],
        vec![u64::MAX, u64::MAX],
        vec![9, 8, 7, 6, 5],
    ]
    .map(|m| Nat::with_sign(&Integer::new(true, Natural::from_limbs(m))));
    let numbers: Vec<Nat> = small.into_iter().chain(numbers).collect();
    let all: Vec<Nat> = numbers.iter().cloned().chain(values()).collect();
    for a in &numbers {
        let _ = writeln!(
            out,
            "{}: succ {} log2 {} sqrt {} bits {} repr {a} digits {} {a:x} u8 {} u64 {} usize {}",
            signed(a),
            signed(&n::big_succ(a)),
            n::log2(a),
            signed(&n::sqrt(a)),
            [0, 2, 31, 63, 64, 65]
                .map(|i| n::test_bit(a, &Nat::small(i)).to_string())
                .join(","),
            a.to_digits(),
            n::uint8_of_big_nat(a),
            n::uint64_of_big_nat(a),
            n::usize_of_big_nat(a)
        );
        for b in &all {
            for (x, y) in [(a, b), (b, a)] {
                let _ = writeln!(
                    out,
                    "{} {}: add {} mul {} div {} mod {} land {} lor {} xor {} gcd {} eq {} le {} lt {} sub {}",
                    signed(x),
                    signed(y),
                    signed(&n::big_add(x, y)),
                    signed(&n::big_mul(x, y)),
                    signed(&n::big_div(x, y)),
                    signed(&n::big_mod(x, y)),
                    signed(&n::big_land(x, y)),
                    signed(&n::big_lor(x, y)),
                    signed(&n::big_xor(x, y)),
                    signed(&n::gcd(x, y)),
                    n::big_eq(x, y),
                    n::big_le(x, y),
                    n::big_lt(x, y),
                    match x.limbs() {
                        Some(_) => signed(&n::big_sub(x, y)),
                        None => "-".into(),
                    }
                );
            }
        }
        for s in [0usize, 1, 5, 63, 64, 65, 130] {
            let s_ = Nat::small(s);
            let _ = writeln!(
                out,
                "{} shift {s}: left {} right {}",
                signed(a),
                signed(&n::shiftl(a, &s_)),
                signed(&n::big_shiftr(a, &s_))
            );
        }
        let far = far().map(|s| signed(&n::big_shiftr(a, &s)));
        let _ = writeln!(out, "{} shift far: right {}", signed(a), far.join(" "));
        for e in [0usize, 1, 2, 3, 17] {
            let e_ = Nat::small(e);
            let pm: Vec<String> = all.iter().map(|m| signed(&n::powmod(a, &e_, m))).collect();
            let _ = writeln!(
                out,
                "{} ^ {e}: {} powmod {}",
                signed(a),
                signed(&n::pow(a, &e_)),
                pm.join(",")
            );
        }
    }
    // (`BitVec.hash` of a number that isn't of its width, too)
    for a in &all {
        let of = |w| slean_rt::bits::hash(&Nat::small(w), a).to_string();
        let hashes = [0, 1, 5, 63, 64, 65, 70, 127, 128, 129, 200, 320].map(of);
        let _ = writeln!(out, "{} hash {}", signed(a), hashes.join(","));
    }
}

/// `n` words at random, with long runs of zeros and ones for each third number of them.
fn some_words(rng: &mut Random, n: usize) -> Natural {
    let word = |i: usize| {
        let word = rng.bits();
        match (n % 3 == 0 && !word.is_multiple_of(4), i % 5 < 2) {
            (true, true) => 0,
            (true, false) => u64::MAX,
            (false, _) => word,
        }
    };
    let mut words: Vec<u64> = (0..n).map(word).collect();
    words.reverse();
    Natural::from_limbs(words)
}

/// Powers modulo a number of each kind (odd, even, one with a long power of two in it, a power of two), of the lengths that
/// slean has a way of its own for and of longer ones, by exponents of up to 700 binary digits.
fn powers(out: &mut String) {
    let rng = &mut Random::new(0x4528_21e6_38d0_1377);
    for n in [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 27, 28, 56, 110, 399, 400,
    ] {
        let a = some_words(rng, n);
        let b = Nat::from(&some_words(rng, n + n / 2));
        let e = some_words(rng, 11);
        let odd = &(&a >> 1) * &Natural::from(2u64) + Natural::ONE;
        let kinds = [
            ("odd", odd.clone()),
            ("even", odd + Natural::ONE),
            ("long", &(&(&a >> (40 * n)) + Natural::ONE) << (40 * n)),
            ("two", &Natural::ONE << (64 * n - 7)),
        ];
        let digits: &[usize] = match n < 14 {
            true => &[1, 7, 8, 26, 82, 242, 700],
            false => &[8, 26],
        };
        for (kind, m) in kinds {
            for digits in digits {
                let e = Nat::from(&(&e >> (704 - digits)));
                let r = n::powmod(&b, &e, &Nat::from(&m));
                let _ = writeln!(out, "{n} {kind} {digits}: {r}");
            }
        }
    }
}

fn render() -> String {
    let mut out = String::new();
    powers(&mut out);
    below_zero(&mut out);
    let vs = values();
    for a in &vs {
        let big = a.limbs().is_some();
        let _ = writeln!(
            out,
            "{}: succ {} log2 {}",
            sn(a),
            if big { sn(&n::big_succ(a)) } else { "-".into() },
            sn(&n::log2(a))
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
                let _ = write!(line, " mod {}", sn(&r));
                // (of a multiple: anything else is no use of it)
                if b.to_small() != Some(0) && r.to_small() == Some(0) {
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
        let far = far().map(|s| sn(&n::big_shiftr(a, &s)));
        let _ = writeln!(out, "{} shift far: right {}", sn(a), far.join(" "));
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
            let m = n::int_big_mod(a, b);
            let mut line = format!(
                "{} {}: add {} sub {} mul {} div {} ediv {} mod {} emod {} eq {} le {} lt {}",
                si(a),
                si(b),
                si(&n::int_big_add(a, b)),
                si(&n::int_big_sub(a, b)),
                si(&n::int_big_mul(a, b)),
                si(&n::int_big_div(a, b)),
                si(&n::int_big_ediv(a, b)),
                si(&m),
                si(&n::int_big_emod(a, b)),
                n::int_big_eq(a, b),
                n::int_big_le(a, b),
                n::int_big_lt(a, b)
            );
            if b.to_i64() != Some(0) && m.to_i64() == Some(0) {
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

/// spec 010 FR2, FR87: the safe `Nat` and `Int` functions give what stock Lean's give, objects where those are objects, with
/// numbers below zero as with others.
#[test]
fn nats_are_as_in_stock_lean() {
    slean_test_env::as_in_stock("engines/slean-rt/tests/stock/nats.lean", &render());
}
