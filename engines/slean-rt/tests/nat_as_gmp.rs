//! slean-rt's functions on big numbers beside GMP's, which Lean computes with: stock Lean's library gives GMP's functions out, and each result here is
//! compared with theirs, limb for limb. (On Linux alone, where such a library is a `.so`.)
#![cfg(target_os = "linux")]

use lean_obj::{Int, Nat};
use slean_base::number::{Integer, Natural};
use slean_base::random::Random;
use slean_rt::nat as n;
use std::ffi::{CString, c_char, c_int, c_void};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut c_void) -> *mut c_void {
    1 as *mut c_void // lean_box(0)
}

/// GMP's `mpz_t`.
#[repr(C)]
struct Mpz {
    alloc: c_int,
    size: c_int,
    limbs: *mut u64,
}

type Of = unsafe extern "C" fn(*mut Mpz);
type OfTwo = unsafe extern "C" fn(*mut Mpz, *const Mpz, *const Mpz);
type OfWord = unsafe extern "C" fn(*mut Mpz, *const Mpz, u64);

macro_rules! gmp {
    ($($name:ident: $ty:ty = $symbol:literal,)*) => {
        /// The functions of GMP's that the tests ask, out of stock Lean's library.
        struct Gmp { $($name: $ty,)* }

        impl Gmp {
            fn new() -> Gmp {
                let lean = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
                let path = lean.join("lib/lean/libleanshared.so");
                let path = CString::new(path.to_str().expect("a path")).expect("a path");
                // SAFETY: stock Lean's library, whose own functions nobody calls here; those of GMP by the types that `gmp.h` gives them.
                unsafe {
                    let library = libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
                    assert!(!library.is_null(), "{path:?}");
                    Gmp { $($name: {
                        let f = libc::dlsym(library, $symbol.as_ptr());
                        assert!(!f.is_null(), "{:?}", $symbol);
                        std::mem::transmute::<*mut c_void, $ty>(f)
                    },)* }
                }
            }
        }
    };
}

gmp! {
    init: Of = c"__gmpz_init",
    clear: Of = c"__gmpz_clear",
    room: unsafe extern "C" fn(*mut Mpz, i64) -> *mut u64 = c"__gmpz_realloc",
    add: OfTwo = c"__gmpz_add",
    sub: OfTwo = c"__gmpz_sub",
    mul: OfTwo = c"__gmpz_mul",
    tdiv_q: OfTwo = c"__gmpz_tdiv_q",
    tdiv_r: OfTwo = c"__gmpz_tdiv_r",
    gcd: OfTwo = c"__gmpz_gcd",
    and: OfTwo = c"__gmpz_and",
    or: OfTwo = c"__gmpz_ior",
    xor: OfTwo = c"__gmpz_xor",
    shl: OfWord = c"__gmpz_mul_2exp",
    shr: OfWord = c"__gmpz_tdiv_q_2exp",
    pow: OfWord = c"__gmpz_pow_ui",
    cmp: unsafe extern "C" fn(*const Mpz, *const Mpz) -> c_int = c"__gmpz_cmp",
    digits: unsafe extern "C" fn(*const Mpz, c_int) -> usize = c"__gmpz_sizeinbase",
    get_str: unsafe extern "C" fn(*mut c_char, c_int, *const Mpz) -> *mut c_char = c"__gmpz_get_str",
}

/// A number of GMP's.
struct Z<'a>(&'a Gmp, Mpz);

impl Drop for Z<'_> {
    fn drop(&mut self) {
        // SAFETY: a number that `init` made.
        unsafe { (self.0.clear)(&mut self.1) }
    }
}

impl Gmp {
    /// What `f` makes of a new number.
    fn made(&self, f: impl FnOnce(*mut Mpz)) -> Z<'_> {
        let mut z = Mpz {
            alloc: 0,
            size: 0,
            limbs: std::ptr::null_mut(),
        };
        // SAFETY: room for a number, which `init` makes one.
        unsafe { (self.init)(&mut z) };
        f(&mut z);
        Z(self, z)
    }

    fn number(&self, i: &Integer) -> Z<'_> {
        let m = i.magnitude().limbs();
        // SAFETY: a number that `init` made, which gets room for the limbs of `m` and then has them.
        self.made(|z| unsafe {
            (self.room)(z, m.len() as i64);
            std::ptr::copy_nonoverlapping(m.as_ptr(), (*z).limbs, m.len());
            let size = m.len() as c_int;
            (*z).size = if i.is_below_zero() { -size } else { size };
        })
    }

    fn of_two(&self, f: OfTwo, a: &Z, b: &Z) -> Integer {
        // SAFETY: three numbers that `init` made.
        self.made(|z| unsafe { f(z, &a.1, &b.1) }).value()
    }

    fn of_word(&self, f: OfWord, a: &Z, k: usize) -> Integer {
        // SAFETY: two numbers that `init` made.
        self.made(|z| unsafe { f(z, &a.1, k as u64) }).value()
    }
}

impl Z<'_> {
    fn value(&self) -> Integer {
        let n = self.1.size.unsigned_abs() as usize;
        let limbs = match n {
            0 => vec![],
            // SAFETY: the limbs that a number of GMP's has.
            _ => unsafe { std::slice::from_raw_parts(self.1.limbs, n) }.to_vec(),
        };
        Integer::new(self.1.size < 0, Natural::from_limbs(limbs))
    }

    fn decimal(&self) -> String {
        // SAFETY: room for as many digits as the number has, a sign and an end.
        unsafe {
            let mut text = vec![0u8; (self.0.digits)(&self.1, 10) + 2];
            (self.0.get_str)(text.as_mut_ptr().cast(), 10, &self.1);
            let end = text.iter().position(|&c| c == 0).expect("an end");
            String::from_utf8(text[..end].to_vec()).expect("digits")
        }
    }
}

/// `n` limbs with none that's 0 above them: random, all ones, a power of two or a number beside one, or long runs of zeros and of ones.
fn limbs(r: &mut Random, n: usize) -> Vec<u64> {
    let kind = r.below(6);
    let mut v: Vec<u64> = (0..n).map(|_| r.bits()).collect();
    match kind {
        0 => v.fill(u64::MAX),
        1 | 2 => {
            v.fill(if kind == 1 { 0 } else { u64::MAX });
            if let Some(top) = v.last_mut() {
                *top = (1 << r.below(64)) - u64::from(kind == 2);
            }
            let low = r.below(2u64);
            v.first_mut().into_iter().for_each(|x| *x ^= low);
        }
        3 => {
            let mut run = 0;
            for x in &mut v {
                if r.chance(1, 4) {
                    run = *r.pick(&[0, u64::MAX, r.clone().bits()]);
                }
                *x = run;
            }
        }
        _ => {}
    }
    if let Some(top) = v.last_mut() {
        let less = r.below(64) * r.below(2usize);
        *top = (*top >> less).max(1);
    }
    v
}

/// spec 010 FR2: `==` of the big number `x` with itself, which is one object, and with a copy; and of numbers that have one bit of it otherwise,
/// in whichever limb, or another sign: none of these is equal to it.
fn equal_or_not(r: &mut Random, x: &Nat) {
    let limbs = x.limbs().expect("a big number");
    let int = |below_zero, limbs: &[u64]| Int::from_parts(below_zero, limbs);
    let (above, below) = (int(false, limbs), int(true, limbs));
    let (copy, copy_below) = (Nat::from_limbs(limbs), int(true, limbs));
    assert!(n::big_eq(x, x) && n::big_eq(x, &copy), "{x:?}");
    assert!(n::int_big_eq(&below, &below) && n::int_big_eq(&below, &copy_below));
    assert!(!n::int_big_eq(&above, &below) && !n::int_big_eq(&below, &above));
    for k in [0, limbs.len() - 1, r.below(limbs.len())] {
        let mut other = limbs.to_vec();
        other[k] ^= 1 << r.below(64);
        let (y, z) = (Nat::from_limbs(&other), int(true, &other));
        assert!(!n::big_eq(x, &y) && !n::big_eq(&y, x), "{x:?} {y:?}");
        assert!(!n::int_big_eq(&above, &int(false, &other)));
        assert!(!n::int_big_eq(&below, &z) && !n::int_big_eq(&z, &below));
    }
}

/// Every operation on one pair of numbers of `n` and `m` limbs, beside GMP.
fn compare(gmp: &Gmp, r: &mut Random, n: usize, m: usize) {
    let x = Natural::from_limbs(limbs(r, n));
    let y = match r.below(8) {
        0 => x.clone(),
        1 => &x + Natural::ONE,
        2 => &x - Natural::ONE,
        3 => {
            let k = r.below(64 * n + 1);
            &(&x >> k) << k
        }
        _ => Natural::from_limbs(limbs(r, m)),
    };
    let (i, j) = (
        Integer::new(r.chance(1, 2), x.clone()),
        Integer::new(r.chance(1, 2), y.clone()),
    );
    let [x, y] = [x, y].map(Integer::from);
    let [a, b, za, zb] = [&x, &y, &i, &j].map(|x| gmp.number(x));
    let [p, q] = [&x, &y].map(|x| Nat::from(x.magnitude()));
    let [i, j] = [&i, &j].map(Int::from);
    let what = || format!("of {x:?} and {y:?}");
    // (`lean.h` computes with two small ones itself, and asks only where one is an object.)
    if p.limbs().is_some() || q.limbs().is_some() {
        let two: [(&str, fn(&Nat, &Nat) -> Nat, OfTwo); 7] = [
            ("+", n::big_add, gmp.add),
            ("*", n::big_mul, gmp.mul),
            ("&&&", n::big_land, gmp.and),
            ("|||", n::big_lor, gmp.or),
            ("^^^", n::big_xor, gmp.xor),
            ("/", n::big_div, gmp.tdiv_q),
            ("%", n::big_mod, gmp.tdiv_r),
        ];
        for (op, ours, theirs) in two {
            if y.is_zero() && matches!(op, "/" | "%") {
                continue;
            }
            let right = gmp.of_two(theirs, &a, &b);
            assert!(
                Natural::from(&ours(&p, &q)) == *right.magnitude(),
                "{op} {}",
                what()
            );
        }
        let right = gmp.of_two(gmp.sub, &a, &b).to_natural();
        assert!(Natural::from(&n::big_sub(&p, &q)) == right, "- {}", what());
        // SAFETY: two numbers.
        let order = unsafe { (gmp.cmp)(&a.1, &b.1) };
        assert_eq!(n::big_le(&p, &q), order <= 0, "≤ {}", what());
        assert_eq!(n::big_lt(&p, &q), order < 0, "< {}", what());
        assert_eq!(n::big_eq(&p, &q), order == 0, "= {}", what());
        if p.limbs().is_some() {
            equal_or_not(r, &p);
        }
    }
    let right = gmp.of_two(gmp.gcd, &a, &b);
    assert!(
        Natural::from(&n::gcd(&p, &q)) == *right.magnitude(),
        "gcd {}",
        what()
    );
    let right = gmp.of_two(gmp.mul, &a, &a);
    assert!(
        Natural::from(&n::big_mul(&p, &p)) == *right.magnitude(),
        "squared {}",
        what()
    );
    let int: [(&str, fn(&Int, &Int) -> Int, OfTwo); 5] = [
        ("+", n::int_big_add, gmp.add),
        ("-", n::int_big_sub, gmp.sub),
        ("*", n::int_big_mul, gmp.mul),
        ("tdiv", n::int_big_div, gmp.tdiv_q),
        ("tmod", n::int_big_mod, gmp.tdiv_r),
    ];
    for (op, ours, theirs) in int {
        if y.is_zero() && op.starts_with('t') {
            continue;
        }
        let right = gmp.of_two(theirs, &za, &zb);
        assert!(Integer::from(&ours(&i, &j)) == right, "Int {op} {}", what());
    }
    // SAFETY: two numbers.
    let order = unsafe { (gmp.cmp)(&za.1, &zb.1) };
    assert_eq!(n::int_big_le(&i, &j), order <= 0, "Int ≤ {}", what());
    assert_eq!(n::int_big_lt(&i, &j), order < 0, "Int < {}", what());
    if i.parts().is_some() || j.parts().is_some() {
        assert_eq!(n::int_big_eq(&i, &j), order == 0, "Int = {}", what());
    }
    assert!(Integer::from(&n::int_big_neg(&i)) == -Integer::from(&i));
    for _ in 0..3 {
        let k = match r.below(3) {
            0 => 64 * r.below(n + 2),
            _ => r.below(64 * n + 70),
        };
        let count = Nat::small(k);
        let right = gmp.of_word(gmp.shl, &a, k);
        assert!(
            Natural::from(&n::shiftl(&p, &count)) == *right.magnitude(),
            "<<< {k} {}",
            what()
        );
        if p.limbs().is_some() {
            let right = gmp.of_word(gmp.shr, &a, k);
            assert!(
                Natural::from(&n::big_shiftr(&p, &count)) == *right.magnitude(),
                ">>> {k} {}",
                what()
            );
        }
        let right = gmp.of_word(gmp.shr, &a, k).magnitude().low_u64() % 2 == 1;
        assert_eq!(p.bit(k), right, "bit {k} {}", what());
    }
    let e = r.below(9usize);
    let right = gmp.of_word(gmp.pow, &a, e);
    assert!(
        Natural::from(&n::pow(&p, &Nat::small(e))) == *right.magnitude(),
        "^ {e} {}",
        what()
    );
    if !x.is_zero() {
        // SAFETY: a number.
        let bits = unsafe { (gmp.digits)(&a.1, 2) };
        assert_eq!(
            n::log2(&p).to_u64(),
            Some(bits as u64 - 1),
            "log2 {}",
            what()
        );
    }
    let text = a.decimal();
    assert!(p.to_string() == text, "printed {}", what());
    assert!(
        Nat::from_decimal(text.as_bytes()).is_some_and(|n| n == p),
        "read {}",
        what()
    );
}

/// spec 010 FR2: every operation on numbers of any length gives what GMP gives, which computes them in Lean: pairs of numbers of every length to 70
/// limbs and of some lengths beyond, like and unlike, random and awkward ones, equal ones and ones beside each other.
#[test]
fn numbers_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..6000 {
        let r = &mut Random::of_case(5, case);
        let length = |r: &mut Random| match r.below(40) {
            0 => r.below(700),
            1..4 => 70 + r.below(200),
            _ => r.below(71),
        };
        let (n, m) = (length(r), length(r));
        let m = if r.chance(1, 2) { n } else { m };
        compare(&gmp, r, n, m);
    }
}

/// spec 010 FR2: products and squares of long numbers are GMP's, random and awkward ones: of 800 to 25,600 limbs, as many of each number of digits, and
/// one of more than 50,000.
#[test]
fn long_products_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..24 {
        let r = &mut Random::of_case(11, case);
        let length = |r: &mut Random| {
            let least = 800 << if case == 0 { 6 } else { r.below(5) };
            least + r.below(least)
        };
        let n = length(r);
        let m = if r.chance(1, 2) { n } else { length(r) };
        product(&gmp, r, n, m);
    }
}

/// The quotient and the remainder of a number by one of `m` limbs, with a quotient of about `k`, beside GMP: of a random or an awkward number, or of a
/// multiple of the divisor, one less than that, one more, or as much more as a remainder can be, where the estimates of a quotient's digits are too large
/// by the least that there is.
fn divide(gmp: &Gmp, r: &mut Random, k: usize, m: usize) {
    let y = Natural::from_limbs(limbs(r, m));
    let multiple = &y * Natural::from_limbs(limbs(r, k));
    let (x, exact) = match r.below(6) {
        0 => (multiple, true),
        1 => (multiple - Natural::ONE, y == Natural::ONE),
        2 => (multiple + Natural::ONE, y == Natural::ONE),
        3 => (multiple + (&y - Natural::ONE), y == Natural::ONE),
        _ => {
            let n = k + m - r.below(2usize);
            (Natural::from_limbs(limbs(r, n)), false)
        }
    };
    let [p, q] = [&x, &y].map(Nat::from);
    if p.limbs().is_none() && q.limbs().is_none() {
        return;
    }
    let [a, b] = [&x, &y].map(|x| gmp.number(&x.clone().into()));
    let what = || format!("{x:?} by {y:?}");
    let right = gmp.of_two(gmp.tdiv_q, &a, &b).to_natural();
    assert!(Natural::from(&n::big_div(&p, &q)) == right, "/ {}", what());
    if exact {
        let ours = n::big_div_exact(&p, &q);
        assert!(Natural::from(&ours) == right, "exactly / {}", what());
    }
    let right = gmp.of_two(gmp.tdiv_r, &a, &b).to_natural();
    assert!(Natural::from(&n::big_mod(&p, &q)) == right, "% {}", what());
}

/// spec 010 FR2: quotients and remainders are GMP's for divisors and quotients of every length to some 40 limbs, of one limb and of two above all, and of
/// some lengths to 300.
#[test]
fn quotients_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..60_000 {
        let r = &mut Random::of_case(6, case);
        let length = |r: &mut Random| match r.below(100) {
            0 => 1 + r.below(300),
            1..30 => 1 + r.below(3),
            _ => 1 + r.below(40),
        };
        let (k, m) = (length(r), length(r));
        divide(&gmp, r, k, m);
    }
}

/// `x ^ e % y` for a `y` above 0. (Lean's library has `mpz_powm` from 4.35 on: here it's GMP's products and remainders, from the exponent's highest bit down.)
fn power_modulo<'g>(gmp: &'g Gmp, x: &Natural, e: &Natural, y: &Natural) -> Z<'g> {
    let [a, c] = [x, y].map(|x| gmp.number(&x.clone().into()));
    let one = gmp.number(&Integer::ONE);
    let times = |x: &Z, y: &Z| {
        // SAFETY: numbers that `init` made, the divisor above 0; GMP's results may go where an argument is.
        gmp.made(|z| unsafe {
            (gmp.mul)(z, &x.1, &y.1);
            (gmp.tdiv_r)(z, z, &c.1);
        })
    };
    let mut right = times(&one, &one);
    for i in (0..e.bits()).rev() {
        right = times(&right, &right);
        if e.bit(i) {
            right = times(&right, &a);
        }
    }
    right
}

/// A number of `n` limbs to the power of one of `k`, modulo one of `m` limbs above 0, odd or even, beside GMP.
fn power(gmp: &Gmp, r: &mut Random, n: usize, k: usize, m: usize) {
    let mut modulus = limbs(r, m);
    // (mostly odd: that's where most of the ways are)
    modulus[0] |= u64::from(r.chance(3, 4));
    let [x, e, y] = [limbs(r, n), limbs(r, k), modulus].map(Natural::from_limbs);
    let right = power_modulo(gmp, &x, &e, &y);
    let [p, q, s] = [&x, &e, &y].map(Nat::from);
    assert!(
        Natural::from(&n::powmod(&p, &q, &s)) == right.value().to_natural(),
        "{x:?} ^ {e:?} % {y:?}"
    );
}

/// spec 010 FR2: powers modulo a number are GMP's, for moduli of every length to 12 limbs, where most lengths have code of their own, and of some lengths
/// to 80.
#[test]
fn powers_modulo_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..12_000 {
        let r = &mut Random::of_case(7, case);
        let most = if r.chance(1, 20) { 80 } else { 12 };
        let m = 1 + r.below(most);
        let (n, k) = (1 + r.below(2 * m), 1 + r.below(3));
        power(&gmp, r, n, k, m);
    }
}

/// spec 010 FR2: powers to a short exponent are GMP's: 65537 and others of few digits 1, by moduli of 2 to 17 limbs whose top bit is set, odd ones, even
/// ones and powers of two, of numbers one limb longer, some with twos of their own.
#[test]
fn short_powers_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..2_000 {
        let r = &mut Random::of_case(12, case);
        let m = 2 + r.below(16usize);
        let mut modulus = limbs(r, m);
        modulus[m - 1] |= 1 << 63;
        let mut number = limbs(r, m + 1);
        match r.below(4) {
            0 => {
                modulus = vec![0; m];
                modulus[m - 1] = 1 << r.below(64);
                number[0] &= u64::MAX << r.below(64);
            }
            1 => modulus[0] &= !1,
            _ => {}
        }
        let e: &[u64] = [
            &[65537][..],
            &[1],
            &[2],
            &[3],
            &[5],
            &[17],
            &[1, 1],
            &[1 << 63],
        ][case as usize % 8];
        let [x, y, z] = [number, e.to_vec(), modulus].map(Natural::from_limbs);
        let right = power_modulo(&gmp, &x, &y, &z);
        let [p, q, s] = [&x, &y, &z].map(Nat::from);
        assert!(
            Natural::from(&n::powmod(&p, &q, &s)) == right.value().to_natural(),
            "{x:?} ^ {y:?} % {z:?}"
        );
    }
}

/// The product of a number of `n` limbs by one of `m`, whichever comes first, and the first one's square, beside GMP.
fn product(gmp: &Gmp, r: &mut Random, n: usize, m: usize) {
    let [x, y] = [n, m].map(|n| Natural::from_limbs(limbs(r, n)));
    let [a, b] = [&x, &y].map(|x| gmp.number(&x.clone().into()));
    let [p, q] = [&x, &y].map(Nat::from);
    if p.limbs().is_none() && q.limbs().is_none() {
        return;
    }
    for (ours, theirs) in [
        ((&p, &q), (&a, &b)),
        ((&q, &p), (&b, &a)),
        ((&p, &p), (&a, &a)),
    ] {
        let right = gmp.of_two(gmp.mul, theirs.0, theirs.1).to_natural();
        let ours = Natural::from(&n::big_mul(ours.0, ours.1));
        assert!(ours == right, "{n} by {m} limbs: {x:?} * {y:?}");
    }
}

/// The lengths of two numbers to multiply: the longer one's up to 4,096 limbs, each power of two as often as another, and the shorter one's any share of
/// it, so that every way of multiplying gets its turn.
fn shape(r: &mut Random) -> (usize, usize) {
    let least = 4 << r.below(10);
    let n = least + r.below(least);
    (n, 1 + r.below(n))
}

/// spec 010 FR2: products are GMP's at every length to 4,096 limbs and for every share of it that the shorter number has.
#[test]
fn products_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..5000 {
        let r = &mut Random::of_case(8, case);
        let (n, m) = shape(r);
        product(&gmp, r, n, m);
    }
}

/// spec 010 FR2: quotients and remainders of very long numbers are GMP's, where the divisor's inverse is found, by a division or by steps of Newton's,
/// and takes as many limbs of the quotient at once as it has: divisors of 300 to 9,000 limbs, quotients of 2,500 to 24,000.
#[test]
fn very_long_quotients_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..35 {
        let r = &mut Random::of_case(9, case);
        let i = case as usize;
        let m = [300, 1000, 2000, 3700, 9000][i % 5] + r.below(64usize);
        let k = [2500, 3500, 4000, 6100, 10_100, 15_000, 24_000][i % 7] + r.below(64usize);
        divide(&gmp, r, k, m);
    }
}

/// spec 010 FR2: powers modulo long numbers are GMP's, where Montgomery's reduction takes the lower half of a product and a product modulo `β^n − 1`:
/// moduli of 90 to 700 limbs, odd ones and even ones, exponents of one to three limbs, numbers of about the modulus' length.
#[test]
fn long_powers_are_gmps() {
    let gmp = Gmp::new();
    for case in 0..28 {
        let r = &mut Random::of_case(10, case);
        let i = case as usize;
        let m = [90, 95, 96, 97, 128, 401, 641][i % 7] + r.below(3usize);
        let (n, k) = (m - 1 + r.below(3usize), 1 + r.below(3usize));
        power(&gmp, r, n, k, m);
    }
}

/// [`numbers_are_gmps`], [`quotients_are_gmps`], [`powers_modulo_are_gmps`] and [`products_are_gmps`] for as long as one lets it run, and longer numbers
/// among them.
#[test]
#[ignore = "runs until it's stopped"]
fn numbers_are_gmps_for_long() {
    let gmp = Gmp::new();
    let seed = std::process::id().into();
    for case in 0..u64::MAX {
        let r = &mut Random::of_case(seed, case);
        let length = |r: &mut Random| match r.below(400) {
            0 => r.below(7000),
            1..8 => r.below(1000),
            8..40 => r.below(270),
            _ => r.below(71),
        };
        let (n, m) = (length(r), length(r));
        let m = if r.chance(1, 2) { n } else { m };
        compare(&gmp, r, n, m);
        let (k, m) = (length(r), length(r));
        divide(&gmp, r, k.max(1), m.max(1));
        let (n, k, m) = (length(r), 1 + r.below(3), length(r));
        power(&gmp, r, n.max(1), k, m.max(1));
        let (n, m) = shape(r);
        product(&gmp, r, n, m);
        if case % 1000 == 0 {
            println!("{case} cases, from {seed}: none differs");
        }
    }
}
