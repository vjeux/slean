//! The kernel's resource limits: the numerals it computes (`LEAN_NAT_MAX_SIZE`, Lean's
//! `src/kernel/type_checker.cpp`) and the stack its threads get.

use slean_base::number::Natural;

/// Upper bound on the bytes of numerals the kernel computes: Lean's `LEAN_NAT_MAX_SIZE`, read once
/// ([`read_nat_size`]).
pub fn nat_max_size() -> usize {
    static N: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    *N.get_or_init(|| read_nat_size(slean_base::env::LEAN_NAT_MAX_SIZE.get().as_deref()))
}

/// `LEAN_NAT_MAX_SIZE_DEFAULT`: 128 MiB.
const NAT_MAX_SIZE_DEFAULT: usize = 128 * 1024 * 1024;

/// `read_nat_size_env` (src/kernel/type_checker.cpp): the value of `strtoull(s, &end, 10)`, the
/// default when it read no digit or something follows the number. White space and a sign may come
/// first, a negative number wraps around, and one past 64 bits is the largest.
fn read_nat_size(value: Option<&std::ffi::OsStr>) -> usize {
    let Some(s) = value else {
        return NAT_MAX_SIZE_DEFAULT;
    };
    let b = s.as_encoded_bytes();
    let mut i = b
        .iter()
        .take_while(|c| matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
        .count();
    let neg = match b.get(i) {
        Some(b'-') => {
            i += 1;
            true
        }
        Some(b'+') => {
            i += 1;
            false
        }
        _ => false,
    };
    let digits = &b[i..];
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return NAT_MAX_SIZE_DEFAULT;
    }
    let mut v: u64 = 0;
    for &d in digits {
        match v
            .checked_mul(10)
            .and_then(|x| x.checked_add(u64::from(d - b'0')))
        {
            Some(x) => v = x,
            None => return usize::MAX,
        }
    }
    (if neg { v.wrapping_neg() } else { v }) as usize
}

/// The bytes Lean's kernel counts for a number below 2^64 (`lean_nat_size_in_bytes`: a scalar
/// occupies one machine word, and so does a one-limb number; [`nat_bytes`]).
pub const WORD_NAT_BYTES: usize = 8;

/// The stack that a check gets which needs a thread for it (only what's used of it is memory): twice what a thread of Lean's has. Per level of a recursion this kernel takes from a tenth to
/// not quite twice of what Lean's takes, so it goes at least as deep in one as Lean's. (Not yet in every term that is itself millions of levels deep: spec 014 FR115.) And not more than that,
/// since a check that goes ever deeper takes about as much memory again beside its stack, until that ends it.
pub const STACK_SIZE: usize = 2 << 30;
/// Stack kept free below the recursion limit.
pub const STACK_MARGIN: usize = 32 << 20;

/// Lean's kernel's refusal of a numeral past `LEAN_NAT_MAX_SIZE` (spec 014 FR31: its words).
pub const NAT_TOO_BIG: &str = "the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it";

/// Lean's kernel's refusal of a `Nat.pow` whose result would be past `LEAN_NAT_MAX_SIZE` (spec 014
/// FR31: its words).
pub const POW_TOO_BIG: &str = "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it";

/// The bytes Lean counts for a numeral (`lean_nat_size_in_bytes`): eight per 64-bit limb, eight
/// for a small one.
pub fn nat_bytes(v: &Natural) -> usize {
    v.limbs().len().max(1) * 8
}

#[cfg(test)]
mod nat_size_tests {
    use super::nat_bytes;
    use slean_base::number::Natural;

    /// spec 014 FR15: numerals are measured as Lean measures them (`lean_nat_size_in_bytes`: eight
    /// bytes per 64-bit limb, eight for a small one), so `LEAN_NAT_MAX_SIZE` refuses the numerals
    /// Lean's kernel refuses (lean4 tests/elab/nat_size_limit.lean: 2^64 is within 16 bytes, 2^128
    /// is not).
    #[test]
    fn numerals_are_measured_as_lean_measures_them() {
        assert_eq!(nat_bytes(&Natural::ZERO), 8);
        assert_eq!(nat_bytes(&Natural::from(u64::MAX)), 8);
        assert_eq!(nat_bytes(&(&Natural::ONE << 64)), 16);
        assert_eq!(nat_bytes(&((&Natural::ONE << 128) - Natural::ONE)), 16);
        assert_eq!(nat_bytes(&(&Natural::ONE << 128)), 24);
        assert_eq!(nat_bytes(&Natural::from(u64::MAX)), super::WORD_NAT_BYTES);
    }

    /// spec 014 FR31: `LEAN_NAT_MAX_SIZE` is read as Lean's `read_nat_size_env` reads it
    /// (`strtoull`; the outputs of stock Lean v4.36.0 on tests/data/fast_kernel_nat_tiny.lean under
    /// these values agree).
    #[test]
    fn the_numeral_size_limit_is_read_as_lean_reads_it() {
        use super::{NAT_MAX_SIZE_DEFAULT, read_nat_size};
        let read = |s: &str| read_nat_size(Some(std::ffi::OsStr::new(s)));
        assert_eq!(read_nat_size(None), NAT_MAX_SIZE_DEFAULT);
        assert_eq!(read("4"), 4);
        assert_eq!(read(" \t4"), 4);
        assert_eq!(read("+4"), 4);
        assert_eq!(read("-1"), usize::MAX);
        assert_eq!(read("-0"), 0);
        assert_eq!(read("99999999999999999999"), usize::MAX);
        assert_eq!(read("18446744073709551615"), usize::MAX);
        for default in ["", " ", "-", "4 ", "4x", "x", "0x10", "+-4"] {
            assert_eq!(read(default), NAT_MAX_SIZE_DEFAULT, "{default:?}");
        }
    }
}
