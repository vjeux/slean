//! spec 010 FR71: the numbers of the environment as C's library reads them, which Lean's runtime reads them with.

use std::ffi::OsStr;

/// The decimal number C's `strtoll` and `strtoull` find at the start of `text`, after white space and
/// a sign: whether the sign is minus, and the digits' value (0 without one, `None` past 2^64 - 1).
fn leading_number(text: &OsStr) -> (bool, Option<u64>) {
    let text = text.as_encoded_bytes();
    // (`isspace`, which has the vertical tab too)
    let space = |b: &u8| matches!(b, b' ' | b'\t'..=b'\r');
    let text = &text[text.iter().take_while(|b| space(b)).count()..];
    let (minus, text) = match text {
        [b'-', rest @ ..] => (true, rest),
        [b'+', rest @ ..] => (false, rest),
        _ => (false, text),
    };
    let digits = text.iter().take_while(|b| b.is_ascii_digit());
    let value = digits.fold(Some(0u64), |n, b| {
        n?.checked_mul(10)?.checked_add(u64::from(b - b'0'))
    });
    (minus, value)
}

/// C's `atoi`, which Lean's runtime reads `LEAN_NUM_THREADS` with: `strtoll` (a number
/// out of its range is the nearest in it), of which the low 32 bits stay.
pub fn atoi(text: &OsStr) -> i32 {
    let (minus, value) = leading_number(text);
    let n = match (minus, value.map(i64::try_from)) {
        (false, Some(Ok(n))) => n,
        (true, Some(Ok(n))) => -n,
        (false, _) => i64::MAX,
        (true, _) => i64::MIN,
    };
    // fits: cut to its low 32 bits as C's `atoi` cuts it
    n as i32
}

/// C's `strtoull`, which Lean's runtime reads `LEAN_STACK_SIZE_KB` with.
pub fn strtoull(text: &OsStr) -> u64 {
    match leading_number(text) {
        (true, Some(n)) => n.wrapping_neg(),
        (false, Some(n)) => n,
        (_, None) => u64::MAX,
    }
}
