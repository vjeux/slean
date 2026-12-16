//! Lean.Util.SafeExponentiation (src/Lean/Util/SafeExponentiation.lean; runtime's): the
//! `exponentiation.threshold` option and `checkExponent`, and v4.37's `isSafeBitVecWidth`,
//! `isSafeShiftLeft` and `checkShiftLeft`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

crate::builtin_options! {
    namespace "Lean";
    init_fn_exponentiation_threshold = "exponentiation.threshold": Nat = 256,
        "maximum value for which exponentiation operations are safe to evaluate. When an exponent is a value greater than this threshold, the exponentiation will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations.";
}

/// `checkExponent n warning`: `n ≤ exponentiation.threshold` (the option's access recorded);
/// above it, `false` and at most one `unsafe.exponentiation` warning in the message log. From
/// v4.37 also `false`, with its own warning, when `n` does not fit in 32 bits (the runtime's
/// `Nat.pow` aborts on such an exponent).
pub fn check_exponent(m: &mut CoreM<'_>, n: Nat, warning: bool) -> Result<bool, Exception> {
    let opt = slean_version::if_else_ge_4_37!({
        {
            // v4.37 adds `Lean.shiftLeft.threshold` to the same module, so `abi-gen` disambiguates
            // the global name there (spec 036 FR4).
            lean_obj::global! {
                pub static THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> =
                    "l_Lean_exponentiation_threshold";
            }
            THRESHOLD.get().clone()
        }
    } else {
        crate::lean_globals::lean::util::safe_exponentiation::THRESHOLD
            .get()
            .clone()
    });
    let threshold: Nat = crate::env::core_m_ops::get_recorded_option_nat(m, &opt)?;
    let too_big = slean_version::TARGET.minor() >= 37 && n >= Nat::from_u64(1 << 32);
    if n <= threshold && !too_big {
        return Ok(true);
    }
    // `pure warning <&&> logMessageKind `unsafe.exponentiation`
    let kind = Name::str(
        Name::str(Name::anonymous(), LString::new("unsafe")),
        LString::new("exponentiation"),
    );
    if warning && crate::env::core_m_ops::log_message_kind(m, kind)? {
        // `logWarning s!"…"`: the string coerced to `MessageData` (`ofFormat ∘ format`)
        let s = if n > threshold {
            format!(
                "exponent {n} exceeds the threshold {threshold}, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold"
            )
        } else {
            format!(
                "exponent {n} does not fit in 32 bits, exponentiation operation was not evaluated"
            )
        };
        let msg = crate::data::vocab::message::message_of_format(Format::text(LString::new(&s)));
        crate::core::rt::log::log_warning(m, msg)?;
    }
    Ok(false)
}

/// v4.37's `isSafeBitVecWidth w`: `w < 2^32`. Most bit-vector operations compute `2^w`, and the
/// runtime's `Nat.pow` aborts the process past a 32-bit exponent, so a procedure evaluating
/// bit-vector literals builds no `BitVec w` value of a wider `w`.
pub fn is_safe_bit_vec_width(w: &Nat) -> bool {
    *w < Nat::from_u64(1 << 32)
}

/// v4.37's `isSafeShiftLeft a n maxShift`: `a` is `0`, or `n ≤ maxShift` and `n` fits in 32 bits
/// (the runtime's `Nat.shiftLeft` aborts on a nonzero value shifted past that).
pub fn is_safe_shift_left(a: &Nat, n: &Nat, max_shift: &Nat) -> bool {
    *a == Nat::from_u64(0) || (n <= max_shift && *n < Nat::from_u64(1 << 32))
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// v4.37's `checkShiftLeft a n warning` (src/Lean/Util/SafeExponentiation.lean), the
        /// compiled original: `isSafeShiftLeft a n shiftLeft.threshold` (the option's access
        /// recorded), else at most one `unsafe.shiftLeft` warning and `false`. `a` is borrowed.
        pub fn check_shift_left(m: &mut CoreM<'_>, a: &Nat, n: Nat, warning: bool) -> Result<bool, Exception> = "l_Lean_checkShiftLeft"(a, n, warning, m..2);
    }
}
