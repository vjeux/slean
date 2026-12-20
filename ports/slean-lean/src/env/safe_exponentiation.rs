//! Lean.Util.SafeExponentiation (Lean v4.37.0's src/Lean/Util/SafeExponentiation.lean): the
//! `exponentiation.threshold` and `shiftLeft.threshold` options, `checkExponent`,
//! `isSafeShiftLeft`, `checkShiftLeft` and `isSafeBitVecWidth`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Util.SafeExponentiation.0.Lean.initFn._@.Lean.Util.SafeExponentiation.3025597618._hygCtx._hyg.4", io, boxed)] init_fn_exponentiation_threshold = "exponentiation.threshold": Nat = 256,
        "maximum value for which exponentiation operations are safe to evaluate. When an exponent is a value greater than this threshold, the exponentiation will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations.";
    #[lean_obj::lean_export("_private.Lean.Util.SafeExponentiation.0.Lean.initFn._@.Lean.Util.SafeExponentiation.3113594732._hygCtx._hyg.4", io, boxed)] init_fn_shift_left_threshold = "shiftLeft.threshold": Nat = 65536,
        "maximum shift amount for which left shift operations are safe to evaluate. When a shift amount is a value greater than this threshold, the left shift will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations.";
}

/// `checkExponent n warning`: `n ≤ exponentiation.threshold` (the option's access recorded);
/// above it, `false` and at most one `unsafe.exponentiation` warning in the message log. Also
/// `false`, with its own warning, when `n` does not fit in 32 bits (the runtime's `Nat.pow`
/// aborts on such an exponent).
pub fn check_exponent(m: &mut CoreM<'_>, n: Nat, warning: bool) -> Result<bool, Exception> {
    let opt = {
        lean_obj::global! {
            pub static THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> =
                "l_Lean_exponentiation_threshold";
        }
        THRESHOLD.get().clone()
    };
    let threshold: Nat = crate::env::core_m_ops::get_recorded_option_nat(m, &opt)?;
    if n <= threshold && fits_32_bits(&n) {
        return Ok(true);
    }
    let s = if n > threshold {
        format!(
            "exponent {n} exceeds the threshold {threshold}, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold"
        )
    } else {
        format!("exponent {n} does not fit in 32 bits, exponentiation operation was not evaluated")
    };
    warn_once(m, warning, "exponentiation", &s)?;
    Ok(false)
}

#[lean_obj::lean_export("Lean.checkExponent", boxed)]
pub fn check_exponent_export(m: &mut CoreM<'_>, n: &Nat, warning: bool) -> Result<bool, Exception> {
    check_exponent(m, n.clone(), warning)
}

/// `n < UInt32.size`.
fn fits_32_bits(n: &Nat) -> bool {
    *n < Nat::from_u64(1 << 32)
}

/// `if (← pure warning <&&> logMessageKind `unsafe.<kind>) then logWarning s!"…"`: at most one
/// warning of the kind in the message log, the string coerced to `MessageData`
/// (`ofFormat ∘ format`).
fn warn_once(m: &mut CoreM<'_>, warning: bool, kind: &str, s: &str) -> Result<(), Exception> {
    let kind = Name::str(
        Name::str(Name::anonymous(), LString::new("unsafe")),
        LString::new(kind),
    );
    if warning && crate::env::core_m_ops::log_message_kind(m, kind)? {
        let msg = crate::data::vocab::message::message_of_format(Format::text(LString::new(s)));
        crate::core::rt::log::log_warning(m, msg)?;
    }
    Ok(())
}

/// `checkShiftLeft a n warning`: `isSafeShiftLeft a n shiftLeft.threshold` (the option's access
/// recorded unless `a` is `0`); otherwise `false` and at most one `unsafe.shiftLeft` warning in
/// the message log.
pub fn check_shift_left(
    m: &mut CoreM<'_>,
    a: &Nat,
    n: Nat,
    warning: bool,
) -> Result<bool, Exception> {
    if *a == Nat::from_u64(0) {
        return Ok(true);
    }
    let opt = {
        lean_obj::global! {
            pub static THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> =
                "l_Lean_shiftLeft_threshold";
        }
        THRESHOLD.get().clone()
    };
    let threshold: Nat = crate::env::core_m_ops::get_recorded_option_nat(m, &opt)?;
    if n <= threshold && fits_32_bits(&n) {
        return Ok(true);
    }
    let s = if n > threshold {
        format!(
            "shift amount {n} exceeds the threshold {threshold}, left shift operation was not evaluated, use `set_option shiftLeft.threshold <num>` to set a new threshold"
        )
    } else {
        format!("shift amount {n} does not fit in 32 bits, left shift operation was not evaluated")
    };
    warn_once(m, warning, "shiftLeft", &s)?;
    Ok(false)
}

#[lean_obj::lean_export("Lean.checkShiftLeft", boxed)]
pub fn check_shift_left_export(
    m: &mut CoreM<'_>,
    a: &Nat,
    n: &Nat,
    warning: bool,
) -> Result<bool, Exception> {
    check_shift_left(m, a, n.clone(), warning)
}

/// `isSafeBitVecWidth w`: `w < 2^32`. Most bit-vector operations compute `2^w`, and the runtime's
/// `Nat.pow` aborts the process past a 32-bit exponent, so a procedure evaluating bit-vector
/// literals builds no `BitVec w` value of a wider `w`.
#[lean_obj::lean_export("Lean.isSafeBitVecWidth", boxed)]
pub fn is_safe_bit_vec_width(w: &Nat) -> bool {
    fits_32_bits(w)
}

/// `isSafeShiftLeft a n maxShift`: `a` is `0`, or `n ≤ maxShift` and `n` fits in 32 bits (the
/// runtime's `Nat.shiftLeft` aborts on a nonzero value shifted past that).
#[lean_obj::lean_export("Lean.isSafeShiftLeft", boxed)]
pub fn is_safe_shift_left(a: &Nat, n: &Nat, max_shift: &Nat) -> bool {
    *a == Nat::from_u64(0) || (n <= max_shift && fits_32_bits(n))
}
