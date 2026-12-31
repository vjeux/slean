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
    #[lean_obj::lean_export("_private.Lean.Util.SafeExponentiation.0.Lean.initFn._@.Lean.Util.SafeExponentiation.3025597618._hygCtx._hyg.4", io, boxed)] init_fn_exponentiation_threshold = "exponentiation.threshold": Nat = 256,
        "maximum value for which exponentiation operations are safe to evaluate. When an exponent is a value greater than this threshold, the exponentiation will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations.";
}

/// `` `unsafe.exponentiation ``: the kind of `checkExponent`'s message.
fn unsafe_exponentiation() -> Name {
    let first = Name::str(Name::anonymous(), LString::new("unsafe"));
    Name::str(first, LString::new("exponentiation"))
}

/// Whether the declaration was warned of an exponent already, and so isn't warned of another one.
pub(crate) fn has_warned(m: &CoreM<'_>) -> bool {
    crate::env::core_m_ops::has_logged_kind(m, &unsafe_exponentiation())
}

/// `checkExponent n warning`: `n ≤ exponentiation.threshold` (the option's access recorded);
/// above it, `false` and at most one `unsafe.exponentiation` warning in the message log. From
/// v4.37 also `false`, with its own warning, when `n` does not fit in 32 bits (the runtime's
/// `Nat.pow` aborts on such an exponent).
#[lean_obj::lean_export("Lean.checkExponent", boxed)]
pub fn check_exponent(m: &mut CoreM<'_>, n: Nat, warning: bool) -> Result<bool, Exception> {
    let opt = crate::lean_globals::lean::util::safe_exponentiation::THRESHOLD
        .get()
        .clone();
    let threshold: Nat = crate::env::core_m_ops::get_recorded_option_nat(m, &opt)?;
    if n <= threshold {
        return Ok(true);
    }
    // `pure warning <&&> logMessageKind `unsafe.exponentiation`
    if warning && crate::env::core_m_ops::log_message_kind(m, unsafe_exponentiation())? {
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
        let msg = crate::data::vocab::message::of_format(Format::text(LString::new(&s)));
        crate::core::rt::log::log_warning(m, msg)?;
    }
    Ok(false)
}
