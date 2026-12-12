//! Lean.Util.SafeExponentiation (src/Lean/Util/SafeExponentiation.lean; runtime's): the
//! `exponentiation.threshold` option and `checkExponent`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_exponentiation_threshold = "exponentiation.threshold": Nat = 256,
        "maximum value for which exponentiation operations are safe to evaluate. When an exponent is a value greater than this threshold, the exponentiation will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations.";
}

/// `checkExponent n warning`: `n ≤ exponentiation.threshold` (the option's access recorded);
/// above it, `false` and at most one `unsafe.exponentiation` warning in the message log.
pub fn check_exponent(m: &mut CoreM<'_>, n: Nat, warning: bool) -> Result<bool, Exception> {
    let opt = lean_calls::lean::util::safe_exponentiation::THRESHOLD
        .get()
        .clone();
    let threshold: Nat = lean_calls::lean::core_m::get_recorded_option(
        m,
        lean_calls::lean::data::kv_map::INST_VALUE_NAT.get().clone(),
        opt,
    )?;
    if n <= threshold {
        return Ok(true);
    }
    // `pure warning <&&> logMessageKind `unsafe.exponentiation`
    let kind = Name::str(
        Name::str(Name::anonymous(), LString::new("unsafe")),
        LString::new("exponentiation"),
    );
    if warning && crate::core_m_ops::log_message_kind(m, kind)? {
        // `logWarning s!"…"`: the string coerced to `MessageData` (`ofFormat ∘ format`)
        let s = format!(
            "exponent {n} exceeds the threshold {threshold}, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold"
        );
        let msg = lean_calls::lean::message::of_format(Format::text(LString::new(&s)));
        slean_core::rt::log::log_warning(m, msg)?;
    }
    Ok(false)
}
