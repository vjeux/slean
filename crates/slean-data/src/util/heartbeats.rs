//! Port of Lean v4.36.0's `src/Lean/Util/Heartbeats.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the heartbeat budget of the current `CoreM` computation. `withHeartbeats` is
//! monad-generic and stays compiled.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;

/// `Lean.getMaxHeartbeats` (CoreM).
pub fn get_max_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    Ok(m.ctx().to_cold().max_heartbeats().clone())
}

/// `Lean.getInitHeartbeats` (CoreM).
pub fn get_init_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    Ok(m.ctx().to_cold().init_heartbeats().clone())
}

/// `Lean.getRemainingHeartbeats` (CoreM): the budget left (`max - (now - init)`, truncated).
pub fn get_remaining_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    let max = get_max_heartbeats(m)?;
    let now = lean_calls::init::system::io::get_num_heartbeats();
    let init = get_init_heartbeats(m)?;
    Ok(max.sub(&now.sub(&init)))
}

/// `Lean.heartbeatsPercent` (CoreM): the share of the budget used so far, in percent.
pub fn heartbeats_percent(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    let now = lean_calls::init::system::io::get_num_heartbeats();
    let init = get_init_heartbeats(m)?;
    let max = get_max_heartbeats(m)?;
    Ok(now.sub(&init).mul(&Nat::small(100)).div(&max))
}

/// `Lean.reportOutOfHeartbeats tac stx threshold` (CoreM): an informational message at `stx`
/// once `threshold` percent of the budget is used.
pub fn report_out_of_heartbeats(
    m: &mut CoreM<'_>,
    tac: Name,
    stx: &Syntax,
    threshold: &Nat,
) -> CoreResult<Obj> {
    if heartbeats_percent(m)? < *threshold {
        return Ok(Obj::boxed(0));
    }
    let text = format!(
        "`{}` stopped because it was running out of time.\nYou may get better results using `set_option maxHeartbeats 0`.",
        lean_calls::init::data::to_string::name::to_string(tac, true).as_str()
    );
    let msg: MessageData = lean_calls::lean::message::of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(&text)),
    );
    use lean_calls::lean::core_m as core;
    // `logInfoAt stx msg`: severity `information`, not silent.
    let act = lean_calls::lean::log::log_at::<Obj>(
        core::INST_MONAD_CORE_M.get().clone(),
        core::INST_MONAD_LOG_CORE_M.get().clone(),
        core::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone(),
        core::INST_MONAD_OPTIONS_CORE_M.get().clone(),
        stx.clone(),
        msg,
        0,
        false,
    );
    Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)
}
