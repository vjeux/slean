//! Port of Lean v4.36.0's `src/Lean/Util/Heartbeats.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the heartbeat budget of the current `CoreM` computation. `withHeartbeats` is
//! monad-generic: plain Rust over the caller's dictionaries.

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
#[lean_obj::lean_export("Lean.getMaxHeartbeats", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_max_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    Ok(m.ctx().to_cold().max_heartbeats().clone())
}

/// `Lean.getInitHeartbeats` (CoreM).
#[lean_obj::lean_export("Lean.getInitHeartbeats", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_init_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    Ok(m.ctx().to_cold().init_heartbeats().clone())
}

/// `Lean.getRemainingHeartbeats` (CoreM): the budget left (`max - (now - init)`, truncated).
#[lean_obj::lean_export("Lean.getRemainingHeartbeats", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_remaining_heartbeats(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    let max = get_max_heartbeats(m)?;
    let now = lean_types::externs::init::system::io::get_num_heartbeats();
    let init = get_init_heartbeats(m)?;
    Ok(max.sub(&now.sub(&init)))
}

/// `Lean.heartbeatsPercent` (CoreM): the share of the budget used so far, in percent.
#[lean_obj::lean_export("Lean.heartbeatsPercent", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn heartbeats_percent(m: &mut CoreM<'_>) -> CoreResult<Nat> {
    let now = lean_types::externs::init::system::io::get_num_heartbeats();
    let init = get_init_heartbeats(m)?;
    let max = get_max_heartbeats(m)?;
    Ok(now.sub(&init).mul(&Nat::small(100)).div(&max))
}

/// `Lean.reportOutOfHeartbeats tac stx threshold` (CoreM): an informational message at `stx`
/// once `threshold` percent of the budget is used.
#[lean_obj::lean_export("Lean.reportOutOfHeartbeats", boxed, types(ret = "()"))]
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
        slean_init::core_data::init::data::to_string::name::name_to_string(tac, true).as_str()
    );
    let msg: MessageData = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(&text)),
    );
    // `logInfoAt stx msg`: severity `information`, not silent.
    let act = crate::env::log::log_at(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_OPTIONS_CORE_M
            .get()
            .clone(),
        stx.clone(),
        msg,
        lean_types::lean::message::MessageSeverity::from_repr(0),
        false,
    );
    Closure::from_obj(act)
        .into_call(m, vec![])
        .map_err(Exception::from_obj)
}

lean_obj::import! {
    pap fn io_get_num_heartbeats_pap() -> lean_obj::closure::Closure = "l_IO_getNumHeartbeats___boxed" / 1;
}

/// `Lean.withHeartbeats x` (monad-generic, over the caller's dictionaries): `x` and the heartbeats
/// it took (`IO.getNumHeartbeats` before and after, through the `MonadLiftT BaseIO m` lift).
#[lean_obj::lean_export("Lean.withHeartbeats", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn with_heartbeats(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_lift: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let d = crate::data::monad::Dict::new(&inst_monad);
    // One lifted `IO.getNumHeartbeats` action, run before and after `x`.
    let get = lean_obj::closure::Closure::from_obj(inst_lift.into_obj()).into_apply2(
        lean_obj::Obj::boxed(0),
        io_get_num_heartbeats_pap().into_obj(),
    );
    let caps = vec![d.inst(), get.clone(), x];
    d.bind_with(get, caps, |c, start| {
        let caps = vec![c[0].clone(), c[1].take(), start];
        crate::data::monad::Dict::of(&c[0]).bind_with(c[2].take(), caps, |c, r| {
            let caps = vec![c[0].clone(), c[2].take(), r];
            crate::data::monad::Dict::of(&c[0]).bind_with(c[1].take(), caps, |c, finish| {
                let used = lean_obj::Nat::cast_ref(&finish).sub(lean_obj::Nat::cast_ref(&c[1]));
                crate::data::monad::Dict::of(&c[0]).pure(
                    lean_types::Prod::<lean_obj::Obj, lean_obj::Nat>::new(c[2].take(), used)
                        .into_obj(),
                )
            })
        })
    })
}
