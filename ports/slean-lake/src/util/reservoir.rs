//! Port of Lake's `Lake.Util.Reservoir` (`src/lake/Lake/Util/Reservoir.lean`): Reservoir's
//! request headers and API responses. Lake code is not under a heartbeat budget.
//!
//! A `ReservoirResp` is 0 `data a` or 1 `error status message`.

#![forbid(unsafe_code)]

use crate::util::json_object::{get_q_with, get_with, json_nat, json_object, json_str};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::data::json::basic::Json;

/// `Lake.Reservoir.lakeHeaders`: the API versions Lake speaks.
#[lean_obj::lean_export("Lake.Reservoir.lakeHeaders", module = "Lake.Util.Reservoir")]
pub fn lake_headers() -> LArray<LString> {
    LArray::from_vec(vec![
        LString::new("X-Reservoir-Api-Version:1.0.0"),
        LString::new("X-Lake-Registry-Api-Version:0.1.0"),
    ])
}

/// `ReservoirResp.fromJson?` with the data decoded by `dec`: an object's `error` (its `status` and
/// `message`), else its `data`, else the whole value is the data.
pub(crate) fn from_json_with<T>(
    val: &Json,
    dec: impl FnOnce(&Json) -> Result<T, String>,
) -> Result<Result<T, (Nat, LString)>, String> {
    if let Ok(obj) = json_object(val) {
        if let Some(err) = get_q_with(&obj, "error", |v| json_object(Json::cast_ref(v)))? {
            let status = get_with(&err, "status", json_nat)?;
            let message = get_with(&err, "message", json_str)?;
            return Ok(Err((status, message)));
        } else if let Some(data) = get_q_with(&obj, "data", |v| Ok(Json::cast_ref(v).clone()))? {
            return dec(&data).map(Ok);
        }
    }
    dec(val).map(Ok)
}

/// `Lake.ReservoirResp.fromJson? val`, the data decoded by the `FromJson` instance (a closure).
#[lean_obj::lean_export("Lake.ReservoirResp.fromJson?", erased = [0], red_arg(x1, x2))]
pub fn reservoir_resp_from_json_q(
    inst: lean_types::lean::data::json::from_to_json::basic::FromJson<Obj>,
    val: Json,
) -> Except<LString, Obj> {
    // `FromJson` has one method: the instance is its `fromJson?` closure.
    let f = Closure::from_obj(inst.into_obj());
    let dec =
        |j: &Json| match Except::<LString, Obj>::from_obj(f.apply1(j.clone().into_obj())).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
        };
    match from_json_with(&val, dec) {
        Ok(Ok(a)) => Except::ok(Obj::new_ctor(0, [a], 0).finish()),
        Ok(Err((status, message))) => {
            Except::ok(Obj::new_ctor(1, [status.into_obj(), message.into_obj()], 0).finish())
        }
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "reservoir/derived.rs"]
pub mod derived;
