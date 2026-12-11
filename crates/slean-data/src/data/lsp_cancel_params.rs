//! Port of Lean v4.36.0's `src/Lean/Data/Lsp/CancelParams.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the instances `CancelParams` derives (`Inhabited, BEq, ToJson, FromJson`) and the
//! compiler's specializations of them. `CancelParams` has one field, so it is its `RequestID`.
#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
use lean_types::lean::data::json::basic::{Json, JsonApi as _, JsonView};
use lean_types::lean::data::json_rpc::{RequestID, RequestIDApi as _, RequestIDView};
use lean_types::lean::data::lsp::cancel_params::CancelParams;
use lean_types::prelude::*;
use lean_types::{List, Prod};

/// `instInhabitedCancelParams.default`: `{ id := default }`.
pub fn inst_inhabited_default() -> Obj {
    lean_calls::lean::data::json_rpc::INST_INHABITED_REQUEST_ID_DEFAULT
        .get()
        .clone()
        .into_obj()
}

/// `instInhabitedCancelParams`: `⟨default⟩`.
pub fn inst_inhabited() -> Obj {
    inst_inhabited_default()
}

/// `instBEqCancelParams.beq a b`: the ids compared (`instBEqRequestID`).
pub fn beq(a: &CancelParams, b: &CancelParams) -> bool {
    lean_calls::lean::data::json_rpc::inst_b_eq_request_id_beq(
        RequestID::cast_ref(a.as_obj()),
        RequestID::cast_ref(b.as_obj()),
    )
}

/// `instBEqCancelParams`: `⟨beq⟩`.
pub fn inst_beq() -> Obj {
    Closure::from_fn_with(vec![], 2, |_, a| {
        Obj::boxed(beq(CancelParams::cast_ref(&a[0]), CancelParams::cast_ref(&a[1])) as usize)
    })
    .into_obj()
}

/// `List.flatMapTR.go` as `toJson` specializes it: each list of fields appended to `acc`, then the
/// whole as a list.
pub fn flat_map_tr_go(xs: Obj, acc: Obj) -> Obj {
    let mut acc = LArray::<Prod<LString, Json>>::from_obj(acc);
    for l in List::<List<Prod<LString, Json>>>::from_obj(xs).iter() {
        acc = lean_calls::init::data::array::basic::append_list(acc, l.clone());
    }
    List::from_vec(acc.iter().cloned().collect()).into_obj()
}

/// `instToJsonCancelParams.toJson p`: `{"id": p.id}` (`toJson` of a `RequestID`: its string, its
/// number or `null`).
pub fn to_json(p: CancelParams) -> Json {
    let p = RequestID::from_obj(p.into_obj());
    let id = match p.view() {
        RequestIDView::Str { s } => Json::str(s.clone()),
        RequestIDView::Num { n } => Json::num(n.clone()),
        _ => Json::null(),
    };
    let fields = List::from_vec(vec![List::from_vec(vec![Prod::new(
        LString::new("id"),
        id,
    )])]);
    let flat = List::<Prod<LString, Json>>::from_obj(flat_map_tr_go(
        fields.into_obj(),
        LArray::<Obj>::from_vec(vec![]).into_obj(),
    ));
    lean_calls::lean::data::json::basic::mk_obj(&flat)
}

/// `instToJsonCancelParams`: `⟨toJson⟩`.
pub fn inst_to_json() -> Obj {
    Closure::from_fn_with(vec![], 1, |_, mut a| {
        to_json(CancelParams::from_obj(a.remove(0))).into_obj()
    })
    .into_obj()
}

/// `Json.getObjValAs? j RequestID k` (`fromJson?` of a `RequestID` inlined): a string or a number
/// field as the id, anything else an error.
pub fn get_obj_val_as_q(j: Obj, k: &Obj) -> Obj {
    let v =
        lean_calls::lean::data::json::basic::get_obj_val_d(Json::from_obj(j), LString::cast_ref(k));
    let r: Except<LString, RequestID> = match v.view() {
        JsonView::Str { s } => Except::ok(RequestID::str(s.clone())),
        JsonView::Num { n } => Except::ok(RequestID::num(n.clone())),
        _ => Except::error(LString::new(
            "a request id needs to be a number or a string",
        )),
    };
    r.into_obj()
}

/// `instFromJsonCancelParams.fromJson j`: the `id` field, an error prefixed with the field's
/// name.
pub fn from_json(j: Json) -> Except<LString, CancelParams> {
    let r = Except::<LString, CancelParams>::from_obj(get_obj_val_as_q(
        j.into_obj(),
        LString::new("id").as_obj(),
    ));
    match r.view() {
        ExceptView::Error { a0 } => {
            let msg = format!("Lean.Lsp.CancelParams.id: {}", a0.as_str());
            Except::error(LString::new(&msg))
        }
        _ => r,
    }
}

/// `instFromJsonCancelParams`: `⟨fromJson⟩`.
pub fn inst_from_json() -> Obj {
    Closure::from_fn_with(vec![], 1, |_, mut a| {
        from_json(Json::from_obj(a.remove(0))).into_obj()
    })
    .into_obj()
}
