//! Port of Lean v4.36.0's `src/Lean/Widget/Types.lean` (Copyright Wojciech Nawrocki, Apache 2.0):
//! the code `deriving Server.RpcEncodable` generates for `WidgetInstance`, its packet structure's
//! `FromJson`/`ToJson` instances and the `RpcEncodable` instance (`enc`, `dec`), with the call-site
//! specializations the compiler made of them.
#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView, Name};
use lean_types::lean::data::json::basic::Json;
use lean_types::prelude::*;
use lean_types::{List, Prod};

fn fld(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a constructor").field(i).clone()
}

/// The packet structure `deriving RpcEncodable` declares (a hygienic name).
type PacketT = lean_types::lean::widget::types::_1;

fn field(n: &str) -> LString {
    LString::new(n)
}

/// `Json.getObjValAs? j Json k` (`FromJson Json` is `Except.ok`): `.ok (j.getObjValD k)`.
pub fn get_obj_val_as_q(j: Obj, k: &Obj) -> Obj {
    let v =
        lean_calls::lean::data::json::basic::get_obj_val_d(Json::from_obj(j), LString::cast_ref(k));
    Except::<LString, Json>::ok(v).into_obj()
}

/// `instFromJsonRpcEncodablePacket.fromJson j`: the packet of the three fields' values (each a
/// `Json`, so the lookups cannot fail).
pub fn from_json(j: Json) -> Except<LString, PacketT> {
    let get = |k: &str| {
        lean_calls::lean::data::json::basic::get_obj_val_d(j.clone(), &field(k)).into_obj()
    };
    let packet = Obj::new_ctor(0, [get("id"), get("javascriptHash"), get("props")], 0).finish();
    Except::<LString, PacketT>::ok(PacketT::from_obj(packet))
}

/// `instFromJsonRpcEncodablePacket`: `⟨fromJson⟩`.
pub fn inst_from_json() -> Obj {
    Closure::from_fn_with(vec![], 1, |_, mut a| {
        from_json(Json::from_obj(a.remove(0))).into_obj()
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

/// `instToJsonRpcEncodablePacket.toJson x`: the object of the packet's three fields.
pub fn to_json(x: &PacketT) -> Json {
    let x = x.as_obj();
    let one =
        |k: &str, i: usize| List::from_vec(vec![Prod::new(field(k), Json::from_obj(fld(x, i)))]);
    let fields = List::from_vec(vec![
        one("id", 0),
        one("javascriptHash", 1),
        one("props", 2),
    ]);
    let flat = List::<Prod<LString, Json>>::from_obj(flat_map_tr_go(
        fields.into_obj(),
        LArray::<Obj>::from_vec(vec![]).into_obj(),
    ));
    lean_calls::lean::data::json::basic::mk_obj(&flat)
}

/// `instToJsonRpcEncodablePacket`: `⟨toJson⟩`.
pub fn inst_to_json() -> Obj {
    Closure::from_fn_with(vec![], 1, |_, a| {
        to_json(PacketT::cast_ref(&a[0])).into_obj()
    })
    .into_obj()
}

/// `instRpcEncodableWidgetInstance.enc a st`: the packet of the encoded fields (the name as its
/// string, the hash as a number, the props run on the object store) as JSON, with the store.
pub fn enc(
    a: lean_types::lean::widget::types::WidgetInstance,
    st: lean_types::lean::server::rpc::basic::RpcObjectStore,
) -> Obj {
    let (a, st) = (a.into_obj(), st.into_obj());
    let id = Name::cast_ref(&fld(&a, 0)).clone();
    let hash = a.ctor().expect("a WidgetInstance").u64(0);
    let props = Closure::cast_ref(&fld(&a, 1)).apply1(st);
    let (json, st) = (fld(&props, 0), fld(&props, 1));
    let id = Json::str(lean_calls::init::data::to_string::name::to_string(id, true));
    let hash = lean_calls::lean::data::json::from_to_json::basic::bignum_to_json(
        lean_obj::Nat::from_u64(hash),
    );
    let packet = Obj::new_ctor(0, [id.into_obj(), hash.into_obj(), json], 0).finish();
    Obj::new_ctor(0, [to_json(PacketT::cast_ref(&packet)).into_obj(), st], 0).finish()
}

/// `instRpcEncodableWidgetInstance.dec._redArg._lam_0 props st`: the decoded props, `pure props`
/// in `StateM`.
pub fn dec_lam_0(props: Obj, st: Obj) -> Obj {
    Obj::new_ctor(0, [props, st], 0).finish()
}

/// `instRpcEncodableWidgetInstance.dec._redArg j`: the packet decoded, then its fields (the name,
/// the hash), the first error returned as it is.
pub fn dec_red_arg(j: Obj) -> Obj {
    let packet = from_json(Json::from_obj(j));
    let packet = match packet.view() {
        ExceptView::Error { .. } => return packet.into_obj(),
        ExceptView::Ok { a0 } => a0.as_obj().clone(),
        _ => unreachable!("an Except is an error or a value"),
    };
    let id = lean_calls::lean::data::json::from_to_json::basic::name_from_json_q(Json::from_obj(
        fld(&packet, 0),
    ));
    let id = match id.view() {
        ExceptView::Error { a0 } => return Except::<LString, Obj>::error(a0.clone()).into_obj(),
        ExceptView::Ok { a0 } => a0.clone(),
        _ => unreachable!("an Except is an error or a value"),
    };
    let hash = lean_calls::lean::data::json::from_to_json::basic::u_int64_from_json_q(
        Json::from_obj(fld(&packet, 1)),
    );
    let hash = match hash.view() {
        ExceptView::Error { a0 } => return Except::<LString, Obj>::error(a0.clone()).into_obj(),
        ExceptView::Ok { a0 } => a0.get(),
        _ => unreachable!("an Except is an error or a value"),
    };
    let props = fld(&packet, 2);
    let props = Closure::from_fn_with(vec![props], 1, |caps, mut a| {
        dec_lam_0(caps[0].clone(), a.remove(0))
    });
    let inst = Obj::new_ctor(0, [id.into_obj(), props.into_obj()], 8)
        .u64(0, hash)
        .finish();
    Except::<LString, Obj>::ok(inst).into_obj()
}

/// `instRpcEncodableWidgetInstance.dec j st`: [`dec_red_arg`] (decoding reads no stored object).
pub fn dec(j: Json, _st: &lean_types::lean::server::rpc::basic::RpcObjectStore) -> Obj {
    dec_red_arg(j.into_obj())
}

/// `MonadExcept.ofExcept` at `Except String` (`dec`'s specialization): the value itself.
pub fn of_except(x: &Obj, _y: &Obj) -> Obj {
    x.clone()
}

/// `MonadExcept.ofExcept`'s `_redArg` at `Except String`: the value itself.
pub fn of_except_red_arg(x: &Obj) -> Obj {
    x.clone()
}

/// `instRpcEncodableWidgetInstance`: `⟨enc, dec⟩`.
pub fn inst_rpc_encodable_widget_instance() -> Obj {
    let e = Closure::from_fn_with(vec![], 2, |_, mut a| {
        let st = a.remove(1);
        enc(Value::from_obj(a.remove(0)), Value::from_obj(st))
    });
    let d = Closure::from_fn_with(vec![], 2, |_, mut a| {
        let st = a.remove(1);
        dec(Json::from_obj(a.remove(0)), &Value::from_obj(st))
    });
    Obj::new_ctor(0, [e.into_obj(), d.into_obj()], 0).finish()
}
