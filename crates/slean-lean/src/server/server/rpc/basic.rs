//! Port of `Lean.Server.Rpc.Basic` (`src/Lean/Server/Rpc/Basic.lean`): RPC references, the
//! per-session object store and the `RpcEncodable` instances of the server's containers. Its
//! explicit instances (`ToString RpcRef`, `RpcEncodable (WithRpcRef α)`) are built here; the
//! derived ones are lean-derive's.
//!
//! `StateM RpcObjectStore α` functions take the store last and return `(a, store)`;
//! `ReaderT RpcObjectStore (ExceptT String Id) α` ones take it borrowed and return an
//! `Except String α`. `RpcRef` is a structure of one `USize`: a `usize`, boxed in maps.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::dynamic::TypeName;
use lean_types::init::prelude::{BEq, Except, ExceptApi, ExceptView, Hashable};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::server::rpc::basic::{
    ReferencedObject, ReferencedObjectApi, RpcEncodable, RpcEncodableApi, RpcObjectStore,
    RpcObjectStoreApi, RpcWireFormat, WithRpcRef, WithRpcRefApi,
};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Option as LOption, OptionApi, Prod, ProdApi};

type AliveRefs = PersistentHashMap<Boxed<usize>, ReferencedObject>;
type RefsById = PersistentHashMap<Boxed<usize>, Boxed<usize>>;

/// `Lean.Lsp.instBEqRpcRef` and `instHashableRpcRef`: the derived instances, as compiled.
fn rpc_ref_instances() -> (BEq<Boxed<usize>>, Hashable<Boxed<usize>>) {
    (
        crate::lean_globals::lean::server::rpc::basic::INST_B_EQ_RPC_REF
            .get()
            .clone(),
        crate::lean_globals::lean::server::rpc::basic::INST_HASHABLE_RPC_REF
            .get()
            .clone(),
    )
}

/// `instBEqOfDecidableEq` at `USize` and `instHashableUSize` (`hash n := n.toUInt64`).
pub(crate) fn usize_instances() -> (BEq<Boxed<usize>>, Hashable<Boxed<usize>>) {
    static BEQ: LeanLazy<Obj> = LeanLazy::new(|| {
        crate::server::support::closure_fn(2, |a| {
            let eq = Boxed::<usize>::cast_ref(&a[0]).get() == Boxed::<usize>::cast_ref(&a[1]).get();
            Obj::boxed(usize::from(eq))
        })
        .into_obj()
    });
    static HASH: LeanLazy<Obj> = LeanLazy::new(|| {
        crate::server::support::closure_fn(1, |a| {
            Boxed::<u64>::new(Boxed::<usize>::cast_ref(&a[0]).get() as u64).into_obj()
        })
        .into_obj()
    });
    (
        BEq::from_obj(BEQ.get().clone()),
        Hashable::from_obj(HASH.get().clone()),
    )
}

fn alive_find(m: &AliveRefs, r: usize) -> Option<ReferencedObject> {
    let (beq, hash) = rpc_ref_instances();
    crate::data::data::persistent_hash_map::find_q(beq, hash, m, Boxed::new(r))
        .get()
        .cloned()
}

fn alive_insert(m: AliveRefs, r: usize, o: ReferencedObject) -> AliveRefs {
    let (beq, hash) = rpc_ref_instances();
    ::lean_obj::retype(crate::data::data::persistent_hash_map::insert(
        beq,
        hash,
        m,
        Boxed::new(r),
        o,
    ))
}

fn alive_erase(m: AliveRefs, r: usize) -> AliveRefs {
    let (beq, hash) = rpc_ref_instances();
    ::lean_obj::retype(crate::data::data::persistent_hash_map::erase(
        ::lean_obj::retype(beq),
        ::lean_obj::retype(hash),
        ::lean_obj::retype(m),
        ::lean_obj::retype(Boxed::new(r)),
    ))
}

fn by_id_find(m: &RefsById, id: usize) -> Option<usize> {
    let (beq, hash) = usize_instances();
    crate::data::data::persistent_hash_map::find_q(beq, hash, m, Boxed::new(id))
        .get()
        .map(|b| b.get())
}

fn by_id_insert(m: RefsById, id: usize, r: usize) -> RefsById {
    let (beq, hash) = usize_instances();
    ::lean_obj::retype(crate::data::data::persistent_hash_map::insert(
        beq,
        hash,
        m,
        Boxed::new(id),
        Boxed::new(r),
    ))
}

fn by_id_erase(m: RefsById, id: usize) -> RefsById {
    let (beq, hash) = usize_instances();
    ::lean_obj::retype(crate::data::data::persistent_hash_map::erase(
        ::lean_obj::retype(beq),
        ::lean_obj::retype(hash),
        ::lean_obj::retype(m),
        ::lean_obj::retype(Boxed::new(id)),
    ))
}

fn state_pair(a: impl Value, s: RpcObjectStore) -> Obj {
    Prod::<Obj, RpcObjectStore>::new(a.into_obj(), s).into_obj()
}

/// `Lean.Lsp.RpcWireFormat.refFieldName`: `"p"` for `v0`, `"__rpcref"` for `v1` (closed terms).
#[lean_obj::lean_export("Lean.Lsp.RpcWireFormat.refFieldName", boxed, repr(x0 = u8))]
pub fn rpc_wire_format_ref_field_name(f: RpcWireFormat) -> LString {
    static P: LeanLazy<LString> = LeanLazy::new(|| LString::new("p"));
    static RPCREF: LeanLazy<LString> = LeanLazy::new(|| LString::new("__rpcref"));
    match f {
        RpcWireFormat::V0 => P.get().clone(),
        RpcWireFormat::V1 => RPCREF.get().clone(),
    }
}

/// `Lean.Server.WithRpcRef.mk val` (BaseIO): `val` with a fresh id from `freshWithRpcRefId`.
#[lean_obj::lean_export("Lean.Server.WithRpcRef.mk", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn with_rpc_ref_mk(val: Obj) -> WithRpcRef<Obj> {
    let r = LeanRef::<Boxed<usize>>::new(
        crate::lean_globals::lean::server::rpc::basic::FRESH_WITH_RPC_REF_ID
            .get()
            .clone(),
    )
    .expect("freshWithRpcRefId is an IO.Ref");
    let mut id = 0usize;
    r.modify(|v| {
        id = v.get();
        Boxed::new(id.wrapping_add(1))
    });
    WithRpcRef::mk(val, id)
}

/// `Lean.Server.rpcStoreRef obj` (StateM RpcObjectStore): the reference serving `obj`, reusing
/// the one already serving its id (counting one more release owed) or a fresh one.
#[lean_obj::lean_export("Lean.Server.rpcStoreRef", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn rpc_store_ref(inst: TypeName<Obj>, obj: &WithRpcRef<Obj>, st: RpcObjectStore) -> Obj {
    match by_id_find(st.refs_by_id(), obj.id()) {
        Some(r) => {
            // Reuse the reference for this object so that clients can reuse their UI state for
            // it; the count makes the object live until every copy is released.
            let Some(referenced) = alive_find(st.alive_refs(), r) else {
                return state_pair(panic_found_in_refs_by_id(), st);
            };
            let rc = referenced.rc().add(&Nat::small(1));
            let referenced = referenced.with_rc(rc);
            let alive = alive_insert(st.alive_refs().clone(), r, referenced);
            let st = st.with_alive_refs(alive);
            state_pair(Boxed::<usize>::new(r), st)
        }
        None => {
            let r = st.next_ref();
            let dynamic = slean_init::system::init::dynamic::mk_impl(inst, obj.val().clone());
            let referenced = ReferencedObject::mk(dynamic, obj.id(), Nat::small(1));
            let alive = alive_insert(st.alive_refs().clone(), r, referenced);
            let by_id = by_id_insert(st.refs_by_id().clone(), obj.id(), r);
            let st = st
                .with_alive_refs(alive)
                .with_refs_by_id(by_id)
                .with_next_ref(r.wrapping_add(1));
            state_pair(Boxed::<usize>::new(r), st)
        }
    }
}

/// `panic! "Found object ID in `refsById` but not in `aliveRefs`."` at `RpcRef` (whose default
/// is `⟨0⟩`): the panic message, then the default.
fn panic_found_in_refs_by_id() -> Boxed<usize> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Server.Rpc.Basic"),
        &LString::new("Lean.Server.rpcStoreRef"),
        Nat::small(132),
        Nat::small(15),
        &LString::new("Found object ID in `refsById` but not in `aliveRefs`."),
    );
    lean_types::externs::init::prelude::panic_core::<Boxed<usize>>(
        &lean_types::init::prelude::Inhabited::from_obj(Boxed::<usize>::new(0).into_obj()),
        msg,
    )
}

/// `Lean.Server.rpcGetRef α r` (ReaderT RpcObjectStore (ExceptT String Id)): the object `r`
/// serves, checked to be an `α`.
#[lean_obj::lean_export("Lean.Server.rpcGetRef", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn rpc_get_ref(inst: TypeName<Obj>, r: usize, st: &RpcObjectStore) -> Obj {
    let Some(referenced) = alive_find(st.alive_refs(), r) else {
        let msg = format!("RPC reference '{r}' is not valid");
        return Except::<LString, Obj>::error(LString::new(&msg)).into_obj();
    };
    let dynamic = referenced.obj_();
    let expected = slean_init::system::init::dynamic::type_name_type_name_impl(&inst);
    let got = slean_init::system::init::dynamic::dynamic_type_name_impl(dynamic);
    match slean_init::system::init::dynamic::get_q_impl(dynamic, &inst).get() {
        Some(val) => {
            Except::<LString, Obj>::ok(WithRpcRef::mk(val.clone(), referenced.id()).into_obj())
                .into_obj()
        }
        None => {
            let msg = format!(
                "RPC call type mismatch in reference '{r}'\nexpected '{}', got '{}'",
                name_to_string(&expected),
                name_to_string(&got)
            );
            Except::<LString, Obj>::error(LString::new(&msg)).into_obj()
        }
    }
}

/// `toString n` of a name (`Name.toString n`, escaping as Lean's `ToString Name` does).
fn name_to_string(n: &lean_types::init::prelude::Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `Lean.Server.rpcReleaseRef r` (StateM RpcObjectStore Bool): drops one copy of `r`, freeing
/// its object with the last; `false` when `r` serves nothing.
#[lean_obj::lean_export("Lean.Server.rpcReleaseRef", boxed)]
pub fn rpc_release_ref(r: usize, st: RpcObjectStore) -> Obj {
    let Some(referenced) = alive_find(st.alive_refs(), r) else {
        return state_pair(Obj::boxed(0), st);
    };
    let rc = referenced.rc().sub(&Nat::small(1));
    let referenced = referenced.with_rc(rc);
    let st = if referenced.rc().is_zero() {
        let alive = alive_erase(st.alive_refs().clone(), r);
        let by_id = by_id_erase(st.refs_by_id().clone(), referenced.id());
        st.with_alive_refs(alive).with_refs_by_id(by_id)
    } else {
        let alive = alive_insert(st.alive_refs().clone(), r, referenced);
        st.with_alive_refs(alive)
    };
    state_pair(Obj::boxed(1), st)
}

/// `Lean.Server.instRpcEncodableOfFromJsonOfToJson`: `rpcEncode a := return toJson a`,
/// `rpcDecode j := ofExcept (fromJson? j)`.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableOfFromJsonOfToJson", erased = [0], red_arg(x1, x2))]
pub fn inst_rpc_encodable_of_from_json_of_to_json(
    from_json: FromJson<Obj>,
    to_json: ToJson<Obj>,
) -> RpcEncodable<Obj> {
    let to_json = lean_obj::Shared::new(to_json.into_obj());
    let from_json = lean_obj::Shared::new(from_json.into_obj());
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (x, st) = (a.next().unwrap(), a.next().unwrap());
        let j = Closure::from_obj(to_json.get().clone()).apply1(x);
        Prod::<Obj, Obj>::new(j, st).into_obj()
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let j = a.into_iter().next().unwrap();
        Closure::from_obj(from_json.get().clone()).apply1(j)
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// `rpcEncode inst a` in `StateM RpcObjectStore`: `(json, store)`.
fn encode_with(inst: &Obj, a: Obj, st: Obj) -> (Obj, Obj) {
    let enc = RpcEncodable::<Obj>::cast_ref(inst).rpc_encode().clone();
    let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(enc).apply2(a, st));
    let (j, st) = r.view();
    (j.clone(), st.clone())
}

/// `rpcDecode inst j store`: `Except String α`.
fn decode_with(inst: &Obj, j: Obj, st: Obj) -> Except<LString, Obj> {
    let dec = RpcEncodable::<Obj>::cast_ref(inst).rpc_decode().clone();
    Except::from_obj(Closure::from_obj(dec).apply2(j, st))
}

/// `Lean.Server.instRpcEncodableOption`: `rpcEncode v := toJson <$> v.mapM rpcEncode`,
/// `rpcDecode j := do Option.mapM rpcDecode (← fromJson? j)`.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableOption", erased = [0], red_arg(x1))]
pub fn inst_rpc_encodable_option(inst: RpcEncodable<Obj>) -> RpcEncodable<Obj> {
    let inst = lean_obj::Shared::new(inst.into_obj());
    let inst2 = inst.clone();
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (v, st) = (a.next().unwrap(), a.next().unwrap());
        match LOption::<Obj>::cast_ref(&v).get() {
            None => Prod::<Obj, Obj>::new(Json::null().into_obj(), st).into_obj(),
            Some(x) => {
                let (j, st) = encode_with(inst.get(), x.clone(), st);
                // `toJson (some j) = toJson j` (`instToJsonOption`).
                Prod::<Obj, Obj>::new(j, st).into_obj()
            }
        }
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        // `fromJson? j : Except String (Option Json)` (`Option.fromJson?`).
        let jo = crate::data::data::json_from_to::option_from_json_q(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                    .get()
                    .clone(),
            )),
            Json::from_obj(j),
        );
        let j = match jo.view() {
            ExceptView::Ok { a0 } => match a0.get() {
                None => {
                    return Except::<LString, Obj>::ok(LOption::<Obj>::none().into_obj())
                        .into_obj();
                }
                Some(j) => j.clone().into_obj(),
            },
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        match decode_with(inst2.get(), j, st).view() {
            ExceptView::Ok { a0 } => {
                Except::<LString, Obj>::ok(LOption::some(a0.clone()).into_obj()).into_obj()
            }
            ExceptView::Error { a0 } => Except::<LString, Obj>::error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// `Lean.Server.instRpcEncodableArray`: `rpcEncode a := toJson <$> a.mapM rpcEncode`,
/// `rpcDecode b := do Array.mapM rpcDecode (← fromJson? b)`.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableArray", erased = [0], red_arg(x1))]
pub fn inst_rpc_encodable_array(inst: RpcEncodable<Obj>) -> RpcEncodable<Obj> {
    let inst = lean_obj::Shared::new(inst.into_obj());
    let inst2 = inst.clone();
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (xs, mut st) = (a.next().unwrap(), a.next().unwrap());
        let mut out = Vec::new();
        for x in LArray::<Obj>::cast_ref(&xs).iter() {
            let (j, st2) = encode_with(inst.get(), x.clone(), st);
            out.push(Json::from_obj(j));
            st = st2;
        }
        let j = Json::arr(LArray::from_vec(out));
        Prod::<Obj, Obj>::new(j.into_obj(), st).into_obj()
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        // `fromJson? b : Except String (Array Json)` (`Array.fromJson?`).
        let elems = match crate::data::data::json_from_to::array_from_json_q(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                    .get()
                    .clone(),
            )),
            Json::from_obj(j),
        )
        .view()
        {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        let mut out = Vec::new();
        for e in elems.iter() {
            match decode_with(inst2.get(), e.clone().into_obj(), st.clone()).view() {
                ExceptView::Ok { a0 } => out.push(a0.clone()),
                ExceptView::Error { a0 } => {
                    return Except::<LString, Obj>::error(a0.clone()).into_obj();
                }
                _ => unreachable!(),
            }
        }
        Except::<LString, Obj>::ok(LArray::from_vec(out).into_obj()).into_obj()
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// `Lean.Server.instRpcEncodableProd`: pairs encode as two-element arrays.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableProd", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_rpc_encodable_prod(
    inst_a: RpcEncodable<Obj>,
    inst_b: RpcEncodable<Obj>,
) -> RpcEncodable<Obj> {
    let (ia, ib) = (
        lean_obj::Shared::new(inst_a.into_obj()),
        lean_obj::Shared::new(inst_b.into_obj()),
    );
    let (ia2, ib2) = (ia.clone(), ib.clone());
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (p, st) = (a.next().unwrap(), a.next().unwrap());
        let (x, y) = Prod::<Obj, Obj>::cast_ref(&p).view();
        let (jx, st) = encode_with(ia.get(), x.clone(), st);
        let (jy, st) = encode_with(ib.get(), y.clone(), st);
        // `toJson (jx, jy) = .arr #[jx, jy]`.
        let j = Json::arr(LArray::from_vec(vec![
            Json::from_obj(jx),
            Json::from_obj(jy),
        ]));
        Prod::<Obj, Obj>::new(j.into_obj(), st).into_obj()
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        // `fromJson? j : Except String (Json × Json)` (`instFromJsonProd`).
        let pair = crate::data::data::json_from_to::prod_from_json_q(
            ::lean_obj::retype(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                    .get()
                    .clone(),
            ),
            Json::from_obj(j),
        );
        let (x, y) = match pair.view() {
            ExceptView::Ok { a0 } => {
                let (x, y) = a0.view();
                (x.clone(), y.clone())
            }
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        let x = match decode_with(ia2.get(), x.into_obj(), st.clone()).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        let y = match decode_with(ib2.get(), y.into_obj(), st).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => {
                return Except::<LString, Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        };
        Except::<LString, Obj>::ok(Prod::<Obj, Obj>::new(x, y).into_obj()).into_obj()
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// `Lean.Server.instRpcEncodableStateMRpcObjectStore`: `rpcEncode fn := fn >>= rpcEncode`,
/// `rpcDecode j := do let a ← rpcDecode j; return return a`.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableStateMRpcObjectStore", erased = [0], red_arg(x1))]
pub fn inst_rpc_encodable_state_m_rpc_object_store(inst: RpcEncodable<Obj>) -> RpcEncodable<Obj> {
    let inst = lean_obj::Shared::new(inst.into_obj());
    let inst2 = inst.clone();
    let encode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (f, st) = (a.next().unwrap(), a.next().unwrap());
        let r = Prod::<Obj, Obj>::from_obj(Closure::from_obj(f).apply1(st));
        let (x, st) = r.view();
        let (j, st) = encode_with(inst.get(), x.clone(), st.clone());
        Prod::<Obj, Obj>::new(j, st).into_obj()
    });
    let decode = crate::server::support::closure_fn(2, move |a| {
        let mut a = a.into_iter();
        let (j, st) = (a.next().unwrap(), a.next().unwrap());
        match decode_with(inst2.get(), j, st).view() {
            ExceptView::Ok { a0 } => {
                let a0 = lean_obj::Shared::new(a0.clone());
                // `return a : StateM RpcObjectStore α`: `fun s => (a, s)`.
                let ret = crate::server::support::closure_fn(1, move |s| {
                    Prod::<Obj, Obj>::new(a0.get().clone(), s.into_iter().next().unwrap())
                        .into_obj()
                });
                Except::<LString, Obj>::ok(ret.into_obj()).into_obj()
            }
            ExceptView::Error { a0 } => Except::<LString, Obj>::error(a0.clone()).into_obj(),
            _ => unreachable!(),
        }
    });
    RpcEncodable::mk(encode.into_obj(), decode.into_obj())
}

/// `Lean.Server.instRpcEncodableWithRpcRefOfTypeName.rpcEncode r` (StateM RpcObjectStore Json):
/// `{"<refFieldName>": p}` for the reference serving `r`.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableWithRpcRefOfTypeName.rpcEncode", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_encode(
    inst: TypeName<Obj>,
    r: &WithRpcRef<Obj>,
    st: RpcObjectStore,
) -> Obj {
    let pr = Prod::<Boxed<usize>, RpcObjectStore>::from_obj(rpc_store_ref(inst, r, st));
    let (rf, st) = pr.view();
    let field = rpc_wire_format_ref_field_name(st.wire_format());
    // `toJson ref.p`: `bignumToJson`, the number as a string.
    let p = crate::data::data::json_from_to::bignum_to_json(Nat::from_u64(rf.get() as u64));
    let j = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![Prod::new(field, p)]));
    state_pair(j, st.clone())
}

/// `Lean.Server.instRpcEncodableWithRpcRefOfTypeName.rpcDecode j` (ReaderT RpcObjectStore
/// (ExceptT String Id)): the object the reference in field `<refFieldName>` serves.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableWithRpcRefOfTypeName.rpcDecode", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_decode(
    inst: TypeName<Obj>,
    j: Json,
    st: &RpcObjectStore,
) -> Obj {
    let field = rpc_wire_format_ref_field_name(st.wire_format());
    // `j.getObjValAs? USize fieldName`: `USize.fromJson? (j.getObjValD fieldName)`.
    let v = crate::data::data::json::get_obj_val_d(j, &field);
    match crate::data::data::json_from_to::usize_from_json_q(v).view() {
        ExceptView::Ok { a0 } => rpc_get_ref(inst, a0.get(), st),
        ExceptView::Error { a0 } => Except::<LString, Obj>::error(a0.clone()).into_obj(),
        _ => unreachable!(),
    }
}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Lsp.instToStringRpcRef`: `toString r.p` (the `USize` in decimal).
#[lean_obj::lean_export("Lean.Lsp.instToStringRpcRef", module = "Lean.Server.Rpc.Basic")]
pub fn inst_to_string_rpc_ref()
-> lean_types::init::data::to_string::basic::ToString<lean_types::Boxed<usize>> {
    let f = lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, a| {
        let p = Boxed::<usize>::from_obj(a[0].clone()).get();
        LString::new(&p.to_string()).into_obj()
    });
    lean_types::init::data::to_string::basic::ToString::from_obj(f.into_obj())
}

/// `rpcEncode` of `WithRpcRef` under the type's name, a function of the reference and the store.
fn with_rpc_ref_rpc_encode_closure(inst: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![inst], 2, |c, a| {
        inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_encode(
            TypeName::from_obj(c[0].clone()),
            WithRpcRef::cast_ref(&a[0]),
            RpcObjectStore::from_obj(a[1].clone()),
        )
    })
}

/// `rpcDecode` of `WithRpcRef` under the type's name, a function of the JSON and the store.
fn with_rpc_ref_rpc_decode_closure(inst: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![inst], 2, |c, a| {
        inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_decode(
            TypeName::from_obj(c[0].clone()),
            Json::from_obj(a[0].clone()),
            RpcObjectStore::cast_ref(&a[1]),
        )
    })
}

/// `Lean.Server.instRpcEncodableWithRpcRefOfTypeName`: `rpcEncode`/`rpcDecode` through the
/// object store, under the type's name.
#[lean_obj::lean_export("Lean.Server.instRpcEncodableWithRpcRefOfTypeName", erased = [0], red_arg(x1))]
pub fn inst_rpc_encodable_with_rpc_ref_of_type_name(
    inst: lean_types::init::dynamic::TypeName<lean_obj::Obj>,
) -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::server::rpc::basic::WithRpcRef<lean_obj::Obj>,
> {
    let inst = lean_obj::Value::into_obj(inst);
    crate::server::support::rpc_encodable(
        with_rpc_ref_rpc_encode_closure(inst.clone()),
        with_rpc_ref_rpc_decode_closure(inst),
    )
}

/// `rpcStoreRef._redArg._boxed_const_1`: `instInhabitedRpcRef.default` (`⟨USize.ofNatLT 0 _⟩`, a
/// `USize`) boxed, a closed constant of the module's initializer (spec 016 FR37: the module's
/// initializer runs in Rust once every computed constant has a port).
#[lean_obj::lean_export(
    "Lean.Server.rpcStoreRef._redArg._boxed_const_1",
    module = "Lean.Server.Rpc.Basic"
)]
pub fn rpc_store_ref_boxed_const_1() -> Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<usize>::new(0))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
