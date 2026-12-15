//! The runtime side of lean-derive's derived `RpcEncodable` instances (spec 002 FR17; Lean's
//! `deriving RpcEncodable` handler, Lean/Server/Rpc/Deriving.lean, Copyright Microsoft
//! Corporation and Lean FRO, Apache 2.0): the trait the derive implements, and Lean's hand-written
//! instances of the base types its code calls (Lean/Server/Rpc/Basic.lean,
//! Lean/Widget/TaggedText.lean), over [`RpcRt`]: the RPC object store operations (`rpcStoreRef`,
//! `rpcGetRef`, the wire format's reference field) that slean-server provides with its ports of
//! Lean.Server.Rpc.Basic.
//!
//! `rpcEncode : α → StateM RpcObjectStore Json` is [`RpcEncodable::rpc_encode`] over a mutable
//! store, `rpcDecode : Json → ExceptT String (ReaderT RpcObjectStore Id) α` is
//! [`RpcEncodable::rpc_decode`] over a borrowed one. Effects run in Lean's order (fields, array
//! elements and tags left to right), so references are numbered as Lean numbers them.

use crate::derive::{FromJson, JsonRt, ToJson};
use crate::lean::data::json::basic::{Json, JsonApi, JsonView};
use crate::lean::server::rpc::basic::{RpcObjectStore, WithRpcRef};
use crate::lean::widget::tagged_text::{TaggedText, TaggedTextApi, TaggedTextView};
use crate::prelude::*;
use lean_obj::{LArray, LString, Nat, Obj, Value};

/// The types RPC references carry in derived instances, whose `TypeName` instance a
/// `WithRpcRef` needs (`instRpcEncodableWithRpcRefOfTypeName`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RpcRefType {
    MessageData,
    InfoWithCtx,
    ContextInfo,
    TermInfo,
    LazyTraceChildren,
}

/// The RPC operations of Lean.Server.Rpc.Basic that derived instances call.
pub trait RpcRt: JsonRt {
    /// `TypeName` instance of `t`.
    fn type_name(t: RpcRefType) -> Obj;
    /// `rpcEncode r` of `WithRpcRef α` (`instRpcEncodableWithRpcRefOfTypeName.rpcEncode`, given
    /// α's `TypeName` instance): the reference stored, `{"<refFieldName>": p}`.
    fn with_rpc_ref_encode(type_name: Obj, r: &Obj, st: &mut RpcObjectStore) -> Json;
    /// `rpcDecode j` of `WithRpcRef α`: the object the reference names, or the error.
    fn with_rpc_ref_decode(type_name: Obj, j: &Json, st: &RpcObjectStore) -> Result<Obj, LString>;
    /// `x st` for `x : StateM RpcObjectStore Json`: its value, the store updated.
    fn run_state(x: &Obj, st: &mut RpcObjectStore) -> Json;
    /// `pure a : StateM RpcObjectStore Json`.
    fn pure_state(a: Json) -> Obj;
    /// `Lean.SubExpr.Pos.toString p`.
    fn pos_to_string(p: &Nat) -> LString;
    /// `Lean.SubExpr.Pos.fromString? s`.
    fn pos_from_string(s: &LString) -> Result<Nat, LString>;
}

/// `RpcEncodable α`.
pub trait RpcEncodable: Sized {
    /// `rpcEncode a` run on the store.
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json;
    /// `rpcDecode j` run on the store.
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString>;
}

/// The instance every type with `FromJson` and `ToJson` gets
/// (`instRpcEncodableOfFromJsonOfToJson`): `return toJson a`, `ofExcept (fromJson? j)`.
macro_rules! rpc_via_json {
    ($($t:ty),* $(,)?) => {$(
        impl RpcEncodable for $t {
            fn rpc_encode<R: RpcRt>(&self, _st: &mut RpcObjectStore) -> Json {
                <$t as ToJson>::to_json::<R>(self)
            }
            fn rpc_decode<R: RpcRt>(j: &Json, _st: &RpcObjectStore) -> Result<Self, LString> {
                <$t as FromJson>::from_json::<R>(j)
            }
        }
    )*};
}
rpc_via_json!(
    Json,
    LString,
    Nat,
    bool,
    u64,
    crate::Boxed<bool>,
    crate::init::prelude::Name,
    crate::lean::expr::FVarId,
    crate::lean::expr::MVarId,
    crate::lean::data::lsp::basic_aux::Range,
    crate::lean::server::go_to::GoToKind,
    crate::lean::widget::interactive_code::DiffTag,
);

/// `instRpcEncodableOption`: `toJson <$> v.mapM rpcEncode`; `Option.mapM rpcDecode (← fromJson?
/// j)`.
impl<T: RpcEncodable + Value> RpcEncodable for crate::Option<T> {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        match self.get() {
            None => Json::null(),
            Some(a) => a.rpc_encode::<R>(st),
        }
    }
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString> {
        match j.view() {
            JsonView::Null => Ok(crate::Option::none()),
            _ => Ok(crate::Option::some(T::rpc_decode::<R>(j, st)?)),
        }
    }
}

/// `instRpcEncodableArray`: `toJson <$> a.mapM rpcEncode`; `Array.mapM rpcDecode (← fromJson?
/// b)`.
impl<T: RpcEncodable + Value> RpcEncodable for LArray<T> {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        let mut out = Vec::with_capacity(self.len());
        for x in self.iter() {
            out.push(x.rpc_encode::<R>(st));
        }
        Json::arr(LArray::from_vec(out))
    }
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString> {
        let elems = <LArray<Json> as FromJson>::from_json::<R>(j)?;
        let mut out = Vec::with_capacity(elems.len());
        for e in elems.iter() {
            out.push(T::rpc_decode::<R>(e, st)?);
        }
        Ok(LArray::from_vec(out))
    }
}

/// The Rust type of a value an RPC reference carries.
pub trait RpcTypeName {
    const TYPE: RpcRefType;
}
impl RpcTypeName for crate::lean::message::MessageData {
    const TYPE: RpcRefType = RpcRefType::MessageData;
}
slean_version::if_else_ge_4_35!({
    impl RpcTypeName for crate::lean::elab::info_tree::util::InfoWithCtx {
        const TYPE: RpcRefType = RpcRefType::InfoWithCtx;
    }
} else {
    impl RpcTypeName for crate::lean::server::info_utils::InfoWithCtx {
        const TYPE: RpcRefType = RpcRefType::InfoWithCtx;
    }
});
impl RpcTypeName for crate::lean::elab::info_tree::types::ContextInfo {
    const TYPE: RpcRefType = RpcRefType::ContextInfo;
}
impl RpcTypeName for crate::lean::elab::info_tree::types::TermInfo {
    const TYPE: RpcRefType = RpcRefType::TermInfo;
}
impl RpcTypeName for crate::lean::widget::interactive_diagnostic::LazyTraceChildren {
    const TYPE: RpcRefType = RpcRefType::LazyTraceChildren;
}

/// `instRpcEncodableWithRpcRefOfTypeName`.
impl<T: RpcTypeName + Value> RpcEncodable for WithRpcRef<T> {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        R::with_rpc_ref_encode(R::type_name(T::TYPE), self.as_obj(), st)
    }
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString> {
        R::with_rpc_ref_decode(R::type_name(T::TYPE), j, st).map(WithRpcRef::<T>::from_obj)
    }
}

/// `StateM RpcObjectStore Json` (a widget's `props`), a closure over the store, as derived code
/// reads such a field (lean-derive's `cast`).
pub type StateMJson = lean_obj::Lean<kinds::StateMJson>;
/// `Lean.SubExpr.Pos` (a `Nat`), as derived code reads such a field (lean-derive's `cast`).
pub type SubExprPos = lean_obj::Lean<kinds::SubExprPos>;
pub mod kinds {
    /// The kind of [`super::StateMJson`].
    pub struct StateMJson;
    /// The kind of [`super::SubExprPos`].
    pub struct SubExprPos;
}
impl lean_obj::Kind for kinds::StateMJson {
    type View<'a> = &'a Obj;
    fn view(o: &Obj) -> &Obj {
        o
    }
    fn matches(_: &Obj) -> bool {
        true
    }
}
impl lean_obj::Kind for kinds::SubExprPos {
    type View<'a> = &'a Nat;
    fn view(o: &Obj) -> &Nat {
        <Nat as Value>::cast_ref(o)
    }
    fn matches(_: &Obj) -> bool {
        true
    }
}

/// `instRpcEncodableStateMRpcObjectStore` over `Json`'s instance: `fn >>= rpcEncode`; `return
/// return (← rpcDecode j)`.
impl RpcEncodable for StateMJson {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        R::run_state(self.as_obj(), st)
    }
    fn rpc_decode<R: RpcRt>(j: &Json, _st: &RpcObjectStore) -> Result<Self, LString> {
        Ok(Self::from_obj(R::pure_state(j.clone())))
    }
}

/// `instance : ToJson Pos := ⟨toJson ∘ Pos.toString⟩`, `instance : FromJson Pos := ⟨fun j =>
/// fromJson? j >>= Pos.fromString?⟩` (Lean/SubExpr.lean), through the default instance.
impl RpcEncodable for SubExprPos {
    fn rpc_encode<R: RpcRt>(&self, _st: &mut RpcObjectStore) -> Json {
        Json::str(R::pos_to_string(self.view()))
    }
    fn rpc_decode<R: RpcRt>(j: &Json, _st: &RpcObjectStore) -> Result<Self, LString> {
        let s = <LString as FromJson>::from_json::<R>(j)?;
        R::pos_from_string(&s).map(|n| Self::from_obj(n.into_obj()))
    }
}

/// `TaggedText.mapM f t` with `f` encoding each tag (`text` and `append` rebuilt, a `tag`'s value
/// before its text).
fn tagged_encode<R: RpcRt, T: RpcEncodable + Value>(
    t: &TaggedText<T>,
    st: &mut RpcObjectStore,
) -> TaggedText<Json> {
    match t.view() {
        TaggedTextView::Text { a0 } => TaggedText::<Json>::text(a0.clone()),
        TaggedTextView::Append { a0 } => {
            let mut out = Vec::with_capacity(a0.len());
            for x in a0.iter() {
                out.push(tagged_encode::<R, T>(x, st));
            }
            TaggedText::<Json>::append(LArray::from_vec(out))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let v = a0.rpc_encode::<R>(st);
            let a = tagged_encode::<R, T>(a1, st);
            TaggedText::<Json>::tag(v, a)
        }
        TaggedTextView::_Phantom(n, _) => match n {},
    }
}

/// `TaggedText.mapM rpcDecode t`.
fn tagged_decode<R: RpcRt, T: RpcEncodable + Value>(
    t: &TaggedText<Json>,
    st: &RpcObjectStore,
) -> Result<TaggedText<T>, LString> {
    Ok(match t.view() {
        TaggedTextView::Text { a0 } => TaggedText::<T>::text(a0.clone()),
        TaggedTextView::Append { a0 } => {
            let mut out = Vec::with_capacity(a0.len());
            for x in a0.iter() {
                out.push(tagged_decode::<R, T>(x, st)?);
            }
            TaggedText::<T>::append(LArray::from_vec(out))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let v = T::rpc_decode::<R>(a0, st)?;
            let a = tagged_decode::<R, T>(a1, st)?;
            TaggedText::<T>::tag(v, a)
        }
        TaggedTextView::_Phantom(n, _) => match n {},
    })
}

/// `instance [RpcEncodable α] : RpcEncodable (TaggedText α)` (Lean/Widget/TaggedText.lean):
/// `toJson <$> a.mapM rpcEncode`; `TaggedText.mapM rpcDecode (← fromJson? a)`.
impl<T: RpcEncodable + Value> RpcEncodable for TaggedText<T> {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        tagged_encode::<R, T>(self, st).to_json::<R>()
    }
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString> {
        let t = <TaggedText<Json> as FromJson>::from_json::<R>(j)?;
        tagged_decode::<R, T>(&t, st)
    }
}

/// `opt k v?` of a derived packet: the property when the encoded value is present.
pub fn packet_opt(k: &str, v: Option<Json>) -> Vec<(LString, Json)> {
    match v {
        Some(j) => vec![(LString::new(k), j)],
        None => Vec::new(),
    }
}

/// A derived packet's `Option Json` field read back (`getObjValAs? j (Option Json) k`): absent
/// or `null` is `none`.
pub fn packet_get_opt<R: RpcRt>(j: &Json, k: &str) -> Option<Json> {
    let v = R::get_obj_val_d(j, k);
    match v.view() {
        JsonView::Null => None,
        _ => Some(v),
    }
}

/// A boxed `Lean.Widget.DiffTag` (an enumeration's value inside an object: `Option DiffTag`), as
/// derived code reads such a value (lean-derive's `cast`), with the enumeration's derived JSON.
pub type DiffTagBoxed = lean_obj::Lean<boxed_kinds::DiffTagBoxed>;
pub mod boxed_kinds {
    /// The kind of [`super::DiffTagBoxed`].
    pub struct DiffTagBoxed;
}
impl lean_obj::Kind for boxed_kinds::DiffTagBoxed {
    type View<'a> = crate::lean::widget::interactive_code::DiffTag;
    fn view(o: &Obj) -> crate::lean::widget::interactive_code::DiffTag {
        crate::lean::widget::interactive_code::DiffTag::from_repr(
            o.unbox().expect("a boxed DiffTag") as u8,
        )
    }
    fn matches(o: &Obj) -> bool {
        o.unbox().is_some()
    }
}
impl RpcEncodable for DiffTagBoxed {
    fn rpc_encode<R: RpcRt>(&self, _st: &mut RpcObjectStore) -> Json {
        self.view().to_json::<R>()
    }
    fn rpc_decode<R: RpcRt>(j: &Json, _st: &RpcObjectStore) -> Result<Self, LString> {
        let t = <crate::lean::widget::interactive_code::DiffTag as FromJson>::from_json::<R>(j)?;
        Ok(Self::from_obj(Obj::boxed(t as usize)))
    }
}

/// `instance : RpcEncodable HighlightedSubexprInfo` (Lean/Server/FileWorker/WidgetRequests.lean):
/// a subexpression's info as `SubexprInfo`'s, a highlighted one as `"highlighted"`.
impl RpcEncodable for crate::lean::server::file_worker::widget_requests::HighlightedSubexprInfo {
    fn rpc_encode<R: RpcRt>(&self, st: &mut RpcObjectStore) -> Json {
        use crate::lean::server::file_worker::widget_requests::HighlightedSubexprInfoView as V;
        match self.view() {
            V::Subexpr { info } => info.rpc_encode::<R>(st),
            V::Highlighted => Json::str(LString::new("highlighted")),
            #[allow(unreachable_patterns)]
            _ => unreachable!(),
        }
    }
    fn rpc_decode<R: RpcRt>(j: &Json, st: &RpcObjectStore) -> Result<Self, LString> {
        use crate::lean::server::file_worker::widget_requests::{
            HighlightedSubexprInfo as H, HighlightedSubexprInfoApi as _,
        };
        if let JsonView::Str { s } = j.view() {
            if s.as_str() == "highlighted" {
                return Ok(H::highlighted());
            }
        }
        Ok(H::subexpr(
            <crate::lean::widget::interactive_code::SubexprInfo as RpcEncodable>::rpc_decode::<R>(
                j, st,
            )?,
        ))
    }
}
