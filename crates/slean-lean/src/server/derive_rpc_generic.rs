//! The generic `RpcEncodable` instances of `src/Lean/Widget/InteractiveDiagnostic.lean` (Copyright
//! Microsoft Corporation and the Lean FRO, Apache 2.0), which compiled code builds from the type
//! parameters' instances (dictionaries) and calls directly: `deriving instance RpcEncodable for
//! Lsp.DiagnosticWith` and `StrictOrLazy`'s `deriving RpcEncodable` (the handler of
//! src/Lean/Server/Rpc/Deriving.lean), with their packets' JSON, and the `_redArg` form of
//! `WidgetInstance`'s derived `dec`.
//!
//! A field of a parameter's type goes through its dictionary (`rpcEncode a : StateM RpcObjectStore
//! Json`, `rpcDecode j : ExceptT String (ReaderT RpcObjectStore Id) α`); every other field of
//! `DiagnosticWith` has the JSON default instance, so its packet field is the field's own JSON (an
//! `Option` field's `Option Json`, absent from the packet's object when `none`), decoded in field
//! order.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::derive::{FromJson, ToJson};
use lean_types::derive_rpc::packet_opt;
use lean_types::init::prelude::Except;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::lsp::basic_aux::Range;
use lean_types::lean::data::lsp::diagnostics::{
    DiagnosticCode, DiagnosticRelatedInformation, DiagnosticSeverity, DiagnosticTag,
    DiagnosticWith, DiagnosticWithApi as _, LeanDiagnosticTag,
};
use lean_types::lean::server::rpc::basic::{RpcEncodable, RpcObjectStore};
use lean_types::lean::widget::interactive_diagnostic::{
    StrictOrLazy, StrictOrLazyApi as _, StrictOrLazyView,
};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

type Rt = crate::server::derive_rpc_rt::Rt;
type R<T> = Result<T, LString>;

/// `ctor_0[Lean.Server.RpcEncodable.mk] rpcEncode rpcDecode`.
fn rpc_mk(enc: Obj, dec: Obj) -> Obj {
    Obj::new_ctor(0, [enc, dec], 0).finish()
}

/// The dictionary's `rpcEncode a st`: the JSON and the store after it.
fn dict_encode(inst: &Obj, a: Obj, st: Obj) -> (Json, Obj) {
    let enc = inst
        .ctor()
        .expect("an RpcEncodable instance")
        .field(0)
        .clone();
    let r = Closure::from_obj(enc).apply2(a, st);
    let c = r.ctor().expect("a StateM result pair");
    (Json::from_obj(c.field(0).clone()), c.field(1).clone())
}

/// The dictionary's `rpcDecode j st`.
fn dict_decode(inst: &Obj, j: Json, st: &Obj) -> R<Obj> {
    let dec = inst
        .ctor()
        .expect("an RpcEncodable instance")
        .field(1)
        .clone();
    let r = Closure::from_obj(dec).apply2(j.into_obj(), st.clone());
    let c = r.ctor().expect("an Except");
    let v = c.field(0).clone();
    if c.tag() == 0 {
        Err(LString::from_obj(v))
    } else {
        Ok(v)
    }
}

/// A `Result` as Lean's `Except String α`.
fn except(r: R<Obj>) -> Obj {
    crate::data::derive_rt::except(r).into_obj()
}

/// `(json, st)`, a `StateM` result.
fn pair(j: Json, st: Obj) -> Obj {
    Obj::new_ctor(0, [j.into_obj(), st], 0).finish()
}

/// A field's JSON default instance read back (`fromJson?` of `getObjValD j k`, `null` when the
/// key is absent).
fn field<T: FromJson>(j: &Json, k: &str) -> R<T> {
    <T as FromJson>::from_json::<Rt>(&<Rt as lean_types::derive::JsonRt>::get_obj_val_d(j, k))
}

lean_obj::import! {
    /// `instRpcEncodableDiagnosticWith.enc` (erased `α`, the instance; then the value, the store).
    pap fn diagnostic_with_enc_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Widget_instRpcEncodableDiagnosticWith_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_" / 4;
    /// `instRpcEncodableDiagnosticWith.dec`'s boxed entry (the store is borrowed).
    pap fn diagnostic_with_dec_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed" / 4;
    /// `instRpcEncodableStrictOrLazy.enc` (erased `α`, `β`, both instances; the value, the store).
    pap fn strict_or_lazy_enc_pap(alpha: Obj, beta: Obj, ia: Obj, ib: Obj) -> Closure = "l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_" / 6;
    /// `instRpcEncodableStrictOrLazy.dec`'s boxed entry.
    pap fn strict_or_lazy_dec_pap(alpha: Obj, beta: Obj, ia: Obj, ib: Obj) -> Closure = "l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed" / 6;
}

// ----- DiagnosticWith -----

/// `instRpcEncodableDiagnosticWith inst._redArg`: `⟨enc inst, dec inst⟩`, closures over the
/// instance functions.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableDiagnosticWith._redArg")]
pub fn inst_diagnostic_with_red_arg(inst: Obj) -> Obj {
    rpc_mk(
        diagnostic_with_enc_pap(Obj::boxed(0), inst.clone()).into_obj(),
        diagnostic_with_dec_pap(Obj::boxed(0), inst).into_obj(),
    )
}

/// `instRpcEncodableDiagnosticWith (α := α) inst`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableDiagnosticWith", erased = [0])]
pub fn inst_diagnostic_with(inst: RpcEncodable<Obj>) -> RpcEncodable<DiagnosticWith<Obj>> {
    RpcEncodable::from_obj(inst_diagnostic_with_red_arg(inst.into_obj()))
}

/// The derived `enc`'s `_redArg` form: the packet's JSON (the fields' JSON, the message through
/// the instance) and the store after the message.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableDiagnosticWith.enc._redArg._@.Lean.Widget.InteractiveDiagnostic.2989700264._hygCtx._hyg.2"
)]
pub fn diagnostic_with_enc_red_arg(inst: Obj, d: Obj, st: Obj) -> Obj {
    let d = DiagnosticWith::<Obj>::from_obj(d);
    let (message, st) = dict_encode(&inst, d.message().clone(), st);
    // `DiagnosticWith Json`'s derived JSON is the packet's: the same keys in the same order, each
    // field's JSON, `Option` fields omitted when `none`.
    let packet = DiagnosticWith::<Json>::mk(
        d.range().clone(),
        d.full_range_q().clone(),
        d.severity_q().clone(),
        d.is_silent_q().clone(),
        d.code_q().clone(),
        d.source_q().clone(),
        message,
        d.tags_q().clone(),
        d.lean_tags_q().clone(),
        d.related_information_q().clone(),
        d.data_q().clone(),
    );
    pair(<DiagnosticWith<Json> as ToJson>::to_json::<Rt>(&packet), st)
}

/// The derived `enc inst d st`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableDiagnosticWith.enc._@.Lean.Widget.InteractiveDiagnostic.2989700264._hygCtx._hyg.2", erased = [0])]
pub fn diagnostic_with_enc(
    inst: RpcEncodable<Obj>,
    d: DiagnosticWith<Obj>,
    st: RpcObjectStore,
) -> Obj {
    diagnostic_with_enc_red_arg(inst.into_obj(), d.into_obj(), st.into_obj())
}

/// The derived `dec`'s `_redArg` form: the packet's fields read back in order, the message
/// through the instance.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableDiagnosticWith.dec._redArg._@.Lean.Widget.InteractiveDiagnostic.2989700264._hygCtx._hyg.2",
    boxed
)]
pub fn diagnostic_with_dec_red_arg(inst: Obj, j: Obj, st: &Obj) -> Obj {
    let j = Json::from_obj(j);
    except((|| {
        let range: Range = field(&j, "range")?;
        let full_range: LOption<Range> = field(&j, "fullRange")?;
        let severity: LOption<Boxed<DiagnosticSeverity>> = field(&j, "severity")?;
        let is_silent: LOption<Boxed<bool>> = field(&j, "isSilent")?;
        let code: LOption<DiagnosticCode> = field(&j, "code")?;
        let source: LOption<LString> = field(&j, "source")?;
        let message = dict_decode(
            &inst,
            <Rt as lean_types::derive::JsonRt>::get_obj_val_d(&j, "message"),
            st,
        )?;
        let tags: LOption<LArray<Boxed<DiagnosticTag>>> = field(&j, "tags")?;
        let lean_tags: LOption<LArray<Boxed<LeanDiagnosticTag>>> = field(&j, "leanTags")?;
        let related: LOption<LArray<DiagnosticRelatedInformation>> =
            field(&j, "relatedInformation")?;
        let data: LOption<Json> = field(&j, "data")?;
        Ok(DiagnosticWith::<Obj>::mk(
            range, full_range, severity, is_silent, code, source, message, tags, lean_tags,
            related, data,
        )
        .into_obj())
    })())
}

/// The derived `dec inst j st`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableDiagnosticWith.dec._@.Lean.Widget.InteractiveDiagnostic.2989700264._hygCtx._hyg.2", erased = [0], boxed)]
pub fn diagnostic_with_dec(inst: RpcEncodable<Obj>, j: Json, st: &RpcObjectStore) -> Obj {
    diagnostic_with_dec_red_arg(inst.into_obj(), j.into_obj(), st.as_obj())
}

/// The packet's derived `toJson` (its fields: each `DiagnosticWith` field's JSON, `Option Json`
/// for an `Option` field): `range`, the options, `message`, the rest.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.58",
    boxed
)]
pub fn diagnostic_packet_to_json(p: &lean_types::lean::widget::interactive_diagnostic::_2) -> Json {
    let c = p.as_obj().ctor().expect("a DiagnosticWith packet");
    let json = |i: usize| Json::from_obj(c.field(i).clone());
    let opt = |i: usize| LOption::<Json>::from_obj(c.field(i).clone()).get().cloned();
    let mut pairs = vec![(LString::new("range"), json(0))];
    for (k, i) in [
        ("fullRange", 1),
        ("severity", 2),
        ("isSilent", 3),
        ("code", 4),
        ("source", 5),
    ] {
        pairs.extend(packet_opt(k, opt(i)));
    }
    pairs.push((LString::new("message"), json(6)));
    for (k, i) in [
        ("tags", 7),
        ("leanTags", 8),
        ("relatedInformation", 9),
        ("data", 10),
    ] {
        pairs.extend(packet_opt(k, opt(i)));
    }
    <Rt as lean_types::derive::JsonRt>::mk_obj(pairs)
}

// ----- StrictOrLazy -----

/// `instRpcEncodableStrictOrLazy ia ib._redArg`: `⟨enc ia ib, dec ia ib⟩`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableStrictOrLazy._redArg")]
pub fn inst_strict_or_lazy_red_arg(ia: Obj, ib: Obj) -> Obj {
    rpc_mk(
        strict_or_lazy_enc_pap(Obj::boxed(0), Obj::boxed(0), ia.clone(), ib.clone()).into_obj(),
        strict_or_lazy_dec_pap(Obj::boxed(0), Obj::boxed(0), ia, ib).into_obj(),
    )
}

/// `instRpcEncodableStrictOrLazy (α := α) (β := β) ia ib`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableStrictOrLazy", erased = [0, 1])]
pub fn inst_strict_or_lazy(
    ia: RpcEncodable<Obj>,
    ib: RpcEncodable<Obj>,
) -> RpcEncodable<StrictOrLazy<Obj, Obj>> {
    RpcEncodable::from_obj(inst_strict_or_lazy_red_arg(ia.into_obj(), ib.into_obj()))
}

/// The constructor's packet JSON: `{"strict": j}` or `{"lazy": j}`.
fn tagged(k: &str, j: Json) -> Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(LString::new(k), j)])
}

/// The derived `enc`'s `_redArg` form: the constructor's argument through its instance.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableStrictOrLazy.enc._redArg._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1"
)]
pub fn strict_or_lazy_enc_red_arg(ia: Obj, ib: Obj, x: Obj, st: Obj) -> Obj {
    let x = StrictOrLazy::<Obj, Obj>::from_obj(x);
    let (k, j, st) = match x.view() {
        StrictOrLazyView::Strict { a0 } => {
            let (j, st) = dict_encode(&ia, a0.clone(), st);
            ("strict", j, st)
        }
        StrictOrLazyView::Lazy { a0 } => {
            let (j, st) = dict_encode(&ib, a0.clone(), st);
            ("lazy", j, st)
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!(),
    };
    pair(tagged(k, j), st)
}

/// The derived `enc ia ib x st`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableStrictOrLazy.enc._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1", erased = [0, 1])]
pub fn strict_or_lazy_enc(
    ia: RpcEncodable<Obj>,
    ib: RpcEncodable<Obj>,
    x: StrictOrLazy<Obj, Obj>,
    st: RpcObjectStore,
) -> Obj {
    strict_or_lazy_enc_red_arg(ia.into_obj(), ib.into_obj(), x.into_obj(), st.into_obj())
}

/// The packet's derived `fromJson?`: the tag `lazy` or `strict` and its one field (Lean's
/// `getTag?`, `parseCtorFields`), else the derive's "no inductive tag found" (no single key) or
/// "no inductive constructor matched" (another key).
fn packet_from_json(j: &Json) -> R<(bool, Json)> {
    use lean_types::derive::JsonRt as _;
    let no_match = || LString::new("no inductive constructor matched");
    let tag = Rt::get_tag_q(j).ok_or_else(|| LString::new("no inductive tag found"))?;
    let strict = match tag.as_str() {
        "lazy" => false,
        "strict" => true,
        _ => return Err(no_match()),
    };
    let fields = Rt::parse_ctor_fields(j, tag.as_str(), 1, None)?;
    let v = fields
        .first()
        .cloned()
        .unwrap_or_else(|| Json::from_obj(Obj::boxed(0)));
    Ok((strict, v))
}

/// The derived `dec`'s `_redArg` form: the packet, then its argument through the constructor's
/// instance.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableStrictOrLazy.dec._redArg._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1",
    boxed
)]
pub fn strict_or_lazy_dec_red_arg(ia: Obj, ib: Obj, j: Obj, st: &Obj) -> Obj {
    let j = Json::from_obj(j);
    except((|| {
        let (strict, v) = packet_from_json(&j)?;
        Ok(if strict {
            StrictOrLazy::<Obj, Obj>::strict(dict_decode(&ia, v, st)?)
        } else {
            StrictOrLazy::<Obj, Obj>::lazy(dict_decode(&ib, v, st)?)
        }
        .into_obj())
    })())
}

/// The derived `dec ia ib j st`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableStrictOrLazy.dec._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1", erased = [0, 1], boxed)]
pub fn strict_or_lazy_dec(
    ia: RpcEncodable<Obj>,
    ib: RpcEncodable<Obj>,
    j: Json,
    st: &RpcObjectStore,
) -> Obj {
    strict_or_lazy_dec_red_arg(ia.into_obj(), ib.into_obj(), j.into_obj(), st.as_obj())
}

/// The packet's derived `toJson`: `{"strict": j}` or `{"lazy": j}`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.38",
    boxed
)]
pub fn strict_or_lazy_packet_to_json(
    p: &lean_types::lean::widget::interactive_diagnostic::_2157017296_hygCtx_hyg1,
) -> Json {
    let c = p.as_obj().ctor().expect("a StrictOrLazy packet");
    let k = if c.tag() == 0 { "strict" } else { "lazy" };
    tagged(k, Json::from_obj(c.field(0).clone()))
}

/// The packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.17"
)]
pub fn strict_or_lazy_packet_from_json(
    j: Json,
) -> Except<LString, lean_types::lean::widget::interactive_diagnostic::_2157017296_hygCtx_hyg1> {
    use lean_types::init::prelude::ExceptApi as _;
    match packet_from_json(&j) {
        Ok((strict, v)) => {
            let tag = if strict { 0 } else { 1 };
            Except::ok(Value::from_obj(
                Obj::new_ctor(tag, [v.into_obj()], 0).finish(),
            ))
        }
        Err(e) => Except::error(e),
    }
}

// ----- WidgetInstance -----

/// `instRpcEncodableWidgetInstance.dec._redArg j` (the derived `dec` without its store, which
/// a `WidgetInstance` never reads: no field is an RPC reference): the derived decoder with an
/// empty store.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableWidgetInstance.dec._redArg._@.Lean.Widget.Types.2243429567._hygCtx._hyg.1"
)]
pub fn widget_instance_dec_red_arg(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    let st = crate::server::server::file_worker::utils::empty_rpc_object_store();
    let r = <lean_types::lean::widget::types::WidgetInstance as lean_types::derive_rpc::RpcEncodable>::rpc_decode::<Rt>(&j, &st);
    except(r.map(Value::into_obj))
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_lean_widget_instrpcencodablemsgembed_dec_00_x40_lean_widget_interactivediagnostic_1765450820_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablemsgembed_enc_00_x40_lean_widget_interactivediagnostic_1765450820_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodablewidgetinstance_dec_00_x40_lean_widget_types_2243429567_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablewidgetinstance_enc_00_x40_lean_widget_types_2243429567_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instImpl._@.Lean.Widget.InteractiveDiagnostic.72002168._hygCtx._hyg.14", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_instimpl_00_x40_lean_widget_interactivediagnostic_72002168_hygctx_hyg_14 "Lean.Widget.instImpl._@.Lean.Widget.InteractiveDiagnostic.72002168._hygCtx._hyg.14" = {
        let v1818_x_1 = s("LazyTraceChildren");
        let v1818_x_2 = s("Widget");
        let v1818_x_3 = s("Lean");
        f_l_lean_name_mkstr3(v1818_x_3.clone(), v1818_x_2.clone(), v1818_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableMsgEmbed", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_instrpcencodablemsgembed "Lean.Widget.instRpcEncodableMsgEmbed" = {
        let v1848_x_1 = obj(p_l_lean_widget_instrpcencodablemsgembed_dec_00_x40_lean_widget_interactivediagnostic_1765450820_hygctx_hyg_1_boxed_0());
        let v1848_x_2 = obj(p_l_lean_widget_instrpcencodablemsgembed_enc_00_x40_lean_widget_interactivediagnostic_1765450820_hygctx_hyg_1_0());
        ctor(0, [v1848_x_2.clone(), v1848_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableWidgetInstance", module = "Lean.Widget.Types")] pub c_l_lean_widget_instrpcencodablewidgetinstance "Lean.Widget.instRpcEncodableWidgetInstance" = {
        let v1860_x_1 = obj(p_l_lean_widget_instrpcencodablewidgetinstance_dec_00_x40_lean_widget_types_2243429567_hygctx_hyg_1_boxed_0());
        let v1860_x_2 = obj(p_l_lean_widget_instrpcencodablewidgetinstance_enc_00_x40_lean_widget_types_2243429567_hygctx_hyg_1_0());
        ctor(0, [v1860_x_2.clone(), v1860_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instTypeNameLazyTraceChildren", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_insttypenamelazytracechildren "Lean.Widget.instTypeNameLazyTraceChildren" = {
        c_l_lean_widget_instimpl_00_x40_lean_widget_interactivediagnostic_72002168_hygctx_hyg_14()
    } }
}
