//! Lean/Data/Lsp (explicit code): the `WorkspaceEdit` builders (Basic), the client capability
//! queries (Capabilities), `DiagnosticWith.fullRange` (Diagnostics), reference identifiers and
//! declaration ranges (Internal), and the diagnostics normalization and merging of the test
//! client (Ipc). The hand-written JSON instances' functions of
//! Diagnostics, TextSync, InitShutdown, CodeActions, Extra, Window, Workspace and BasicAux are here
//! too; derived instances are lean-derive's.

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::lean::data::declaration_range::{
    DeclarationRange, DeclarationRangeApi, DeclarationRanges, DeclarationRangesApi,
};
use lean_types::lean::data::lsp::basic::{
    DocumentChange, DocumentChangeApi, TextDocumentEdit, TextDocumentEditApi, TextEdit,
    VersionedTextDocumentIdentifier, WorkspaceEdit, WorkspaceEditApi,
};
use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
use lean_types::lean::data::lsp::capabilities::{
    ClientCapabilities, ClientCapabilitiesApi, LeanClientCapabilitiesApi,
};
use lean_types::lean::data::lsp::diagnostics::{
    DiagnosticWith, DiagnosticWithApi, PublishDiagnosticsParams, PublishDiagnosticsParamsApi,
};
use lean_types::lean::data::lsp::internal::{
    DeclInfo, DeclInfoApi, Location as RefLocation, LocationApi as RefLocationApi, RefIdent,
    RefIdentApi, RefIdentView,
};

use lean_types::lean::server::rpc::basic::RpcWireFormat;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};

type LOption<T> = lean_types::Option<T>;

// ----- Basic -----

/// `WorkspaceEdit.ofTextDocumentEdit e`.
#[lean_obj::lean_export("Lean.Lsp.WorkspaceEdit.ofTextDocumentEdit")]
pub fn workspace_edit_of_text_document_edit(e: TextDocumentEdit) -> WorkspaceEdit {
    WorkspaceEdit::mk(
        LOption::none(),
        LOption::some(LArray::from_vec(vec![DocumentChange::edit(e)])),
        LOption::none(),
    )
}
/// `WorkspaceEdit.ofTextEdit doc te`.
#[lean_obj::lean_export("Lean.Lsp.WorkspaceEdit.ofTextEdit")]
pub fn workspace_edit_of_text_edit(
    doc: VersionedTextDocumentIdentifier,
    te: TextEdit,
) -> WorkspaceEdit {
    workspace_edit_of_text_document_edit(TextDocumentEdit::mk(doc, LArray::from_vec(vec![te])))
}

// ----- Capabilities -----

fn lean_flag(
    c: &ClientCapabilities,
    f: impl Fn(
        &lean_types::lean::data::lsp::capabilities::LeanClientCapabilities,
    ) -> &LOption<Boxed<bool>>,
) -> bool {
    c.lean_q()
        .get()
        .and_then(|l| f(l).get().map(|b| b.get()))
        .unwrap_or(false)
}
/// `ClientCapabilities.incrementalDiagnosticSupport c`.
#[lean_obj::lean_export("Lean.Lsp.ClientCapabilities.incrementalDiagnosticSupport", boxed)]
pub fn incremental_diagnostic_support(c: &ClientCapabilities) -> bool {
    lean_flag(c, |l| l.incremental_diagnostic_support_q())
}
/// `ClientCapabilities.silentDiagnosticSupport c`.
#[lean_obj::lean_export("Lean.Lsp.ClientCapabilities.silentDiagnosticSupport", boxed)]
pub fn silent_diagnostic_support(c: &ClientCapabilities) -> bool {
    lean_flag(c, |l| l.silent_diagnostic_support_q())
}
/// `ClientCapabilities.rpcWireFormat c`: `.v0` unless the client says otherwise.
#[lean_obj::lean_export("Lean.Lsp.ClientCapabilities.rpcWireFormat", boxed, ret_repr = u8)]
pub fn rpc_wire_format(c: &ClientCapabilities) -> RpcWireFormat {
    c.lean_q()
        .get()
        .and_then(|l| l.rpc_wire_format_q().get().map(|v| v.get()))
        .unwrap_or(RpcWireFormat::V0)
}

// ----- Diagnostics -----

fn full_range<T: Value>(d: &DiagnosticWith<T>) -> Range {
    d.full_range_q()
        .get()
        .cloned()
        .unwrap_or_else(|| d.range().clone())
}
/// `DiagnosticWith.fullRange d`.
#[lean_obj::lean_export("Lean.Lsp.DiagnosticWith.fullRange", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn diagnostic_full_range(d: &DiagnosticWith<lean_obj::Obj>) -> Range {
    full_range(d)
}

// ----- Internal -----

fn line0(p: &lean_types::lean::data::position::Position) -> Nat {
    use lean_types::lean::data::position::PositionApi as _;
    p.line().sub(&Nat::small(1))
}
/// `DeclInfo.ofDeclarationRanges r`: 0-based lines, UTF-16 characters.
#[lean_obj::lean_export("Lean.Lsp.DeclInfo.ofDeclarationRanges", boxed)]
pub fn decl_info_of_declaration_ranges(r: &DeclarationRanges) -> DeclInfo {
    let (a, b): (&DeclarationRange, &DeclarationRange) = (r.range(), r.selection_range());
    DeclInfo::mk(
        line0(a.pos()),
        a.char_utf16().clone(),
        line0(a.end_pos()),
        a.end_char_utf16().clone(),
        line0(b.pos()),
        b.char_utf16().clone(),
        line0(b.end_pos()),
        b.end_char_utf16().clone(),
    )
}
fn range(l1: &Nat, c1: &Nat, l2: &Nat, c2: &Nat) -> Range {
    Range::mk(
        Position::mk(l1.clone(), c1.clone()),
        Position::mk(l2.clone(), c2.clone()),
    )
}
/// `DeclInfo.range i`.
#[lean_obj::lean_export("Lean.Lsp.DeclInfo.range", boxed)]
pub fn decl_info_range(i: &DeclInfo) -> Range {
    range(
        i.range_start_pos_line(),
        i.range_start_pos_character(),
        i.range_end_pos_line(),
        i.range_end_pos_character(),
    )
}
/// `DeclInfo.selectionRange i`.
#[lean_obj::lean_export("Lean.Lsp.DeclInfo.selectionRange", boxed)]
pub fn decl_info_selection_range(i: &DeclInfo) -> Range {
    range(
        i.selection_range_start_pos_line(),
        i.selection_range_start_pos_character(),
        i.selection_range_end_pos_line(),
        i.selection_range_end_pos_character(),
    )
}
/// `RefInfo.Location.mk range parentDecl?`: the parent as `""` when absent.
#[lean_obj::lean_export("Lean.Lsp.RefInfo.Location.mk", boxed)]
pub fn ref_location_mk(r: &Range, parent_decl: &LOption<LString>) -> RefLocation {
    RefLocation::mk(
        r.start().line().clone(),
        r.start().character().clone(),
        r.end().line().clone(),
        r.end().character().clone(),
        parent_decl
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new("")),
    )
}
/// `RefInfo.Location.range l`.
#[lean_obj::lean_export("Lean.Lsp.RefInfo.Location.range", boxed)]
pub fn ref_location_range(l: &RefLocation) -> Range {
    range(
        l.start_pos_line(),
        l.start_pos_character(),
        l.end_pos_line(),
        l.end_pos_character(),
    )
}
/// `RefInfo.Location.parentDecl? l`.
#[lean_obj::lean_export("Lean.Lsp.RefInfo.Location.parentDecl?", boxed)]
pub fn ref_location_parent_decl_q(l: &RefLocation) -> LOption<LString> {
    if l.parent_decl().as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(l.parent_decl().clone())
    }
}

// ----- Ipc -----

fn cmp_pos(a: &Position, b: &Position) -> std::cmp::Ordering {
    a.line()
        .cmp(b.line())
        .then_with(|| a.character().cmp(b.character()))
}
/// The derived `Ord Range`: start, then end.
fn cmp_range(a: &Range, b: &Range) -> std::cmp::Ordering {
    cmp_pos(a.start(), b.start()).then_with(|| cmp_pos(a.end(), b.end()))
}
/// `Ipc.normalizePublishDiagnosticsParams p`: diagnostics stably sorted by full range, then message.
#[lean_obj::lean_export("Lean.Lsp.Ipc.normalizePublishDiagnosticsParams")]
pub fn normalize_publish_diagnostics_params(
    p: PublishDiagnosticsParams,
) -> PublishDiagnosticsParams {
    let mut ds: Vec<DiagnosticWith<LString>> = p.diagnostics().iter().cloned().collect();
    ds.sort_by(|a, b| {
        cmp_range(&full_range(a), &full_range(b))
            .then_with(|| a.message().as_str().cmp(b.message().as_str()))
    });
    p.with_diagnostics(LArray::from_vec(ds))
}
/// `Ipc.mergePublishDiagnosticsParams prev? next`.
#[lean_obj::lean_export("Lean.Lsp.Ipc.mergePublishDiagnosticsParams")]
pub fn merge_publish_diagnostics_params(
    prev: LOption<PublishDiagnosticsParams>,
    next: PublishDiagnosticsParams,
) -> PublishDiagnosticsParams {
    let incremental = next.is_incremental_q().get().is_some_and(|b| b.get());
    let not_incremental = LOption::some(Boxed::new(false));
    match prev.get() {
        Some(prev) if incremental => {
            let ds: Vec<DiagnosticWith<LString>> = prev
                .diagnostics()
                .iter()
                .chain(next.diagnostics().iter())
                .cloned()
                .collect();
            next.with_diagnostics(LArray::from_vec(ds))
                .with_is_incremental_q(not_incremental)
        }
        _ => next.with_is_incremental_q(not_incremental),
    }
}

// ----- Communication -----

/// `parseHeaderField s`: `name: value\r\n` split at the first `": "`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Communication.0.Lean.IO.FS.Stream.parseHeaderField"
)]
pub fn parse_header_field(s: LString) -> LOption<lean_types::Prod<LString, LString>> {
    use lean_types::ProdApi;
    let s = s.as_str();
    let Some(body) = s.strip_suffix("\r\n") else {
        return LOption::none();
    };
    match body.split_once(": ") {
        Some((name, value)) => LOption::some(lean_types::Prod::new(
            LString::new(name),
            LString::new(value),
        )),
        None => LOption::none(),
    }
}
/// `isLean3Request s`: a JSON object with `command` and `seq_num` fields.
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Communication.0.Lean.IO.FS.Stream.isLean3Request",
    boxed
)]
pub fn is_lean3_request(s: LString) -> bool {
    use lean_types::init::prelude::ExceptView;
    let j = crate::data::data::json_parse::parse(s);
    let ExceptView::Ok { a0: j } = j.view() else {
        return false;
    };
    let ok = |k: &str| {
        matches!(
            crate::data::data::json::get_obj_val_q(j.clone(), &LString::new(k)).view(),
            ExceptView::Ok { .. }
        )
    };
    ok("command") && ok("seq_num")
}

// ## Hand-written JSON instances (their functions: the compiler's lambdas take raw objects)

mod hand_json {
    use lean_obj::{Int, LString, Nat, Obj};
    use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
    use lean_types::lean::data::json::basic::{
        Json, JsonApi as _, JsonNumber, JsonNumberApi as _, JsonView,
    };

    pub(super) fn ok_idx(k: usize) -> Obj {
        Except::<LString, Obj>::ok(Obj::boxed(k)).into_obj()
    }
    pub(super) fn ok(v: Obj) -> Obj {
        Except::<LString, Obj>::ok(v).into_obj()
    }
    pub(super) fn err(s: String) -> Obj {
        Except::<LString, Obj>::error(LString::new(&s)).into_obj()
    }
    pub(super) fn json_nat(n: u64) -> Obj {
        Json::num(JsonNumber::mk(Int::from_i64(n as i64), Nat::small(0))).into_obj()
    }
    pub(super) fn json_str(s: &str) -> Obj {
        Json::str(LString::new(s)).into_obj()
    }
    /// `j.getNat?` (`Json.num ⟨n, 0⟩`, `n ≥ 0`), as a machine word when small.
    pub(super) fn get_nat(j: &Json) -> Option<u64> {
        match crate::data::data::json::get_nat_q(j.clone()).view() {
            ExceptView::Ok { a0 } => a0.to_u64(),
            _ => None,
        }
    }
    /// `j.getNat?`'s result itself.
    pub(super) fn get_nat_full(j: &Json) -> Result<Nat, LString> {
        match crate::data::data::json::get_nat_q(j.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    /// `toString j` (`Json.pretty` at width 80).
    pub(super) fn show(j: &Json) -> String {
        crate::data::data::json::pretty(j.clone(), &Nat::small(80))
            .as_str()
            .to_string()
    }
    /// The constructor whose number `j.getNat?` is (`values[i]` for constructor `i`).
    pub(super) fn of_nat(j: &Json, values: &[u64]) -> Option<usize> {
        let n = get_nat(j)?;
        values.iter().position(|&v| v == n)
    }
    /// The natural number a JSON literal pattern `| (k : Nat) =>` matches: `Json.num ⟨k, 0⟩`, `k ≥ 0`.
    pub(super) fn json_nat_lit(j: &Json) -> Option<u64> {
        match j.view() {
            JsonView::Num { n } if n.exponent().is_zero() => {
                n.mantissa().to_i64().filter(|&m| m >= 0).map(|m| m as u64)
            }
            _ => None,
        }
    }
}
use hand_json::*;

/// `Lean.Lsp.instFromJsonDiagnosticSeverity._lam_0`: `1` to `4`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDiagnosticSeverity._lam_0")]
pub fn from_json_diagnostic_severity(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match of_nat(&j, &[1, 2, 3, 4]) {
        Some(k) => ok_idx(k),
        None => err(format!("unknown DiagnosticSeverity '{}'", show(&j))),
    }
}
/// `Lean.Lsp.instToJsonDiagnosticSeverity._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDiagnosticSeverity._lam_0", boxed)]
pub fn to_json_diagnostic_severity(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonDiagnosticTag._lam_0`: `1`, `2`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDiagnosticTag._lam_0")]
pub fn from_json_diagnostic_tag(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match of_nat(&j, &[1, 2]) {
        Some(k) => ok_idx(k),
        None => err("unknown DiagnosticTag".to_string()),
    }
}
/// `Lean.Lsp.instToJsonDiagnosticTag._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDiagnosticTag._lam_0", boxed)]
pub fn to_json_diagnostic_tag(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonLeanDiagnosticTag._lam_0`: `1`, `2`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonLeanDiagnosticTag._lam_0")]
pub fn from_json_lean_diagnostic_tag(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match of_nat(&j, &[1, 2]) {
        Some(k) => ok_idx(k),
        None => err("unknown LeanDiagnosticTag".to_string()),
    }
}
/// `Lean.Lsp.instToJsonLeanDiagnosticTag._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonLeanDiagnosticTag._lam_0", boxed)]
pub fn to_json_lean_diagnostic_tag(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonDiagnosticCode._lam_0`: an integer or a string.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDiagnosticCode._lam_0")]
pub fn from_json_diagnostic_code(j: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonNumberApi as _, JsonView};
    use lean_types::lean::data::lsp::diagnostics::{DiagnosticCode, DiagnosticCodeApi as _};
    let j = Json::from_obj(j);
    match j.view() {
        // `num (i : Int)`: an integer literal, exponent 0.
        JsonView::Num { n } if n.exponent().is_zero() => {
            ok(DiagnosticCode::int(n.mantissa().clone()).into_obj())
        }
        JsonView::Str { s } => ok(DiagnosticCode::string(s.clone()).into_obj()),
        _ => err(format!(
            "expected string or integer diagnostic code, got '{}'",
            show(&j)
        )),
    }
}
/// `Lean.Lsp.instToJsonDiagnosticCode._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDiagnosticCode._lam_0")]
pub fn to_json_diagnostic_code(c: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _, JsonNumber, JsonNumberApi as _};
    use lean_types::lean::data::lsp::diagnostics::{DiagnosticCode, DiagnosticCodeView};
    match DiagnosticCode::from_obj(c).view() {
        DiagnosticCodeView::Int { i } => {
            Json::num(JsonNumber::mk(i.clone(), Nat::small(0))).into_obj()
        }
        DiagnosticCodeView::String { s } => Json::str(s.clone()).into_obj(),
        _ => unreachable!(),
    }
}
/// `Lean.Lsp.instFromJsonTextDocumentSyncKind._lam_0`: `0` to `2`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonTextDocumentSyncKind._lam_0")]
pub fn from_json_text_document_sync_kind(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match of_nat(&j, &[0, 1, 2]) {
        Some(k) => ok_idx(k),
        None => err("unknown TextDocumentSyncKind".to_string()),
    }
}
/// `Lean.Lsp.instToJsonTextDocumentSyncKind._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonTextDocumentSyncKind._lam_0", boxed)]
pub fn to_json_text_document_sync_kind(a: u8) -> lean_obj::Obj {
    json_nat(a as u64)
}
/// `Lean.Lsp.TextDocumentContentChangeEvent.hasToJson._lam_0`: `{range, text}` or `{text}`.
#[lean_obj::lean_export("Lean.Lsp.TextDocumentContentChangeEvent.hasToJson._lam_0")]
pub fn to_json_text_document_content_change_event(e: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::lean::data::lsp::text_sync::{
        TextDocumentContentChangeEvent, TextDocumentContentChangeEventView,
    };
    let kv = |k: &str, v: Json| lean_types::Prod::<LString, Json>::new(LString::new(k), v);
    let fields = match TextDocumentContentChangeEvent::from_obj(e).view() {
        TextDocumentContentChangeEventView::RangeChange { range, text } => {
            let inst = crate::lean_globals::lean::data::lsp::basic_aux::INST_TO_JSON_RANGE
                .get()
                .clone();
            let r = Json::from_obj(
                lean_obj::closure::Closure::from_obj(inst.into_obj())
                    .into_apply1(range.clone().into_obj()),
            );
            vec![kv("range", r), kv("text", Json::str(text.clone()))]
        }
        TextDocumentContentChangeEventView::FullChange { text } => {
            vec![kv("text", Json::str(text.clone()))]
        }
        _ => unreachable!(),
    };
    crate::data::data::json::mk_obj(&lean_types::List::from_vec(fields)).into_obj()
}
/// `Lean.Lsp.instFromJsonTrace._lam_0`: `"off"`, `"messages"`, `"verbose"`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonTrace._lam_0")]
pub fn from_json_trace(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match crate::data::data::json::get_str_q(j).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => match a0.as_str() {
            "off" => ok_idx(0),
            "messages" => ok_idx(1),
            "verbose" => ok_idx(2),
            _ => err("unknown trace".to_string()),
        },
        _ => err("unknown trace".to_string()),
    }
}
/// `Lean.Lsp.Trace.hasToJson._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.Trace.hasToJson._lam_0", boxed)]
pub fn to_json_trace(a: u8) -> lean_obj::Obj {
    json_str(["off", "messages", "verbose"][a as usize])
}
/// `Lean.Lsp.instFromJsonInitializedParams._lam_0`: `InitializedParams.mk` whatever the JSON.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonInitializedParams._lam_0", boxed)]
pub fn from_json_initialized_params(_j: &lean_obj::Obj) -> lean_obj::Obj {
    ok_idx(0)
}
/// `Lean.Lsp.instToJsonInitializedParams._lam_0`: `null`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonInitializedParams._lam_0")]
pub fn to_json_initialized_params(_p: lean_obj::Obj) -> lean_obj::Obj {
    lean_types::lean::data::json::basic::Json::null().into_obj()
}
/// `Lean.Lsp.instFromJsonCodeActionTriggerKind._lam_0`: `1`, `2`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonCodeActionTriggerKind._lam_0")]
pub fn from_json_code_action_trigger_kind(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match get_nat_full(&j) {
        Err(e) => lean_types::init::prelude::Except::<LString, lean_obj::Obj>::error(e).into_obj(),
        Ok(n) => match n.to_u64() {
            Some(1) => ok_idx(0),
            Some(2) => ok_idx(1),
            _ => err(format!("Unexpected CodeActionTriggerKind {}", n)),
        },
    }
}
/// `Lean.Lsp.instToJsonCodeActionTriggerKind._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonCodeActionTriggerKind._lam_0", boxed)]
pub fn to_json_code_action_trigger_kind(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonLeanFileProgressKind._lam_0`: `1`, `2`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonLeanFileProgressKind._lam_0")]
pub fn from_json_lean_file_progress_kind(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match of_nat(&j, &[1, 2]) {
        Some(k) => ok_idx(k),
        None => err(format!("unknown LeanFileProgressKind '{}'", show(&j))),
    }
}
/// `Lean.Lsp.instToJsonLeanFileProgressKind._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonLeanFileProgressKind._lam_0", boxed)]
pub fn to_json_lean_file_progress_kind(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonWaitForDiagnostics._lam_0`: `WaitForDiagnostics.mk` whatever the JSON.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonWaitForDiagnostics._lam_0", boxed)]
pub fn from_json_wait_for_diagnostics(_j: &lean_obj::Obj) -> lean_obj::Obj {
    ok_idx(0)
}
/// `Lean.Lsp.instToJsonWaitForDiagnostics._lam_0`: `{}`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonWaitForDiagnostics._lam_0")]
pub fn to_json_wait_for_diagnostics(_w: lean_obj::Obj) -> lean_obj::Obj {
    crate::data::data::json::mk_obj(&lean_types::List::nil()).into_obj()
}
/// `Lean.Lsp.instFromJsonMessageType._lam_0`: `1` to `4`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonMessageType._lam_0", boxed)]
pub fn from_json_message_type(j: &lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j.clone());
    match json_nat_lit(&j) {
        Some(k @ 1..=4) => ok_idx((k - 1) as usize),
        _ => err("Unknown MessageType ID".to_string()),
    }
}
/// `Lean.Lsp.instToJsonMessageType._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonMessageType._lam_0", boxed)]
pub fn to_json_message_type(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instFromJsonFileChangeType._lam_0`: `1` to `3`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonFileChangeType._lam_0")]
pub fn from_json_file_change_type(j: lean_obj::Obj) -> lean_obj::Obj {
    let j = lean_types::lean::data::json::basic::Json::from_obj(j);
    match get_nat_full(&j) {
        Err(e) => lean_types::init::prelude::Except::<LString, lean_obj::Obj>::error(e).into_obj(),
        Ok(n) => match n.to_u64() {
            Some(k @ 1..=3) => ok_idx((k - 1) as usize),
            _ => err(format!("expected 1, 2, or 3, got {}", show(&j))),
        },
    }
}
/// `Lean.Lsp.instToJsonFileChangeType._lam_0`: `toJson 1` to `toJson 3`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonFileChangeType._lam_0", boxed)]
pub fn to_json_file_change_type(a: u8) -> lean_obj::Obj {
    json_nat(a as u64 + 1)
}
/// `Lean.Lsp.instToStringPosition._lam_0`: `(line, character)`.
#[lean_obj::lean_export("Lean.Lsp.instToStringPosition._lam_0")]
pub fn to_string_position(p: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi as _};
    let p = Position::from_obj(p);
    LString::new(&format!("({}, {})", p.line(), p.character())).into_obj()
}

/// `Lean.Lsp.instToJsonImportInfo._lam_0`: `[module, isPrivate, isAll, isMeta]`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonImportInfo._lam_0", boxed)]
pub fn to_json_import_info(info: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::lean::data::lsp::internal::{ImportInfo, ImportInfoApi as _};
    let i = ImportInfo::cast_ref(info);
    Json::arr(LArray::from_vec(vec![
        Json::str(i.module().clone()),
        Json::bool(i.is_private()),
        Json::bool(i.is_all()),
        Json::bool(i.is_meta()),
    ]))
    .into_obj()
}

/// `Lean.Lsp.instFromJsonImportInfo._lam_0`: the inverse, of an array of four.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonImportInfo._lam_0", boxed)]
pub fn from_json_import_info(j: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::json::basic::{Json, JsonView};
    use lean_types::lean::data::lsp::internal::{ImportInfo, ImportInfoApi as _};
    let JsonView::Arr { elems } = Json::cast_ref(j).view() else {
        return err("Expected array, got other JSON type".to_string());
    };
    if elems.len() != 4 {
        return err("Expected array, got other JSON type".to_string());
    }
    let module = match crate::data::data::json::get_str_q(elems.get(0).unwrap().clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => {
            return lean_types::init::prelude::Except::<LString, lean_obj::Obj>::error(a0.clone())
                .into_obj();
        }
        _ => unreachable!(),
    };
    let mut flags = [false; 3];
    for (k, f) in flags.iter_mut().enumerate() {
        match crate::data::data::json::get_bool_q(elems.get(k + 1).unwrap()).view() {
            ExceptView::Ok { a0 } => *f = a0.get(),
            ExceptView::Error { a0 } => {
                return lean_types::init::prelude::Except::<LString, lean_obj::Obj>::error(
                    a0.clone(),
                )
                .into_obj();
            }
            _ => unreachable!(),
        }
    }
    ok(ImportInfo::mk(module, flags[0], flags[1], flags[2]).into_obj())
}

/// `Lean.Lsp.instToJsonDeclInfo._lam_0`: the eight positions, in order.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDeclInfo._lam_0")]
pub fn to_json_decl_info(i: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _, JsonNumber, JsonNumberApi as _};
    use lean_types::lean::data::lsp::internal::{DeclInfo, DeclInfoApi as _};
    let i = DeclInfo::from_obj(i);
    let ns = [
        i.range_start_pos_line(),
        i.range_start_pos_character(),
        i.range_end_pos_line(),
        i.range_end_pos_character(),
        i.selection_range_start_pos_line(),
        i.selection_range_start_pos_character(),
        i.selection_range_end_pos_line(),
        i.selection_range_end_pos_character(),
    ];
    Json::arr(LArray::from_vec(
        ns.iter()
            .map(|n| Json::num(JsonNumber::mk(lean_obj::Int::of_nat(n), Nat::small(0))))
            .collect(),
    ))
    .into_obj()
}

/// `Lean.Lsp.instFromJsonDeclInfo._lam_0` (its first argument is `Inhabited Json`'s default, for
/// `xs[i]!`): the inverse, of a list of eight.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDeclInfo._lam_0", boxed)]
pub fn from_json_decl_info(_inhabited: &lean_obj::Obj, j: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonView};
    use lean_types::lean::data::lsp::internal::{DeclInfo, DeclInfoApi as _};
    let j = Json::from_obj(j);
    let JsonView::Arr { elems } = j.view() else {
        return err("Expected list".to_string());
    };
    if elems.len() != 8 {
        return err(format!(
            "Expected list of length 8, not length {}",
            elems.len()
        ));
    }
    let mut ns = Vec::with_capacity(8);
    for e in elems.iter() {
        match get_nat_full(e) {
            Ok(n) => ns.push(n),
            Err(e) => {
                return lean_types::init::prelude::Except::<LString, lean_obj::Obj>::error(e)
                    .into_obj();
            }
        }
    }
    let mut it = ns.into_iter();
    let mut n = || it.next().unwrap();
    ok(DeclInfo::mk(n(), n(), n(), n(), n(), n(), n(), n()).into_obj())
}

/// `Lean.Lsp.RefIdent.toJson id`: the compact `[kind, moduleName, name]` (`.arr #[(0 : Nat), m, n]`
/// for a constant, `1` for a free variable).
#[lean_obj::lean_export("Lean.Lsp.RefIdent.toJson", boxed)]
pub fn ref_ident_to_json(id: &RefIdent) -> lean_types::lean::data::json::basic::Json {
    {
        use lean_types::lean::data::json::basic::{Json, JsonApi as _};
        let (kind, m, n) = match id.view() {
            RefIdentView::Const {
                module_name,
                ident_name,
            } => (0, module_name, ident_name),
            RefIdentView::Fvar { module_name, id } => (1, module_name, id),
            _ => unreachable!("RefIdent has two constructors"),
        };
        Json::arr(lean_obj::LArray::from_vec(vec![
            Json::num(crate::data::data::json::from_nat(Nat::small(kind))),
            Json::str(m.clone()),
            Json::str(n.clone()),
        ]))
    }
}

/// `Lean.Lsp.RefIdent.fromJson? s`: `[kind, moduleName, name]` decoded, the two strings first,
/// then the kind (0 or 1), each failure with Lean's message (`Json` printed by `toString`, i.e.
/// `Json.pretty` at width 80).
#[lean_obj::lean_export("Lean.Lsp.RefIdent.fromJson?")]
pub fn ref_ident_from_json_q(
    s: lean_types::lean::data::json::basic::Json,
) -> lean_types::init::prelude::Except<LString, RefIdent> {
    use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};

    {
        use lean_types::lean::data::json::basic::JsonView;
        let shown = |j: &lean_types::lean::data::json::basic::Json| {
            crate::data::data::json::pretty(j.clone(), &Nat::small(80))
        };
        let elems = match s.view() {
            JsonView::Arr { elems } if elems.len() == 3 => elems.clone(),
            _ => {
                return Except::error(LString::new(&format!(
                    "expected a 3-element array, got '{}'",
                    shown(&s).as_str()
                )));
            }
        };
        let [kind, m, n] = [0, 1, 2].map(|i| elems.get(i).cloned().unwrap());
        let m = match crate::data::data::json::get_str_q(m).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
            _ => unreachable!(),
        };
        let n = match crate::data::data::json::get_str_q(n).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
            _ => unreachable!(),
        };
        let k = match crate::data::data::json::get_nat_q(kind.clone()).view() {
            ExceptView::Ok { a0 } => a0.to_small(),
            ExceptView::Error { a0 } => return Except::error(a0.clone()),
            _ => unreachable!(),
        };
        match k {
            Some(0) => Except::ok(RefIdent::r#const(m, n)),
            Some(1) => Except::ok(RefIdent::fvar(m, n)),
            _ => Except::error(LString::new(&format!(
                "expected 0 or 1, got '{}'",
                shown(&kind).as_str()
            ))),
        }
    }
}

/// `Lean.Lsp.instFromJsonMarkupKind._lam_0`: `"plaintext"`, `"markdown"`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonMarkupKind._lam_0", boxed)]
pub fn from_json_markup_kind(j: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonView};
    match Json::cast_ref(j).view() {
        JsonView::Str { s } if s.as_str() == "plaintext" => ok_idx(0),
        JsonView::Str { s } if s.as_str() == "markdown" => ok_idx(1),
        _ => err("unknown MarkupKind".to_string()),
    }
}

/// `Lean.Lsp.instToJsonMarkupKind._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonMarkupKind._lam_0", boxed)]
pub fn to_json_markup_kind(a: u8) -> lean_obj::Obj {
    json_str(["plaintext", "markdown"][a as usize])
}

/// `Lean.Lsp.instToStringTextDocumentPositionParams._lam_0`: `uri:line:character`.
#[lean_obj::lean_export("Lean.Lsp.instToStringTextDocumentPositionParams._lam_0")]
pub fn to_string_text_document_position_params(p: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::lsp::basic::{
        TextDocumentIdentifierApi as _, TextDocumentPositionParams,
        TextDocumentPositionParamsApi as _,
    };
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    let p = TextDocumentPositionParams::from_obj(p);
    LString::new(&format!(
        "{}:{}:{}",
        p.text_document().uri().as_str(),
        p.position().line(),
        p.position().character()
    ))
    .into_obj()
}

/// `Lean.Lsp.instCoeTextEditTextEditBatch._lam_0`: `#[te]`.
#[lean_obj::lean_export("Lean.Lsp.instCoeTextEditTextEditBatch._lam_0")]
pub fn coe_text_edit_text_edit_batch(te: lean_obj::Obj) -> lean_obj::Obj {
    LArray::<lean_obj::Obj>::from_vec(vec![te]).into_obj()
}

/// `Lean.Lsp.instFromJsonInitializeParams._lam_0 int clientInfo string initOptions capabilities
/// workspaceFolders trace j` (the field decoders it is closed over): every field but
/// `capabilities` liberal (missing, `null` or ill-typed is `none`, `trace` defaults to `off`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Lsp.instFromJsonInitializeParams._lam_0")]
pub fn from_json_initialize_params(
    i_int: lean_obj::Obj,
    i_client_info: lean_obj::Obj,
    i_string: lean_obj::Obj,
    i_init_options: lean_obj::Obj,
    i_capabilities: lean_obj::Obj,
    i_workspace_folders: lean_obj::Obj,
    i_trace: lean_obj::Obj,
    j: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::Json;
    use lean_types::lean::data::lsp::init_shutdown::{
        InitializeParams, InitializeParamsApi as _, Trace,
    };
    let j = Json::from_obj(j);
    let get = |inst: &lean_obj::Obj, k: &str| -> Except<LString, lean_obj::Obj> {
        crate::data::data::json_from_to::get_obj_val_as_q(
            j.clone(),
            Value::from_obj(inst.clone()),
            &LString::new(k),
        )
    };
    let opt = |r: Except<LString, lean_obj::Obj>| -> lean_types::Option<lean_obj::Obj> {
        match r.view() {
            ExceptView::Ok { a0 } => lean_types::Option::some(a0.clone()),
            _ => lean_types::Option::none(),
        }
    };
    let process_id = opt(get(&i_int, "processId"));
    let client_info = opt(get(&i_client_info, "clientInfo"));
    let root_uri = opt(get(&i_string, "rootUri"));
    let init_options = opt(get(&i_init_options, "initializationOptions"));
    let capabilities = match get(&i_capabilities, "capabilities").view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => {
            return Except::<LString, lean_obj::Obj>::error(a0.clone()).into_obj();
        }
        _ => unreachable!(),
    };
    let trace = match get(&i_trace, "trace").view() {
        ExceptView::Ok { a0 } => Trace::from_repr(a0.unbox().unwrap_or(0) as u8),
        _ => Trace::Off,
    };
    let workspace_folders = opt(get(&i_workspace_folders, "workspaceFolders"));
    ok(InitializeParams::mk(
        Value::from_obj(process_id.into_obj()),
        Value::from_obj(client_info.into_obj()),
        Value::from_obj(root_uri.into_obj()),
        Value::from_obj(init_options.into_obj()),
        Value::from_obj(capabilities),
        trace,
        Value::from_obj(workspace_folders.into_obj()),
    )
    .into_obj())
}

/// `Lean.Lsp.instToJsonDocumentChange._lam_0`: the change's JSON, with its `kind` for the file
/// operations.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentChange._lam_0")]
pub fn to_json_document_change(c: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::lean::data::lsp::basic::DocumentChangeView;
    let enc = |inst: lean_obj::Obj, v: lean_obj::Obj| {
        Json::from_obj(lean_obj::closure::Closure::from_obj(inst).into_apply1(v))
    };
    let with_kind = |j: Json, k: &str| {
        crate::data::data::json::set_obj_val_bang(
            j,
            LString::new("kind"),
            Json::str(LString::new(k)),
        )
        .into_obj()
    };
    match DocumentChange::from_obj(c).view() {
        DocumentChangeView::Create { a0 } => with_kind(
            enc(
                crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_CREATE_FILE
                    .get()
                    .clone()
                    .into_obj(),
                a0.clone().into_obj(),
            ),
            "create",
        ),
        DocumentChangeView::Rename { a0 } => with_kind(
            enc(
                crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_RENAME_FILE
                    .get()
                    .clone()
                    .into_obj(),
                a0.clone().into_obj(),
            ),
            "rename",
        ),
        DocumentChangeView::Delete { a0 } => with_kind(
            enc(
                crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_DELETE_FILE
                    .get()
                    .clone()
                    .into_obj(),
                a0.clone().into_obj(),
            ),
            "delete",
        ),
        DocumentChangeView::Edit { a0 } => enc(
            crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_TEXT_DOCUMENT_EDIT
                .get()
                .clone()
                .into_obj(),
            a0.clone().into_obj(),
        )
        .into_obj(),
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instFromJsonTextDocumentContentChangeEvent._lam_0 string range j` (the decoders it is
/// closed over): a range change when `range` and `text` decode, else a full change of `text`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonTextDocumentContentChangeEvent._lam_0")]
pub fn from_json_text_document_content_change_event(
    i_string: lean_obj::Obj,
    i_range: lean_obj::Obj,
    j: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::Json;
    use lean_types::lean::data::lsp::text_sync::{
        TextDocumentContentChangeEvent, TextDocumentContentChangeEventApi as _,
    };
    let j = Json::from_obj(j);
    let get = |inst: &lean_obj::Obj, k: &str| -> Except<LString, lean_obj::Obj> {
        crate::data::data::json_from_to::get_obj_val_as_q(
            j.clone(),
            Value::from_obj(inst.clone()),
            &LString::new(k),
        )
    };
    // `a <|> b`: `b` when `a` fails.
    if let ExceptView::Ok { a0: range } = get(&i_range, "range").view()
        && let ExceptView::Ok { a0: text } = get(&i_string, "text").view()
    {
        return ok(TextDocumentContentChangeEvent::range_change(
            Value::from_obj(range.clone()),
            LString::from_obj(text.clone()),
        )
        .into_obj());
    }
    match get(&i_string, "text").view() {
        ExceptView::Ok { a0 } => ok(TextDocumentContentChangeEvent::full_change(
            LString::from_obj(a0.clone()),
        )
        .into_obj()),
        ExceptView::Error { a0 } => Except::<LString, lean_obj::Obj>::error(a0.clone()).into_obj(),
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instAppendTextEditBatch._aux_1`: `Array.append` (`inferInstanceAs (Append (Array _))`).
#[lean_obj::lean_export("Lean.Lsp.instAppendTextEditBatch._aux_1", boxed)]
pub fn text_edit_batch_append(x: LArray<TextEdit>, y: &LArray<TextEdit>) -> LArray<TextEdit> {
    let mut v: Vec<TextEdit> = x.iter().cloned().collect();
    v.extend(y.iter().cloned());
    LArray::from_vec(v)
}

// ### The ilean instances (`Decls`, `RefInfo`, `ModuleRefs`): their instance constants are built
// here whole, the compiler's lambdas they are split into are then unreachable.

pub mod ilean_json {
    use super::*;
    use lean_obj::Obj;
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::{Json, JsonNumber, JsonView};
    use lean_types::lean::data::lsp::internal::{Location, RefIdentView, RefInfo};
    use std::cmp::Ordering;

    pub(crate) type R<T> = Result<T, LString>;

    pub(super) fn except(r: R<Obj>) -> Obj {
        match r {
            Ok(v) => Except::<LString, Obj>::ok(v).into_obj(),
            Err(e) => Except::<LString, Obj>::error(e).into_obj(),
        }
    }
    fn res<T: Value>(e: Except<LString, T>) -> R<T> {
        match e.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn nat_json(n: &Nat) -> Json {
        Json::num(JsonNumber::mk(lean_obj::Int::of_nat(n), Nat::small(0)))
    }
    fn nat_of(j: &Json) -> R<Nat> {
        res(crate::data::data::json::get_nat_q(j.clone()))
    }
    fn str_of(j: &Json) -> R<LString> {
        res(crate::data::data::json::get_str_q(j.clone()))
    }
    /// `Array.fromJson?` at `FromJson Json`.
    fn json_array(j: &Json) -> R<LArray<Json>> {
        match j.view() {
            JsonView::Arr { elems } => Ok(elems.clone()),
            _ => Err(LString::new(&format!(
                "expected JSON array, got '{}'",
                show(j)
            ))),
        }
    }
    /// `j.getObjValAs? α k`: `fromJson? (j.getObjValD k)`.
    fn field(j: &Json, k: &str) -> Json {
        crate::data::data::json::get_obj_val_d(j.clone(), &LString::new(k))
    }
    fn str_cmp(a: &Obj, b: &Obj) -> Ordering {
        LString::cast_ref(a)
            .as_str()
            .cmp(LString::cast_ref(b).as_str())
    }
    fn entries(kvs: Vec<(LString, Json)>) -> Json {
        crate::data::data::json::mk_obj(&lean_types::List::from_vec(
            kvs.into_iter()
                .map(|(k, v)| lean_types::Prod::new(k, v))
                .collect(),
        ))
    }
    /// `node.foldlM (init := ∅) fun m k v => return m.insert (← key k) (← val v)`, in key order.
    fn fold_obj(
        j: Json,
        cmp: &impl Fn(&Obj, &Obj) -> Ordering,
        key: impl Fn(&LString) -> R<Obj>,
        val: impl Fn(&Json) -> R<Obj>,
    ) -> R<Obj> {
        let node = res(crate::data::data::json::get_obj_q(j))?;
        slean_rt::containers::tree_map::raw::foldl(
            node.as_obj(),
            Ok(slean_rt::containers::tree_map::raw::empty()),
            |m, k, v| {
                let m = m?;
                let k = key(LString::cast_ref(k))?;
                let v = val(Json::cast_ref(v))?;
                Ok(slean_rt::containers::tree_map::raw::insert(cmp, m, k, v))
            },
        )
    }
    fn to_list(m: &Obj) -> Vec<(Obj, Obj)> {
        slean_rt::containers::tree_map::raw::foldl(m, Vec::new(), |mut v, k, x| {
            v.push((k.clone(), x.clone()));
            v
        })
    }

    /// `ToJson Decls`: `Json.mkObj <| m.toList.map fun (declName, info) => (declName, toJson info)`.
    pub(crate) fn decls_to_json(m: &Obj) -> Json {
        entries(
            to_list(m)
                .into_iter()
                .map(|(k, info)| {
                    (
                        LString::from_obj(k),
                        Json::from_obj(super::to_json_decl_info(info)),
                    )
                })
                .collect(),
        )
    }
    /// `FromJson Decls`.
    pub(crate) fn decls_from_json(j: Json) -> R<Obj> {
        let dummy = Obj::boxed(0);
        fold_obj(
            j,
            &str_cmp,
            |k| Ok(k.clone().into_obj()),
            |v| {
                res(Except::<LString, Obj>::from_obj(
                    super::from_json_decl_info(&dummy, v.clone().into_obj()),
                ))
            },
        )
    }

    /// `ToJson RefInfo`: `definition` and `usages`, each location a list of its four positions and
    /// its parent declaration when it has one.
    pub(super) fn ref_info_to_json(i: &RefInfo) -> Json {
        let location_to_list = |l: &Location| -> Json {
            let mut v = vec![
                nat_json(l.start_pos_line()),
                nat_json(l.start_pos_character()),
                nat_json(l.end_pos_line()),
                nat_json(l.end_pos_character()),
            ];
            if !l.parent_decl().as_str().is_empty() {
                v.push(Json::str(l.parent_decl().clone()));
            }
            Json::arr(LArray::from_vec(v))
        };
        let definition = match i.definition_q().get() {
            Some(l) => location_to_list(l),
            None => Json::null(),
        };
        let usages = Json::arr(LArray::from_vec(
            i.usages().iter().map(location_to_list).collect(),
        ));
        entries(vec![
            (LString::new("definition"), definition),
            (LString::new("usages"), usages),
        ])
    }
    /// `FromJson RefInfo`.
    pub(super) fn ref_info_from_json(j: &Json) -> R<RefInfo> {
        let to_location = |a: &LArray<Json>| -> R<Location> {
            let n = a.len();
            if n != 4 && n != 5 {
                return Err(LString::new(&format!(
                    "Expected list of length 4 or 5, not {n}"
                )));
            }
            let start_pos_line = nat_of(a.get(0).unwrap())?;
            let start_pos_character = nat_of(a.get(1).unwrap())?;
            let end_pos_line = nat_of(a.get(2).unwrap())?;
            let end_pos_character = nat_of(a.get(3).unwrap())?;
            let parent_decl = if n == 5 {
                str_of(a.get(4).unwrap())?
            } else {
                LString::new("")
            };
            Ok(Location::mk(
                start_pos_line,
                start_pos_character,
                end_pos_line,
                end_pos_character,
                parent_decl,
            ))
        };
        // `getObjValAs? (Option (Array Json)) "definition"`.
        let d = field(j, "definition");
        let definition = match d.view() {
            JsonView::Null => lean_types::Option::none(),
            _ => lean_types::Option::some(to_location(&json_array(&d)?)?),
        };
        // `getObjValAs? (Array (Array Json)) "usages"`, then `mapM toLocation`.
        let u = json_array(&field(j, "usages"))?;
        let mut arrays = Vec::with_capacity(u.len());
        for x in u.iter() {
            arrays.push(json_array(x)?);
        }
        let mut usages = Vec::with_capacity(arrays.len());
        for a in &arrays {
            usages.push(to_location(a)?);
        }
        Ok(RefInfo::mk(definition, LArray::from_vec(usages)))
    }

    /// The derived `Ord RefIdent`: constructor, then the fields in order.
    fn ref_ident_cmp(a: &Obj, b: &Obj) -> Ordering {
        let key = |o: &Obj| match RefIdent::cast_ref(o).view() {
            RefIdentView::Const {
                module_name,
                ident_name,
            } => (0u8, module_name.clone(), ident_name.clone()),
            RefIdentView::Fvar { module_name, id } => (1u8, module_name.clone(), id.clone()),
            _ => unreachable!(),
        };
        let (ka, ma, na) = key(a);
        let (kb, mb, nb) = key(b);
        ka.cmp(&kb)
            .then_with(|| ma.as_str().cmp(mb.as_str()))
            .then_with(|| na.as_str().cmp(nb.as_str()))
    }

    /// `ToJson ModuleRefs`: the array `[ident₀, info₀, ident₁, info₁, …]` of the map in order.
    pub(crate) fn module_refs_to_json(m: &Obj) -> Json {
        use lean_types::lean::data::json::basic::JsonApi as _;
        let mut a = Vec::new();
        for (ident, info) in to_list(m) {
            a.push(super::ref_ident_to_json(&RefIdent::from_obj(ident)));
            a.push(ref_info_to_json(&RefInfo::from_obj(info)));
        }
        Json::arr(LArray::from_vec(a))
    }
    /// `FromJson ModuleRefs`: an array of even length, each identifier followed by its info,
    /// inserted in order.
    pub(crate) fn module_refs_from_json(j: Json) -> R<Obj> {
        let a = res(crate::data::data::json::get_arr_q(j))?;
        if a.len() % 2 != 0 {
            return Err(LString::new("expected even-length array"));
        }
        let mut m = slean_rt::containers::tree_map::raw::empty();
        for i in 0..a.len() / 2 {
            let ident = a.get(2 * i).cloned().unwrap();
            let k = res(super::ref_ident_from_json_q(ident))?.into_obj();
            let v = ref_info_from_json(a.get(2 * i + 1).unwrap())?.into_obj();
            m = slean_rt::containers::tree_map::raw::insert(&ref_ident_cmp, m, k, v);
        }
        Ok(m)
    }

    /// spec 031 FR118: the `Ilean` of a held `.ilean`'s tree ([`slean_pack::ilean::Tree`]), built
    /// as `Json.parse` then `fromJson? : Ilean` would build it from its text (the same objects, maps
    /// filled in the same order), without the text: none for any shape that path would refuse or
    /// read otherwise, which then reads the text.
    pub fn ilean_of_tree(
        t: &slean_pack::ilean::Tree<'_>,
    ) -> Option<lean_types::lean::server::references::Ilean> {
        use slean_pack::ilean::{Tree, TreeKey};
        let Tree::Obj(fields) = t else {
            return None;
        };
        // `getObjValAs?`: the field of that name (the last, as the parse keeps it).
        let get = |name: &str| {
            fields.iter().rev().find_map(|(k, v)| match k {
                TreeKey::Str(n) if *n == name => Some(v),
                _ => None,
            })
        };
        let nat = |v: &Tree<'_>| match v {
            Tree::Nat(n) => Some(Nat::from_u64(*n)),
            _ => None,
        };
        let version = nat(get("version")?)?;
        let Tree::Str(module) = get("module")? else {
            return None;
        };
        let module = res(crate::data::data::json_from_to::name_from_json_q(
            Json::str(LString::new(module)),
        ))
        .ok()?;
        let Tree::Arr(imports) = get("directImports")? else {
            return None;
        };
        let mut direct_imports = Vec::with_capacity(imports.len());
        for i in imports {
            let Tree::Arr(i) = i else { return None };
            let [Tree::Str(m), Tree::Bool(p), Tree::Bool(a), Tree::Bool(me)] = &i[..] else {
                return None;
            };
            direct_imports.push(lean_types::lean::data::lsp::internal::ImportInfo::mk(
                LString::new(m),
                *p,
                *a,
                *me,
            ));
        }
        // `toLocation`: four positions, then the parent declaration's name when there is one.
        let location = |v: &Tree<'_>| -> Option<Location> {
            let (n, parent): (&[u64], &str) = match v {
                Tree::Nats(n) if n.len() == 4 => (&n[..], ""),
                Tree::Arr(a) if a.len() == 5 => {
                    let mut n = [0u64; 4];
                    for (x, v) in n.iter_mut().zip(a) {
                        let Tree::Nat(v) = v else { return None };
                        *x = *v;
                    }
                    let Tree::Str(p) = &a[4] else { return None };
                    return Some(Location::mk(
                        Nat::from_u64(n[0]),
                        Nat::from_u64(n[1]),
                        Nat::from_u64(n[2]),
                        Nat::from_u64(n[3]),
                        LString::new(p),
                    ));
                }
                _ => return None,
            };
            Some(Location::mk(
                Nat::from_u64(n[0]),
                Nat::from_u64(n[1]),
                Nat::from_u64(n[2]),
                Nat::from_u64(n[3]),
                LString::new(parent),
            ))
        };
        // Identifiers (`[0, module, name]`, `[1, module, id]`), each followed by its info.
        let Tree::Arr(refs) = get("references")? else {
            return None;
        };
        if refs.len() % 2 != 0 {
            return None;
        }
        let mut references = slean_rt::containers::tree_map::raw::empty();
        for r in refs.chunks_exact(2) {
            let Tree::Arr(ident) = &r[0] else {
                return None;
            };
            let ident = match &ident[..] {
                [Tree::Nat(0), Tree::Str(m), Tree::Str(n)] => {
                    RefIdent::r#const(LString::new(m), LString::new(n))
                }
                [Tree::Nat(1), Tree::Str(m), Tree::Str(id)] => {
                    RefIdent::fvar(LString::new(m), LString::new(id))
                }
                _ => return None,
            };
            let Tree::Obj(info) = &r[1] else {
                return None;
            };
            let field = |name: &str| {
                info.iter().rev().find_map(|(k, v)| match k {
                    TreeKey::Str(n) if *n == name => Some(v),
                    _ => None,
                })
            };
            let definition = match field("definition") {
                None | Some(Tree::Null) => lean_types::Option::none(),
                Some(d) => lean_types::Option::some(location(d)?),
            };
            let Tree::Arr(us) = field("usages")? else {
                return None;
            };
            let mut usages = Vec::with_capacity(us.len());
            for u in us {
                usages.push(location(u)?);
            }
            let info = RefInfo::mk(definition, LArray::from_vec(usages));
            references = slean_rt::containers::tree_map::raw::insert(
                &ref_ident_cmp,
                references,
                ident.into_obj(),
                info.into_obj(),
            );
        }
        let Tree::Obj(ds) = get("decls")? else {
            return None;
        };
        let mut decls = slean_rt::containers::tree_map::raw::empty();
        for (k, v) in ds {
            let TreeKey::Str(name) = k else { return None };
            let Tree::Nats(n) = v else { return None };
            let [a, b, c, d, e, f, g, h] = n[..] else {
                return None;
            };
            let n = Nat::from_u64;
            let info = lean_types::lean::data::lsp::internal::DeclInfo::mk(
                n(a),
                n(b),
                n(c),
                n(d),
                n(e),
                n(f),
                n(g),
                n(h),
            );
            decls = slean_rt::containers::tree_map::raw::insert(
                &str_cmp,
                decls,
                LString::new(name).into_obj(),
                info.into_obj(),
            );
        }
        Some(lean_types::lean::server::references::Ilean::mk(
            version,
            module,
            LArray::from_vec(direct_imports),
            Value::from_obj(references),
            Value::from_obj(decls),
        ))
    }

    pub(super) fn closure(f: impl Fn(Obj) -> Obj + Send + Sync + 'static) -> Obj {
        crate::data::data::lsp::closure_fn(1, move |a| f(a[0].clone())).into_obj()
    }
}

/// `Lean.Lsp.instToJsonDecls`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDecls", module = "Lean.Data.Lsp.Internal")]
pub fn inst_to_json_decls() -> lean_obj::Obj {
    ilean_json::closure(|m| ilean_json::decls_to_json(&m).into_obj())
}
/// `Lean.Lsp.instFromJsonDecls`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDecls", module = "Lean.Data.Lsp.Internal")]
pub fn inst_from_json_decls() -> lean_obj::Obj {
    ilean_json::closure(|j| ilean_json::except(ilean_json::decls_from_json(Value::from_obj(j))))
}
/// `Lean.Lsp.instToJsonRefInfo`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonRefInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_to_json_ref_info() -> lean_obj::Obj {
    ilean_json::closure(|i| ilean_json::ref_info_to_json(&Value::from_obj(i)).into_obj())
}
/// `Lean.Lsp.instFromJsonRefInfo`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonRefInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_from_json_ref_info() -> lean_obj::Obj {
    ilean_json::closure(|j| {
        ilean_json::except(ilean_json::ref_info_from_json(&Value::from_obj(j)).map(Value::into_obj))
    })
}
/// `Lean.Lsp.instToJsonModuleRefs`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonModuleRefs", module = "Lean.Data.Lsp.Internal")]
pub fn inst_to_json_module_refs() -> lean_obj::Obj {
    ilean_json::closure(|m| ilean_json::module_refs_to_json(&m).into_obj())
}
/// `Lean.Lsp.instFromJsonModuleRefs`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonModuleRefs", module = "Lean.Data.Lsp.Internal")]
pub fn inst_from_json_module_refs() -> lean_obj::Obj {
    ilean_json::closure(|j| {
        ilean_json::except(ilean_json::module_refs_from_json(Value::from_obj(j)))
    })
}

// ### `Lean.Data.Lsp.Basic`'s instances whose functions the compiler split: built whole.

/// `TreeMap.mergeWith f t₁ t₂`: `t₂`'s entries folded into `t₁`, `f k v₁ v₂` where both have `k`.
fn tree_merge_with(
    t1: lean_obj::Obj,
    t2: &lean_obj::Obj,
    f: impl Fn(&lean_obj::Obj, &lean_obj::Obj) -> lean_obj::Obj,
) -> lean_obj::Obj {
    use slean_rt::containers::tree_map::raw;
    let cmp = |a: &lean_obj::Obj, b: &lean_obj::Obj| {
        LString::cast_ref(a)
            .as_str()
            .cmp(LString::cast_ref(b).as_str())
    };
    raw::foldl(t2, t1, |t, k, v2| {
        let v = match raw::get_entry(&cmp, &t, k) {
            Some((_, v1)) => f(v1, v2),
            None => v2.clone(),
        };
        raw::insert(&cmp, t, k.clone(), v)
    })
}

/// `WorkspaceEdit.instAppend`'s `append x y`: each field of the one that has it, merged when both
/// do (`changes?`'s batches appended, `documentChanges?` appended, `changeAnnotations?`'s right
/// value kept).
pub fn workspace_edit_append(x: WorkspaceEdit, y: WorkspaceEdit) -> WorkspaceEdit {
    fn either<T: Value>(
        a: &lean_types::Option<T>,
        b: &lean_types::Option<T>,
        both: impl Fn(&T, &T) -> T,
    ) -> lean_types::Option<T> {
        match (a.get(), b.get()) {
            (_, None) => a.clone(),
            (None, _) => b.clone(),
            (Some(a), Some(b)) => lean_types::Option::some(both(a, b)),
        }
    }
    let changes = either(x.changes_q(), y.changes_q(), |a, b| {
        Value::from_obj(tree_merge_with(
            a.clone().into_obj(),
            b.as_obj(),
            |v1, v2| {
                text_edit_batch_append(LArray::from_obj(v1.clone()), LArray::cast_ref(v2))
                    .into_obj()
            },
        ))
    });
    let document_changes = either(x.document_changes_q(), y.document_changes_q(), |a, b| {
        let mut v: Vec<DocumentChange> = a.iter().cloned().collect();
        v.extend(b.iter().cloned());
        LArray::from_vec(v)
    });
    let change_annotations = either(
        x.change_annotations_q(),
        y.change_annotations_q(),
        |a, b| {
            Value::from_obj(tree_merge_with(
                a.clone().into_obj(),
                b.as_obj(),
                |_v1, v2| v2.clone(),
            ))
        },
    );
    WorkspaceEdit::mk(changes, document_changes, change_annotations)
}

/// `Lean.Lsp.WorkspaceEdit.instAppend`.
#[lean_obj::lean_export("Lean.Lsp.WorkspaceEdit.instAppend", module = "Lean.Data.Lsp.Basic")]
pub fn workspace_edit_inst_append() -> lean_obj::Obj {
    crate::data::data::lsp::closure_fn(2, |a| {
        workspace_edit_append(Value::from_obj(a[0].clone()), Value::from_obj(a[1].clone()))
            .into_obj()
    })
    .into_obj()
}

/// `FromJson DocumentChange`: a file operation by its `kind`, else a text document edit.
pub fn document_change_from_json(
    j: &lean_types::lean::data::json::basic::Json,
) -> Result<DocumentChange, LString> {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::JsonView;
    let dec = |inst: lean_obj::Obj| -> Result<lean_obj::Obj, LString> {
        let r = lean_obj::closure::Closure::from_obj(inst).into_apply1(j.clone().into_obj());
        match Except::<LString, lean_obj::Obj>::from_obj(r).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    };
    let by_kind = || -> Result<DocumentChange, LString> {
        let kind =
            match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new("kind")).view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0 } => return Err(a0.clone()),
                _ => unreachable!(),
            };
        match kind.view() {
            JsonView::Str { s } if s.as_str() == "create" => {
                Ok(DocumentChange::create(Value::from_obj(dec(
                    crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_CREATE_FILE
                        .get()
                        .clone()
                        .into_obj(),
                )?)))
            }
            JsonView::Str { s } if s.as_str() == "rename" => {
                Ok(DocumentChange::rename(Value::from_obj(dec(
                    crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_RENAME_FILE
                        .get()
                        .clone()
                        .into_obj(),
                )?)))
            }
            JsonView::Str { s } if s.as_str() == "delete" => {
                Ok(DocumentChange::delete(Value::from_obj(dec(
                    crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_DELETE_FILE
                        .get()
                        .clone()
                        .into_obj(),
                )?)))
            }
            _ => Err(LString::new(&format!("Unrecognized kind: {}", show(&kind)))),
        }
    };
    // `a <|> b`: `b` when `a` fails.
    by_kind().or_else(|_| {
        Ok(DocumentChange::edit(Value::from_obj(dec(
            crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_TEXT_DOCUMENT_EDIT
                .get()
                .clone()
                .into_obj(),
        )?)))
    })
}

/// `Lean.Lsp.instFromJsonDocumentChange`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDocumentChange", module = "Lean.Data.Lsp.Basic")]
pub fn inst_from_json_document_change() -> lean_obj::Obj {
    crate::data::data::lsp::closure_fn(1, |a| {
        use lean_types::init::prelude::Except;
        match document_change_from_json(&Value::from_obj(a[0].clone())) {
            Ok(c) => Except::<LString, lean_obj::Obj>::ok(c.into_obj()).into_obj(),
            Err(e) => Except::<LString, lean_obj::Obj>::error(e).into_obj(),
        }
    })
    .into_obj()
}

// ### InitShutdown's local `HashSet` instances, Ipc's stdio configuration, Workspace's watcher
// kinds.

/// `Lean.Lsp.instToJsonHashSet` (InitShutdown's local instance): `.arr (s.toArray.map toJson)`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonHashSet", erased = [0], boxed, red_arg(x3))]
pub fn inst_to_json_hash_set(
    beq: &lean_types::init::prelude::BEq<lean_obj::Obj>,
    hashable: &lean_types::init::prelude::Hashable<lean_obj::Obj>,
    inst: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>,
) -> lean_types::lean::data::json::from_to_json::basic::ToJson<
    lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Obj>,
> {
    let (beq, hashable, inst) = (
        lean_obj::Shared::new(beq.clone().into_obj()),
        lean_obj::Shared::new(hashable.clone().into_obj()),
        lean_obj::Shared::new(inst.into_obj()),
    );
    Value::from_obj(
        crate::data::data::lsp::closure_fn(1, move |a| {
            use lean_types::lean::data::json::basic::{Json, JsonApi as _};
            let arr = slean_init::core_data::lean_std::data::hash_set::basic::hash_set_to_array(
                &Value::from_obj(beq.get().clone()),
                &Value::from_obj(hashable.get().clone()),
                Value::from_obj(a[0].clone()),
            );
            let f = lean_obj::closure::Closure::cast_ref(inst.get());
            Json::arr(LArray::from_vec(
                arr.iter()
                    .map(|x| Json::from_obj(f.apply1(x.clone())))
                    .collect(),
            ))
            .into_obj()
        })
        .into_obj(),
    )
}

/// `Lean.Lsp.instFromJsonHashSet` (InitShutdown's local instance): `HashSet.ofArray` of the
/// decoded elements.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonHashSet", erased = [0], red_arg(x1, x2, x3))]
pub fn inst_from_json_hash_set(
    beq: lean_types::init::prelude::BEq<lean_obj::Obj>,
    hashable: lean_types::init::prelude::Hashable<lean_obj::Obj>,
    inst: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>,
) -> lean_types::lean::data::json::from_to_json::basic::FromJson<
    lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Obj>,
> {
    let (beq, hashable, inst) = (
        lean_obj::Shared::new(beq.into_obj()),
        lean_obj::Shared::new(hashable.into_obj()),
        lean_obj::Shared::new(inst.into_obj()),
    );
    Value::from_obj(
        crate::data::data::lsp::closure_fn(1, move |a| {
            use lean_types::init::prelude::{Except, ExceptView};
            use lean_types::lean::data::json::basic::{Json, JsonView};
            let j = Json::from_obj(a[0].clone());
            let JsonView::Arr { elems } = j.view() else {
                return err("Expected array when converting JSON to Std.HashSet".to_string());
            };
            let f = lean_obj::closure::Closure::cast_ref(inst.get());
            let mut xs = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                match Except::<LString, lean_obj::Obj>::from_obj(f.apply1(e.clone().into_obj()))
                    .view()
                {
                    ExceptView::Ok { a0 } => xs.push(a0.clone()),
                    ExceptView::Error { a0 } => {
                        return Except::<LString, lean_obj::Obj>::error(a0.clone()).into_obj();
                    }
                    _ => unreachable!(),
                }
            }
            let s = slean_init::core_data::lean_std::data::hash_set::basic::hash_set_of_array(
                Value::from_obj(beq.get().clone()),
                Value::from_obj(hashable.get().clone()),
                LArray::from_vec(xs),
            );
            ok(s.into_obj())
        })
        .into_obj(),
    )
}

/// `Lean.Lsp.Ipc.ipcStdioConfig`: stdin and stdout piped, stderr inherited.
#[lean_obj::lean_export("Lean.Lsp.Ipc.ipcStdioConfig", module = "Lean.Data.Lsp.Ipc")]
pub fn ipc_stdio_config() -> lean_types::init::system::io::StdioConfig {
    use lean_types::init::system::io::{Stdio, StdioConfig, StdioConfigApi as _};
    StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Inherit)
}

/// `Lean.Lsp.FileSystemWatcher.create`: bit flag 1.
#[lean_obj::lean_export(
    "Lean.Lsp.FileSystemWatcher.create",
    module = "Lean.Data.Lsp.Workspace"
)]
pub fn file_system_watcher_create() -> Nat {
    Nat::small(1)
}
/// `Lean.Lsp.FileSystemWatcher.change`: bit flag 2.
#[lean_obj::lean_export(
    "Lean.Lsp.FileSystemWatcher.change",
    module = "Lean.Data.Lsp.Workspace"
)]
pub fn file_system_watcher_change() -> Nat {
    Nat::small(2)
}
/// `Lean.Lsp.FileSystemWatcher.delete`: bit flag 4.
#[lean_obj::lean_export(
    "Lean.Lsp.FileSystemWatcher.delete",
    module = "Lean.Data.Lsp.Workspace"
)]
pub fn file_system_watcher_delete() -> Nat {
    Nat::small(4)
}

// ### The instance constants whose value is their function's closure (spec 002 FR16): built here, so
// nothing is copied from the compiled original.

lean_obj::import! {
    pap fn inst_to_string_position_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToStringPosition___lam__0" / 1;
}
/// `Lean.Lsp.instToStringPosition`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToStringPosition", module = "Lean.Data.Lsp.BasicAux")]
pub fn inst_to_string_position() -> lean_obj::Obj {
    inst_to_string_position_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_append_text_edit_batch_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instAppendTextEditBatch___aux__1___boxed" / 2;
}
/// `Lean.Lsp.instAppendTextEditBatch`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instAppendTextEditBatch", module = "Lean.Data.Lsp.Basic")]
pub fn inst_append_text_edit_batch() -> lean_obj::Obj {
    inst_append_text_edit_batch_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_coe_text_edit_text_edit_batch_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instCoeTextEditTextEditBatch___lam__0" / 1;
}
/// `Lean.Lsp.instCoeTextEditTextEditBatch`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instCoeTextEditTextEditBatch",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn inst_coe_text_edit_text_edit_batch() -> lean_obj::Obj {
    inst_coe_text_edit_text_edit_batch_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_markup_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonMarkupKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonMarkupKind`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonMarkupKind", module = "Lean.Data.Lsp.Basic")]
pub fn inst_from_json_markup_kind() -> lean_obj::Obj {
    inst_from_json_markup_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_document_change_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentChange___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonDocumentChange`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentChange", module = "Lean.Data.Lsp.Basic")]
pub fn inst_to_json_document_change() -> lean_obj::Obj {
    inst_to_json_document_change_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_markup_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonMarkupKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonMarkupKind`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToJsonMarkupKind", module = "Lean.Data.Lsp.Basic")]
pub fn inst_to_json_markup_kind() -> lean_obj::Obj {
    inst_to_json_markup_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_string_text_document_position_params_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToStringTextDocumentPositionParams___lam__0" / 1;
}
/// `Lean.Lsp.instToStringTextDocumentPositionParams`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToStringTextDocumentPositionParams",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn inst_to_string_text_document_position_params() -> lean_obj::Obj {
    inst_to_string_text_document_position_params_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_code_action_trigger_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonCodeActionTriggerKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonCodeActionTriggerKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonCodeActionTriggerKind",
    module = "Lean.Data.Lsp.CodeActions"
)]
pub fn inst_from_json_code_action_trigger_kind() -> lean_obj::Obj {
    inst_from_json_code_action_trigger_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_code_action_trigger_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonCodeActionTriggerKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonCodeActionTriggerKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonCodeActionTriggerKind",
    module = "Lean.Data.Lsp.CodeActions"
)]
pub fn inst_to_json_code_action_trigger_kind() -> lean_obj::Obj {
    inst_to_json_code_action_trigger_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_diagnostic_code_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDiagnosticCode___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonDiagnosticCode`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDiagnosticCode",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_from_json_diagnostic_code() -> lean_obj::Obj {
    inst_from_json_diagnostic_code_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_diagnostic_severity_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDiagnosticSeverity___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonDiagnosticSeverity`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDiagnosticSeverity",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_from_json_diagnostic_severity() -> lean_obj::Obj {
    inst_from_json_diagnostic_severity_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_diagnostic_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDiagnosticTag___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonDiagnosticTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDiagnosticTag",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_from_json_diagnostic_tag() -> lean_obj::Obj {
    inst_from_json_diagnostic_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_lean_diagnostic_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonLeanDiagnosticTag___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonLeanDiagnosticTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonLeanDiagnosticTag",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_from_json_lean_diagnostic_tag() -> lean_obj::Obj {
    inst_from_json_lean_diagnostic_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_diagnostic_code_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDiagnosticCode___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonDiagnosticCode`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDiagnosticCode",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_to_json_diagnostic_code() -> lean_obj::Obj {
    inst_to_json_diagnostic_code_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_diagnostic_severity_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDiagnosticSeverity___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonDiagnosticSeverity`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDiagnosticSeverity",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_to_json_diagnostic_severity() -> lean_obj::Obj {
    inst_to_json_diagnostic_severity_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_diagnostic_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDiagnosticTag___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonDiagnosticTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDiagnosticTag",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_to_json_diagnostic_tag() -> lean_obj::Obj {
    inst_to_json_diagnostic_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_lean_diagnostic_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonLeanDiagnosticTag___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonLeanDiagnosticTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonLeanDiagnosticTag",
    module = "Lean.Data.Lsp.Diagnostics"
)]
pub fn inst_to_json_lean_diagnostic_tag() -> lean_obj::Obj {
    inst_to_json_lean_diagnostic_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_lean_file_progress_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonLeanFileProgressKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonLeanFileProgressKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonLeanFileProgressKind",
    module = "Lean.Data.Lsp.Extra"
)]
pub fn inst_from_json_lean_file_progress_kind() -> lean_obj::Obj {
    inst_from_json_lean_file_progress_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_wait_for_diagnostics_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonWaitForDiagnostics___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonWaitForDiagnostics`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonWaitForDiagnostics",
    module = "Lean.Data.Lsp.Extra"
)]
pub fn inst_from_json_wait_for_diagnostics() -> lean_obj::Obj {
    inst_from_json_wait_for_diagnostics_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_lean_file_progress_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonLeanFileProgressKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonLeanFileProgressKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonLeanFileProgressKind",
    module = "Lean.Data.Lsp.Extra"
)]
pub fn inst_to_json_lean_file_progress_kind() -> lean_obj::Obj {
    inst_to_json_lean_file_progress_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_wait_for_diagnostics_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonWaitForDiagnostics___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonWaitForDiagnostics`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonWaitForDiagnostics",
    module = "Lean.Data.Lsp.Extra"
)]
pub fn inst_to_json_wait_for_diagnostics() -> lean_obj::Obj {
    inst_to_json_wait_for_diagnostics_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_initialized_params_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonInitializedParams___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonInitializedParams`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonInitializedParams",
    module = "Lean.Data.Lsp.InitShutdown"
)]
pub fn inst_from_json_initialized_params() -> lean_obj::Obj {
    inst_from_json_initialized_params_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_trace_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonTrace___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonTrace`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonTrace", module = "Lean.Data.Lsp.InitShutdown")]
pub fn inst_from_json_trace() -> lean_obj::Obj {
    inst_from_json_trace_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_initialized_params_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonInitializedParams___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonInitializedParams`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonInitializedParams",
    module = "Lean.Data.Lsp.InitShutdown"
)]
pub fn inst_to_json_initialized_params() -> lean_obj::Obj {
    inst_to_json_initialized_params_pap().into_obj()
}

lean_obj::import! {
    pap fn trace_has_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_Trace_hasToJson___lam__0___boxed" / 1;
}
/// `Lean.Lsp.Trace.hasToJson`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.Trace.hasToJson", module = "Lean.Data.Lsp.InitShutdown")]
pub fn trace_has_to_json() -> lean_obj::Obj {
    trace_has_to_json_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_import_info_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonImportInfo___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonImportInfo`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonImportInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_from_json_import_info() -> lean_obj::Obj {
    inst_from_json_import_info_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_decl_info_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDeclInfo___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonDeclInfo`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDeclInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_to_json_decl_info() -> lean_obj::Obj {
    inst_to_json_decl_info_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_import_info_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonImportInfo___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonImportInfo`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToJsonImportInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_to_json_import_info() -> lean_obj::Obj {
    inst_to_json_import_info_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_text_document_sync_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonTextDocumentSyncKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonTextDocumentSyncKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonTextDocumentSyncKind",
    module = "Lean.Data.Lsp.TextSync"
)]
pub fn inst_from_json_text_document_sync_kind() -> lean_obj::Obj {
    inst_from_json_text_document_sync_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_text_document_sync_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonTextDocumentSyncKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonTextDocumentSyncKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonTextDocumentSyncKind",
    module = "Lean.Data.Lsp.TextSync"
)]
pub fn inst_to_json_text_document_sync_kind() -> lean_obj::Obj {
    inst_to_json_text_document_sync_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn text_document_content_change_event_has_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_TextDocumentContentChangeEvent_hasToJson___lam__0" / 1;
}
/// `Lean.Lsp.TextDocumentContentChangeEvent.hasToJson`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.TextDocumentContentChangeEvent.hasToJson",
    module = "Lean.Data.Lsp.TextSync"
)]
pub fn text_document_content_change_event_has_to_json() -> lean_obj::Obj {
    text_document_content_change_event_has_to_json_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_message_type_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonMessageType___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonMessageType`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonMessageType", module = "Lean.Data.Lsp.Window")]
pub fn inst_from_json_message_type() -> lean_obj::Obj {
    inst_from_json_message_type_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_message_type_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonMessageType___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonMessageType`: its function's closure.
#[lean_obj::lean_export("Lean.Lsp.instToJsonMessageType", module = "Lean.Data.Lsp.Window")]
pub fn inst_to_json_message_type() -> lean_obj::Obj {
    inst_to_json_message_type_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_file_change_type_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonFileChangeType___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonFileChangeType`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonFileChangeType",
    module = "Lean.Data.Lsp.Workspace"
)]
pub fn inst_from_json_file_change_type() -> lean_obj::Obj {
    inst_from_json_file_change_type_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_file_change_type_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonFileChangeType___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonFileChangeType`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonFileChangeType",
    module = "Lean.Data.Lsp.Workspace"
)]
pub fn inst_to_json_file_change_type() -> lean_obj::Obj {
    inst_to_json_file_change_type_pap().into_obj()
}

// ### Instance constants closed over other values: built here too.

/// `Array.toJson` at the element instance `inst`: `.arr (a.map toJson)`.
fn array_to_json(inst: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    let f = lean_obj::closure::Closure::cast_ref(inst);
    let a = LArray::<lean_obj::Obj>::from_obj(a);
    Json::arr(LArray::from_vec(
        a.iter()
            .map(|x| Json::from_obj(f.apply1(x.clone())))
            .collect(),
    ))
    .into_obj()
}

/// `Array.fromJson?` at the element instance `inst`: `mapM fromJson?` of an array, else
/// ``expected JSON array, got '{j}'``.
fn array_from_json(inst: &lean_obj::Obj, j: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::{Json, JsonView};
    let j = Json::from_obj(j);
    let JsonView::Arr { elems } = j.view() else {
        return err(format!("expected JSON array, got '{}'", show(&j)));
    };
    let f = lean_obj::closure::Closure::cast_ref(inst);
    let mut out = Vec::with_capacity(elems.len());
    for e in elems.iter() {
        match Except::<LString, lean_obj::Obj>::from_obj(f.apply1(e.clone().into_obj())).view() {
            ExceptView::Ok { a0 } => out.push(a0.clone()),
            ExceptView::Error { a0 } => {
                return Except::<LString, lean_obj::Obj>::error(a0.clone()).into_obj();
            }
            _ => unreachable!(),
        }
    }
    ok(LArray::from_vec(out).into_obj())
}

fn closure1(f: impl Fn(lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static) -> lean_obj::Obj {
    crate::data::data::lsp::closure_fn(1, move |a| f(a[0].clone())).into_obj()
}

/// `Lean.Lsp.instToJsonTextEditBatch`: `⟨@toJson (Array TextEdit) _⟩`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonTextEditBatch", module = "Lean.Data.Lsp.Basic")]
pub fn inst_to_json_text_edit_batch() -> lean_obj::Obj {
    let inst = crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_TEXT_EDIT
        .get()
        .clone()
        .into_obj();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |a| array_to_json(inst.get(), a))
}
/// `Lean.Lsp.instFromJsonTextEditBatch`: `⟨@fromJson? (Array TextEdit) _⟩`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonTextEditBatch", module = "Lean.Data.Lsp.Basic")]
pub fn inst_from_json_text_edit_batch() -> lean_obj::Obj {
    let inst = crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_TEXT_EDIT
        .get()
        .clone()
        .into_obj();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |j| array_from_json(inst.get(), j))
}
/// `Lean.Lsp.instToJsonDocumentSelector`: `⟨@toJson (Array DocumentFilter) _⟩`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentSelector", module = "Lean.Data.Lsp.Basic")]
pub fn inst_to_json_document_selector() -> lean_obj::Obj {
    // The derived instance (lean-derive), built directly: its global is a port of this module
    // too, which may be stored after this one.
    let inst = crate::lean_lsp_inst_to_json_document_filter();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |a| array_to_json(inst.get(), a))
}
/// `Lean.Lsp.instFromJsonDocumentSelector`: `⟨@fromJson? (Array DocumentFilter) _⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDocumentSelector",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn inst_from_json_document_selector() -> lean_obj::Obj {
    let inst = crate::lean_lsp_inst_from_json_document_filter();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |j| array_from_json(inst.get(), j))
}
/// `Lean.Lsp.instEmptyCollectionTextEditBatch`: `⟨#[]⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.instEmptyCollectionTextEditBatch",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn inst_empty_collection_text_edit_batch() -> LArray<TextEdit> {
    LArray::from_vec(vec![])
}
/// `Lean.Lsp.WorkspaceEdit.instEmptyCollection`: `⟨{}⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.WorkspaceEdit.instEmptyCollection",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn workspace_edit_inst_empty_collection() -> WorkspaceEdit {
    WorkspaceEdit::mk(
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}
/// `Lean.Lsp.instFromJsonDeclInfo`: its function's closure (the `Inhabited Json` default it is
/// closed over is only for `xs[i]!`).
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDeclInfo", module = "Lean.Data.Lsp.Internal")]
pub fn inst_from_json_decl_info() -> lean_obj::Obj {
    closure1(|j| {
        from_json_decl_info(
            &lean_types::lean::data::json::basic::Json::null().into_obj(),
            j,
        )
    })
}

lean_obj::import! {
    pap fn json_get_str_pap() -> lean_obj::closure::Closure = "l_Lean_Json_getStr_x3f" / 1;
}

/// `Lean.Lsp.instFromJsonTextDocumentContentChangeEvent`: its function closed over the `String`
/// and `Range` decoders.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonTextDocumentContentChangeEvent",
    module = "Lean.Data.Lsp.TextSync"
)]
pub fn inst_from_json_text_document_content_change_event() -> lean_obj::Obj {
    let s = json_get_str_pap().into_obj();
    let r = crate::lean_globals::lean::data::lsp::basic_aux::INST_FROM_JSON_RANGE
        .get()
        .clone()
        .into_obj();
    let (s, r) = (lean_obj::Shared::new(s), lean_obj::Shared::new(r));
    closure1(move |j| {
        from_json_text_document_content_change_event(s.get().clone(), r.get().clone(), j)
    })
}

/// `Lean.Lsp.instForInModuleRefsProdRefIdentRefInfoOfMonad`: `forIn` over the underlying
/// `Std.TreeMap RefIdent RefInfo`, entries in key order as pairs, stopping at the first `.done`
/// (`Impl.forInStep`, then the step's value).
#[lean_obj::lean_export("Lean.Lsp.instForInModuleRefsProdRefIdentRefInfoOfMonad", erased = [0], red_arg(x1))]
pub fn inst_for_in_module_refs(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
) -> lean_obj::Obj {
    use crate::data::monad::Dict;
    use lean_obj::{LArray, Obj};
    let inst = lean_obj::Shared::new(inst);
    crate::data::data::lsp::closure_fn(4, move |a| {
        let d = Dict::new(inst.get());
        let entries: LArray<Obj> = LArray::from_vec(slean_rt::containers::tree_map::raw::foldl(
            &a[1],
            Vec::new(),
            |mut v, k, x| {
                v.push(lean_types::Prod::<Obj, Obj>::new(k.clone(), x.clone()).into_obj());
                v
            },
        ));
        // `ForInStep.done b` is constructor 0, `.yield b` constructor 1. A continuation's Lean
        // values (the instance, `f`, the entries) are its captures.
        fn step(d: &Dict, f: &Obj, es: &LArray<Obj>, i: usize, acc: Obj) -> Obj {
            let Some(e) = es.get(i) else {
                return d.pure(Obj::new_ctor(1, [acc], 0).finish());
            };
            let r = lean_obj::closure::Closure::cast_ref(f).apply2(e.clone(), acc);
            let caps = vec![d.inst(), f.clone(), es.clone().into_obj()];
            d.bind_with(r, caps, move |c, s| {
                let d = Dict::of(&c[0]);
                let ctor = s.ctor().expect("ForInStep");
                let (tag, field) = (ctor.tag(), ctor.field(0).clone());
                if tag == 0 {
                    d.pure(Obj::new_ctor(0, [field], 0).finish())
                } else {
                    step(&d, &c[1], LArray::<Obj>::cast_ref(&c[2]), i + 1, field)
                }
            })
        }
        let r = step(&d, &a[3], &entries, 0, a[2].clone());
        d.bind_with(r, vec![d.inst()], |c, s| {
            Dict::of(&c[0]).pure(s.ctor().expect("ForInStep").field(0).clone())
        })
    })
    .into_obj()
}

lean_obj::import! {
    pap fn json_get_int_pap() -> lean_obj::closure::Closure = "l_Lean_Json_getInt_x3f" / 1;
}

/// `Lean.Lsp.instFromJsonInitializeParams`: its function closed over its field decoders (`Int`,
/// `ClientInfo`, `String`, `InitializationOptions`, `ClientCapabilities`, `Array WorkspaceFolder`,
/// `Trace`).
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonInitializeParams",
    module = "Lean.Data.Lsp.InitShutdown"
)]
pub fn inst_from_json_initialize_params() -> lean_obj::Obj {
    let int = json_get_int_pap().into_obj();
    let client_info =
        crate::lean_globals::lean::data::lsp::init_shutdown::INST_FROM_JSON_CLIENT_INFO
            .get()
            .clone()
            .into_obj();
    let string = json_get_str_pap().into_obj();
    let init_options =
        crate::lean_globals::lean::data::lsp::init_shutdown::INST_FROM_JSON_INITIALIZATION_OPTIONS
            .get()
            .clone()
            .into_obj();
    let capabilities =
        crate::lean_globals::lean::data::lsp::capabilities::INST_FROM_JSON_CLIENT_CAPABILITIES
            .get()
            .clone()
            .into_obj();
    let folder = crate::lean_globals::lean::data::lsp::workspace::INST_FROM_JSON_WORKSPACE_FOLDER
        .get()
        .clone()
        .into_obj();
    let folder = lean_obj::Shared::new(folder);
    let folders = closure1(move |j| array_from_json(folder.get(), j));
    let trace = inst_from_json_trace();
    let decoders = lean_obj::Shared::new(LArray::<lean_obj::Obj>::from_vec(vec![
        int,
        client_info,
        string,
        init_options,
        capabilities,
        folders,
        trace,
    ]));
    closure1(move |j| {
        let d: Vec<lean_obj::Obj> = decoders.get().iter().cloned().collect();
        from_json_initialize_params(
            d[0].clone(),
            d[1].clone(),
            d[2].clone(),
            d[3].clone(),
            d[4].clone(),
            d[5].clone(),
            d[6].clone(),
            j,
        )
    })
}

/// `Lean.Lsp.RefIdent.instFromJson`: `⟨fromJson?⟩`.
#[lean_obj::lean_export("Lean.Lsp.RefIdent.instFromJson", module = "Lean.Data.Lsp.Internal")]
pub fn ref_ident_inst_from_json() -> lean_obj::Obj {
    closure1(|j| ref_ident_from_json_q(Value::from_obj(j)).into_obj())
}
/// `Lean.Lsp.RefIdent.instToJson`: `⟨toJson⟩`.
#[lean_obj::lean_export("Lean.Lsp.RefIdent.instToJson", module = "Lean.Data.Lsp.Internal")]
pub fn ref_ident_inst_to_json() -> lean_obj::Obj {
    closure1(|i| ref_ident_to_json(&RefIdent::from_obj(i)).into_obj())
}

/// `Lean.Lsp.instLTPosition`: `ltOfOrd` (a proposition: erased).
#[lean_obj::lean_export("Lean.Lsp.instLTPosition", module = "Lean.Data.Lsp.BasicAux")]
pub fn inst_lt_position() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
/// `Lean.Lsp.instLEPosition`: `leOfOrd` (erased).
#[lean_obj::lean_export("Lean.Lsp.instLEPosition", module = "Lean.Data.Lsp.BasicAux")]
pub fn inst_le_position() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
/// `Lean.Lsp.instLTRange`: `ltOfOrd` (erased).
#[lean_obj::lean_export("Lean.Lsp.instLTRange", module = "Lean.Data.Lsp.BasicAux")]
pub fn inst_lt_range() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}
/// `Lean.Lsp.instLERange`: `leOfOrd` (erased).
#[lean_obj::lean_export("Lean.Lsp.instLERange", module = "Lean.Data.Lsp.BasicAux")]
pub fn inst_le_range() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Closure::from_fn` with the `Send + Sync` bound that lean-obj's `from_fn` will get (elab-do's
/// tier-1 fix). A Rust closure crosses threads inside its Lean closure object, and
/// `lean_mark_mt` cannot see what the Rust closure captures, so every Lean value it captures must
/// be a `lean_obj::Shared` (marked multi-threaded when captured).
pub(crate) fn closure_fn(
    arity: usize,
    f: impl Fn(Vec<lean_obj::Obj>) -> lean_obj::Obj + Send + Sync + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn(arity, f)
}

/// `Lean.Lsp.instForInIdDeclsProdStringDeclInfo`'s `forIn` (`deriving ForIn Id` on `Decls :=
/// Std.TreeMap String DeclInfo`; the instance closes over this function): the map's entries in
/// key order as pairs given to `f` with the accumulator, stopping at the first `.done`
/// (`Impl.forInStep` in `Id`), then the step's value.
#[lean_obj::lean_export("Lean.Lsp.instForInIdDeclsProdStringDeclInfo._lam_0", erased = [0], boxed)]
pub fn inst_for_in_id_decls_lam_0(
    decls: &lean_obj::Obj,
    init: lean_obj::Obj,
    f: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Obj;
    let f = lean_obj::closure::Closure::cast_ref(&f);
    // `ForInStep.done b` is constructor 0, `.yield b` constructor 1.
    let mut acc = init;
    let entries: Vec<(Obj, Obj)> =
        slean_rt::containers::tree_map::raw::foldl(decls, Vec::new(), |mut v, k, x| {
            v.push((k.clone(), x.clone()));
            v
        });
    for (k, x) in entries {
        let r = f.apply2(lean_types::Prod::<Obj, Obj>::new(k, x).into_obj(), acc);
        let ctor = r.ctor().expect("ForInStep");
        let (tag, value) = (ctor.tag(), ctor.field(0).clone());
        acc = value;
        if tag == 0 {
            break;
        }
    }
    acc
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_lean_lsp_instforiniddeclsprodstringdeclinfo_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0___boxed" / 4;
        pap fn p_l_lean_option_fromjson_x3f_at_00lean_lsp_instfromjsonshowmessageresponse_spec_0_0() -> lean_obj::closure::Closure = "l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_instFromJsonShowMessageResponse_spec__0" / 1;
        pap fn p_l_lean_option_tojson_at_00lean_lsp_insttojsonshowmessageresponse_spec_0_0() -> lean_obj::closure::Closure = "l_Lean_Option_toJson___at___00Lean_Lsp_instToJsonShowMessageResponse_spec__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instEmptyCollectionDecls", module = "Lean.Data.Lsp.Internal")] pub c_l_lean_lsp_instemptycollectiondecls "Lean.Lsp.instEmptyCollectionDecls" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instEmptyCollectionDecls._aux_1", module = "Lean.Data.Lsp.Internal")] pub c_l_lean_lsp_instemptycollectiondecls_aux_1 "Lean.Lsp.instEmptyCollectionDecls._aux_1" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instEmptyCollectionModuleRefs", module = "Lean.Data.Lsp.Internal")] pub c_l_lean_lsp_instemptycollectionmodulerefs "Lean.Lsp.instEmptyCollectionModuleRefs" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instEmptyCollectionModuleRefs._aux_1", module = "Lean.Data.Lsp.Internal")] pub c_l_lean_lsp_instemptycollectionmodulerefs_aux_1 "Lean.Lsp.instEmptyCollectionModuleRefs._aux_1" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instForInIdDeclsProdStringDeclInfo", module = "Lean.Data.Lsp.Internal")] pub c_l_lean_lsp_instforiniddeclsprodstringdeclinfo "Lean.Lsp.instForInIdDeclsProdStringDeclInfo" = { obj(p_l_lean_lsp_instforiniddeclsprodstringdeclinfo_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instFromJsonShowMessageResponse", module = "Lean.Data.Lsp.Window")] pub c_l_lean_lsp_instfromjsonshowmessageresponse "Lean.Lsp.instFromJsonShowMessageResponse" = {
        obj(p_l_lean_option_fromjson_x3f_at_00lean_lsp_instfromjsonshowmessageresponse_spec_0_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instToJsonShowMessageResponse", module = "Lean.Data.Lsp.Window")] pub c_l_lean_lsp_insttojsonshowmessageresponse "Lean.Lsp.instToJsonShowMessageResponse" = { obj(p_l_lean_option_tojson_at_00lean_lsp_insttojsonshowmessageresponse_spec_0_0()) } }
}
