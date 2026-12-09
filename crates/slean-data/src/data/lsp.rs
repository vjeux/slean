//! Lean/Data/Lsp (explicit code): the `WorkspaceEdit` builders (Basic), the client capability
//! queries (Capabilities), `DiagnosticWith.fullRange` (Diagnostics), reference identifiers and
//! declaration ranges (Internal), and the diagnostics normalization and merging of the test
//! client (Ipc). Derived instances, the hand-written instances and the IO functions stay Lean's.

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
    RefIdentApi, RefIdentJsonRepr, RefIdentJsonReprApi, RefIdentJsonReprView, RefIdentView,
};
use lean_types::lean::server::rpc::basic::RpcWireFormat;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};

type LOption<T> = lean_types::Option<T>;

// ----- Basic -----

/// `WorkspaceEdit.ofTextDocumentEdit e`.
pub fn workspace_edit_of_text_document_edit(e: TextDocumentEdit) -> WorkspaceEdit {
    WorkspaceEdit::mk(
        LOption::none(),
        LOption::some(LArray::from_vec(vec![DocumentChange::edit(e)])),
        LOption::none(),
    )
}
/// `WorkspaceEdit.ofTextEdit doc te`.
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
pub fn incremental_diagnostic_support(c: &ClientCapabilities) -> bool {
    lean_flag(c, |l| l.incremental_diagnostic_support_q())
}
/// `ClientCapabilities.silentDiagnosticSupport c`.
pub fn silent_diagnostic_support(c: &ClientCapabilities) -> bool {
    lean_flag(c, |l| l.silent_diagnostic_support_q())
}
/// `ClientCapabilities.rpcWireFormat c`: `.v0` unless the client says otherwise.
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
pub fn diagnostic_full_range(d: &DiagnosticWith<lean_obj::Obj>) -> Range {
    full_range(d)
}

// ----- Internal -----

/// `RefIdent.toJsonRepr id`.
pub fn ref_ident_to_json_repr(id: RefIdent) -> RefIdentJsonRepr {
    match id.view() {
        RefIdentView::Const {
            module_name,
            ident_name,
        } => RefIdentJsonRepr::c(module_name.clone(), ident_name.clone()),
        RefIdentView::Fvar { module_name, id } => {
            RefIdentJsonRepr::f(module_name.clone(), id.clone())
        }
        _ => unreachable!("RefIdent has two constructors"),
    }
}
/// `RefIdent.fromJsonRepr repr`.
pub fn ref_ident_from_json_repr(r: RefIdentJsonRepr) -> RefIdent {
    match r.view() {
        RefIdentJsonReprView::C { m, n } => RefIdent::r#const(m.clone(), n.clone()),
        RefIdentJsonReprView::F { m, i } => RefIdent::fvar(m.clone(), i.clone()),
        _ => unreachable!("RefIdentJsonRepr has two constructors"),
    }
}
fn line0(p: &lean_types::lean::data::position::Position) -> Nat {
    use lean_types::lean::data::position::PositionApi as _;
    p.line().sub(&Nat::small(1))
}
/// `DeclInfo.ofDeclarationRanges r`: 0-based lines, UTF-16 characters.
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
pub fn decl_info_range(i: &DeclInfo) -> Range {
    range(
        i.range_start_pos_line(),
        i.range_start_pos_character(),
        i.range_end_pos_line(),
        i.range_end_pos_character(),
    )
}
/// `DeclInfo.selectionRange i`.
pub fn decl_info_selection_range(i: &DeclInfo) -> Range {
    range(
        i.selection_range_start_pos_line(),
        i.selection_range_start_pos_character(),
        i.selection_range_end_pos_line(),
        i.selection_range_end_pos_character(),
    )
}
/// `RefInfo.Location.mk range parentDecl?`: the parent as `""` when absent.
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
pub fn ref_location_range(l: &RefLocation) -> Range {
    range(
        l.start_pos_line(),
        l.start_pos_character(),
        l.end_pos_line(),
        l.end_pos_character(),
    )
}
/// `RefInfo.Location.parentDecl? l`.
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
pub fn is_lean3_request(s: LString) -> bool {
    use lean_types::init::prelude::ExceptView;
    let j = crate::data::json_parse::parse(s);
    let ExceptView::Ok { a0: j } = j.view() else {
        return false;
    };
    let ok = |k: &str| {
        matches!(
            crate::data::json::get_obj_val_q(j.clone(), &LString::new(k)).view(),
            ExceptView::Ok { .. }
        )
    };
    ok("command") && ok("seq_num")
}
