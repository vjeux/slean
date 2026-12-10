//! Port of `Lean.Server.Utils` (`src/Lean/Server/Utils.lean`): stream combinators, document
//! metadata and edits, notification builders and the module/URI mapping. The derived
//! `Inhabited DocumentMeta` stays compiled.

use lean_calls::init::data::string::basic as string_calls;
use lean_calls::init::data::string::extra as string_extra;
use lean_calls::init::system::file_path as file_path_calls;
use lean_calls::init::system::io as io_calls;
use lean_calls::init::system::uri as uri_calls;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::data::position as position_calls;
use lean_calls::lean::util::path as path_calls;
use lean_obj::closure::{Closure, decode_est_out, est_out};
use lean_obj::{Int, LArray, LString, LeanLazy, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Name, NameView, PosRaw};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json_rpc::{Notification, Request, RequestID};
use lean_types::lean::data::lsp::basic::{
    ApplyWorkspaceEditParams, VersionedTextDocumentIdentifier,
};
use lean_types::lean::data::lsp::basic_aux::Range;
use lean_types::lean::data::lsp::diagnostics::{DiagnosticWith, PublishDiagnosticsParams};
use lean_types::lean::data::lsp::extra::{
    LeanFileProgressKind, LeanFileProgressParams, LeanFileProgressProcessingInfo,
};
use lean_types::lean::data::lsp::text_sync::{
    TextDocumentContentChangeEvent, TextDocumentContentChangeEventView,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::lean::syntax::Range as SyntaxRange;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

/// The world token an `IO` action is applied to.
fn world() -> Obj {
    Obj::boxed(0)
}

/// Runs the `IO` action closure `f` on `args`: its result or its exception.
fn run_io(f: &Obj, mut args: Vec<Obj>) -> Result<Obj, Obj> {
    args.push(world());
    decode_est_out(Closure::from_obj(f.clone()).apply(args))
}

/// `Lean.IO.throwServerError err`: `throw (userError err)`.
pub fn throw_server_error(err: LString) -> Result<Obj, IoError> {
    Err(IoError::user_error(err))
}

/// `Lean.IO.FS.Stream.chainRight a b flushEagerly`: writes go to `a`; reads from `a` are also
/// written to `b` (`a | tee b`).
pub fn chain_right(a: Stream, b: Stream, flush_eagerly: bool) -> Stream {
    let (sa, sb) = (Shared::new(a.clone()), Shared::new(b));
    let flush = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(1, move |_| {
            est_out(run_io(sa.get().flush(), vec![]).and_then(|_| run_io(sb.get().flush(), vec![])))
        })
    };
    let read = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(2, move |args| {
            let sz = args.into_iter().next().unwrap();
            est_out((|| {
                let bs = run_io(sa.get().read(), vec![sz])?;
                run_io(sb.get().write(), vec![bs.clone()])?;
                if flush_eagerly {
                    run_io(sb.get().flush(), vec![])?;
                }
                Ok(bs)
            })())
        })
    };
    let get_line = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(1, move |_| {
            est_out((|| {
                let ln = run_io(sa.get().get_line(), vec![])?;
                run_io(sb.get().put_str(), vec![ln.clone()])?;
                if flush_eagerly {
                    run_io(sb.get().flush(), vec![])?;
                }
                Ok(ln)
            })())
        })
    };
    a.with_flush(flush.into_obj())
        .with_read(read.into_obj())
        .with_get_line(get_line.into_obj())
}

/// `Lean.IO.FS.Stream.chainLeft a b flushEagerly`: writes go to `a`, then `b` (`tee a | b`);
/// everything else is `b`'s.
pub fn chain_left(a: Stream, b: Stream, flush_eagerly: bool) -> Stream {
    let (sa, sb) = (Shared::new(a), Shared::new(b.clone()));
    let flush = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(1, move |_| {
            est_out(run_io(sa.get().flush(), vec![]).and_then(|_| run_io(sb.get().flush(), vec![])))
        })
    };
    let write = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(2, move |args| {
            let bs = args.into_iter().next().unwrap();
            est_out((|| {
                run_io(sa.get().write(), vec![bs.clone()])?;
                if flush_eagerly {
                    run_io(sa.get().flush(), vec![])?;
                }
                run_io(sb.get().write(), vec![bs])
            })())
        })
    };
    let put_str = {
        let (sa, sb) = (sa.clone(), sb.clone());
        Closure::from_fn(2, move |args| {
            let s = args.into_iter().next().unwrap();
            est_out((|| {
                run_io(sa.get().put_str(), vec![s.clone()])?;
                if flush_eagerly {
                    run_io(sa.get().flush(), vec![])?;
                }
                run_io(sb.get().put_str(), vec![s])
            })())
        })
    };
    b.with_flush(flush.into_obj())
        .with_write(write.into_obj())
        .with_put_str(put_str.into_obj())
}

/// `Lean.IO.FS.Stream.withPrefix a pre`: every write to `a` prefixed with `pre`.
pub fn with_prefix(a: Stream, pre: LString) -> Stream {
    let sa = Shared::new(a.clone());
    let pre = Shared::new(pre);
    let write = {
        let (sa, pre) = (sa.clone(), pre.clone());
        Closure::from_fn(2, move |args| {
            let bs = args.into_iter().next().unwrap();
            est_out((|| {
                run_io(sa.get().put_str(), vec![pre.get().clone().into_obj()])?;
                run_io(sa.get().write(), vec![bs])
            })())
        })
    };
    let put_str = {
        let (sa, pre) = (sa.clone(), pre.clone());
        Closure::from_fn(2, move |args| {
            let s = LString::from_obj(args.into_iter().next().unwrap());
            let s = pre.get().clone().append(s.as_str());
            est_out(run_io(sa.get().put_str(), vec![s.into_obj()]))
        })
    };
    a.with_write(write.into_obj())
        .with_put_str(put_str.into_obj())
}

/// `Lean.Server.DocumentMeta.mkInputContext doc`: the document's text, with the path of its URI
/// (or the URI itself) as the file name.
pub fn document_meta_mk_input_context(doc: DocumentMeta) -> InputContext {
    let file_name = match uri_calls::file_uri_to_path_q(doc.uri().clone()).get() {
        Some(p) => FilePathApi::to_string(p).clone(),
        None => doc.uri().clone(),
    };
    let text = doc.text().clone();
    let input = text.source().clone();
    let end_pos = PosRaw::mk(Nat::small(input.as_bytes().len()));
    InputContext::mk(input, file_name, text, end_pos)
}

/// `Lean.Server.replaceLspRange text r newText`: `text` with the range `r` (LSP UTF-16
/// positions) replaced by `newText` (line endings normalized).
pub fn replace_lsp_range(text: &FileMap, r: Range, new_text: &LString) -> FileMap {
    let start = utf16::lsp_pos_to_utf8_pos(text, r.start().clone());
    let end = utf16::lsp_pos_to_utf8_pos(text, r.end().clone());
    let src = text.source();
    let pre = string_calls::raw_extract(src, &PosRaw::mk(Nat::small(0)), &start);
    let post = string_calls::raw_extract(src, &end, &PosRaw::mk(Nat::small(src.as_bytes().len())));
    let s = pre
        .append(string_extra::crlf_to_lf(new_text).as_str())
        .append(post.as_str());
    position_calls::to_file_map(s)
}

/// `Lean.Server.applyDocumentChange oldText change`.
pub fn apply_document_change(
    old_text: &FileMap,
    change: TextDocumentContentChangeEvent,
) -> FileMap {
    match change.view() {
        TextDocumentContentChangeEventView::RangeChange { range, text } => {
            replace_lsp_range(old_text, range.clone(), text)
        }
        TextDocumentContentChangeEventView::FullChange { text } => {
            position_calls::to_file_map(string_extra::crlf_to_lf(text))
        }
        _ => unreachable!(),
    }
}

/// `Lean.Server.foldDocumentChanges changes oldText`.
pub fn fold_document_changes(
    changes: &LArray<TextDocumentContentChangeEvent>,
    old_text: FileMap,
) -> FileMap {
    changes
        .iter()
        .fold(old_text, |t, c| apply_document_change(&t, c.clone()))
}

/// `Lean.Server.mkPublishDiagnosticsNotification m diagnostics isIncremental`.
pub fn mk_publish_diagnostics_notification(
    m: DocumentMeta,
    diagnostics: LArray<DiagnosticWith<LString>>,
    is_incremental: LOption<Boxed<bool>>,
) -> Notification<PublishDiagnosticsParams> {
    static METHOD: LeanLazy<LString> =
        LeanLazy::new(|| LString::new("textDocument/publishDiagnostics"));
    let param = PublishDiagnosticsParams::mk(
        m.uri().clone(),
        LOption::some(Int::of_nat(m.version())),
        is_incremental,
        diagnostics,
    );
    Notification::mk(METHOD.get().clone(), param)
}

/// `Lean.Server.mkFileProgressNotification m processing`.
pub fn mk_file_progress_notification(
    m: &DocumentMeta,
    processing: LArray<LeanFileProgressProcessingInfo>,
) -> Notification<LeanFileProgressParams> {
    static METHOD: LeanLazy<LString> = LeanLazy::new(|| LString::new("$/lean/fileProgress"));
    let doc =
        VersionedTextDocumentIdentifier::mk(m.uri().clone(), LOption::some(m.version().clone()));
    Notification::mk(
        METHOD.get().clone(),
        LeanFileProgressParams::mk(doc, processing),
    )
}

/// `Lean.Server.mkFileProgressAtPosNotification m pos kind`: processing from `pos` to the end.
pub fn mk_file_progress_at_pos_notification(
    m: DocumentMeta,
    pos: &PosRaw,
    kind: LeanFileProgressKind,
) -> Notification<LeanFileProgressParams> {
    let text = m.text();
    let end = PosRaw::mk(Nat::small(text.source().as_bytes().len()));
    let range = Range::mk(
        utf16::utf8_pos_to_lsp_pos(text.clone(), pos),
        utf16::utf8_pos_to_lsp_pos(text.clone(), &end),
    );
    let info = LeanFileProgressProcessingInfo::mk(range, kind);
    mk_file_progress_notification(&m, LArray::from_vec(vec![info]))
}

/// `Lean.Server.mkFileProgressDoneNotification m`: no processing left.
pub fn mk_file_progress_done_notification(
    m: &DocumentMeta,
) -> Notification<LeanFileProgressParams> {
    mk_file_progress_notification(m, LArray::new())
}

/// `Lean.Server.mkApplyWorkspaceEditRequest params`.
pub fn mk_apply_workspace_edit_request(
    params: ApplyWorkspaceEditParams,
) -> Request<ApplyWorkspaceEditParams> {
    static METHOD: LeanLazy<LString> = LeanLazy::new(|| LString::new("workspace/applyEdit"));
    static ID: LeanLazy<RequestID> =
        LeanLazy::new(|| RequestID::str(LString::new("workspace/applyEdit")));
    Request::mk(ID.get().clone(), METHOD.get().clone(), params)
}

/// `Lean.Server.externalUriToName uri`: `` `external:<uri> `` as a one-component name.
pub fn external_uri_to_name(uri: &LString) -> Name {
    let s = format!("external:{}", uri.as_str());
    Name::str(Name::anonymous(), LString::new(&s))
}

/// `Lean.Server.externalNameToUri? name`: the URI of a name made by `externalUriToName`.
pub fn external_name_to_uri_q(name: Name) -> LOption<LString> {
    let NameView::Str { pre, str: s, .. } = name.view() else {
        return LOption::none();
    };
    if !matches!(pre.view(), NameView::Anonymous) {
        return LOption::none();
    }
    match s.as_str().strip_prefix("external:") {
        Some(uri) => LOption::some(LString::new(uri)),
        None => LOption::none(),
    }
}

/// `Lean.Server.documentUriFromModule? modName`: the URI of the module's source in the source
/// search path, symlinks resolved; `none` when the file is gone.
pub fn document_uri_from_module_q(mod_name: Name) -> Result<LOption<LString>, IoError> {
    if let Some(uri) = external_name_to_uri_q(mod_name.clone()).get() {
        return Ok(LOption::some(uri.clone()));
    }
    let sp = path_calls::get_src_search_path()?;
    static LEAN: LeanLazy<LString> = LeanLazy::new(|| LString::new("lean"));
    let Some(path) = path_calls::find_module_with_ext(sp, LEAN.get(), mod_name)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    // Resolve symlinks (such as `src` in the build dir) so that files are opened in the right
    // folder.
    let path = io_calls::real_path(path)?;
    Ok(LOption::some(uri_calls::path_to_uri(path)))
}

/// `Lean.Server.moduleFromDocumentUri uri`: the module the URI's file is in the source search
/// path, or `` `external:<uri> ``.
pub fn module_from_document_uri(uri: LString) -> Result<Name, IoError> {
    let Some(path) = uri_calls::file_uri_to_path_q(uri.clone()).get().cloned() else {
        return Ok(external_uri_to_name(&uri));
    };
    let is_lean = file_path_calls::extension(path.clone())
        .get()
        .is_some_and(|e| e.as_str() == "lean");
    if !is_lean {
        return Ok(external_uri_to_name(&uri));
    }
    let sp = path_calls::get_src_search_path()?;
    match path_calls::search_module_name_of_file_name(path, &sp)?.get() {
        Some(m) => Ok(m.clone()),
        None => Ok(external_uri_to_name(&uri)),
    }
}

/// `Lean.Syntax.Range.toLspRange text r`.
pub fn syntax_range_to_lsp_range(text: FileMap, r: SyntaxRange) -> Range {
    Range::mk(
        utf16::utf8_pos_to_lsp_pos(text.clone(), r.start()),
        utf16::utf8_pos_to_lsp_pos(text, r.stop()),
    )
}

#[allow(dead_code)]
fn _unused(_: Nat) {}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Server.instInhabitedDocumentMeta.default` (`deriving Inhabited`).
pub fn inst_inhabited_document_meta_default() -> lean_types::lean::server::utils::DocumentMeta {
    use lean_types::lean::server::utils::{DocumentMeta, DocumentMetaApi as _};
    DocumentMeta::mk(
        lean_obj::LString::new(""),
        lean_types::init::prelude::Name::anonymous(),
        lean_obj::Nat::small(0),
        lean_calls::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        lean_types::lean::data::lsp::extra::DependencyBuildMode::from_repr(0),
    )
}

/// `Lean.Server.instInhabitedDocumentMeta`.
pub fn inst_inhabited_document_meta()
-> lean_types::init::prelude::Inhabited<lean_types::lean::server::utils::DocumentMeta> {
    lean_types::init::prelude::Inhabited::from_obj(lean_obj::Value::into_obj(
        inst_inhabited_document_meta_default(),
    ))
}
