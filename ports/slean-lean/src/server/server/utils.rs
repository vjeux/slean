//! Port of `Lean.Server.Utils` (`src/Lean/Server/Utils.lean`): stream combinators, document
//! metadata and edits, notification builders and the module/URI mapping. The derived
//! `Inhabited DocumentMeta` is lean-derive's.

use crate::env::resolve_name::NameKey;
use lean_obj::closure::{Closure, decode_est_out, est_out};
use lean_obj::{Int, LArray, LString, LeanLazy, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Name, NameView, PosRaw};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json_rpc::Notification;
use lean_types::lean::data::lsp::basic::VersionedTextDocumentIdentifier;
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
use lean_types::{Boxed, List, Option as LOption};

/// The world token an `IO` action is applied to.
fn world() -> Obj {
    Obj::boxed(0)
}

/// Runs the `IO` action closure `f` on `args`: its result or its exception.
fn run_io(f: &Obj, mut args: Vec<Obj>) -> Result<Obj, Obj> {
    args.push(world());
    decode_est_out(Closure::from_obj(f.clone()).into_apply(args))
}

/// `Lean.IO.throwServerError err`: `throw (userError err)`.
#[lean_obj::lean_export("Lean.IO.throwServerError", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn throw_server_error(err: LString) -> Result<Obj, IoError> {
    Err(IoError::user_error(err))
}

/// `Lean.IO.FS.Stream.withPrefix a pre`: every write to `a` prefixed with `pre`.
pub fn with_prefix(a: Stream, pre: LString) -> Stream {
    let sa = Shared::new(a.clone());
    let pre = Shared::new(pre);
    let write = {
        let (sa, pre) = (sa.clone(), pre.clone());
        crate::server::support::closure_fn(2, move |args| {
            let bs = args.into_iter().next().unwrap();
            est_out((|| {
                run_io(sa.get().put_str(), vec![pre.get().clone().into_obj()])?;
                run_io(sa.get().write(), vec![bs])
            })())
        })
    };
    let put_str = {
        let (sa, pre) = (sa.clone(), pre.clone());
        crate::server::support::closure_fn(2, move |args| {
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
    let file_name = match slean_init::system::init::system::uri::file_uri_to_path_q(
        lean_obj::LString::clone(doc.uri()),
    )
    .get()
    {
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
    let start = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(text, r.start().clone());
    let end = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(text, r.end().clone());
    let src = text.source();
    let pre = slean_rt::string::utf8_extract(
        src,
        ::lean_obj::retype_ref(&PosRaw::mk(Nat::small(0))),
        ::lean_obj::retype_ref(&start),
    );
    let post = slean_rt::string::utf8_extract(
        src,
        ::lean_obj::retype_ref(&end),
        ::lean_obj::retype_ref(&PosRaw::mk(Nat::small(src.as_bytes().len()))),
    );
    let s = pre
        .append(
            slean_init::core_data::init::data::string::extra::string_crlf_to_lf(new_text).as_str(),
        )
        .append(post.as_str());
    crate::data::data::position::string_to_file_map(s)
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
            crate::data::data::position::string_to_file_map(
                slean_init::core_data::init::data::string::extra::string_crlf_to_lf(text),
            )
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
        crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), pos),
        crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), &end),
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

/// spec 042 FR5: a run of lookups of modules' sources in the source search path `sp` ([`with_source_lookups`]), and the
/// URI of each that it has asked for so far.
struct SourceLookups {
    sp: List<FilePath>,
    uris: std::collections::HashMap<NameKey, LOption<LString>>,
}

thread_local! {
    static SOURCE_LOOKUPS: std::cell::RefCell<Option<SourceLookups>> =
        const { std::cell::RefCell::new(None) };
}

/// spec 042 FR5: runs `f` with each module's source looked up once ([`document_uri_from_module_q`]), in the source search
/// path `sp`: loading the search path's `.ilean` files asks for each one's module and for its imports, about 100,000 times
/// for Mathlib's 9,117, and each time every package's directory is asked for the module.
pub fn with_source_lookups<T>(sp: List<FilePath>, f: impl FnOnce() -> T) -> T {
    let run = SourceLookups {
        sp,
        uris: Default::default(),
    };
    let _run = slean_base::scoped::replace(&SOURCE_LOOKUPS, Some(run));
    f()
}

/// `Lean.Server.documentUriFromModule? modName`: the URI of the module's source in the source
/// search path, symlinks resolved; `none` when the file is gone.
pub fn document_uri_from_module_q(mod_name: Name) -> Result<LOption<LString>, IoError> {
    if let Some(uri) = external_name_to_uri_q(mod_name.clone()).get() {
        return Ok(LOption::some(uri.clone()));
    }
    let key = NameKey(mod_name.clone());
    let run = SOURCE_LOOKUPS.with(|s| {
        let s = s.borrow();
        s.as_ref()
            .map(|run| (run.sp.clone(), run.uris.get(&key).cloned()))
    });
    let sp = match run {
        Some((_, Some(uri))) => return Ok(uri),
        Some((sp, None)) => sp,
        None => crate::data::util::path::get_src_search_path()?,
    };
    static LEAN: LeanLazy<LString> = LeanLazy::new(|| LString::new("lean"));
    let path = crate::data::util::path::find_module_with_ext(sp, LEAN.get(), mod_name)?;
    // Resolve symlinks (such as `src` in the build dir) so that files are opened in the right
    // folder.
    let path = path.get().cloned();
    let path = path.map(lean_types::externs::init::system::io::real_path);
    let uri = LOption::from_option(
        path.transpose()?
            .map(slean_init::system::init::system::uri::path_to_uri),
    );
    SOURCE_LOOKUPS.with(|s| {
        if let Some(run) = s.borrow_mut().as_mut() {
            run.uris.insert(key, uri.clone());
        }
    });
    Ok(uri)
}

/// `Lean.Server.moduleFromDocumentUri uri`: the module the URI's file is in the source search
/// path, or `` `external:<uri> ``.
pub fn module_from_document_uri(uri: LString) -> Result<Name, IoError> {
    let Some(path) =
        slean_init::system::init::system::uri::file_uri_to_path_q(lean_obj::LString::clone(&uri))
            .get()
            .cloned()
    else {
        return Ok(external_uri_to_name(&uri));
    };
    let is_lean = slean_init::system::init::system::file_path::extension(path.clone())
        .get()
        .is_some_and(|e| e.as_str() == "lean");
    if !is_lean {
        return Ok(external_uri_to_name(&uri));
    }
    let sp = crate::data::util::path::get_src_search_path()?;
    match crate::data::util::path::search_module_name_of_file_name(path, &sp)?.get() {
        Some(m) => Ok(m.clone()),
        None => Ok(external_uri_to_name(&uri)),
    }
}

/// `Lean.Syntax.Range.toLspRange text r`.
pub fn syntax_range_to_lsp_range(text: FileMap, r: SyntaxRange) -> Range {
    Range::mk(
        crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text.clone(), r.start()),
        crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text, r.stop()),
    )
}

#[allow(dead_code)]
fn _unused(_: Nat) {}

// The module's constants and instances, built here (spec 002 FR16).
