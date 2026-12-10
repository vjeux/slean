//! Port of `Lean.Server.Completion.ImportCompletion`
//! (`src/Lean/Server/Completion/ImportCompletion.lean`): completion of module names in the
//! header. The functions matching the header's syntax quotations
//! (`isImportNameCompletionRequest`, `isImportCmdCompletionRequest`,
//! `computePartialImportCompletions`) and `collectAvailableImportsFromSrcSearchPath` (a
//! monad-generic directory walk at `StateT`) stay compiled.

use crate::support;
use lean_calls::init::prelude as prelude_calls;
use lean_calls::init::system::io as io_calls;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::data::name_trie as trie_calls;
use lean_calls::lean::server::completion::import_completion as ic_calls;
use lean_calls::lean::util::lake_path as lake_path_calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{ExceptView, Name, PosRaw, TSyntax};
use lean_types::init::system::io::{SpawnArgs, Stdio, StdioConfig};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::lsp::basic_aux::Position;
use lean_types::lean::data::lsp::language_features::{
    CompletionItem, CompletionList, CompletionParams, ResolvableCompletionItemData,
};
use lean_types::lean::data::position::FileMap;
use lean_types::prelude::*;

/// `Lean.Lsp.ImportCompletion.AvailableImports.toImportTrie imports`.
pub fn available_imports_to_import_trie(imports: &LArray<Name>) -> Obj {
    let mut trie = trie_calls::empty();
    for i in imports.iter() {
        trie = trie_calls::insert(trie, i, i.clone());
    }
    trie
}

/// `p + c` for a `String.Pos.Raw` and a character (its UTF-8 size).
fn add_char(p: &PosRaw, c: char) -> PosRaw {
    PosRaw::mk(p.byte_idx().add(&Nat::small(c.len_utf8())))
}

/// `Lean.Lsp.ImportCompletion.isImportCompletionRequest text headerStx params`: whether the
/// completion position is at most two spaces past the header.
pub fn is_import_completion_request(
    text: &FileMap,
    header_stx: &TSyntax,
    params: CompletionParams,
) -> bool {
    let completion_pos = utf16::lsp_pos_to_utf8_pos(
        text,
        params.to_text_document_position_params().position().clone(),
    );
    let raw = header_stx.raw();
    let header_start = prelude_calls::syntax_get_pos_q(raw, false)
        .get()
        .cloned()
        .unwrap_or_else(|| PosRaw::mk(Nat::small(0)));
    let header_end = prelude_calls::syntax_get_tail_pos_q(raw, false)
        .get()
        .cloned()
        .unwrap_or(header_start);
    let bound = add_char(&add_char(&header_end, ' '), ' ');
    completion_pos.byte_idx() <= bound.byte_idx()
}

/// `Lean.Lsp.ImportCompletion.collectAvailableImportsFromLake` (IO): `lake available-imports`'s
/// modules, `none` when it fails.
pub fn collect_available_imports_from_lake() -> Result<LOption<LArray<Name>>, IoError> {
    let lake_path = lake_path_calls::determine_lake_path()?;
    let cfg = StdioConfig::mk(Stdio::Null, Stdio::Piped, Stdio::Piped);
    let spawn_args = SpawnArgs::mk(
        cfg.clone(),
        lake_path.to_string().clone(),
        LArray::from_vec(vec![LString::new("available-imports")]),
        LOption::none(),
        LArray::new(),
        true,
        false,
    );
    let lake_proc = io_calls::spawn(spawn_args)?;
    let out = io_calls::handle_read_to_end(lake_proc.stdout())?;
    let stdout = LString::new(
        out.as_str()
            .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n')),
    );
    let exit_code = io_calls::child_wait(&cfg, &lake_proc)?;
    match exit_code {
        0 => {
            let parsed = lean_calls::lean::data::json::parser::parse(stdout.clone());
            let imports = match parsed.view() {
                ExceptView::Ok { a0: j } => {
                    let r = lean_calls::lean::data::json::from_to_json::basic::array_from_json_q::<
                        Name,
                    >(
                        lean_calls::lean::data::json::from_to_json::basic::INST_FROM_JSON_NAME
                            .get()
                            .clone(),
                        j.clone(),
                    );
                    match r.view() {
                        ExceptView::Ok { a0 } => Some(a0.clone()),
                        _ => None,
                    }
                }
                _ => None,
            };
            match imports {
                Some(imports) => Ok(LOption::some(imports)),
                None => Err(IoError::user_error(LString::new(&format!(
                    "invalid output from `lake available-imports`:\n{}",
                    stdout.as_str()
                )))),
            }
        }
        _ => Ok(LOption::none()),
    }
}

/// `Lean.Lsp.ImportCompletion.collectAvailableImports` (IO): Lake's modules, else those under
/// the source search path.
pub fn collect_available_imports() -> Result<LArray<Name>, IoError> {
    match collect_available_imports_from_lake()?.get() {
        // Lake is not available: walk LEAN_SRC_PATH for an approximation.
        None => ic_calls::collect_available_imports_from_src_search_path(),
        Some(available) => Ok(available.clone()),
    }
}

/// `Lean.Lsp.ImportCompletion.addCompletionItemData uri pos completionList`: every item's
/// `data?` set to the request's document and position (so that resolution is routed).
pub fn add_completion_item_data(
    uri: LString,
    pos: Position,
    completion_list: CompletionList,
) -> CompletionList {
    let data = ResolvableCompletionItemData::mk(uri, pos, LOption::none(), LOption::none());
    let to_json = lean_calls::lean::data::lsp::language_features::INST_TO_JSON_RESOLVABLE_COMPLETION_ITEM_DATA
        .get()
        .clone();
    let j = Json::from_obj(Closure::from_obj(to_json.into_obj()).apply1(data.into_obj()));
    let items: Vec<CompletionItem> = completion_list
        .items()
        .iter()
        .map(|item| item.clone().with_data_q(LOption::some(j.clone())))
        .collect();
    completion_list.with_items(LArray::from_vec(items))
}

fn item(label: LString) -> CompletionItem {
    CompletionItem::mk(
        label,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    )
}

/// `Lean.Lsp.ImportCompletion.find uri pos text headerStx availableImports`: all module names
/// after `import `, `import <module>` items in free header space, else the completions of the
/// partial module name.
pub fn find(
    uri: LString,
    pos: Position,
    text: &FileMap,
    header_stx: TSyntax,
    available_imports: &LArray<Name>,
) -> CompletionList {
    let trie = available_imports_to_import_trie(available_imports);
    let completion_pos = utf16::lsp_pos_to_utf8_pos(text, pos.clone());
    let items: Vec<CompletionItem> =
        if ic_calls::is_import_name_completion_request(header_stx.clone(), &completion_pos) {
            trie_calls::to_array::<Name>(trie)
                .iter()
                .map(|n| item(support::name_to_string(n)))
                .collect()
        } else if ic_calls::is_import_cmd_completion_request(header_stx.clone(), &completion_pos) {
            trie_calls::to_array::<Name>(trie)
                .iter()
                .map(|n| {
                    item(LString::new(&format!(
                        "import {}",
                        support::name_to_string(n).as_str()
                    )))
                })
                .collect()
        } else {
            ic_calls::compute_partial_import_completions(header_stx, &completion_pos, trie)
                .iter()
                .map(|n| item(support::name_to_string(n)))
                .collect()
        };
    add_completion_item_data(uri, pos, CompletionList::mk(false, LArray::from_vec(items)))
}

/// `Lean.Lsp.ImportCompletion.computeCompletions uri pos text headerStx` (IO).
pub fn compute_completions(
    uri: LString,
    pos: Position,
    text: &FileMap,
    header_stx: TSyntax,
) -> Result<CompletionList, IoError> {
    let available_imports = collect_available_imports()?;
    let completion_list = find(
        uri.clone(),
        pos.clone(),
        text,
        header_stx,
        &available_imports,
    );
    Ok(add_completion_item_data(uri, pos, completion_list))
}
