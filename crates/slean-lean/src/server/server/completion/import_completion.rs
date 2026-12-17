//! Port of `Lean.Server.Completion.ImportCompletion`
//! (`src/Lean/Server/Completion/ImportCompletion.lean`): completion of module names in the
//! header.

use crate::server::support;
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
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.AvailableImports.toImportTrie", boxed)]
pub fn available_imports_to_import_trie(imports: &LArray<Name>) -> Obj {
    let mut trie = crate::data::data::name_trie::empty();
    for i in imports.iter() {
        trie = crate::data::data::name_trie::insert(
            trie,
            i,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(i.clone())),
        );
    }
    trie
}

/// `p + c` for a `String.Pos.Raw` and a character (its UTF-8 size).
fn add_char(p: &PosRaw, c: char) -> PosRaw {
    PosRaw::mk(p.byte_idx().add(&Nat::small(c.len_utf8())))
}

/// `Lean.Lsp.ImportCompletion.isImportCompletionRequest text headerStx params`: whether the
/// completion position is at most two spaces past the header.
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.isImportCompletionRequest", boxed)]
pub fn is_import_completion_request(
    text: &FileMap,
    header_stx: &TSyntax,
    params: CompletionParams,
) -> bool {
    let completion_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(
        text,
        params.to_text_document_position_params().position().clone(),
    );
    let raw = header_stx.raw();
    let header_start = slean_init::core_data::init::prelude::syntax_get_pos_q(raw, false)
        .get()
        .cloned()
        .unwrap_or_else(|| PosRaw::mk(Nat::small(0)));
    let header_end = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(raw, false)
        .get()
        .cloned()
        .unwrap_or(header_start);
    let bound = add_char(&add_char(&header_end, ' '), ' ');
    completion_pos.byte_idx() <= bound.byte_idx()
}

/// `Lean.Lsp.ImportCompletion.collectAvailableImportsFromLake` (IO): `lake available-imports`'s
/// modules, `none` when it fails.
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.collectAvailableImportsFromLake", io, boxed)]
pub fn collect_available_imports_from_lake() -> Result<LOption<LArray<Name>>, IoError> {
    let lake_path = crate::data::util::misc::determine_lake_path()?;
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
    let lake_proc = lean_types::externs::init::system::io::spawn(spawn_args)?;
    let out = slean_init::system::init::system::io::handle_read_to_end(lake_proc.stdout())?;
    let stdout = LString::new(
        out.as_str()
            .trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n')),
    );
    let exit_code = lean_types::externs::init::system::io::child_wait(&cfg, &lake_proc)?;
    match exit_code {
        0 => {
            let parsed = crate::data::data::json_parse::parse(stdout.clone());
            let imports = match parsed.view() {
                ExceptView::Ok { a0: j } => {
                    let r = crate::data::data::json_from_to::array_from_json_q_as::<
                        Name,
                    >(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_NAME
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
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.collectAvailableImports", io, boxed)]
pub fn collect_available_imports() -> Result<LArray<Name>, IoError> {
    match collect_available_imports_from_lake()?.get() {
        // Lake is not available: walk LEAN_SRC_PATH for an approximation.
        None => collect_available_imports_from_src_search_path(),
        Some(available) => Ok(available.clone()),
    }
}

/// `Lean.Lsp.ImportCompletion.addCompletionItemData uri pos completionList`: every item's
/// `data?` set to the request's document and position (so that resolution is routed).
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.addCompletionItemData")]
pub fn add_completion_item_data(
    uri: LString,
    pos: Position,
    completion_list: CompletionList,
) -> CompletionList {
    let data = ResolvableCompletionItemData::mk(uri, pos, LOption::none(), LOption::none());
    let to_json = crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_RESOLVABLE_COMPLETION_ITEM_DATA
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
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.find", boxed)]
pub fn find(
    uri: LString,
    pos: Position,
    text: &FileMap,
    header_stx: TSyntax,
    available_imports: &LArray<Name>,
) -> CompletionList {
    let trie = available_imports_to_import_trie(available_imports);
    let completion_pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(text, pos.clone());
    let items: Vec<CompletionItem> =
        if is_import_name_completion_request(header_stx.clone(), &completion_pos) {
            lean_obj::retype::<_, lean_obj::LArray<Name>>(crate::data::data::name_trie::to_array(
                lean_obj::Value::into_obj(trie),
            ))
            .iter()
            .map(|n| item(support::name_to_string(n)))
            .collect()
        } else if is_import_cmd_completion_request(header_stx.clone(), &completion_pos) {
            lean_obj::retype::<_, lean_obj::LArray<Name>>(crate::data::data::name_trie::to_array(
                lean_obj::Value::into_obj(trie),
            ))
            .iter()
            .map(|n| {
                item(LString::new(&format!(
                    "import {}",
                    support::name_to_string(n).as_str()
                )))
            })
            .collect()
        } else {
            compute_partial_import_completions(header_stx, &completion_pos, trie)
                .iter()
                .map(|n| item(support::name_to_string(n)))
                .collect()
        };
    add_completion_item_data(uri, pos, CompletionList::mk(false, LArray::from_vec(items)))
}

/// `Lean.Lsp.ImportCompletion.computeCompletions uri pos text headerStx` (IO).
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.computeCompletions", io, boxed)]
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

// ## The header's syntax (the quotation patterns `(Parser.Module.header| $[module]? $[prelude]?
// $importsStx*)` and `(Parser.Module.«import»| $[public]? $[meta]? import $[all]? $importId
// $[.%$trailingDotTk?$_]?)`, matched as compiled Lean matches them)

fn module_kind(k: &str) -> Name {
    support::name(&["Lean", "Parser", "Module", k])
}

/// `$[k]?`: an absent optional, or one node of kind `Lean.Parser.Module.k`.
fn optional_of_kind(stx: &lean_types::init::prelude::Syntax, k: &str) -> bool {
    slean_init::core_data::init::meta::defs::syntax_is_none(stx)
        || (slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(1))
            && slean_init::core_data::init::prelude::syntax_is_of_kind(
                slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0)),
                &module_kind(k),
            ))
}

/// The header's imports, when `headerStx` matches the header pattern.
fn header_imports(header_stx: &TSyntax) -> Option<LArray<lean_types::init::prelude::Syntax>> {
    let stx = header_stx.raw();
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &module_kind("header"))
    {
        return None;
    }
    let arg = |i: usize| slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i));
    if !optional_of_kind(&arg(0), "moduleTk") || !optional_of_kind(&arg(1), "prelude") {
        return None;
    }
    Some(slean_init::core_data::init::prelude::syntax_get_args(&arg(
        2,
    )))
}

fn tail_pos(stx: &lean_types::init::prelude::Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
}

/// `Lean.Lsp.ImportCompletion.isImportNameCompletionRequest headerStx completionPos`: whether
/// the position is one space past an import's keywords whose module name is missing.
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.isImportNameCompletionRequest", boxed)]
pub fn is_import_name_completion_request(header_stx: TSyntax, completion_pos: &PosRaw) -> bool {
    let Some(imports) = header_imports(&header_stx) else {
        return false;
    };
    imports.iter().any(|import_stx| {
        // `importStx[0]` is `private`?, `importStx[1]` is `meta`?.
        let arg = |i: usize| {
            slean_init::core_data::init::prelude::syntax_get_arg(import_stx, &Nat::small(i))
        };
        let import_cmd = arg(2);
        let all_tk_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(3))
            .get()
            .cloned();
        let import_id = arg(4);
        let keywords_tail_pos = all_tk_q
            .and_then(|t| tail_pos(&t))
            .or_else(|| tail_pos(&import_cmd));
        slean_init::core_data::init::prelude::syntax_is_missing(&import_id)
            && keywords_tail_pos
                .is_some_and(|p| completion_pos.byte_idx() == &p.byte_idx().add(&Nat::small(1)))
    })
}

/// `Lean.Lsp.ImportCompletion.isImportCmdCompletionRequest headerStx completionPos`: whether
/// the position is in free space of the header (inside no import's argument).
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.isImportCmdCompletionRequest", boxed)]
pub fn is_import_cmd_completion_request(header_stx: TSyntax, completion_pos: &PosRaw) -> bool {
    let Some(imports) = header_imports(&header_stx) else {
        return false;
    };
    !imports.iter().any(|import_stx| {
        slean_init::core_data::init::prelude::syntax_get_args(import_stx)
            .iter()
            .any(|arg| {
                let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(arg, false)
                    .get()
                    .cloned();
                let tail = tail_pos(arg);
                match (pos, tail) {
                    (Some(pos), Some(tail)) => {
                        pos.byte_idx() <= completion_pos.byte_idx()
                            && completion_pos.byte_idx() <= tail.byte_idx()
                    }
                    _ => false,
                }
            })
    })
}

/// `unreachable!` in `computePartialImportCompletions` (an import not matching its pattern):
/// Lean's panic message, then the default (`none`).
fn unreachable_import() -> Option<(Name, LString)> {
    let _: LOption<Obj> = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(LOption::none()),
        LString::new(
            "PANIC at Lean.Lsp.ImportCompletion.computePartialImportCompletions Lean.Server.Completion.ImportCompletion:60:10: unreachable code has been reached",
        ),
    );
    None
}

/// The complete prefix and the incomplete suffix of the module name `completionPos` ends, in
/// one import.
fn partial_import_at(
    import_stx: &lean_types::init::prelude::Syntax,
    completion_pos: &PosRaw,
) -> Option<(Name, LString)> {
    use lean_types::init::prelude::NameView;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        import_stx.clone(),
        &module_kind("import"),
    ) {
        return unreachable_import();
    }
    let arg =
        |i: usize| slean_init::core_data::init::prelude::syntax_get_arg(import_stx, &Nat::small(i));
    if !optional_of_kind(&arg(0), "public")
        || !optional_of_kind(&arg(1), "meta")
        || !optional_of_kind(&arg(3), "all")
    {
        return unreachable_import();
    }
    let import_id = arg(4);
    let trailing = arg(5);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&trailing) {
        let tail = tail_pos(&import_id)?;
        if tail.byte_idx() != completion_pos.byte_idx() {
            return None;
        }
        return match slean_init::core_data::init::prelude::syntax_get_id(&import_id).view() {
            NameView::Str { pre, str } => Some((pre.clone(), str.clone())),
            _ => None,
        };
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(trailing.clone(), &Nat::small(2))
    {
        return unreachable_import();
    }
    let trailing_dot_tk =
        slean_init::core_data::init::prelude::syntax_get_arg(&trailing, &Nat::small(0));
    let tail = tail_pos(&trailing_dot_tk)?;
    if tail.byte_idx() != completion_pos.byte_idx() {
        return None;
    }
    Some((
        slean_init::core_data::init::prelude::syntax_get_id(&import_id),
        LString::new(""),
    ))
}

/// `Lean.Lsp.ImportCompletion.computePartialImportCompletions headerStx completionPos
/// availableImports`: the available modules completing the partial module name at the position,
/// sorted by `Name.quickLt`.
#[lean_obj::lean_export("Lean.Lsp.ImportCompletion.computePartialImportCompletions", boxed)]
pub fn compute_partial_import_completions(
    header_stx: TSyntax,
    completion_pos: &PosRaw,
    available_imports: Obj,
) -> LArray<Name> {
    let Some(imports) = header_imports(&header_stx) else {
        return LArray::new();
    };
    let Some((complete_prefix, incomplete_suffix)) = imports
        .iter()
        .find_map(|i| partial_import_at(i, completion_pos))
    else {
        return LArray::new();
    };
    let mut completions: Vec<Name> =
        crate::data::data::name_trie::matching_to_array(available_imports, &complete_prefix)
            .iter()
            .map(|n| {
                slean_init::core_data::init::meta::defs::name_replace_prefix(
                    ::lean_obj::retype(n.clone()),
                    &complete_prefix,
                    &Name::anonymous(),
                )
            })
            .filter(|n| {
                support::name_to_string(n)
                    .as_str()
                    .starts_with(incomplete_suffix.as_str())
            })
            .filter(|n| !matches!(n.view(), lean_types::init::prelude::NameView::Anonymous))
            .collect();
    support::qsort(&mut completions, &mut |a, b| {
        crate::data::data::name::quick_lt(a, b)
    });
    LArray::from_vec(completions)
}

/// `Lean.Lsp.ImportCompletion.collectAvailableImportsFromSrcSearchPath` (IO): the modules under
/// the source search path's directories, in walk order.
#[lean_obj::lean_export(
    "Lean.Lsp.ImportCompletion.collectAvailableImportsFromSrcSearchPath",
    io,
    boxed
)]
pub fn collect_available_imports_from_src_search_path() -> Result<LArray<Name>, IoError> {
    let mut mods: Vec<Name> = Vec::new();
    for p in crate::data::util::path::get_src_search_path()?.iter() {
        if !slean_init::system::init::system::io::is_dir(p) {
            continue;
        }
        modules_in_dir(p, &Name::anonymous(), &mut mods)?;
    }
    Ok(LArray::from_vec(mods))
}

/// `Lean.forEachModuleInDir dir fun mod => modify (·.push mod)` (src/Lean/Util/Path.lean:34): the
/// modules of the directory's `.lean` files and subdirectories, recursively, in `readDir` order,
/// each named `pre ++ mod` (a subdirectory's name prefixing its modules, a file's stem one
/// component).
fn modules_in_dir(
    dir: &lean_types::init::system::file_path::FilePath,
    pre: &Name,
    out: &mut Vec<Name>,
) -> Result<(), IoError> {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::init::system::file_path::FilePathApi as _;
    use lean_types::init::system::io::DirEntryApi as _;
    for entry in lean_types::externs::init::system::io::read_dir(dir)?.iter() {
        let name = entry.file_name().clone();
        // `DirEntry.path`: `root / fileName`.
        let path = slean_init::system::init::system::file_path::join(
            entry.root().clone(),
            lean_types::init::system::file_path::FilePath::mk(name.clone()),
        );
        if slean_init::system::init::system::io::is_dir(&path) {
            modules_in_dir(&path, &Name::str(pre.clone(), name), out)?;
        } else if slean_init::system::init::system::file_path::extension(path.clone())
            .get()
            .is_some_and(|e| e.as_str() == "lean")
        {
            let stem = slean_init::system::init::system::file_path::with_extension(
                lean_types::init::system::file_path::FilePath::mk(name),
                &lean_obj::LString::new(""),
            );
            out.push(Name::str(pre.clone(), stem.to_string().clone()));
        }
    }
    Ok(())
}
