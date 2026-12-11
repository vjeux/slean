//! Port of Lake's `Lake.Config.Kinds` (`src/lake/Lake/Config/Kinds.lean`): the keywords, facet
//! kinds and configuration kinds of Lake's targets, and the facet kind of a Lake target
//! namespace. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi, NameView};

/// The name `` `s ``.
fn kind(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// `Lake.Package.keyword`: `` `package ``.
pub fn package_keyword() -> Name {
    kind("package")
}

/// `Lake.Package.facetKind`: the keyword.
pub fn package_facet_kind() -> Name {
    package_keyword()
}

/// `Lake.Module.keyword`: `` `module `` (no such declarations exist; it is the facet kind of
/// modules).
pub fn module_keyword() -> Name {
    kind("module")
}

/// `Lake.Module.facetKind`: the keyword.
pub fn module_facet_kind() -> Name {
    module_keyword()
}

/// `Lake.LeanLib.keyword`: `` `lean_lib ``.
pub fn lean_lib_keyword() -> Name {
    kind("lean_lib")
}

/// `Lake.LeanLib.facetKind`: `` `lean_lib ``.
pub fn lean_lib_facet_kind() -> Name {
    kind("lean_lib")
}

/// `Lake.LeanLib.configKind`: the facet kind.
pub fn lean_lib_config_kind() -> Name {
    lean_lib_facet_kind()
}

/// `Lake.LeanExe.keyword`: `` `lean_exe ``.
pub fn lean_exe_keyword() -> Name {
    kind("lean_exe")
}

/// `Lake.LeanExe.facetKind`: the keyword.
pub fn lean_exe_facet_kind() -> Name {
    lean_exe_keyword()
}

/// `Lake.LeanExe.configKind`: the facet kind.
pub fn lean_exe_config_kind() -> Name {
    lean_exe_facet_kind()
}

/// `Lake.ExternLib.keyword`: `` `extern_lib ``.
pub fn extern_lib_keyword() -> Name {
    kind("extern_lib")
}

/// `Lake.ExternLib.facetKind`: the keyword.
pub fn extern_lib_facet_kind() -> Name {
    extern_lib_keyword()
}

/// `Lake.ExternLib.configKind`: the facet kind.
pub fn extern_lib_config_kind() -> Name {
    extern_lib_facet_kind()
}

/// `Lake.InputFile.keyword`: `` `input_file ``.
pub fn input_file_keyword() -> Name {
    kind("input_file")
}

/// `Lake.InputFile.facetKind`: the keyword.
pub fn input_file_facet_kind() -> Name {
    input_file_keyword()
}

/// `Lake.InputFile.configKind`: the facet kind.
pub fn input_file_config_kind() -> Name {
    input_file_facet_kind()
}

/// `Lake.InputDir.keyword`: `` `input_dir ``.
pub fn input_dir_keyword() -> Name {
    kind("input_dir")
}

/// `Lake.InputDir.facetKind`: the keyword.
pub fn input_dir_facet_kind() -> Name {
    input_dir_keyword()
}

/// `Lake.InputDir.configKind`: the facet kind.
pub fn input_dir_config_kind() -> Name {
    input_dir_facet_kind()
}

/// `facetKindForNamespace ns` (private; used by the `builtin_facet` macro): `package`,
/// `module`, `lean_lib`, `lean_exe`, `extern_lib`, `input_file` or `input_dir` for the namespace
/// `Lake.<Kind>`, else `anonymous`.
pub fn facet_kind_for_namespace(ns: &Name) -> Name {
    let kind = match ns.view() {
        NameView::Str { pre, str } => match pre.view() {
            NameView::Str {
                pre: root,
                str: lake,
            } if lake.as_str() == "Lake" && matches!(root.view(), NameView::Anonymous) => {
                match str.as_str() {
                    "Package" => Some("package"),
                    "Module" => Some("module"),
                    "LeanLib" => Some("lean_lib"),
                    "LeanExe" => Some("lean_exe"),
                    "ExternLib" => Some("extern_lib"),
                    "InputFile" => Some("input_file"),
                    "InputDir" => Some("input_dir"),
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    };
    match kind {
        Some(k) => Name::str(Name::anonymous(), LString::new(k)),
        None => Name::anonymous(),
    }
}
