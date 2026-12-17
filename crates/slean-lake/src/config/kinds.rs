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
#[lean_obj::lean_export("Lake.Package.keyword")]
pub fn package_keyword() -> Name {
    kind("package")
}

/// `Lake.Package.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.Package.facetKind")]
pub fn package_facet_kind() -> Name {
    package_keyword()
}

/// `Lake.Module.keyword`: `` `module `` (no such declarations exist; it is the facet kind of
/// modules).
#[lean_obj::lean_export("Lake.Module.keyword")]
pub fn module_keyword() -> Name {
    kind("module")
}

/// `Lake.Module.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.Module.facetKind")]
pub fn module_facet_kind() -> Name {
    module_keyword()
}

/// `Lake.LeanLib.keyword`: `` `lean_lib ``.
#[lean_obj::lean_export("Lake.LeanLib.keyword")]
pub fn lean_lib_keyword() -> Name {
    kind("lean_lib")
}

/// `Lake.LeanLib.facetKind`: `` `lean_lib ``.
#[lean_obj::lean_export("Lake.LeanLib.facetKind")]
pub fn lean_lib_facet_kind() -> Name {
    kind("lean_lib")
}

/// `Lake.LeanLib.configKind`: the facet kind.
#[lean_obj::lean_export("Lake.LeanLib.configKind")]
pub fn lean_lib_config_kind() -> Name {
    lean_lib_facet_kind()
}

/// `Lake.LeanExe.keyword`: `` `lean_exe ``.
#[lean_obj::lean_export("Lake.LeanExe.keyword")]
pub fn lean_exe_keyword() -> Name {
    kind("lean_exe")
}

/// `Lake.LeanExe.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.LeanExe.facetKind")]
pub fn lean_exe_facet_kind() -> Name {
    lean_exe_keyword()
}

/// `Lake.LeanExe.configKind`: the facet kind.
#[lean_obj::lean_export("Lake.LeanExe.configKind")]
pub fn lean_exe_config_kind() -> Name {
    lean_exe_facet_kind()
}

/// `Lake.ExternLib.keyword`: `` `extern_lib ``.
#[lean_obj::lean_export("Lake.ExternLib.keyword")]
pub fn extern_lib_keyword() -> Name {
    kind("extern_lib")
}

/// `Lake.ExternLib.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.ExternLib.facetKind")]
pub fn extern_lib_facet_kind() -> Name {
    extern_lib_keyword()
}

/// `Lake.ExternLib.configKind`: the facet kind.
#[lean_obj::lean_export("Lake.ExternLib.configKind")]
pub fn extern_lib_config_kind() -> Name {
    extern_lib_facet_kind()
}

/// `Lake.InputFile.keyword`: `` `input_file ``.
#[lean_obj::lean_export("Lake.InputFile.keyword")]
pub fn input_file_keyword() -> Name {
    kind("input_file")
}

/// `Lake.InputFile.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.InputFile.facetKind")]
pub fn input_file_facet_kind() -> Name {
    input_file_keyword()
}

/// `Lake.InputFile.configKind`: the facet kind.
#[lean_obj::lean_export("Lake.InputFile.configKind")]
pub fn input_file_config_kind() -> Name {
    input_file_facet_kind()
}

/// `Lake.InputDir.keyword`: `` `input_dir ``.
#[lean_obj::lean_export("Lake.InputDir.keyword")]
pub fn input_dir_keyword() -> Name {
    kind("input_dir")
}

/// `Lake.InputDir.facetKind`: the keyword.
#[lean_obj::lean_export("Lake.InputDir.facetKind")]
pub fn input_dir_facet_kind() -> Name {
    input_dir_keyword()
}

/// `Lake.InputDir.configKind`: the facet kind.
#[lean_obj::lean_export("Lake.InputDir.configKind")]
pub fn input_dir_config_kind() -> Name {
    input_dir_facet_kind()
}

/// `facetKindForNamespace ns` (private; used by the `builtin_facet` macro): `package`,
/// `module`, `lean_lib`, `lean_exe`, `extern_lib`, `input_file` or `input_dir` for the namespace
/// `Lake.<Kind>`, else `anonymous`.
#[lean_obj::lean_export("_private.Lake.Config.Kinds.0.Lake.facetKindForNamespace", boxed)]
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
