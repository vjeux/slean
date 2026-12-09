//! Port of Lake's `Lake.Config.Kinds` (`src/lake/Lake/Config/Kinds.lean`): the facet kind of a
//! Lake target namespace. The module's name constants are the original's objects (export!'s
//! aliases). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi, NameView};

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
