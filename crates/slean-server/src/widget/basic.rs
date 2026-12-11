//! Port of Lean v4.36.0's `src/Lean/Widget/Basic.lean` (Copyright Wojciech Nawrocki, Apache 2.0):
//! the `TypeName` instances it derives (`deriving instance TypeName for …`). A derived
//! `TypeName α` is `unsafe (.mk _ ``α)`, so at run time the instance (and the `instImpl` constant
//! it aliases) is the type's name.
#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi as _};

fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `Lean.Widget.instTypeNameInfoWithCtx` (and its `instImpl`): ``Lean.Elab.InfoWithCtx``.
pub fn inst_type_name_info_with_ctx() -> Obj {
    dotted(&["Lean", "Elab", "InfoWithCtx"]).into_obj()
}

/// `Lean.Widget.instTypeNameLocalContext` (and its `instImpl`): ``Lean.LocalContext``.
pub fn inst_type_name_local_context() -> Obj {
    dotted(&["Lean", "LocalContext"]).into_obj()
}

/// `Lean.Widget.instTypeNameContextInfo` (and its `instImpl`): ``Lean.Elab.ContextInfo``.
pub fn inst_type_name_context_info() -> Obj {
    dotted(&["Lean", "Elab", "ContextInfo"]).into_obj()
}

/// `Lean.Widget.instTypeNameTermInfo` (and its `instImpl`): ``Lean.Elab.TermInfo``.
pub fn inst_type_name_term_info() -> Obj {
    dotted(&["Lean", "Elab", "TermInfo"]).into_obj()
}
