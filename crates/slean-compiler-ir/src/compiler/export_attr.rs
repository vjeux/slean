//! Port of `Lean.Compiler.ExportAttr` (`src/Lean/Compiler/ExportAttr.lean`): `@[export]`
//! names. The attribute's registration stays Lean's.

use lean_calls::lean::compiler::export_attr::EXPORT_ATTR;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::attributes::ParametricAttribute;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::{Option as LOption, OptionApi};

/// `Lean.isValidCppId` (private): a letter followed by letters, digits and `_` (an empty string
/// passes: its `front` is `default`, `'A'`).
pub fn is_valid_cpp_id(id: &str) -> bool {
    let first = id.chars().next().unwrap_or('A');
    first.is_ascii_alphabetic()
        && id
            .chars()
            .skip(1)
            .all(|c| c.is_ascii_alphabetic() || c.is_ascii_digit() || c == '_')
}

/// `Lean.isValidCppName` (private).
pub fn is_valid_cpp_name(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => match pre.view() {
            NameView::Anonymous => is_valid_cpp_id(str.as_str()),
            _ => is_valid_cpp_id(str.as_str()) && is_valid_cpp_name(pre),
        },
        _ => false,
    }
}

/// `Lean.getExportNameFor?`: `exportAttr.getParam? env n`.
pub fn get_export_name_for_q(env: LeanEnvironment, n: Name) -> LOption<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(EXPORT_ATTR.get().as_obj());
    let r = slean_env::attributes::get_param_q(crate::unused_inhabited(), attr, env, n);
    LOption::from_obj(r.into_obj())
}

/// `Lean.isExport`: `@[export]` definitions and `main`.
pub fn is_export(env: LeanEnvironment, n: Name) -> bool {
    get_export_name_for_q(env, n.clone()).get().is_some() || is_main(&n)
}

/// `n == `main`.
fn is_main(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == "main"
        }
        _ => false,
    }
}
