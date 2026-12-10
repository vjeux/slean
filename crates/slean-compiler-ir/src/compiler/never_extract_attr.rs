//! Port of `Lean.Compiler.NeverExtractAttr` (`src/Lean/Compiler/NeverExtractAttr.lean`). The
//! attribute's registration stays Lean's.

use lean_calls::lean::compiler::never_extract_attr::NEVER_EXTRACT_ATTR;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::environment::LeanEnvironment;

/// `Lean.hasNeverExtractAttribute.visit`: the declaration or, for internal names, a prefix.
fn has_never_extract_attribute_visit(env: &LeanEnvironment, n: &Name) -> bool {
    let mut n = n;
    loop {
        if slean_env::attributes::has_tag(NEVER_EXTRACT_ATTR.get(), env.clone(), n.clone()) {
            return true;
        }
        if !lean_calls::lean::data::name::is_internal(n) {
            return false;
        }
        n = match n.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre,
            _ => return false,
        };
    }
}

/// `Lean.hasNeverExtractAttribute`.
pub fn has_never_extract_attribute(env: LeanEnvironment, n: Name) -> bool {
    has_never_extract_attribute_visit(&env, &n)
}
