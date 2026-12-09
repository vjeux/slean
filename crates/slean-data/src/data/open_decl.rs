//! Lean/Data/OpenDecl.lean.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// `removeRoot n`: `n` without a leading `_root_`.
pub fn remove_root(n: Name) -> Name {
    let root = Name::str(Name::anonymous(), LString::new("_root_"));
    lean_calls::init::meta::defs::replace_prefix(n, &root, &Name::anonymous())
}
