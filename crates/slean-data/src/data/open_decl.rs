//! Lean/Data/OpenDecl.lean.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// `removeRoot n`: `n` without a leading `_root_`.
pub fn remove_root(n: Name) -> Name {
    let root = Name::str(Name::anonymous(), LString::new("_root_"));
    slean_init::core_data::init::meta::defs::name_replace_prefix(n, &root, &Name::anonymous())
}

/// `rootNamespace := `_root_` (src/Lean/Data/OpenDecl.lean).
pub fn root_namespace() -> Name {
    Name::str(Name::anonymous(), LString::new("_root_"))
}

/// `instance : Inhabited OpenDecl := ⟨simple Name.anonymous []⟩`.
pub fn inst_inhabited() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)], 0).finish()
}
