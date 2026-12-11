//! Lean/Data/OpenDecl.lean.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// `removeRoot n`: `n` without a leading `_root_`.
pub fn remove_root(n: Name) -> Name {
    let root = Name::str(Name::anonymous(), LString::new("_root_"));
    lean_calls::init::meta::defs::replace_prefix(n, &root, &Name::anonymous())
}

/// `rootNamespace := `_root_` (src/Lean/Data/OpenDecl.lean).
pub fn root_namespace() -> Name {
    Name::str(Name::anonymous(), LString::new("_root_"))
}

lean_obj::import! {
    pap fn name_beq_pap() -> lean_obj::closure::Closure = "l_Lean_Name_beq___boxed" / 2;
    pap fn name_to_string_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Name_instToString___lam__0" / 1;
    pap fn open_decl_to_string_lam_0_pap(beq: lean_obj::Obj, to_string: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_OpenDecl_instToString___lam__0" / 3;
}

/// `instance : Inhabited OpenDecl := ⟨simple Name.anonymous []⟩`.
pub fn inst_inhabited() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)], 0).finish()
}

/// `instance : ToString OpenDecl`: its `_lam_0`'s closure over the `BEq Name` and `ToString Name`
/// instances it was compiled with (`Name.beq` and `Name.instToString`'s function).
pub fn inst_to_string() -> lean_obj::Obj {
    use lean_obj::Value as _;
    open_decl_to_string_lam_0_pap(
        name_beq_pap().into_obj(),
        name_to_string_lam_0_pap().into_obj(),
    )
    .into_obj()
}
