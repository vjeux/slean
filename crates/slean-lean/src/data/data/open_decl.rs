//! Lean/Data/OpenDecl.lean.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// `removeRoot n`: `n` without a leading `_root_`.
#[lean_obj::lean_export("Lean.removeRoot")]
pub fn remove_root(n: Name) -> Name {
    let root = Name::str(Name::anonymous(), LString::new("_root_"));
    slean_init::core_data::init::meta::defs::name_replace_prefix(n, &root, &Name::anonymous())
}

/// `rootNamespace := `_root_` (src/Lean/Data/OpenDecl.lean).
#[lean_obj::lean_export("Lean.rootNamespace", module = "Lean.Data.OpenDecl")]
pub fn root_namespace() -> Name {
    Name::str(Name::anonymous(), LString::new("_root_"))
}

/// `instance : Inhabited OpenDecl := ⟨simple Name.anonymous []⟩`.
#[lean_obj::lean_export("Lean.OpenDecl.instInhabited", module = "Lean.Data.OpenDecl")]
pub fn inst_inhabited() -> lean_obj::Obj {
    lean_obj::Obj::new_ctor(0, [lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)], 0).finish()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_name_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_beq___boxed" / 2;
        pap fn p_l_lean_name_insttostring_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Name_instToString___lam__0" / 1;
        pap fn p_l_lean_opendecl_insttostring_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_OpenDecl_instToString___lam__0" / 3;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.OpenDecl.instToString", module = "Lean.Data.OpenDecl")] pub c_l_lean_opendecl_insttostring "Lean.OpenDecl.instToString" = {
        let v1233_x_1 = obj(p_l_lean_name_insttostring_lam_0_0());
        let v1233_x_2 = obj(p_l_lean_name_beq_boxed_0());
        obj(p_l_lean_opendecl_insttostring_lam_0_2(v1233_x_2.clone(), v1233_x_1.clone()))
    } }
}
