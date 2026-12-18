//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): `instBEqPostponedCompileDecls` and its `beq` helper.

use lean_obj::Value as _;
use lean_types::lean::compiler::lcnf::main::{
    PostponedCompileDecls, PostponedCompileDeclsApi as _,
};
use lean_types::lean::data::kv_map::{DataValue, KVMapApi as _};

/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqPostponedCompileDecls",
    module = "Lean.Compiler.LCNF.Main"
)]
pub fn lean_compiler_lcnf_inst_beq_postponed_compile_decls() -> lean_obj::Obj {
    K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS
        .get()
        .clone()
}

/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq",
    boxed,
    types(
        x0 = "lean_types::lean::compiler::lcnf::main::PostponedCompileDecls",
        x1 = "lean_types::lean::compiler::lcnf::main::PostponedCompileDecls"
    )
)]
pub fn lean_compiler_lcnf_inst_beq_postponed_compile_decls_beq<
    A1: lean_obj::Value,
    A2: lean_obj::Value,
>(
    x_1: A1,
    x_2: A2,
) -> bool {
    let a = PostponedCompileDecls::from_obj(x_1.into_obj());
    let b = PostponedCompileDecls::from_obj(x_2.into_obj());
    if a.decl_names().len() != b.decl_names().len() {
        return false;
    }
    for (na, nb) in a.decl_names().iter().zip(b.decl_names().iter()) {
        if !na.key_eq(nb) {
            return false;
        }
    }
    let ma = a.options().entries();
    let mb = b.options().entries();
    if ma.len() != mb.len() {
        return false;
    }
    for (k, va) in ma.iter() {
        let Some(vb) = mb.get(slean_rt::containers::name::quick_cmp, k) else {
            return false;
        };
        if !lean_types::derive::BEq::<crate::data::derive_rt::Rt>::beq(
            DataValue::cast_ref(va.as_obj()),
            DataValue::cast_ref(vb.as_obj()),
        ) {
            return false;
        }
    }
    true
}

lean_obj::import! {
    pap fn pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq___boxed" / 2;
}

static K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| {
        pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0().into_obj()
    });
