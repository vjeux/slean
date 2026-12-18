//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): `instBEqPostponedCompileDecls` and its `beq` helper.

use lean_obj::Value as _;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::main::{
    PostponedCompileDecls, PostponedCompileDeclsApi as _,
};
use lean_types::lean::data::kv_map::DataValue;
use lean_types::lean::data::options::OptionsApi as _;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::tree_map::TreeMapExt as _;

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
        if na != nb {
            return false;
        }
    }
    let ma = TreeMap::<Name, DataValue>::cast_ref(a.options().map());
    let mb = TreeMap::<Name, DataValue>::cast_ref(b.options().map());
    if ma.size() != mb.size() {
        return false;
    }
    ma.foldl(true, |eq, k, va| {
        if !eq {
            return false;
        }
        match mb.get(slean_rt::containers::name::quick_cmp, k) {
            Some(vb) => lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<
                crate::data::derive_rt::Rt,
            >(va, vb),
            None => false,
        }
    })
}

lean_obj::import! {
    pap fn pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq___boxed" / 2;
}

static K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| {
        pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0().into_obj()
    });
