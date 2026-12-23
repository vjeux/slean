//! `FunDeclInfoMap.format` (`src/Lean/Compiler/LCNF/Simp/FunDeclInfo.lean`), which `trace.Compiler.simp.inline.info`
//! shows: the local function declarations' occurrence statistics that decide whether the simplifier inlines them. The
//! simplifier has them by variable (compiler/lcnf/arena/simp_ops.rs).

use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{FunDeclInfoMap, FunDeclInfoMapApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

/// `FunDeclInfoMap.format s`: `\n<binder name> ↦ <repr info>` per entry, in the order of
/// `s.map.toList` (the hash map's fold order); the `Repr` is lean-derive's.
pub fn format(
    m: &mut CompilerM<'_>,
    s: &FunDeclInfoMap,
) -> Result<lean_types::init::data::format::basic::Format, Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let entries = s.map().fold(Vec::new(), |mut acc, f, info| {
        acc.push((f.clone(), info.get()));
        acc
    });
    let mut result = Format::nil();
    for (f, info) in entries {
        let name = crate::compiler::lcnf::compiler_m_ports::get_binder_name(m, &f)?;
        let name = Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(name, true),
        );
        let repr = ::lean_types::lean::compiler::lcnf::simp::fun_decl_info::lean_compiler_lcnf_simp_inst_repr_fun_decl_info_repr::<crate::data::derive_rt::Rt>(
            info,
            &lean_obj::Nat::from_u64(0),
        );
        let line = Format::append(
            Format::append(name, Format::text(lean_obj::LString::new(" ↦ "))),
            repr,
        );
        result = Format::append(
            Format::append(result, Format::text(lean_obj::LString::new("\n"))),
            line,
        );
    }
    Ok(result)
}
