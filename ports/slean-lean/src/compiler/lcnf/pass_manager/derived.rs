//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedPassInstaller.default._lam_0`: Lean v4.37 takes `Core.instInhabitedCoreM`'s default for the
/// installer, which throws the default exception (v4.36 gave the passes back).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instInhabitedPassInstaller.default._lam_0",
    world,
    boxed
)]
pub fn lean_compiler_lcnf_inst_inhabited_pass_installer_default_lam_0(
    _passes: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    _st: &lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::est_out(Err(crate::env::globals::inst_inhabited_exception()))
}
}
