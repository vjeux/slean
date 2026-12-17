//! Port of `Lean.Compiler.Specialize` (`src/Lean/Compiler/Specialize.lean`): the `@[specialize]`,
//! `@[nospecialize]` and `@[weak_specialize]` queries. The attributes' registrations and
//! `elabSpecArgs` (their syntax, in `MetaM`) stay Lean's.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::ParametricAttribute;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::{Option as LOption, OptionApi};

/// `Lean.Compiler.getSpecializationArgs?`: `specializeAttr.getParam? env declName`.
#[lean_obj::lean_export("Lean.Compiler.getSpecializationArgs?")]
pub fn get_specialization_args_q(env: LeanEnvironment, decl_name: Name) -> LOption<LArray<Nat>> {
    let attr = ParametricAttribute::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::specialize::SPECIALIZE_ATTR
            .get()
            .as_obj(),
    );
    let r = crate::env::attributes::get_param_q(
        crate::compiler_ir::unused_inhabited(),
        attr,
        env,
        decl_name,
    );
    LOption::from_obj(r.into_obj())
}

/// `Lean.Compiler.hasSpecializeAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasSpecializeAttribute", boxed)]
pub fn has_specialize_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    get_specialization_args_q(env, decl_name).get().is_some()
}

/// `Lean.Compiler.hasNospecializeAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasNospecializeAttribute", boxed)]
pub fn has_nospecialize_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::compiler::specialize::NOSPECIALIZE_ATTR.get(),
        env,
        decl_name,
    )
}

/// `Lean.Compiler.hasWeakSpecializeAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasWeakSpecializeAttribute", boxed)]
pub fn has_weak_specialize_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::compiler::specialize::WEAK_SPECIALIZE_ATTR.get(),
        env,
        decl_name,
    )
}
