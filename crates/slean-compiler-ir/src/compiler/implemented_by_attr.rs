//! Port of `Lean.Compiler.ImplementedByAttr` (`src/Lean/Compiler/ImplementedByAttr.lean`): the
//! `@[implemented_by]` queries. The attribute's registration and the monad-generic
//! `Lean.setImplementedBy` stay Lean's.

use lean_calls::lean::compiler::implemented_by_attr::IMPLEMENTED_BY_ATTR;
use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Except, Name};
use lean_types::lean::attributes::ParametricAttribute;
use lean_types::lean::environment::LeanEnvironment;

/// `Lean.Compiler.getImplementedBy?`: `implementedByAttr.getParam? env declName`.
pub fn get_implemented_by_q(env: LeanEnvironment, decl_name: Name) -> LOption<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(IMPLEMENTED_BY_ATTR.get().as_obj());
    let r = slean_env::attributes::get_param_q(crate::unused_inhabited(), attr, env, decl_name);
    LOption::from_obj(r.into_obj())
}

/// `Lean.Compiler.setImplementedBy`: `implementedByAttr.setParam env declName impName`.
pub fn set_implemented_by(
    env: LeanEnvironment,
    decl_name: Name,
    imp_name: Name,
) -> Except<LString, LeanEnvironment> {
    lean_calls::lean::attributes::set_param(
        IMPLEMENTED_BY_ATTR.get().clone(),
        env,
        decl_name,
        imp_name,
    )
}
