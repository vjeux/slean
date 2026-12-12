//! Lean.PrettyPrinter.Delaborator.Attributes (src/Lean/PrettyPrinter/Delaborator/Attributes.lean;
//! runtime's): the lookups of the pretty printer's tag attributes. Their registrations (the
//! module's `builtin_initialize`s) stay compiled.

#![forbid(unsafe_code)]

use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;

/// `hasPPUsingAnonymousConstructorAttribute env declName`: the
/// `@[pp_using_anonymous_constructor]` tag.
pub fn has_pp_using_anonymous_constructor_attribute(env: LeanEnvironment, decl: Name) -> bool {
    let attr = lean_calls::lean::pretty_printer::delaborator::attributes::PP_USING_ANONYMOUS_CONSTRUCTOR_ATTR.get();
    crate::attributes::has_tag(attr, env, decl)
}

/// `hasPPNoDotAttribute env declName`: the `@[pp_nodot]` tag.
pub fn has_pp_no_dot_attribute(env: LeanEnvironment, decl: Name) -> bool {
    let attr = lean_calls::lean::pretty_printer::delaborator::attributes::PP_NO_DOT_ATTR.get();
    crate::attributes::has_tag(attr, env, decl)
}
