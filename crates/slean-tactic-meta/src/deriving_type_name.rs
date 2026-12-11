//! Startup code of `Lean.Elab.Deriving.TypeName` (`src/Lean/Elab/Deriving/TypeName.lean`): the
//! `initialize registerDerivingHandler ``TypeName deriveTypeNameInstance` block. The handler
//! itself (`deriveTypeNameInstance`, a quotation elaborated as commands) stays compiled.

mod compiled {
    lean_obj::import! {
        /// `deriveTypeNameInstance : Array Name → CommandElabM Bool` as a closure.
        pub pap fn derive_type_name_instance() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Deriving_TypeName_0__Lean_Elab_deriveTypeNameInstance___boxed" / 4;
    }
}

/// `initialize registerDerivingHandler ``TypeName deriveTypeNameInstance`: its `initFn`.
pub fn init_fn_register_type_name_handler() -> Result<(), lean_types::init::system::io_error::Error>
{
    use lean_obj::Value as _;
    slean_tactic::elab::deriving::basic::register_deriving_handler(
        slean_core::rt::names::name(&["TypeName"]),
        compiled::derive_type_name_instance().into_obj(),
    )
}
