//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.Config.Opaque.0.Lake.OpaqueWorkspace.nonemptyType", module = "Lake.Config.Opaque")] pub c_l_private_lake_config_opaque_0_lake_opaqueworkspace_nonemptytype "_private.Lake.Config.Opaque.0.Lake.OpaqueWorkspace.nonemptyType" = { boxed(0) } }
}
