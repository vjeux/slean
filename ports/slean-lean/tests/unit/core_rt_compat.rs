//! Unit tests of `slean_lean::core::rt::compat`, moved from `src/core/rt/compat.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::TagAttribute;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, EnvExtension, LeanEnvironment, PersistentEnvExtension,
};
use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
use slean_lean::core::rt::compat::*;

mod tests {
    use super::v435_root_segment_is_impl_detail;

    /// spec 036 FR4: `LocalDeclKind.ofBinderName` on <= v4.35 treats root `"__"` names as
    /// `implDetail` while keeping hygienic `inst` / `_x` binders as `default`.
    #[test]
    fn local_decl_kind_distinguishes_impl_detail_from_hygienic() {
        assert!(v435_root_segment_is_impl_detail("__do_lift"));
        assert!(v435_root_segment_is_impl_detail("__x"));
        assert!(!v435_root_segment_is_impl_detail("inst"));
        assert!(!v435_root_segment_is_impl_detail("_x"));
        assert!(!v435_root_segment_is_impl_detail(""));
    }
}
