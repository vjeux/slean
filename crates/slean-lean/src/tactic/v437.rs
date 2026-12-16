//! v4.37 declarations that slean-tactic's ported code calls but slean does not port: their compiled
//! originals (spec 036 FR4).

#![forbid(unsafe_code)]

use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::MetaM;

lean_obj::import! {
    /// `Linter.checkDeprecatedAt ref declName hint` (Lean/Linter/Deprecated.lean, v4.37).
    fn check_deprecated_at_core(m: &mut MetaM<'_>, ref0: &Syntax, n1: Name, hint2: lean_obj::Obj) -> core::result::Result<lean_obj::Obj, Exception> = "l_Lean_Linter_checkDeprecatedAt"(ref0, n1, hint2, m..4);
}

/// `Linter.checkDeprecatedAt ref declName` with its default hint `.ident` (`DeprecationHint`'s
/// second constructor).
pub fn check_deprecated_at(
    m: &mut MetaM<'_>,
    r#ref: &Syntax,
    decl_name: Name,
) -> core::result::Result<(), Exception> {
    check_deprecated_at_core(m, r#ref, decl_name, lean_obj::Obj::boxed(1)).map(drop)
}
