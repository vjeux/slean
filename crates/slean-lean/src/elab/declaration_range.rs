//! Port of Lean v4.36.0's `src/Lean/Elab/DeclarationRange.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): declaration ranges. The `[Monad m] [MonadFileMap m]`-generic functions stay
//! compiled.

use lean_obj::{LString, LeanLazy, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::prelude::*;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Command", "instance"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});

/// `getDeclarationSelectionRef stx`: the syntax whose range is a declaration's selection range,
/// its name (an instance's optional name, a `declId`, a raw identifier) or else its keyword.
#[lean_obj::lean_export("Lean.Elab.getDeclarationSelectionRef")]
pub fn get_declaration_selection_ref(stx: Syntax) -> Syntax {
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), INSTANCE.get()) {
        let named = arg(&stx, 3);
        if !slean_init::core_data::init::meta::defs::syntax_is_none(&named) {
            arg(&named, 0)
        } else {
            arg(&stx, 1)
        }
    } else {
        let id = arg(&stx, 1);
        let decl_id = arg(&id, 0);
        if slean_init::core_data::init::prelude::syntax_is_ident(&decl_id) {
            decl_id
        } else if slean_init::core_data::init::prelude::syntax_is_ident(&id) {
            id
        } else {
            arg(&stx, 0)
        }
    }
}
