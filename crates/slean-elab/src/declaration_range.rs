//! Port of Lean v4.36.0's `src/Lean/Elab/DeclarationRange.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): declaration ranges. The `[Monad m] [MonadFileMap m]`-generic functions stay
//! compiled.

use lean_calls::init::meta::defs::is_none;
use lean_calls::init::prelude::{get_arg, is_ident, is_of_kind};
use lean_obj::{LString, LeanLazy, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::prelude::*;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| {
    ["Lean", "Parser", "Command", "instance"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
});

/// `getDeclarationSelectionRef stx`: the syntax whose range is a declaration's selection range,
/// its name (an instance's optional name, a `declId`, a raw identifier) or else its keyword.
pub fn get_declaration_selection_ref(stx: Syntax) -> Syntax {
    if is_of_kind(stx.clone(), INSTANCE.get()) {
        let named = arg(&stx, 3);
        if !is_none(&named) {
            arg(&named, 0)
        } else {
            arg(&stx, 1)
        }
    } else {
        let id = arg(&stx, 1);
        let decl_id = arg(&id, 0);
        if is_ident(&decl_id) {
            decl_id
        } else if is_ident(&id) {
            id
        } else {
            arg(&stx, 0)
        }
    }
}
