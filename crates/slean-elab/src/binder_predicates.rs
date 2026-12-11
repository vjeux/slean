//! Port of Lean v4.36.0's `src/Lean/Elab/BinderPredicates.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the `binder_predicate` command's missing-docs handler. Its command
//! elaborator stays compiled.

use lean_obj::{LString, LeanLazy};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

static K_LOCAL: LeanLazy<Name> =
    LeanLazy::new(|| crate::options::name_of(&["Lean", "Parser", "Term", "local"]));

/// `checkBinderPredicate stx` (the `binder_predicate` missing-docs handler): a global binder
/// predicate without a doc comment is linted at its pattern, or at its `(name := …)`.
pub fn check_binder_predicate(m: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    use crate::quot::arg;
    let kind = lean_calls::init::prelude::get_kind(arg(&arg(&arg(stx, 2), 0), 0));
    if !lean_calls::init::meta::defs::is_none(&arg(stx, 0))
        || lean_calls::init::prelude::name_beq(&kind, K_LOCAL.get())
    {
        return Ok(());
    }
    let msg = LString::new("binder predicate");
    let name = arg(stx, 4);
    if lean_calls::init::meta::defs::is_none(&name) {
        lean_calls::lean::linter::missing_docs::lint(m, arg(stx, 3), msg)?;
    } else {
        lean_calls::lean::linter::missing_docs::lint_named(m, arg(&arg(&name, 0), 3), msg)?;
    }
    Ok(())
}
