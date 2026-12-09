//! Port of Lean v4.36.0's `src/Lean/Elab/Util.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `MacroScopesView.equalScope` and `getBetterRef`. The rest of the module stays compiled.

use lean_calls::init::prelude::syntax_get_pos_q;
use lean_obj::{HashEq, Value};
use lean_types::init::prelude::{MacroScopesView, MacroScopesViewApi, Name, Syntax};
use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
use lean_types::{List, ListApi, OptionApi};

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `MacroScopesView.equalScope a b`: whether two names come from the same lexical scope (their
/// scopes, context and imported prefix agree).
pub fn macro_scopes_view_equal_scope(a: &MacroScopesView, b: &MacroScopesView) -> bool {
    a.scopes().len() == b.scopes().len()
        && a.scopes()
            .iter()
            .zip(b.scopes().iter())
            .all(|(x, y)| x == y)
        && name_beq(a.ctx(), b.ctx())
        && name_beq(a.imported(), b.imported())
}

/// `getBetterRef ref macroStack`: `ref`, or when it has no position the first macro expansion
/// input that has one.
pub fn get_better_ref(r#ref: &Syntax, macro_stack: &List<MacroStackElem>) -> Syntax {
    if syntax_get_pos_q(r#ref, false).get().is_some() {
        return r#ref.clone();
    }
    macro_stack
        .iter()
        .find(|e| syntax_get_pos_q(e.before(), false).get().is_some())
        .map(|e| e.before().clone())
        .unwrap_or_else(|| r#ref.clone())
}

/// `withRef ref x` in `MetaM`: `x` with `replaceRef ref` as the reference.
pub(crate) fn meta_with_ref<R>(
    m: &mut lean_types::monad::MetaM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}
