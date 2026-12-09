//! Port of Lean v4.36.0's `src/Lean/Elab/WhereFinally.lean` (Copyright Lean FRO, Apache 2.0):
//! the `where ... finally` view. The `[Monad m] [MonadError m]` `mkWhereFinallyView` stays
//! compiled (its callers specialize it).

use lean_calls::init::prelude::is_missing;
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::where_finally::WhereFinallyView;
use lean_types::prelude::*;

/// `WhereFinallyView.none := { ref := .missing, tactic := ⟨.missing⟩ }`
pub fn none() -> WhereFinallyView {
    WhereFinallyView::mk(Syntax::missing(), TSyntax::mk(Syntax::missing()))
}

/// `WhereFinallyView.isNone o := o.ref.isMissing && o.tactic.raw.isMissing`
pub fn is_none(o: &WhereFinallyView) -> bool {
    is_missing(o.r#ref()) && is_missing(o.tactic().raw())
}
