//! Port of Lean v4.36.0's `src/Lean/Elab/Command/WithWeakNamespace.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `resolveNamespaceRelative`. `withWeakNamespace` and its command
//! elaborator stay compiled.

use lean_obj::{HashEq, LeanLazy, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::prelude::*;

static ROOT: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), lean_obj::LString::new("_root_")));

/// `resolveNamespaceRelative ns n`: `n` under `ns`, or from the root through a `_root_` prefix.
pub fn resolve_namespace_relative(ns: &Name, n: Name) -> Name {
    if <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(n.as_obj(), ROOT.get().as_obj())
    {
        return Name::anonymous();
    }
    match n.view() {
        NameView::Str { pre, str, .. } => {
            Name::str(resolve_namespace_relative(ns, pre.clone()), str.clone())
        }
        NameView::Num { pre, i, .. } => {
            Name::num(resolve_namespace_relative(ns, pre.clone()), i.clone())
        }
        NameView::Anonymous => ns.clone(),
        _ => unreachable!(),
    }
}
