//! Port of Lean v4.36.0's `src/Lean/Elab/Command/WithWeakNamespace.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): `resolveNamespaceRelative`, `withWeakNamespace` and its command
//! elaborator.

use lean_obj::{HashEq, LeanLazy, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::prelude::*;

static ROOT: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), lean_obj::LString::new("_root_")));

/// `resolveNamespaceRelative ns n`: `n` under `ns`, or from the root through a `_root_` prefix.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.WithWeakNamespace.0.Lean.Elab.Command.resolveNamespaceRelative",
    boxed
)]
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

/// `withWeakNamespace ns x` (private in Lean): `x` with the current namespace changed to `ns`
/// (relative to it, `_root_`-aware) without leaving the scope (scoped entries stay active); the
/// namespace is registered, and the old one is restored after `x`, also on error.
pub fn with_weak_namespace<T>(
    m: &mut lean_types::monad::CommandM<'_>,
    ns: Name,
    x: impl FnOnce(
        &mut lean_types::monad::CommandM<'_>,
    ) -> Result<T, lean_types::lean::exception::Exception>,
) -> Result<T, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    let old = crate::elab::command::get_scope(m)?.curr_namespace().clone();
    let ns = resolve_namespace_relative(&old, ns);
    // `modify fun s => { s with env := s.env.registerNamespace ns }`
    let ns2 = ns.clone();
    m.state().update(|s| {
        let env = s.env().clone();
        s.with_env(crate::env::namespace::register_namespace(env, ns2))
    });
    set_curr_namespace(m, ns);
    let r = x(m);
    set_curr_namespace(m, old);
    r
}

/// `modifyScope ({ · with currNamespace := ns })`.
fn set_curr_namespace(m: &mut lean_types::monad::CommandM<'_>, ns: Name) {
    use lean_types::ListApi as _;
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    m.state().update(|s| {
        let mut v: Vec<lean_types::lean::elab::command::scope::Scope> =
            s.scopes().iter().cloned().collect();
        let head = v.first().expect("the scope stack is never empty").clone();
        v[0] = head.with_curr_namespace(ns);
        s.with_scopes(lean_types::List::from_vec(v))
    });
}

/// `elabWithWeakNamespace` (the `with_weak_namespace $ns:ident $cmd` command elaborator):
/// `cmd` elaborated under the weak namespace `ns`; other syntax is unsupported.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.withWeakNamespace",
    decl = "_private.Lean.Elab.Command.WithWeakNamespace.0.Lean.Elab.Command.elabWithWeakNamespace",
    lean_src = "Lean/Elab/Command/WithWeakNamespace.lean:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.WithWeakNamespace.0.Lean.Elab.Command.elabWithWeakNamespace",
    boxed
)]
pub fn elab_with_weak_namespace(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    let stx = &stx;
    let unsupported = || {
        crate::elab::exception::internal(
            crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get(),
        )
    };
    if !crate::elab::quot::is_of_kind(stx, WITH_WEAK_NAMESPACE.get()) {
        return Err(unsupported());
    }
    let ns = crate::elab::quot::arg(stx, 1);
    if !crate::elab::quot::is_of_kind(&ns, IDENT_KIND.get()) {
        return Err(unsupported());
    }
    let cmd = crate::elab::quot::arg(stx, 2);
    let id = slean_init::core_data::init::prelude::syntax_get_id(&ns);
    with_weak_namespace(m, id, |m| crate::elab::command::elab_command(m, cmd))
}

static WITH_WEAK_NAMESPACE: LeanLazy<Name> = LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Command", "withWeakNamespace"])
});
static IDENT_KIND: LeanLazy<Name> = LeanLazy::new(|| crate::elab::options::name_of(&["ident"]));

/// `withWeakNamespace ns x` for a `CommandElabM` action `x` (an object; its `_redArg`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.WithWeakNamespace.0.Lean.Elab.Command.withWeakNamespace._redArg",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn with_weak_namespace_red_arg(
    m: &mut lean_types::monad::CommandM<'_>,
    ns: lean_obj::Obj,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    with_weak_namespace(m, Name::from_obj(ns), |m| {
        lean_obj::closure::Closure::from_obj(x)
            .into_call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
