//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Builtins.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: the builtin elaborators of the `ensure_eval_*` commands.

#![forbid(unsafe_code)]

use crate::quot::{arg, is_none, is_of_kind, matches_null, name};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Term.elabTermAndSynthesize stx expectedType?`, as a TermElabM closure.
    pap fn elab_term_and_synthesize_pap(stx: Syntax, expected: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabTermAndSynthesize___boxed" / 9;
    /// `Term.withoutErrToSorry x` (its type argument erased), as a TermElabM closure.
    pap fn without_err_to_sorry_pap(erased: Obj, x: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_ConfigEval_elabEnsureEvalTermInstance_spec__1___boxed" / 9;
    /// `ensureEvalTerm vis? kind tk t type` (CommandElabM).
    fn ensure_eval_term(m: &mut CommandM<'_>, vis: Obj, kind: Syntax, tk: Syntax, t: Syntax, ty: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_ensureEvalTerm"(vis, kind, tk, t, ty, m..2);
    /// `ensureEvalExpr vis? kind tk t type` (CommandElabM).
    fn ensure_eval_expr(m: &mut CommandM<'_>, vis: Obj, kind: Syntax, tk: Syntax, t: Syntax, ty: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_ensureEvalExpr"(vis, kind, tk, t, ty, m..2);
    /// `deriveEvalExprUsingMetaEval vis? kind tk t type` (CommandElabM).
    fn derive_eval_expr_using_meta_eval(m: &mut CommandM<'_>, vis: Obj, kind: Syntax, tk: Syntax, t: Syntax, ty: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_deriveEvalExprUsingMetaEval"(vis, kind, tk, t, ty, m..2);
}

fn unsupported<T>() -> R<T> {
    Err(crate::exception::unsupported_syntax_exception())
}

/// `$[$vis?:visibility]? $kind:attrKind <kw>%$tk $t:term` of command kind `k`:
/// `(vis?, kind, tk, t)`.
fn match_ensure(stx: &Syntax, k: &str) -> Option<(Option<Syntax>, Syntax, Syntax, Syntax)> {
    if !is_of_kind(stx, &name(&["Lean", "Elab", "ConfigEval", k])) {
        return None;
    }
    let v = arg(stx, 0);
    let vis = if is_none(&v) {
        None
    } else if matches_null(&v, 1) {
        Some(arg(&v, 0))
    } else {
        return None;
    };
    let kind = arg(stx, 1);
    if !is_of_kind(&kind, &name(&["Lean", "Parser", "Term", "attrKind"])) {
        return None;
    }
    Some((vis, kind, arg(stx, 2), arg(stx, 3)))
}

/// The common body: `t`'s type (`withoutErrToSorry <| elabTermAndSynthesize t none`), then
/// `f vis? kind tk t type`.
fn elab_with_type(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    k: &str,
    f: fn(&mut CommandM<'_>, Obj, Syntax, Syntax, Syntax, Obj) -> Result<Obj, Exception>,
) -> R<()> {
    let Some((vis, kind, tk, t)) = match_ensure(stx, k) else {
        return unsupported();
    };
    let elab =
        elab_term_and_synthesize_pap(t.clone(), lean_types::Option::<Obj>::none().into_obj());
    let x = without_err_to_sorry_pap(Obj::boxed(0), elab.into_obj());
    let ty = crate::macro_arg_util::imports::lift_term_elab_m(m, x.into_obj())?;
    f(
        m,
        lean_types::Option::from_option(vis).into_obj(),
        kind,
        tk,
        t,
        ty,
    )?;
    Ok(())
}

/// `elabEnsureEvalTermInstance`.
pub fn elab_ensure_eval_term_instance(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    elab_with_type(m, stx, "ensureEvalTermInstance", ensure_eval_term)
}

/// `elabEnsureEvalExprInstance`.
pub fn elab_ensure_eval_expr_instance(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    elab_with_type(m, stx, "ensureEvalExprInstance", ensure_eval_expr)
}

/// `elabDeriveEvalExprUsingMeta`.
pub fn elab_derive_eval_expr_using_meta(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    elab_with_type(
        m,
        stx,
        "deriveEvalExprUsingMeta",
        derive_eval_expr_using_meta_eval,
    )
}

/// Port entries of the builtin `ensure_eval_*` elaborators.
pub mod entries {
    use super::*;

    /// `elabEnsureEvalTermInstance` (a `CommandElab`).
    pub fn elab_ensure_eval_term_instance(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_ensure_eval_term_instance(m, &stx)
    }
    /// `elabEnsureEvalExprInstance` (a `CommandElab`).
    pub fn elab_ensure_eval_expr_instance(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_ensure_eval_expr_instance(m, &stx)
    }
    /// `elabDeriveEvalExprUsingMeta` (a `CommandElab`).
    pub fn elab_derive_eval_expr_using_meta(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_derive_eval_expr_using_meta(m, &stx)
    }
    #[allow(dead_code)]
    fn _n(n: Name) -> Name {
        n
    }
}

/// `expandEnsureEvalTermExprInstance`: `ensure_eval_term_expr_instances t` as
/// `ensure_eval_term_instance t` and `ensure_eval_expr_instance t` (their keywords at `tk`).
pub fn expand_ensure_eval_term_expr_instance(
    m: &mut crate::macro_m::MacroM,
    stx: &Syntax,
) -> crate::macro_m::MResult<Syntax> {
    let Some((vis, kind, tk, t)) = match_ensure(stx, "ensureEvalTermExprInstances") else {
        return m.throw_unsupported();
    };
    let q = m.quot();
    let v = q.null(vis.into_iter().collect());
    let kw = |s: &str| {
        Syntax::atom(
            lean_calls::init::prelude::from_ref(&tk, false),
            lean_obj::LString::new(s),
        )
    };
    let c1 = q.node(
        name(&["Lean", "Elab", "ConfigEval", "ensureEvalTermInstance"]),
        vec![
            v.clone(),
            kind.clone(),
            kw("ensure_eval_term_instance"),
            t.clone(),
        ],
    );
    let c2 = q.node(
        name(&["Lean", "Elab", "ConfigEval", "ensureEvalExprInstance"]),
        vec![v, kind, kw("ensure_eval_expr_instance"), t],
    );
    Ok(q.null(vec![c1, c2]))
}

/// Port entry of `expandEnsureEvalTermExprInstance`.
pub mod macro_entries {
    use super::*;
    use lean_types::init::prelude::{
        Context, Exception as MacroException, Result as EResult, State,
    };

    /// `expandEnsureEvalTermExprInstance` (a `Macro`).
    pub fn expand_ensure_eval_term_expr_instance(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = crate::macro_m::MacroM::new(ctx, st);
        let r = super::expand_ensure_eval_term_expr_instance(&mut m, &stx);
        m.finish(r)
    }
}
