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

// ---------------------------------------------------------------------------------------------
// def_eval_config_item (Builtins.lean: mkEvalConfigItemView, elabDefEvalConfigItemCmd)

use lean_types::lean::elab::config_eval::derive_eval_config_item::{
    EvalConfigItemHandler, EvalConfigItemHandlerKind, EvalConfigItemView,
};

lean_obj::import! {
    /// `defEvalConfigItem doc? vis? kind tk struct fn binders view` (CommandElabM).
    fn def_eval_config_item(m: &mut CommandM<'_>, doc: Obj, vis: Obj, kind: Syntax, tk: Syntax, strct: Syntax, f: Syntax, binders: Obj, view: EvalConfigItemView) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_defEvalConfigItem"(doc, vis, kind, tk, strct, f, binders, view, m..2);
}

fn ce(k: &str) -> Name {
    name(&["Lean", "Elab", "ConfigEval", k])
}

/// The elements of a separated list (`getSepElems`).
fn sep_elems(stx: &Syntax) -> Vec<Syntax> {
    crate::quot::args(stx).into_iter().step_by(2).collect()
}

/// `mkEvalConfigItemView entries?`: the omitted fields and option handlers of a `where` clause.
pub fn mk_eval_config_item_view(entries: Option<&Syntax>) -> R<EvalConfigItemView> {
    let mut omit_fields: Vec<lean_types::Prod<lean_types::init::prelude::TSyntax, Name>> =
        Vec::new();
    let mut handlers: Vec<EvalConfigItemHandler> = Vec::new();
    if let Some(entries) = entries {
        if !is_of_kind(entries, &ce("configEntries")) {
            return unsupported();
        }
        let es = sep_elems(&arg(entries, 1));
        if !es.iter().all(|e| is_of_kind(e, &ce("configEntry"))) {
            return unsupported();
        }
        for entry in &es {
            if !is_of_kind(entry, &ce("configEntry")) {
                return unsupported();
            }
            let e0 = arg(entry, 0);
            if is_of_kind(&e0, &ce("configEntryOmit")) {
                for f in sep_elems(&arg(&e0, 1)) {
                    let n = lean_calls::init::prelude::erase_macro_scopes(&crate::quot::get_id(&f));
                    omit_fields.push(lean_types::Prod::new(
                        lean_types::init::prelude::TSyntax::from_obj(f.into_obj()),
                        n,
                    ));
                }
            } else if is_of_kind(&e0, &ce("configEntryHandler")) {
                let key = arg(&e0, 1);
                if !is_of_kind(&key, &ce("configEntryHandlerKey")) {
                    return unsupported();
                }
                let body = arg(&e0, 3);
                let k0 = arg(&key, 0);
                let (opt_name, kind) = if is_of_kind(&k0, &ce("configEntryHandlerKeyPrefix")) {
                    let id = arg(&k0, 0);
                    if !is_of_kind(&id, &name(&["ident"])) {
                        return unsupported();
                    }
                    let star = arg(&k0, 1);
                    let n =
                        lean_calls::init::prelude::erase_macro_scopes(&crate::quot::get_id(&id));
                    if matches_null(&star, 0) {
                        (n, EvalConfigItemHandlerKind::Exact)
                    } else if matches_null(&star, 2) {
                        (n, EvalConfigItemHandlerKind::Wildcard)
                    } else {
                        return unsupported();
                    }
                } else if is_of_kind(&k0, &ce("configEntryHandlerKeyWildcard")) {
                    (Name::anonymous(), EvalConfigItemHandlerKind::Wildcard)
                } else {
                    return unsupported();
                };
                handlers.push(EvalConfigItemHandler::mk(
                    key,
                    opt_name,
                    kind,
                    lean_types::init::prelude::TSyntax::from_obj(body.into_obj()),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                ));
            } else {
                return unsupported();
            }
        }
    }
    Ok(EvalConfigItemView::mk(
        lean_obj::LArray::from_vec(omit_fields),
        lean_obj::LArray::from_vec(handlers),
    ))
}

/// `elabDefEvalConfigItemCmd`: `def_eval_config_item fn binders* for struct [where …]`.
pub fn elab_def_eval_config_item_cmd(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &ce("defEvalConfigItemCmd")) {
        return unsupported();
    }
    let opt = |s: &Syntax, k: Option<&Name>| -> Option<Option<Syntax>> {
        if is_none(s) {
            Some(None)
        } else if matches_null(s, 1) && k.is_none_or(|k| is_of_kind(&arg(s, 0), k)) {
            Some(Some(arg(s, 0)))
        } else {
            None
        }
    };
    let Some(doc) = opt(
        &arg(stx, 0),
        Some(&name(&["Lean", "Parser", "Command", "docComment"])),
    ) else {
        return unsupported();
    };
    let kind = arg(stx, 2);
    if !is_of_kind(&kind, &name(&["Lean", "Parser", "Term", "attrKind"])) {
        return unsupported();
    }
    let f = arg(stx, 4);
    let strct = arg(stx, 7);
    if !is_of_kind(&f, &name(&["ident"])) || !is_of_kind(&strct, &name(&["ident"])) {
        return unsupported();
    }
    let tk = arg(stx, 3);
    let binders = crate::quot::args(&arg(stx, 5));
    let Some(entries) = opt(&arg(stx, 8), Some(&ce("configEntries"))) else {
        return unsupported();
    };
    let Some(vis) = opt(&arg(stx, 1), None) else {
        return unsupported();
    };
    let view = mk_eval_config_item_view(entries.as_ref())?;
    def_eval_config_item(
        m,
        lean_types::Option::from_option(doc).into_obj(),
        lean_types::Option::from_option(vis).into_obj(),
        kind,
        tk,
        strct,
        f,
        lean_obj::LArray::from_vec(binders).into_obj(),
        view,
    )?;
    Ok(())
}

/// Port entries of `def_eval_config_item`.
pub mod def_entries {
    use super::*;

    /// `mkEvalConfigItemView` (CommandElabM).
    pub fn mk_eval_config_item_view(
        _m: &mut CommandM<'_>,
        entries: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> R<EvalConfigItemView> {
        super::mk_eval_config_item_view(entries.get().map(|e| e.raw()))
    }
    /// `elabDefEvalConfigItemCmd` (a `CommandElab`).
    pub fn elab_def_eval_config_item_cmd(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_def_eval_config_item_cmd(m, &stx)
    }
}

// ---------------------------------------------------------------------------------------------
// Builtins.lean: getBracketedBinderArgs

lean_obj::import! {
    /// `Macro.throwErrorAt ref msg` (MacroM, its type argument erased).
    fn macro_throw_error_at(r#ref: &Syntax, msg: lean_obj::LString, ctx: &lean_types::init::prelude::Context, st: lean_types::init::prelude::State) -> lean_types::init::prelude::Result<lean_types::init::prelude::Exception, lean_types::init::prelude::State, Obj> =
        "l_Lean_Macro_throwErrorAt___redArg";
}

/// `getBracketedBinderArgs stx` (private): the arguments a bracketed binder's names stand for
/// (`_` for an anonymous instance binder).
pub fn get_bracketed_binder_args(
    m: &mut crate::macro_m::MacroM,
    stx: &Syntax,
) -> crate::macro_m::MResult<Vec<Syntax>> {
    let term = |k: &str| name(&["Lean", "Parser", "Term", k]);
    let ident = name(&["ident"]);
    let ids = |s: &Syntax| -> Option<Vec<Syntax>> {
        let xs = crate::quot::args(&arg(s, 1));
        xs.iter().all(|x| is_of_kind(x, &ident)).then_some(xs)
    };
    let found =
        if is_of_kind(stx, &term("explicitBinder")) || is_of_kind(stx, &term("implicitBinder")) {
            let t = arg(stx, 2);
            if is_none(&t) || matches_null(&t, 2) {
                ids(stx)
            } else {
                None
            }
        } else if is_of_kind(stx, &term("strictImplicitBinder")) {
            if matches_null(&arg(stx, 2), 2) {
                ids(stx)
            } else {
                None
            }
        } else if is_of_kind(stx, &term("instBinder")) {
            let o = arg(stx, 1);
            if matches_null(&o, 2) {
                let id = arg(&o, 0);
                is_of_kind(&id, &ident).then(|| vec![id])
            } else if matches_null(&o, 0) {
                Some(vec![
                    lean_calls::init::meta::defs::mk_hole(stx, false)
                        .raw()
                        .clone(),
                ])
            } else {
                None
            }
        } else {
            None
        };
    match found {
        Some(v) => Ok(v),
        None => {
            let r = m.call(|ctx, st| {
                macro_throw_error_at(stx, lean_obj::LString::new("Unsupported binder"), ctx, st)
            })?;
            let _ = r;
            unreachable!("Macro.throwErrorAt returned")
        }
    }
}

/// Port entry of `getBracketedBinderArgs`.
pub mod binder_entries {
    use super::*;
    use lean_types::init::prelude::{
        Context, Exception as MacroException, Result as EResult, State,
    };

    /// `getBracketedBinderArgs` (private, MacroM).
    pub fn get_bracketed_binder_args(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_obj::LArray<lean_types::init::prelude::TSyntax>> {
        let mut m = crate::macro_m::MacroM::new(ctx, st);
        let r = super::get_bracketed_binder_args(&mut m, &stx).map(|v| {
            lean_obj::LArray::from_vec(
                v.into_iter()
                    .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.into_obj()))
                    .collect(),
            )
        });
        m.finish(r)
    }
}
