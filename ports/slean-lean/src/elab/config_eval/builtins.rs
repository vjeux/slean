//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Builtins.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: the builtin elaborators of the `ensure_eval_*` commands.

#![forbid(unsafe_code)]

use crate::elab::quot::{arg, is_none, is_of_kind, matches_null, name};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Term.elabTermAndSynthesize stx expectedType?`, as a TermElabM closure.
    pap fn elab_term_and_synthesize_pap(stx: Syntax, expected: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabTermAndSynthesize___boxed" / 9;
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
    Err(crate::elab::exception::unsupported_syntax_exception())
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
    // `withoutErrToSorry elab` through the Rust `withoutErrToSorryImp`.
    let x = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |m, _| {
            crate::elab::term::term_elab_m::without_err_to_sorry_imp(m, elab.clone().into_obj())
                .map_err(lean_obj::Value::into_obj)
        },
    );
    let ty = crate::elab::macro_arg_util::imports::lift_term_elab_m(m, x.into_obj())?;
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
    #[lean_obj::builtin_command_elab(
        "Lean.Elab.ConfigEval.ensureEvalTermInstance",
        decl = "Lean.Elab.ConfigEval.elabEnsureEvalTermInstance",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:26"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabEnsureEvalTermInstance", boxed)]
    pub fn elab_ensure_eval_term_instance(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_ensure_eval_term_instance(m, &stx)
    }
    /// `elabEnsureEvalExprInstance` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Elab.ConfigEval.ensureEvalExprInstance",
        decl = "Lean.Elab.ConfigEval.elabEnsureEvalExprInstance",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:33"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabEnsureEvalExprInstance", boxed)]
    pub fn elab_ensure_eval_expr_instance(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_ensure_eval_expr_instance(m, &stx)
    }
    /// `elabDeriveEvalExprUsingMeta` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Elab.ConfigEval.deriveEvalExprUsingMeta",
        decl = "Lean.Elab.ConfigEval.elabDeriveEvalExprUsingMeta",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:47"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDeriveEvalExprUsingMeta", boxed)]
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
    m: &mut crate::elab::macro_m::MacroM,
    stx: &Syntax,
) -> crate::elab::macro_m::MResult<Syntax> {
    let Some((vis, kind, tk, t)) = match_ensure(stx, "ensureEvalTermExprInstances") else {
        return m.throw_unsupported();
    };
    let q = m.quot();
    let v = q.null(vis.into_iter().collect());
    let kw = |s: &str| {
        Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&tk, false),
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
    #[lean_obj::builtin_macro(
        "Lean.Elab.ConfigEval.ensureEvalTermExprInstances",
        decl = "Lean.Elab.ConfigEval.expandEnsureEvalTermExprInstance",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:40"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.expandEnsureEvalTermExprInstance", boxed)]
    pub fn expand_ensure_eval_term_expr_instance(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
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
    crate::elab::quot::args(stx)
        .into_iter()
        .step_by(2)
        .collect()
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
                    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                        &crate::elab::quot::get_id(&f),
                    );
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
                    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                        &crate::elab::quot::get_id(&id),
                    );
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
    let binders = crate::elab::quot::args(&arg(stx, 5));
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
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.mkEvalConfigItemView", boxed)]
    pub fn mk_eval_config_item_view(
        _m: &mut CommandM<'_>,
        entries: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> R<EvalConfigItemView> {
        super::mk_eval_config_item_view(entries.get().map(|e| e.raw()))
    }
    /// `elabDefEvalConfigItemCmd` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Elab.ConfigEval.defEvalConfigItemCmd",
        decl = "Lean.Elab.ConfigEval.elabDefEvalConfigItemCmd",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:77"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDefEvalConfigItemCmd", boxed)]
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
    m: &mut crate::elab::macro_m::MacroM,
    stx: &Syntax,
) -> crate::elab::macro_m::MResult<Vec<Syntax>> {
    let term = |k: &str| name(&["Lean", "Parser", "Term", k]);
    let ident = name(&["ident"]);
    let ids = |s: &Syntax| -> Option<Vec<Syntax>> {
        let xs = crate::elab::quot::args(&arg(s, 1));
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
                    slean_init::core_data::init::meta::defs::mk_hole(stx, false)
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
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.getBracketedBinderArgs",
        boxed
    )]
    pub fn get_bracketed_binder_args(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, lean_obj::LArray<lean_types::init::prelude::TSyntax>> {
        let mut m = crate::elab::macro_m::MacroM::new(ctx, st);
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

// ---------------------------------------------------------------------------------------------
// Builtins.lean: mkElabConfigCmd and the declare_*_config_elab macros

use crate::elab::macro_m::{MResult, MacroM};
use crate::elab::quot::Quot;
use lean_types::init::prelude::{Preresolved, PreresolvedApi};

/// The namespaces open at `Lean/Elab/ConfigEval/Builtins.lean`'s quotations (their
/// `hygieneInfo`).
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "ConfigEval"],
    &["Lean", "Meta", "Command"],
    &["Lean", "Elab", "Command"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Meta"],
];

fn tk_(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn ck(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn decl_ns(n: Name) -> Vec<Preresolved> {
    vec![
        Preresolved::decl(n.clone(), lean_types::List::nil()),
        Preresolved::namespace(n),
    ]
}

fn decl_only(n: Name) -> Vec<Preresolved> {
    vec![Preresolved::decl(n, lean_types::List::nil())]
}

fn mk_ident(n: &[&str]) -> Syntax {
    slean_init::core_data::init::meta::defs::mk_ident(name(n))
        .raw()
        .clone()
}

fn named_arg(q: &Quot, n: Syntax, v: Syntax) -> Syntax {
    q.node(
        tk_("namedArgument"),
        vec![q.atom("("), n, q.atom(":="), v, q.atom(")")],
    )
}

fn app(q: &Quot, f: Syntax, xs: Vec<Syntax>) -> Syntax {
    q.node(tk_("app"), vec![f, q.null(xs)])
}

fn explicit_binder(q: &Quot, id: Syntax, ty: Syntax, default: Option<Syntax>) -> Syntax {
    q.node(
        tk_("explicitBinder"),
        vec![
            q.atom("("),
            q.null(vec![id]),
            q.null(vec![q.atom(":"), ty]),
            q.null(
                default
                    .map(|d| q.node(tk_("binderDefault"), vec![q.atom(":="), d]))
                    .into_iter()
                    .collect(),
            ),
            q.atom(")"),
        ],
    )
}

fn do_let(q: &Quot, id: Syntax, ty: Option<Syntax>, val: Syntax) -> Syntax {
    let let_id_decl = q.node(
        tk_("letIdDecl"),
        vec![
            q.node(tk_("letId"), vec![id]),
            q.null(vec![]),
            q.null(
                ty.map(|t| q.node(tk_("typeSpec"), vec![q.atom(":"), t]))
                    .into_iter()
                    .collect(),
            ),
            q.atom(":="),
            val,
        ],
    );
    let do_let = q.node(
        tk_("doLet"),
        vec![
            q.atom("let"),
            q.null(vec![]),
            q.node(tk_("letConfig"), vec![q.null(vec![])]),
            q.node(tk_("letDecl"), vec![let_id_decl]),
        ],
    );
    q.node(tk_("doSeqItem"), vec![do_let, q.null(vec![])])
}

/// `mkElabConfigCmd monad mkMonadAdapt logExceptionsDefault mkLogExceptionsTerm doc? vis? tk
/// elabName type binders entries?` (private): the private `def_eval_config_item` setter and the
/// configuration elaborator `elabName` in `monad`.
#[allow(clippy::too_many_arguments)]
pub fn mk_elab_config_cmd(
    m: &mut MacroM,
    monad: &Syntax,
    mk_monad_adapt: &dyn Fn(&mut MacroM, Syntax) -> MResult<Syntax>,
    log_exceptions_default: &Syntax,
    mk_log_exceptions_term: &dyn Fn(&mut MacroM, Syntax) -> MResult<Syntax>,
    doc: Option<Syntax>,
    vis: Option<Syntax>,
    tk: &Syntax,
    elab_name: &Syntax,
    ty: &Syntax,
    binders: &[Syntax],
    entries: Option<Syntax>,
) -> MResult<Syntax> {
    let fn_name = slean_init::core_data::init::meta::defs::mk_ident_from(
        elab_name,
        slean_init::core_data::init::prelude::name_append(
            crate::elab::quot::get_id(elab_name),
            name(&["evalConfigItem"]),
        ),
        false,
    )
    .raw()
    .clone();
    let mut binder_args = Vec::new();
    for b in binders {
        binder_args.extend(get_bracketed_binder_args(m, b)?);
    }
    let cfg_ident = mk_ident(&["cfg"]);
    let init_ident = mk_ident(&["init"]);
    let log_ident = mk_ident(&["logExceptions"]);
    let log_term = mk_log_exceptions_term(m, log_ident.clone())?;
    let q = m.quot();
    let set_config = q.ident_pre(
        "EvalConfigItem.setConfig'",
        name(&["EvalConfigItem", "setConfig'"]),
        decl_only(name(&[
            "Lean",
            "Elab",
            "ConfigEval",
            "EvalConfigItem",
            "setConfig'",
        ])),
    );
    let on_err = q.ident("onErr");
    let call = app(
        &q,
        set_config,
        vec![
            q.ident("eval"),
            init_ident.clone(),
            cfg_ident.clone(),
            named_arg(&q, on_err.clone(), on_err),
            named_arg(&q, q.ident("logExceptions"), log_term),
        ],
    );
    let go = mk_monad_adapt(m, call)?;
    let r = slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        tk.clone(),
        elab_name.clone(),
        ty.clone(),
    ]));
    m.with_ref(&r, |m| {
        let q = m.quot();
        let cmd1 = q.node(
            name(&["Lean", "Elab", "ConfigEval", "defEvalConfigItemCmd"]),
            vec![
                q.null(vec![]),
                q.null(vec![q.node(ck("private"), vec![q.atom("private")])]),
                q.node(
                    tk_("attrKind"),
                    vec![q.null(vec![q.node(tk_("local"), vec![q.atom("local")])])],
                ),
                q.atom("def_eval_config_item"),
                fn_name.clone(),
                q.null(binders.to_vec()),
                q.atom("for"),
                ty.clone(),
                q.null(entries.into_iter().collect()),
            ],
        );
        let modifiers = q.node(
            ck("declModifiers"),
            vec![
                q.null(doc.into_iter().collect()),
                q.null(vec![]),
                q.null(vis.into_iter().collect()),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![]),
            ],
        );
        let none_null =
            slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![]));
        let decl_id = slean_init::core_data::init::prelude::mk_node(
            ck("declId"),
            lean_obj::LArray::from_vec(vec![elab_name.clone(), none_null]),
        )
        .raw()
        .clone();
        let syntax_ty = q.ident_pre(
            "Lean.Syntax",
            name(&["Lean", "Syntax"]),
            decl_ns(name(&["Lean", "Syntax"])),
        );
        let bool_ty = q.ident_pre(
            "Bool",
            name(&["Bool"]),
            vec![
                Preresolved::decl(name(&["Bool"]), lean_types::List::nil()),
                Preresolved::namespace(name(&["Lean", "Bool"])),
            ],
        );
        let empty_struct = q.node(
            name(&["choice"]),
            vec![
                q.node(name(&["term{}"]), vec![q.atom("{"), q.atom("}")]),
                q.node(
                    tk_("structInst"),
                    vec![
                        q.atom("{"),
                        q.null(vec![]),
                        q.node(tk_("structInstFields"), vec![q.null(vec![])]),
                        q.node(tk_("optEllipsis"), vec![q.null(vec![])]),
                        q.null(vec![]),
                        q.atom("}"),
                    ],
                ),
            ],
        );
        let mut all_binders = binders.to_vec();
        all_binders.push(explicit_binder(&q, cfg_ident.clone(), syntax_ty, None));
        all_binders.push(explicit_binder(
            &q,
            init_ident.clone(),
            ty.clone(),
            Some(empty_struct),
        ));
        all_binders.push(explicit_binder(
            &q,
            log_ident.clone(),
            bool_ty,
            Some(log_exceptions_default.clone()),
        ));
        let sig = q.node(
            ck("optDeclSig"),
            vec![
                q.null(all_binders),
                q.null(vec![q.node(
                    tk_("typeSpec"),
                    vec![q.atom(":"), app(&q, monad.clone(), vec![ty.clone()])],
                )]),
            ],
        );
        let eci = name(&["Lean", "Elab", "ConfigEval", "EvalConfigItem"]);
        let eval_ty = app(
            &q,
            q.ident_pre("EvalConfigItem", name(&["EvalConfigItem"]), decl_ns(eci)),
            vec![ty.clone()],
        );
        let eval_val = app(
            &q,
            q.node(tk_("explicit"), vec![q.atom("@"), fn_name.clone()]),
            binder_args.clone(),
        );
        let default_on_err = q.ident_pre(
            "EvalConfigItem.defaultOnErr",
            name(&["EvalConfigItem", "defaultOnErr"]),
            decl_only(name(&[
                "Lean",
                "Elab",
                "ConfigEval",
                "EvalConfigItem",
                "defaultOnErr",
            ])),
        );
        let mk_const = q.ident_pre(
            "mkConst",
            name(&["mkConst"]),
            decl_only(name(&["Lean", "mkConst"])),
        );
        let quoted_ty = q.node(
            tk_("doubleQuotedName"),
            vec![q.atom("`"), q.atom("`"), ty.clone()],
        );
        let on_err_val = app(
            &q,
            default_on_err,
            vec![named_arg(
                &q,
                q.ident("cfgType?"),
                app(&q, mk_const, vec![quoted_ty]),
            )],
        );
        let body = q.node(
            tk_("do"),
            vec![
                q.atom("do"),
                q.node(
                    tk_("doSeqIndent"),
                    vec![q.null(vec![
                        do_let(&q, q.ident("eval"), Some(eval_ty), eval_val),
                        do_let(&q, q.ident("onErr"), None, on_err_val),
                        q.node(
                            tk_("doSeqItem"),
                            vec![q.node(tk_("doExpr"), vec![go.clone()]), q.null(vec![])],
                        ),
                    ])],
                ),
            ],
        );
        let def = q.node(
            ck("definition"),
            vec![
                q.atom("def"),
                decl_id,
                sig,
                q.node(
                    ck("declValSimple"),
                    vec![
                        q.atom(":="),
                        body,
                        q.node(
                            name(&["Lean", "Parser", "Termination", "suffix"]),
                            vec![q.null(vec![]), q.null(vec![])],
                        ),
                        q.null(vec![]),
                    ],
                ),
                q.null(vec![]),
            ],
        );
        let decl = q.node(ck("declaration"), vec![modifiers, def]);
        Ok(q.null(vec![cmd1, decl]))
    })
}

/// `$[$doc?:docComment]? $[$vis?:visibility]? <kw>%$tk $elabName:ident $type:ident
/// $(binders)* $[$entries?:configEntries]?` of command kind `k`.
fn match_declare(
    stx: &Syntax,
    k: &str,
) -> Option<(
    Option<Syntax>,
    Option<Syntax>,
    Syntax,
    Syntax,
    Syntax,
    Vec<Syntax>,
    Option<Syntax>,
)> {
    if !is_of_kind(stx, &ce(k)) {
        return None;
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
    let doc = opt(&arg(stx, 0), Some(&ck("docComment")))?;
    let vis = opt(&arg(stx, 1), None)?;
    let elab_name = arg(stx, 3);
    let ty = arg(stx, 4);
    if !is_of_kind(&elab_name, &name(&["ident"])) || !is_of_kind(&ty, &name(&["ident"])) {
        return None;
    }
    let entries = opt(&arg(stx, 6), Some(&ce("configEntries")))?;
    Some((
        doc,
        vis,
        arg(stx, 2),
        elab_name,
        ty,
        crate::elab::quot::args(&arg(stx, 5)),
        entries,
    ))
}

/// `($l && (← read).<field>)`.
fn and_read(m: &mut MacroM, l: Syntax, field: &str) -> MResult<Syntax> {
    let q = m.quot();
    let read = q.ident_pre(
        "read",
        name(&["read"]),
        decl_only(name(&["MonadReader", "read"])),
    );
    let action = q.node(
        tk_("nestedAction"),
        vec![q.atom("←"), q.node(tk_("doExpr"), vec![read])],
    );
    let paren = q.paren(OPENS, action);
    let proj = q.node(tk_("proj"), vec![paren, q.atom("."), q.ident(field)]);
    Ok(q.node(name(&["term_&&_"]), vec![l, q.atom("&&"), proj]))
}

fn declare(
    m: &mut MacroM,
    stx: &Syntax,
    k: &str,
    monad: &[&str],
    default_true: bool,
    adapt: &dyn Fn(&mut MacroM, Syntax) -> MResult<Syntax>,
    log: &dyn Fn(&mut MacroM, Syntax) -> MResult<Syntax>,
) -> MResult<Syntax> {
    let Some((doc, vis, tk, elab_name, ty, binders, entries)) = match_declare(stx, k) else {
        return m.throw_unsupported();
    };
    let monad = slean_init::core_data::init::meta::defs::mk_c_ident(name(monad))
        .raw()
        .clone();
    let default = slean_init::core_data::init::meta::defs::mk_c_ident(name(&[
        "Bool",
        if default_true { "true" } else { "false" },
    ]))
    .raw()
    .clone();
    mk_elab_config_cmd(
        m, &monad, adapt, &default, log, doc, vis, &tk, &elab_name, &ty, &binders, entries,
    )
}

fn pure_(_m: &mut MacroM, s: Syntax) -> MResult<Syntax> {
    Ok(s)
}

/// `elabDeclareCoreConfigElab`.
pub fn elab_declare_core_config_elab(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    declare(
        m,
        stx,
        "declareCoreConfigElab",
        &["Lean", "Core", "CoreM"],
        false,
        &pure_,
        &pure_,
    )
}

/// `elabDeclareTermConfigElab`.
pub fn elab_declare_term_config_elab(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    declare(
        m,
        stx,
        "declareTermConfigElab",
        &["Lean", "Elab", "Term", "TermElabM"],
        true,
        &pure_,
        &|m, l| and_read(m, l, "errToSorry"),
    )
}

/// `elabDeclareTacticConfig`.
pub fn elab_declare_tactic_config(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    declare(
        m,
        stx,
        "declareTacticConfig",
        &["Lean", "Elab", "Tactic", "TacticM"],
        true,
        &pure_,
        &|m, l| and_read(m, l, "recover"),
    )
}

/// `elabDeclareCommandConfig`.
pub fn elab_declare_command_config(m: &mut MacroM, stx: &Syntax) -> MResult<Syntax> {
    let adapt = |m: &mut MacroM, eval: Syntax| -> MResult<Syntax> {
        let q = m.quot();
        let n = name(&["Lean", "Elab", "Command", "liftTermElabM"]);
        let f = q.ident_pre(
            "Command.liftTermElabM",
            name(&["Command", "liftTermElabM"]),
            decl_ns(n),
        );
        Ok(app(&q, f, vec![eval]))
    };
    declare(
        m,
        stx,
        "declareCommandConfig",
        &["Lean", "Elab", "Command", "CommandElabM"],
        true,
        &adapt,
        &pure_,
    )
}

/// Port entries of the `declare_*_config_elab` macros.
pub mod declare_entries {
    use super::*;
    use lean_types::init::prelude::{
        Context, Exception as MacroException, Result as EResult, State,
    };

    fn run(
        stx: Syntax,
        ctx: &Context,
        st: State,
        f: fn(&mut MacroM, &Syntax) -> MResult<Syntax>,
    ) -> EResult<MacroException, State, Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = f(&mut m, &stx);
        m.finish(r)
    }

    /// `elabDeclareCoreConfigElab` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Elab.ConfigEval.declareCoreConfigElab",
        decl = "Lean.Elab.ConfigEval.elabDeclareCoreConfigElab",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:129"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDeclareCoreConfigElab", boxed)]
    pub fn elab_declare_core_config_elab(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        run(stx, ctx, st, super::elab_declare_core_config_elab)
    }
    /// `elabDeclareTermConfigElab` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Elab.ConfigEval.declareTermConfigElab",
        decl = "Lean.Elab.ConfigEval.elabDeclareTermConfigElab",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:144"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDeclareTermConfigElab", boxed)]
    pub fn elab_declare_term_config_elab(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        run(stx, ctx, st, super::elab_declare_term_config_elab)
    }
    /// `elabDeclareTacticConfig` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Elab.ConfigEval.declareTacticConfig",
        decl = "Lean.Elab.ConfigEval.elabDeclareTacticConfig",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:159"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDeclareTacticConfig", boxed)]
    pub fn elab_declare_tactic_config(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        run(stx, ctx, st, super::elab_declare_tactic_config)
    }
    /// `elabDeclareCommandConfig` (a `Macro`).
    #[lean_obj::builtin_macro(
        "Lean.Elab.ConfigEval.declareCommandConfig",
        decl = "Lean.Elab.ConfigEval.elabDeclareCommandConfig",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:174"
    )]
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.elabDeclareCommandConfig", boxed)]
    pub fn elab_declare_command_config(
        stx: Syntax,
        ctx: &Context,
        st: State,
    ) -> EResult<MacroException, State, Syntax> {
        run(stx, ctx, st, super::elab_declare_command_config)
    }
}

/// The missing-docs handlers of the config-elab commands (`checkDefEvalConfigItemCmd`,
/// `checkDeclareCoreConfigElab`, `checkDeclareTermConfigElab`, `checkDeclareTacticConfig`,
/// `checkCommandConfigElab`): `mkSimpleHandler "config elab"` (declaration name at index 2), through
/// the linter's port.
pub mod missing_docs_entries {
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::exception::Exception;
    use lean_types::monad::CommandM;

    fn config_elab_handler(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        // `Lean.Linter.MissingDocs.mkSimpleHandler "config elab" 2 stx`: the linter's port.
        crate::elab::linter::missing_docs::mk_simple_handler(c, "config elab", 2, stx)
    }

    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Elab.ConfigEval.defEvalConfigItemCmd",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDefEvalConfigItemCmd",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:88"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDefEvalConfigItemCmd",
        boxed
    )]
    pub fn check_def_eval_config_item_cmd(
        c: &mut CommandM<'_>,
        stx: &Syntax,
    ) -> Result<(), Exception> {
        config_elab_handler(c, stx)
    }
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Elab.ConfigEval.declareCoreConfigElab",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareCoreConfigElab",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:141"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareCoreConfigElab",
        boxed
    )]
    pub fn check_declare_core_config_elab(
        c: &mut CommandM<'_>,
        stx: &Syntax,
    ) -> Result<(), Exception> {
        config_elab_handler(c, stx)
    }
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Elab.ConfigEval.elabDeclareTermConfigElab",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareTermConfigElab",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:156"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareTermConfigElab",
        boxed
    )]
    pub fn check_declare_term_config_elab(
        c: &mut CommandM<'_>,
        stx: &Syntax,
    ) -> Result<(), Exception> {
        config_elab_handler(c, stx)
    }
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Elab.ConfigEval.elabDeclareTacticConfig",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareTacticConfig",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:171"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkDeclareTacticConfig",
        boxed
    )]
    pub fn check_declare_tactic_config(
        c: &mut CommandM<'_>,
        stx: &Syntax,
    ) -> Result<(), Exception> {
        config_elab_handler(c, stx)
    }
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Elab.ConfigEval.elabDeclareCommandConfig",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkCommandConfigElab",
        lean_src = "Lean/Elab/ConfigEval/Builtins.lean:186"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Builtins.0.Lean.Elab.ConfigEval.checkCommandConfigElab",
        boxed
    )]
    pub fn check_command_config_elab(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        config_elab_handler(c, stx)
    }
}
