//! Port of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Metavariable.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0) on lean-obj's safe API: how metavariables print (`?_`, `?n`, `?m.5`,
//! `?_mvar.7`) and the hover description of a metavariable.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Name, NameApi, SourceInfo, Syntax, SyntaxApi, TSyntax, TSyntaxApi,
};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId, MVarIdApi};
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::lean::meta::basic::{ContextApi as MetaContextApi, StateApi as MetaStateApi};
use lean_types::lean::metavar_context::{
    DelayedMetavarAssignmentApi, MetavarContext, MetavarDecl, MetavarDeclApi, MetavarKind,
};
use lean_types::monad::{DelabM, MetaM};
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;
type R<T> = Result<T, Exception>;

fn mctx(m: &MetaM<'_>) -> MetavarContext {
    m.with_state(|s| s.mctx().clone())
}

fn lctx(m: &MetaM<'_>) -> LocalContext {
    m.ctx().lctx().clone()
}

fn find_decl(m: &mut MetaM<'_>, mvar: &MVarId) -> R<Option<MetavarDecl>> {
    Ok(
        crate::meta::meta_basic::exports::mvar_id_find_decl_q(m, mvar)?
            .get()
            .cloned(),
    )
}

fn get_assignment(m: &MetaM<'_>, mvar: &MVarId) -> Option<Expr> {
    crate::data::vocab::metavar_context::get_expr_assignment_core_q(&mctx(m), mvar)
        .get()
        .cloned()
}

fn get_delayed(
    m: &MetaM<'_>,
    mvar: &MVarId,
) -> Option<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(&mctx(m), mvar)
        .get()
        .cloned()
}

/// `instantiateMVars e` in `MetaM`.
fn instantiate_mvars(m: &mut MetaM<'_>, e: Expr) -> Expr {
    if !crate::data::vocab::expr::has_mvar(&e) {
        return e;
    }
    let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx(m), e);
    let (e2, mctx2) = (r.fst().clone(), r.snd().clone());
    m.state().update(|s| s.with_mctx(mctx2));
    e2
}

/// What `delabMVarAuxAux` chooses: the placeholder, a reachable name, or an unreachable one.
enum MVarName {
    Placeholder,
    Named(Name),
    Dead(Name),
}

/// `delabMVarAuxAux m … ppMVars ppMVarsAnonymous` (private).
fn mvar_name(m: &mut MetaM<'_>, mvar: &MVarId, pp_mvars: bool, pp_anon: bool) -> R<MVarName> {
    if !pp_mvars {
        return Ok(MVarName::Placeholder);
    }
    match find_decl(m, mvar)? {
        Some(decl) => {
            let un = decl.user_name().clone();
            if crate::data::data::name::is_anonymous(&un) {
                if pp_anon {
                    Ok(MVarName::Named(Name::num(
                        name(&["m"]),
                        decl.index().add(&Nat::small(1)),
                    )))
                } else {
                    Ok(MVarName::Placeholder)
                }
            } else {
                let found = crate::data::vocab::metavar_context::find_user_name_q(&mctx(m), &un);
                if found.get() == Some(mvar) {
                    Ok(MVarName::Named(un))
                } else {
                    Ok(MVarName::Dead(un))
                }
            }
        }
        None => Ok(MVarName::Named(
            slean_init::core_data::init::meta::defs::name_replace_prefix(
                mvar.name().clone(),
                &name(&["_uniq"]),
                &name(&["_mvar"]),
            ),
        )),
    }
}

fn synthetic_hole(info: &SourceInfo, arg: Syntax) -> Syntax {
    let q = Syntax::atom(info.clone(), LString::new("?"));
    Syntax::node(
        info.clone(),
        name(&["Lean", "Parser", "Term", "syntheticHole"]),
        LArray::from_vec(vec![q, arg]),
    )
}

/// `delabMVarAux m`: `?_`, `?n`, or `?n` with a macro scope when `n` is unreachable.
pub fn delab_mvar_aux(m: &mut DelabM<'_>, mvar: &MVarId) -> R<TSyntax> {
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let pp_mvars = crate::pp::delab_options::get_pp_mvars(&opts);
    let opts = crate::pp::delab_basic::get_options_at_curr_pos(m)?;
    let pp_anon = crate::pp::delab_options::get_pp_mvars_anonymous(&opts);
    let choice = mvar_name(m.inner_mut(), mvar, pp_mvars, pp_anon)?;
    let r = m.inner().inner().ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let stx = match choice {
        MVarName::Placeholder => {
            synthetic_hole(&info, Syntax::atom(info.clone(), LString::new("_")))
        }
        MVarName::Named(n) => synthetic_hole(
            &info,
            slean_init::core_data::init::meta::defs::mk_ident(n)
                .raw()
                .clone(),
        ),
        MVarName::Dead(n) => {
            let ctx = slean_init::core_data::init::prelude::name_append(
                name(&["_delabMVar"]),
                mvar.name().clone(),
            );
            let n2 = slean_init::core_data::init::prelude::add_macro_scope(ctx, n, Nat::small(0));
            synthetic_hole(
                &info,
                slean_init::core_data::init::meta::defs::mk_ident(n2)
                    .raw()
                    .clone(),
            )
        }
    };
    Ok(TSyntax::mk(stx))
}

/// `delabMVarAsStr m` (private).
pub fn delab_mvar_as_str(m: &mut MetaM<'_>, mvar: &MVarId) -> R<String> {
    use lean_types::lean::core_m::ColdApi as _;
    let opts = m.inner().ctx().to_cold().options().clone();
    let pp_mvars = crate::pp::delab_options::get_pp_mvars(&opts);
    let pp_anon = crate::pp::delab_options::get_pp_mvars_anonymous(&opts);
    let to_s = |n: Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
            .as_str()
            .to_owned()
    };
    Ok(match mvar_name(m, mvar, pp_mvars, pp_anon)? {
        MVarName::Placeholder => "?_".to_owned(),
        MVarName::Named(n) => format!("?{}", to_s(n)),
        MVarName::Dead(n) => format!("?{} (unreachable)", to_s(n)),
    })
}

fn mk_fvar(id: &FVarId) -> Expr {
    Expr::fvar(id.clone())
}

/// `checkDelayedMVarAssignment e decl`: `e` applies the pending metavariable to distinct free
/// variables in place of its context's non-let variables.
pub fn check_delayed_mvar_assignment(
    m: &mut MetaM<'_>,
    e: &Expr,
    decl: &lean_types::lean::metavar_context::DelayedMetavarAssignment,
) -> R<bool> {
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let fvars = decl.fvars();
    if args.len() != fvars.len() {
        return Ok(false);
    }
    let Some(mdecl) = find_decl(m, decl.mvar_id_pending())? else {
        return Ok(false);
    };
    let mut seen: Vec<FVarId> = Vec::new();
    for (fvar, arg) in fvars.iter().zip(args.iter()) {
        let fvar_id = crate::data::vocab::expr::fvar_id_bang(fvar);
        let Some(ldecl) = crate::data::vocab::local_context::find_fvar_q(
            mdecl.lctx().clone(),
            &mk_fvar(&fvar_id),
        )
        .get()
        .cloned() else {
            return Ok(false);
        };
        if !crate::data::vocab::local_context::has_value(&ldecl, false) {
            let ExprView::Fvar { fvar_id: arg_id } = arg.view() else {
                return Ok(false);
            };
            if seen.iter().any(|s| s == arg_id) {
                return Ok(false);
            }
            seen.push(arg_id.clone());
        }
    }
    Ok(true)
}

/// `getDelayedMVarIdPending mvarIdPending`: follows delayed assignments to the metavariable that
/// stands for the pending one.
pub fn get_delayed_mvar_id_pending(m: &mut MetaM<'_>, pending: MVarId) -> R<MVarId> {
    let Some(e) = get_assignment(m, &pending) else {
        return Ok(pending);
    };
    if !crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn_prime(&e)) {
        return Ok(pending);
    }
    let e = crate::data::vocab::expr::consume_mdata(&instantiate_mvars(m, e));
    if let ExprView::Mvar { mvar_id } = e.view() {
        return Ok(mvar_id.clone());
    }
    let f = crate::data::vocab::expr::get_app_fn_prime(&e);
    let ExprView::Mvar { mvar_id } = f.view() else {
        return Ok(pending);
    };
    match get_delayed(m, mvar_id) {
        Some(decl) => {
            if !check_delayed_mvar_assignment(m, &e, &decl)? {
                return Ok(pending);
            }
            get_delayed_mvar_id_pending(m, decl.mvar_id_pending().clone())
        }
        None => Ok(pending),
    }
}

const DELAYED_EXPL: &str = "Substitution is delayed until the metavariable's value contains no metavariables, since all occurrences of the variables from its local context will need to be replaced with expressions that are valid in the current context.";

fn wrap(n: &str) -> String {
    format!("`{n}`")
}

/// `Nat.plural n singular`.
fn plural(n: usize, singular: &str) -> String {
    if n == 1 {
        singular.to_owned()
    } else {
        format!("{singular}s")
    }
}

/// `describeMVar.namesToString`.
fn names_to_string(ns: &[Name]) -> String {
    let parts: Vec<String> = ns
        .iter()
        .map(|n| {
            wrap(
                &if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
                    format!(
                        "{} (unreachable)",
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            slean_init::core_data::init::prelude::name_erase_macro_scopes(n),
                            true
                        )
                        .as_str()
                    )
                } else {
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        n.clone(),
                        true,
                    )
                    .as_str()
                    .to_owned()
                },
            )
        })
        .collect();
    parts.join(", ")
}

/// The local declarations of a context, in order.
fn decls(l: &LocalContext) -> Vec<LocalDecl> {
    // `LocalContext.foldr` from the last declaration to the first, consing: the list in order
    let f = Closure::from_fn_with(vec![], 2, |_, mut args| {
        let acc = args.pop().expect("the list");
        let d = args.pop().expect("a declaration");
        lean_types::List::<Obj>::cons(d, lean_types::List::<Obj>::from_obj(acc)).into_obj()
    });
    let nil = lean_types::List::<Obj>::nil().into_obj();
    let l: Obj = crate::data::vocab::local_context::lctx_foldr(l.clone(), f.into_obj(), nil);
    lean_types::List::<Obj>::from_obj(l)
        .iter()
        .map(|d| LocalDecl::from_obj(d.clone()))
        .collect()
}

fn decl_fvar_id(d: &LocalDecl) -> FVarId {
    crate::data::vocab::local_context::fvar_id(d)
}

/// `describeMVar.extraLCtxVars mdecl`.
fn extra_lctx_vars(m: &MetaM<'_>, mdecl: &MetavarDecl) -> String {
    let l = lctx(m);
    let ns: Vec<Name> = decls(mdecl.lctx())
        .iter()
        .filter(|d| !crate::data::vocab::local_context::contains(&l, &decl_fvar_id(d)))
        .map(crate::data::vocab::local_context::user_name)
        .collect();
    if ns.is_empty() {
        String::new()
    } else {
        format!(
            "\n\nAdditional {} in this metavariable's local context: {}",
            plural(ns.len(), "variable"),
            names_to_string(&ns)
        )
    }
}

/// `describeMVar.absentLCtxVars mdecl`.
fn absent_lctx_vars(m: &MetaM<'_>, mdecl: &MetavarDecl, init_indices: &Nat) -> String {
    let l = lctx(m);
    let ns: Vec<Name> = decls(&l)
        .iter()
        .filter(|d| {
            let idx = crate::data::vocab::local_context::index(d);
            !(idx >= *init_indices
                || crate::data::vocab::local_context::contains(mdecl.lctx(), &decl_fvar_id(d)))
        })
        .map(crate::data::vocab::local_context::user_name)
        .collect();
    if ns.is_empty() {
        String::new()
    } else {
        format!(
            "\n\n{} absent from this metavariable's local context: {}",
            plural(ns.len(), "Variable"),
            names_to_string(&ns)
        )
    }
}

/// `describeMVar.collectAwaiting e`.
fn collect_awaiting(m: &mut MetaM<'_>, e: Expr) -> R<String> {
    let mut awaiting: Vec<MVarId> =
        crate::meta::collect_mvars::exports::get_mvars_no_delayed(m, e)?
            .iter()
            .cloned()
            .collect();
    let l = lctx(m);
    let mut filtered = Vec::new();
    for mv in &awaiting {
        let md = crate::meta::meta_basic::exports::mvar_id_get_decl(m, mv.clone())?;
        if !crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
            md.lctx(),
            &l,
            &LArray::new(),
        ) {
            filtered.push(mv.clone());
        }
    }
    if !filtered.is_empty() {
        awaiting = filtered;
    }
    if awaiting.is_empty() {
        return Ok(String::new());
    }
    let mut strs = Vec::new();
    for mv in &awaiting {
        strs.push(wrap(&delab_mvar_as_str(m, mv)?));
    }
    Ok(format!(
        " Substitution is awaiting assignment of the following {}: {}",
        plural(strs.len(), "metavariable"),
        strs.join(", ")
    ))
}

/// `describeMVar mvarId lctxInitIndices fromDelayed` (private): the hover text of a metavariable.
pub fn describe_mvar(
    m: &mut MetaM<'_>,
    mvar: &MVarId,
    init_indices: &Nat,
    from_delayed: bool,
) -> R<String> {
    let Some(decl) = find_decl(m, mvar)? else {
        return Ok("[Error: This metavariable is not present in the metavariable context. Please report this issue.]".to_owned());
    };
    let mut msg;
    if let Some(d) = get_delayed(m, mvar) {
        let pending = get_delayed_mvar_id_pending(m, d.mvar_id_pending().clone())?;
        match find_decl(m, &pending)? {
            Some(decl_pending) => {
                msg = format!(
                    "Part of the encoding of the *delayed assignment* mechanism. Represents the metavariable {}, which has additional local context variables. {DELAYED_EXPL}",
                    wrap(&delab_mvar_as_str(m, &pending)?)
                );
                if let Some(e) = get_assignment(m, &pending) {
                    msg.push_str(&collect_awaiting(m, e)?);
                }
                msg.push_str(&extra_lctx_vars(m, &decl_pending));
            }
            None => {
                msg = "[Error: This delayed assignment refers to a metavariable not present in the metavariable context. Please report this issue.]".to_owned();
            }
        }
        return Ok(msg);
    }
    msg = match decl.kind() {
        MetavarKind::Natural => "A metavariable representing an expression that should be solved for by unification during the elaboration process. They are created during elaboration as placeholders for implicit arguments and by `_` placeholder syntax.",
        MetavarKind::Synthetic => "A metavariable representing a typeclass instance whose synthesis is still pending. They can be solved for by unification during the elaboration process, but the inferred expression and the synthesized instance must be definitionally equal.",
        MetavarKind::SyntheticOpaque => "A metavariable representing a tactic goal or an expression whose elaboration is still pending. They usually act like constants until they are completely solved for. They can be created using `?_` and `?n` synthetic placeholder syntax.",
    }
    .to_owned();
    let un = decl.user_name().clone();
    if !crate::data::data::name::is_anonymous(&un) {
        let found = crate::data::vocab::metavar_context::find_user_name_q(&mctx(m), &un);
        if found.get() != Some(mvar) {
            msg.push_str("\n\nThis metavariable has a name but it is unreachable.");
        }
    }
    if let Some(e) = get_assignment(m, mvar) {
        if !from_delayed {
            msg.push_str("\n\nThis metavariable has been assigned.");
        } else {
            msg.push_str("\n\nThis metavariable has been assigned, but it appears here via a *delayed assignment*. ");
            msg.push_str(DELAYED_EXPL);
            msg.push_str(&collect_awaiting(m, e)?);
        }
    } else if !is_assignable(m, mvar)? {
        msg.push_str("\n\nThis metavariable cannot be assigned due to the current metavariable context depth.");
    } else if from_delayed {
        msg.push_str("\n\nThis metavariable appears here via a *delayed assignment*. ");
        msg.push_str(DELAYED_EXPL);
    }
    if from_delayed
        && !crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
            decl.lctx(),
            &lctx(m),
            &LArray::new(),
        )
    {
        msg.push_str(&extra_lctx_vars(m, &decl));
    } else {
        msg.push_str(&absent_lctx_vars(m, &decl, init_indices));
    }
    Ok(msg)
}

/// `MVarId.isAssignable mvarId`: its depth is the context's.
fn is_assignable(m: &mut MetaM<'_>, mvar: &MVarId) -> R<bool> {
    use lean_types::lean::metavar_context::MetavarContextApi;
    let d = crate::meta::meta_basic::exports::mvar_id_get_decl(m, mvar.clone())?;
    Ok(*d.depth() == *mctx(m).depth())
}

lean_obj::import! {
    /// `mkDescribeMVar`'s closure (`fun ppCtx => ppCtx.runMetaM (describeMVar …)`), as compiled
    /// code builds it over the metavariable, the context's initial local index and `fromDelayed`.
    pap fn describe_lam_pap(mvar: Obj, init_indices: Obj, from_delayed: Obj) -> Closure = "l_Lean_PrettyPrinter_Delaborator_mkDescribeMVar___redArg___lam__0___boxed" / 5;
}

/// `mkDescribeMVar mvarId fromDelayed`: the description, computed when the hover asks for it.
pub fn mk_describe_mvar(m: &mut DelabM<'_>, mvar: MVarId, from_delayed: bool) -> R<Obj> {
    use lean_types::lean::pretty_printer::delaborator::basic::ContextApi as _;
    let init = m.ctx().lctx_init_indices().clone();
    Ok(describe_lam_pap(
        mvar.into_obj(),
        init.into_obj(),
        Obj::boxed(usize::from(from_delayed)),
    )
    .into_obj())
}

/// Port entries of `Lean.PrettyPrinter.Delaborator.Metavariable`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    /// `delabMVarAux`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.delabMVarAux", boxed)]
    pub fn delab_mvar_aux(m: &mut DelabM<'_>, mvar: MVarId) -> R<TSyntax> {
        super::delab_mvar_aux(m, &mvar)
    }
    /// `checkDelayedMVarAssignment`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.checkDelayedMVarAssignment", boxed)]
    pub fn check_delayed_mvar_assignment(
        m: &mut MetaM<'_>,
        e: Expr,
        decl: lean_types::lean::metavar_context::DelayedMetavarAssignment,
    ) -> R<bool> {
        super::check_delayed_mvar_assignment(m, &e, &decl)
    }
    /// `getDelayedMVarIdPending`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.getDelayedMVarIdPending", boxed)]
    pub fn get_delayed_mvar_id_pending(m: &mut MetaM<'_>, pending: MVarId) -> R<MVarId> {
        super::get_delayed_mvar_id_pending(m, pending)
    }
    /// `mkDescribeMVar`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.mkDescribeMVar", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn mk_describe_mvar(m: &mut DelabM<'_>, mvar: MVarId, from_delayed: bool) -> R<Obj> {
        super::mk_describe_mvar(m, mvar, from_delayed)
    }
    /// `delabMVarAsStr` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Metavariable.0.Lean.PrettyPrinter.Delaborator.delabMVarAsStr",
        boxed
    )]
    pub fn delab_mvar_as_str(m: &mut MetaM<'_>, mvar: MVarId) -> R<LString> {
        Ok(LString::new(&super::delab_mvar_as_str(m, &mvar)?))
    }
    /// `describeMVar` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.Metavariable.0.Lean.PrettyPrinter.Delaborator.describeMVar",
        boxed
    )]
    pub fn describe_mvar(
        m: &mut MetaM<'_>,
        mvar: MVarId,
        init_indices: &Nat,
        from_delayed: bool,
    ) -> R<LString> {
        Ok(LString::new(&super::describe_mvar(
            m,
            &mvar,
            init_indices,
            from_delayed,
        )?))
    }
}

lean_obj::import! {
    /// `describeMVar mvarId lctxInitIndices fromDelayed` as a `MetaM` action.
    pap fn describe_mvar_pap(mvar: Obj, init_indices: Obj, from_delayed: Obj) -> Closure = "l___private_Lean_PrettyPrinter_Delaborator_Metavariable_0__Lean_PrettyPrinter_Delaborator_describeMVar___boxed" / 8;
}

/// `mkDescribeMVar._lam_0` (src/Lean/PrettyPrinter/Delaborator/Metavariable.lean): `fun ppCtx =>
/// ppCtx.runMetaM do describeMVar mvarId lctxInitIndices (fromDelayed := fromDelayed)`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Delaborator.mkDescribeMVar._redArg._lam_0",
    world,
    boxed
)]
pub fn mk_describe_mvar_lam_0(mvar: Obj, init_indices: Obj, from_delayed: u8, pp_ctx: Obj) -> Obj {
    let x = describe_mvar_pap(mvar, init_indices, Obj::boxed(usize::from(from_delayed)));
    let r = crate::meta::basic_misc::exports::pp_context_run_meta_m(
        &lean_types::lean::data::pp_context::PPContext::from_obj(pp_ctx),
        x.into_obj(),
    );
    // an `IO` result: `EST.Out`
    lean_obj::closure::est_out(r.map(|s| s.into_obj()).map_err(|e| e.into_obj()))
}
