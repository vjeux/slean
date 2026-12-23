//! Port of Lean v4.35.0's `src/Lean/Linter/List.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the off-by-default `linter.indexVariables` (index, width and `BitVec`
//! width variables named `i`/`j`/`k`, `n`/`m`, `w`).

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::elab::linter::rt_helpers::{get_info_trees, log_lint};
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::elab::info_tree::types::{ContextInfo, Info, InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt;

type R<T> = Result<T, Exception>;

lean_obj::global! {
    /// `linter.indexVariables : Lean.Option Bool`.
    pub static LINTER_INDEX_VARIABLES: Obj = "l_Lean_Linter_List_linter_indexVariables";
}

/// `match_expr e with | f a₁ … aₙ => …`: `e`'s arguments when it is (after cleaning up
/// annotations at each application) `f` applied to exactly `n` arguments.
fn match_app(e: &Expr, f: &[&str], n: usize) -> Option<Vec<Expr>> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (fun, arg) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(arg);
        e = crate::data::vocab::expr2::cleanup_annotations(fun);
    }
    match e.view() {
        ExprView::Const { decl_name, .. } if *decl_name == name(f) => {
            args.reverse();
            Some(args)
        }
        _ => None,
    }
}

/// The `(head, arity, index positions)` table of `numericalIndices`.
const INDEX_FNS: &[(&[&str], usize, &[usize])] = &[
    (&["GetElem", "getElem"], 8, &[6]),
    (&["GetElem?", "getElem?"], 7, &[6]),
    (&["List", "take"], 3, &[1]),
    (&["List", "drop"], 3, &[1]),
    (&["List", "set"], 4, &[2]),
    (&["List", "insertIdx"], 4, &[2]),
    (&["List", "eraseIdx"], 3, &[2]),
    (&["List", "modify"], 4, &[2]),
    (&["List", "zipIdx"], 3, &[2]),
    (&["Array", "extract"], 4, &[2, 3]),
    (&["Array", "take"], 3, &[2]),
    (&["Array", "drop"], 3, &[2]),
    (&["Array", "shrink"], 3, &[2]),
    (&["Array", "set"], 5, &[2]),
    (&["Array", "uset"], 5, &[2]),
    (&["Array", "setIfInBounds"], 4, &[2]),
    (&["Array", "insertIdx"], 5, &[2]),
    (&["Array", "insertIdxIfInBounds"], 4, &[2]),
    (&["Array", "insertIdx!"], 4, &[2]),
    (&["Array", "eraseIdx"], 4, &[2]),
    (&["Array", "eraseIdxIfInBounds"], 3, &[2]),
    (&["Array", "eraseIdx!"], 3, &[2]),
    (&["Array", "modify"], 4, &[2]),
    (&["Array", "zipIdx"], 3, &[2]),
    (&["Array", "swap"], 5, &[2, 3]),
    (&["Vector", "extract"], 5, &[3, 4]),
    (&["Vector", "take"], 4, &[3]),
    (&["Vector", "drop"], 4, &[3]),
    (&["Vector", "shrink"], 4, &[3]),
    (&["Vector", "set"], 6, &[3]),
    (&["Vector", "setIfInBounds"], 5, &[3]),
    (&["Vector", "insertIdx"], 6, &[3]),
    (&["Vector", "eraseIdx"], 5, &[3]),
    (&["Vector", "insertIdx!"], 5, &[3]),
    (&["Vector", "eraseIdx!"], 4, &[3]),
    (&["Vector", "zipIdx"], 4, &[3]),
    (&["Vector", "swap"], 6, &[3, 4]),
];

/// The table of `numericalWidths`.
const WIDTH_FNS: &[(&[&str], usize, &[usize])] = &[
    (&["List", "replicate"], 3, &[1]),
    (&["Array", "replicate"], 3, &[1]),
    (&["Vector", "replicate"], 3, &[1]),
    (&["List", "range"], 1, &[0]),
    (&["List", "range'"], 3, &[1]),
    (&["Array", "range"], 1, &[0]),
    (&["Array", "range'"], 3, &[1]),
    (&["Vector", "range"], 1, &[0]),
    (&["Vector", "range'"], 3, &[1]),
    (&["Vector"], 2, &[1]),
];

/// The table of `bitVecWidths`.
const BITVEC_FNS: &[(&[&str], usize, &[usize])] = &[(&["BitVec"], 1, &[0])];

/// The first table row matching `e` (`match_expr` tries its cases in order).
fn indices_of(e: &Expr, table: &[(&[&str], usize, &[usize])]) -> Vec<Expr> {
    for (f, n, pos) in table {
        if let Some(args) = match_app(e, f, *n) {
            return pos.iter().map(|i| args[*i].clone()).collect();
        }
    }
    Vec::new()
}

/// `numericalIndices`/`numericalWidths`/`bitVecWidths`: at the deepest term-info nodes whose
/// expression matches the table, the syntax and user names of the free variables in those positions.
fn collect(t: &InfoTree, table: &[(&[&str], usize, &[usize])]) -> Vec<(Syntax, Name)> {
    use lean_types::lean::elab::info_tree::types::TermInfoApi as _;
    let mut p = |_ctx: &ContextInfo,
                 info: &Info,
                 rs: Vec<Vec<(Syntax, Name)>>|
     -> Vec<Vec<(Syntax, Name)>> {
        if !rs.is_empty() {
            return rs;
        }
        let InfoView::OfTermInfo { i: ti } = info.view() else {
            return Vec::new();
        };
        let stx = crate::elab::info_tree::basic::info_stx(info);
        let idxs = indices_of(ti.expr(), table);
        if idxs.is_empty() {
            return Vec::new();
        }
        let found: Vec<(Syntax, Name)> = idxs
            .iter()
            .filter_map(|i| match i.view() {
                ExprView::Fvar { fvar_id } => {
                    crate::data::vocab::local_context::find_q(ti.lctx().clone(), fvar_id.clone())
                        .get()
                        .map(|ld| {
                            (
                                stx.clone(),
                                crate::data::vocab::local_context::user_name(ld),
                            )
                        })
                }
                _ => None,
            })
            .collect();
        vec![found]
    };
    crate::elab::linter::info_util::collect_nodes_bottom_up(t, None, &mut p)
        .unwrap_or_default()
        .into_iter()
        .flatten()
        .collect()
}

/// `stripBinderName s`: without a trailing `'`, then `₁`, `₂`, `₃` and `₄` (each at most once).
pub fn strip_binder_name(s: &str) -> &str {
    let mut s = s;
    for suf in ["'", "₁", "₂", "₃", "₄"] {
        s = s.strip_suffix(suf).unwrap_or(s);
    }
    s
}

const ALLOWED_INDICES: &[&str] = &["i", "j", "k", "start", "stop", "step"];
const ALLOWED_WIDTHS: &[&str] = &["n", "m", "k", "l", "size"];
const ALLOWED_BITVEC_WIDTHS: &[&str] = &["w"];

/// `indexLinter.run`'s body (`indexLinter._lam_0`, under `withSetOptionIn`).
pub fn index_linter(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let opts = m
        .with_state(|st| st.scopes().iter().next().cloned())
        .expect("scopes")
        .opts()
        .clone();
    if !crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::linter::list::LINTER_INDEX_VARIABLES.get(),
    ) {
        return Ok(());
    }
    if m.with_state(|st| crate::data::vocab::message::has_errors(st.messages())) {
        return Ok(());
    }
    if !m.with_state(|st| st.info_state().enabled()) {
        return Ok(());
    }
    let trees = get_info_trees(m)?;
    let ts: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let checks: [(&[(&[&str], usize, &[usize])], &[&str], &str); 3] = [
        (
            INDEX_FNS,
            ALLOWED_INDICES,
            "Forbidden variable appearing as an index: use `i`, `j`, or `k`: ",
        ),
        (
            WIDTH_FNS,
            ALLOWED_WIDTHS,
            "Forbidden variable appearing as a width: use `n` or `m`: ",
        ),
        (
            BITVEC_FNS,
            ALLOWED_BITVEC_WIDTHS,
            "Forbidden variable appearing as a BitVec width: use `w`: ",
        ),
    ];
    for t in &ts {
        for (table, allowed, text) in checks.iter() {
            for (idx_stx, n) in collect(t, table) {
                if let NameView::Str { str: n, .. } = n.view() {
                    if !allowed.contains(&strip_binder_name(n.as_str())) {
                        let msg = MessageData::compose(
                            s(text),
                            crate::data::vocab::message_format::string_to_message_data_port(
                                n.clone(),
                            ),
                        );
                        log_lint(m, LINTER_INDEX_VARIABLES.get().clone(), idx_stx, msg)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Port entries of the index-variables linter.
pub mod entries {
    use super::*;

    /// `indexLinter._lam_0` (the linter body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "Lean.Linter.List.indexLinter._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn index_linter_lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> R<Obj> {
        super::index_linter(m).map(|()| Obj::boxed(0))
    }
    /// `stripBinderName`.
    #[lean_obj::lean_export("Lean.Linter.List.stripBinderName")]
    pub fn strip_binder_name(s: LString) -> LString {
        LString::new(super::strip_binder_name(s.as_str()))
    }

    fn to_list(v: Vec<(Syntax, Name)>) -> lean_types::List<lean_types::Prod<Syntax, Name>> {
        lean_types::ListApi::from_vec(
            v.into_iter()
                .map(|(s, n)| lean_types::Prod::new(s, n))
                .collect(),
        )
    }

    /// `numericalIndices t`: the syntax and user names of the free variables used as indices.
    #[lean_obj::lean_export("Lean.Linter.List.numericalIndices")]
    pub fn numerical_indices(t: InfoTree) -> lean_types::List<lean_types::Prod<Syntax, Name>> {
        to_list(super::collect(&t, INDEX_FNS))
    }

    /// `numericalWidths t`: the syntax and user names of the free variables used as widths.
    #[lean_obj::lean_export("Lean.Linter.List.numericalWidths")]
    pub fn numerical_widths(t: InfoTree) -> lean_types::List<lean_types::Prod<Syntax, Name>> {
        to_list(super::collect(&t, WIDTH_FNS))
    }

    /// `bitVecWidths t`: the syntax and user names of the free variables used as `BitVec` widths.
    #[lean_obj::lean_export("Lean.Linter.List.bitVecWidths")]
    pub fn bit_vec_widths(t: InfoTree) -> lean_types::List<lean_types::Prod<Syntax, Name>> {
        to_list(super::collect(&t, BITVEC_FNS))
    }
}

// ---------------------------------------------------------------------------------------------
// The list-variables linter (List.lean: listVariablesLinter)

/// `InfoTree.foldInfoM f init` (Util.lean): `f` on every node under a context, in preorder,
/// threading the accumulator; nodes outside any context are skipped.
fn fold_info<A, E>(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    a: A,
    f: &mut dyn FnMut(&ContextInfo, &Info, A) -> Result<A, E>,
) -> Result<A, E> {
    use lean_types::lean::elab::info_tree::types::InfoTreeView;
    let opt = |o: Option<ContextInfo>| match o {
        Some(c) => lean_types::Option::some(c),
        None => lean_types::Option::none(),
    };
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = crate::elab::info_tree::basic::merge_into_outer_q(i.clone(), opt(ctx));
            fold_info(t, ctx.get().cloned(), a, f)
        }
        InfoTreeView::Node { i, children } => {
            let a = match &ctx {
                None => a,
                Some(c) => f(c, i, a)?,
            };
            let ctx2 = crate::elab::info_tree::basic::update_context_q(opt(ctx), i)
                .get()
                .cloned();
            children.foldl(Ok(a), |acc, c| {
                acc.and_then(|a| fold_info(c, ctx2.clone(), a, &mut *f))
            })
        }
        _ => Ok(a),
    }
}

/// `binders t p` (IO): the binders the info tree elaborates (syntax, user name and type, the
/// latest first) whose type, without annotations, satisfies `p`. A type that cannot be inferred
/// becomes `Unit`, as Lean's does.
pub fn binders_rs(
    t: &InfoTree,
    p: &dyn Fn(&Expr) -> bool,
) -> Result<Vec<(Syntax, Name, Expr)>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::elab::info_tree::types::{ElabInfoApi as _, TermInfoApi as _};
    let mut found = fold_info(t, None, Vec::new(), &mut |ctx,
                                                         info,
                                                         mut acc: Vec<(
        Syntax,
        Name,
        Expr,
    )>| {
        let InfoView::OfTermInfo { i: ti } = info.view() else {
            return Ok(acc);
        };
        if !ti.is_binder() {
            return Ok(acc);
        }
        let e = ti.expr().clone();
        let x = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                use crate::meta::basic::MetaOps as _;
                use lean_obj::except::LeanException as _;
                let ty = match m.infer_type(e.clone()) {
                    Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => {
                        Expr::r#const(name(&["Unit"]), lean_types::List::nil())
                    }
                    r => r.map_err(lean_obj::Value::into_obj)?,
                };
                Ok(lean_obj::Value::into_obj(m.instantiate_mvars(ty)))
            },
        );
        let ty: Expr = ::lean_obj::retype(crate::elab::info_tree::main::context_info_run_meta_m(
            ctx.clone(),
            ti.lctx().clone(),
            lean_obj::Value::into_obj(x),
        )?);
        if !p(&crate::data::vocab::expr2::cleanup_annotations(ty.clone())) {
            return Ok(acc);
        }
        if let ExprView::Fvar { fvar_id } = ti.expr().view()
            && let Some(ld) =
                crate::data::vocab::local_context::find_q(ti.lctx().clone(), fvar_id.clone()).get()
        {
            acc.push((
                ti.to_elab_info().stx().clone(),
                crate::data::vocab::local_context::user_name(ld),
                ty,
            ));
        }
        Ok(acc)
    })?;
    // `a :: result`: the latest binder first.
    found.reverse();
    Ok(found)
}

lean_obj::global! {
    /// `linter.listVariables : Lean.Option Bool`.
    pub static LINTER_LIST_VARIABLES: Obj = "l_Lean_Linter_List_linter_listVariables";
}

const ALLOWED_LIST_NAMES: &[&str] = &[
    "l", "r", "s", "t", "tl", "ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc",
];
const ALLOWED_ARRAY_NAMES: &[&str] = &["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"];
const ALLOWED_VECTOR_NAMES: &[&str] = &["ws", "xs", "ys", "zs", "as", "bs", "cs", "ds", "acc"];

fn is_app_of(e: &Expr, n: &str) -> bool {
    crate::data::vocab::expr::is_app_of(e, &name(&[n]))
}

/// `ty.getArg! 0`.
fn first_arg(e: &Expr) -> Expr {
    let n = crate::data::vocab::expr::get_app_num_args(e);
    crate::data::vocab::expr_odb::more_entries::get_arg_bang(e, &lean_obj::Nat::small(0), &n)
}

/// `listVariablesLinter.run`'s body (`listVariablesLinter._lam_0`, under `withSetOptionIn`).
pub fn list_variables_linter(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let opts = m
        .with_state(|st| st.scopes().iter().next().cloned())
        .expect("scopes")
        .opts()
        .clone();
    if !crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::linter::list::LINTER_LIST_VARIABLES.get(),
    ) {
        return Ok(());
    }
    if m.with_state(|st| crate::data::vocab::message::has_errors(st.messages())) {
        return Ok(());
    }
    if !m.with_state(|st| st.info_state().enabled()) {
        return Ok(());
    }
    let trees = get_info_trees(m)?;
    let ts: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    for t in ts {
        let bs = binders_rs(&t, &|_| true).map_err(|e| {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = crate::data::vocab::message::message_of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ));
            Exception::error(m.ctx().r#ref().clone(), msg)
        })?;
        let kinds: [(&str, &[&str], &str); 3] = [
            (
                "List",
                ALLOWED_LIST_NAMES,
                "Forbidden variable appearing as a `List` name: ",
            ),
            (
                "Array",
                ALLOWED_ARRAY_NAMES,
                "Forbidden variable appearing as a `Array` name: ",
            ),
            (
                "Vector",
                ALLOWED_VECTOR_NAMES,
                "Forbidden variable appearing as a `Vector` name: ",
            ),
        ];
        for (k, allowed, text) in kinds {
            for (stx, n, ty) in bs.iter().filter(|(_, _, ty)| is_app_of(ty, k)) {
                let NameView::Str { str: n, .. } = n.view() else {
                    continue;
                };
                let n = strip_binder_name(n.as_str());
                if allowed.contains(&n) {
                    continue;
                }
                let a0 = first_arg(ty);
                let exempt = match k {
                    "List" => {
                        (is_app_of(&a0, "List") || is_app_of(&a0, "Array"))
                            && (n == "L" || n == "xss")
                    }
                    "Array" => (is_app_of(&a0, "Array") || is_app_of(&a0, "Vector")) && n == "xss",
                    _ => is_app_of(&a0, "Vector") && n == "xss",
                };
                if !exempt {
                    let msg = MessageData::compose(
                        s(text),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(n),
                        ),
                    );
                    log_lint(m, LINTER_LIST_VARIABLES.get().clone(), stx.clone(), msg)?;
                }
            }
        }
    }
    Ok(())
}

/// Port entry of the list-variables linter.
pub mod list_entries {
    use super::*;

    /// `listVariablesLinter._lam_0` (the linter body under `withSetOptionIn`).
    #[lean_obj::lean_export(
        "Lean.Linter.List.listVariablesLinter._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn list_variables_linter_lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> R<Obj> {
        super::list_variables_linter(m).map(|()| Obj::boxed(0))
    }

    /// `binders t p` (IO), `p` a compiled predicate.
    #[lean_obj::lean_export("Lean.Linter.List.binders", io, boxed)]
    pub fn binders(
        t: InfoTree,
        p: Obj,
    ) -> Result<
        lean_types::List<lean_types::Prod<Syntax, lean_types::Prod<Name, Expr>>>,
        lean_types::init::system::io_error::Error,
    > {
        let p: lean_obj::closure::Closure = lean_obj::Value::from_obj(p);
        let pred = |e: &Expr| {
            let b = p.apply1(lean_obj::Value::into_obj(e.clone()));
            b.unbox() == Some(1)
        };
        let bs = super::binders_rs(&t, &pred)?;
        Ok(lean_types::ListApi::from_vec(
            bs.into_iter()
                .map(|(s, n, ty)| lean_types::Prod::new(s, lean_types::Prod::new(n, ty)))
                .collect(),
        ))
    }
}
