//! Port of Lean v4.36.0's `src/Lean/Elab/Quotation/Precheck.lean` (Copyright (c) 2021 Sebastian
//! Ullrich, Apache 2.0): the eager name analysis of double-backtick quotations (`precheck`, the
//! registered `[quot_precheck]` hooks, then macro expansion), the builtin hooks for identifiers,
//! applications, type ascriptions, `@`, choice nodes and the expression-tree elaborators, and the
//! `precheckedQuot` elaborator.
//!
//! The quotation patterns of the hooks check what the compiled matchers check: a node's kind
//! (`isOfKind`), then fixed argument positions. Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{PrecheckM, TermM};
use lean_types::prelude::*;
use slean_rt::containers::{TreeMapExt as _, TreeSetExt as _};

type R<T> = Result<T, Exception>;

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| s(""));
    it.fold(first, MessageData::compose)
}

lean_obj::import! {
    /// `expandMacro? stx` as a `MacroM` action.
    pap fn expand_macro_q_pap(stx: Obj) -> lean_obj::closure::Closure = "l_Lean_Macro_expandMacro_x3f___boxed" / 3;
}

lean_obj::global! {
    /// `precheckAttribute : KeyedDeclsAttribute Precheck`.
    pub static PRECHECK_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<Obj> =
        "l_Lean_Elab_Term_Quotation_precheckAttribute";
}

/// The environment of a `PrecheckM` computation.
fn env(m: &PrecheckM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use crate::core::rt::CoreOps;
    m.inner().inner().inner().env().clone()
}

/// `getOptions` in `PrecheckM` (`Core.instMonadOptionsCoreM.checkedOptions`).
fn options(m: &PrecheckM<'_>) -> lean_types::lean::data::options::Options {
    crate::env::core_m_ops::checked_options(m.inner().inner().inner().ctx())
}

/// `withRef ref x` in `PrecheckM`: `x` with the core context's reference at `ref` (when it has
/// a position).
fn with_ref<T>(
    m: &mut PrecheckM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut PrecheckM<'_>) -> R<T>,
) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    let ctx = m.ctx();
    m.inner_mut().with_inner(
        |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
        |t| {
            let mut p = lean_obj::monad::ReaderLayer::new(ctx, t.reborrow());
            f(&mut p)
        },
    )
}

/// `throwUnsupportedSyntax`.
fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `Quotation.withNewLocal l x`: `x` with `l` a local of the quotation.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.withNewLocal", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_with_new_local(m: &mut PrecheckM<'_>, l: Name, x: Obj) -> R<Obj> {
    use lean_types::lean::elab::quotation::precheck::{Context, ContextApi};
    let set = m
        .ctx()
        .quot_l_ctx()
        .clone()
        .insert(slean_rt::containers::name::quick_cmp, l);
    let ctx = Context::mk(set);
    let x: lean_obj::closure::Closure = Value::from_obj(x);
    m.with_ctx(&ctx, |m| x.call(m, Vec::new()).map_err(Exception::from_obj))
}

/// `Quotation.withNewLocals ls x`: `x` with `ls` locals of the quotation.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.withNewLocals", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_with_new_locals(m: &mut PrecheckM<'_>, ls: &LArray<Name>, x: Obj) -> R<Obj> {
    use lean_types::lean::elab::quotation::precheck::{Context, ContextApi};
    let set = ls.iter().fold(m.ctx().quot_l_ctx().clone(), |s, l| {
        s.insert(slean_rt::containers::name::quick_cmp, l.clone())
    });
    let ctx = Context::mk(set);
    let x: lean_obj::closure::Closure = Value::from_obj(x);
    m.with_ctx(&ctx, |m| x.call(m, Vec::new()).map_err(Exception::from_obj))
}

/// `precheck.hasQuotedIdent stx` (private): an identifier occurs in `stx`, outside
/// antiquotations and hygiene information.
pub fn has_quoted_ident(stx: &Syntax) -> bool {
    if let SyntaxView::Ident { .. } = stx.view() {
        return true;
    }
    if crate::data::vocab::syntax::is_any_antiquot(stx.clone()) {
        return false;
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &name(&["hygieneInfo"]))
    {
        return false;
    }
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().any(has_quoted_ident),
        _ => false,
    }
}

/// `catchInternalId unsupportedSyntaxExceptionId (withRef stx (p stx); pure true) (fun _ => pure false)`:
/// whether the registered hook `p` handled `stx`.
fn run_hook(m: &mut PrecheckM<'_>, p: &Obj, stx: &Syntax) -> R<bool> {
    use lean_obj::except::LeanException as _;
    let p: &lean_obj::closure::Closure = lean_obj::closure::Closure::cast_ref(p);
    match with_ref(m, stx, |m| {
        p.call(m, vec![stx.clone().into_obj()])
            .map_err(Exception::from_obj)
    }) {
        Ok(_) => Ok(true),
        Err(ex)
            if !(ex.is_interrupt() || ex.is_runtime())
                && crate::elab::exception::is_unsupported_syntax_exception(&ex) =>
        {
            Ok(false)
        }
        Err(ex) => Err(ex),
    }
}

/// `precheck stx`: an unbound identifier of the quotation `stx` reported now (deprecated syntax
/// kinds reported by `checkDeprecatedQuotedSyntax`), by the first `[quot_precheck]` hook of its
/// kind, else by its macro expansion.
pub fn precheck(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    {
        crate::elab::deprecated_syntax::check_deprecated_quoted_syntax(
            m.inner_mut().inner_mut().inner_mut(),
            stx,
        )?;
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
        let hooks =
            crate::env::keyed_decls_attribute::get_values(PRECHECK_ATTRIBUTE.get(), env(m), &kind);
        if let Some(p) = hooks.iter().next()
            && run_hook(m, p, stx)?
        {
            return Ok(());
        }
        if crate::data::vocab::syntax::is_any_antiquot(stx.clone()) {
            return Ok(());
        }
        if !has_quoted_ident(stx) {
            return Ok(());
        }
        let expanded = crate::elab::util::lift_macro_m(
            m,
            &expand_macro_q_pap(stx.clone().into_obj()).into_obj(),
        )?;
        let expanded: lean_types::Option<Syntax> = Value::from_obj(expanded);
        if let Some(stx2) = expanded.get() {
            return precheck(m, stx2);
        }
        let msg = cat(vec![
            s("no macro or `[quot_precheck]` instance for syntax kind `"),
            crate::data::vocab::message::message_of_name(kind),
            s("` found"),
            crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
                stx.clone(),
            )),
            s(
                "\nThis means we cannot eagerly check your notation/quotation for unbound identifiers; you can use `set_option quotPrecheck false` to disable this check.",
            ),
        ]);
        crate::elab::port_util::throw_error_at(m, stx, msg)
    }
}

/// `runPrecheck stx`: `precheck stx` from no quotation locals, when `quotPrecheck` and `hygiene`
/// are on.
pub fn run_precheck(m: &mut TermM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::quotation::precheck::{Context, ContextApi};
    let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
    let on = crate::core::rt::options::get_bool(&opts, &name(&["quotPrecheck"]), true)
        && crate::core::rt::options::get_bool(&opts, &name(&["hygiene"]), true);
    if !on {
        return Ok(());
    }
    let ctx = Context::mk(lean_types::lean_std::data::tree_set::basic::TreeSet::empty());
    let mut p = lean_obj::monad::ReaderLayer::new(&ctx, {
        use lean_obj::monad::MonadHandle as _;
        m.reborrow()
    });
    precheck(&mut p, stx)
}

/// `isSectionVariable e` (private): `e` is a section variable of the elaboration.
pub fn is_section_variable(m: &TermM<'_>, e: &Expr) -> bool {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let fvars = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Expr>::cast_ref(
        m.ctx().section_f_vars(),
    );
    fvars.foldl(false, |found, _, v| found || v == e)
}

/// `isQuotLocal quotLCtx n` (private): whether `n` is a variable bound in the quotation, possibly
/// followed by field projections (the macro scopes belong to the variable, as in
/// `resolveGlobalName`).
pub fn is_quot_local(
    quot_l_ctx: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    n: Name,
) -> bool {
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(n);
    is_quot_local_loop(quot_l_ctx, &view, view.name().clone())
}

/// `isQuotLocal.loop quotLCtx view n`: `n` or one of its string prefixes, with `view`'s macro
/// scopes, is in `quotLCtx`.
pub fn is_quot_local_loop(
    quot_l_ctx: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    view: &lean_types::init::prelude::MacroScopesView,
    n: Name,
) -> bool {
    use lean_types::init::prelude::MacroScopesViewApi as _;
    let mut cur = n;
    loop {
        let lean_types::init::prelude::NameView::Str { pre, .. } = cur.view() else {
            return false;
        };
        let pre = pre.clone();
        let candidate = slean_init::core_data::init::prelude::macro_scopes_view_review(
            view.clone().with_name(cur.clone()),
        );
        if quot_l_ctx.contains(slean_rt::containers::name::quick_cmp, &candidate) {
            return true;
        }
        cur = pre;
    }
}

/// `precheckIdent stx`: a preresolved identifier, a global (recorded in the info tree; a
/// deprecated one reported, unless the identifier was produced by a macro or names a variable),
/// a local of the quotation, or (with `quotPrecheck.allowSectionVars`) a section variable;
/// anything else is reported.
pub fn precheck_ident(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    use lean_obj::except::LeanException as _;
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let SyntaxView::Ident {
        val, preresolved, ..
    } = stx.view()
    else {
        return unsupported();
    };
    let val = val.clone();
    if preresolved.iter().next().is_some() {
        return Ok(());
    }
    let globals = crate::elab::info_tree::main::realize_global_name_with_infos(
        m.inner_mut().inner_mut().inner_mut(),
        stx,
        &val,
    )?;
    if globals.iter().next().is_some() {
        // As in `precheck`, identifiers produced by macro expansion are reported when elaborating
        // the quotation's result, which also resolves overloads. Section variables shadow
        // constants there, see `quoteSyntax`.
        let consts: Vec<_> = globals.iter().cloned().collect();
        if let [c] = consts.as_slice() {
            let (decl_name, fields) = (c.fst().clone(), c.snd().clone());
            let synthetic = matches!(
                slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
                SourceInfoView::Synthetic { .. }
            );
            let skip = synthetic
                || is_quot_local(m.ctx().quot_l_ctx(), val.clone())
                || crate::elab::quotation::util::resolve_section_variable(
                    m.inner().ctx().section_vars(),
                    val.clone(),
                )
                .iter()
                .next()
                .is_some();
            if !skip {
                // Report at the constant's part of the identifier, excluding field notation, as in
                // `elabAppFnId`
                let n_fields = lean_types::Option::some(lean_obj::Nat::small(fields.len()));
                let comps = crate::data::vocab::syntax::ident_components(stx.clone(), &n_fields);
                let head = Syntax::from_obj(
                    slean_init::core_data::init::data::list::basic_aux::list_head_bang(
                        &lean_types::init::prelude::Inhabited::mk(Syntax::missing().into_obj()),
                        ::lean_obj::retype_ref(&comps),
                    ),
                );
                with_ref(m, &head, |m| {
                    use lean_types::lean::linter::deprecated::{
                        DeprecationHint, DeprecationHintApi as _,
                    };
                    crate::elab::term::term_elab_m::check_deprecated_core(
                        m.inner_mut(),
                        decl_name.clone(),
                        DeprecationHint::ident(),
                    )
                })?;
            }
        }
        return Ok(());
    }
    if is_quot_local(m.ctx().quot_l_ctx(), val.clone()) {
        return Ok(());
    }
    let rs = match crate::elab::term::term_elab_m::resolve_name(
        m.inner_mut(),
        stx.clone(),
        val.clone(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::Option::none(),
    ) {
        Ok(rs) => rs,
        Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => lean_types::List::nil(),
        Err(ex) => return Err(ex),
    };
    for r in rs.iter() {
        let e = r.fst();
        if let ExprView::Fvar { .. } = e.view() {
            let allow = crate::core::rt::options::get_bool(
                &options(m),
                &name(&["quotPrecheck", "allowSectionVars"]),
                false,
            );
            if allow && is_section_variable(m.inner(), e) {
                return Ok(());
            }
        }
    }
    let msg = MessageData::compose(
        cat(vec![
            s("Unknown identifier `"),
            crate::data::vocab::message::message_of_name(val),
            s("` at quotation precheck"),
        ]),
        crate::data::vocab::message::message_note(s(
            "You can use `set_option quotPrecheck false` to disable this check.",
        )),
    );
    crate::elab::port_util::throw_error(m, msg)
}

/// `stx[i]`.
fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(i))
}

fn is_of_kind(stx: &Syntax, k: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &name(k))
}

/// `precheckApp`: `$f $args*`: the function and every argument (a named argument's value; `..`
/// skipped).
pub fn precheck_app(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &["Lean", "Parser", "Term", "app"]) {
        return unsupported();
    }
    let f = arg(stx, 0);
    let args = slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1));
    precheck(m, &f)?;
    for a in args.iter() {
        if is_of_kind(a, &["Lean", "Parser", "Term", "namedArgument"]) {
            precheck(m, &arg(a, 3))?;
        } else if is_of_kind(a, &["Lean", "Parser", "Term", "ellipsis"]) {
        } else {
            precheck(m, a)?;
        }
    }
    Ok(())
}

fn matches_null(stx: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &lean_obj::Nat::small(n))
}

/// `precheckTypeAscription`: `($e : $type)` (both) or `($e :)`.
pub fn precheck_type_ascription(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &["Lean", "Parser", "Term", "typeAscription"]) {
        return unsupported();
    }
    // The quotation's hygienic parenthesis: `hygienicLParen` with an anonymous `hygieneInfo`.
    let lparen = arg(stx, 0);
    if !is_of_kind(&lparen, &["Lean", "Parser", "Term", "hygienicLParen"]) {
        return unsupported();
    }
    let info = arg(&lparen, 1);
    if !is_of_kind(&info, &["hygieneInfo"]) {
        return unsupported();
    }
    if !slean_init::core_data::init::prelude::syntax_matches_ident(
        &arg(&info, 0),
        &Name::anonymous(),
    ) {
        return unsupported();
    }
    let e = arg(stx, 1);
    let ty = arg(stx, 3);
    if matches_null(&ty, 1) {
        precheck(m, &e)?;
        precheck(m, &arg(&ty, 0))
    } else if matches_null(&ty, 0) {
        precheck(m, &e)
    } else {
        unsupported()
    }
}

/// `precheckExplicit`: `@ $id`.
pub fn precheck_explicit(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &["Lean", "Parser", "Term", "explicit"]) {
        return unsupported();
    }
    precheck(m, &arg(stx, 1))
}

/// `precheckChoice`: every interpretation prechecked (errors observed, interrupts and runtime
/// exceptions not); the failed ones reported together.
pub fn precheck_choice(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
    use lean_obj::except::LeanException as _;
    let args = slean_init::core_data::init::prelude::syntax_get_args(stx);
    let mut fails: Vec<MessageData> = Vec::new();
    let mut checks: Vec<Option<Exception>> = Vec::new();
    for a in args.iter() {
        match precheck(m, a) {
            Ok(()) => checks.push(None),
            Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => checks.push(Some(ex)),
            Err(ex) => return Err(ex),
        }
    }
    for (check, a) in checks.into_iter().zip(args.iter()) {
        if let Some(ex) = check {
            fails.push(MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::of_syntax(a.clone()),
                    s("\n"),
                ),
                crate::env::exception::to_message_data(ex),
            ));
        }
    }
    if fails.is_empty() {
        return Ok(());
    }
    let msg = MessageData::compose(
        s(
            "ambiguous notation with at least one interpretation that failed quotation precheck, possible interpretations ",
        ),
        crate::data::vocab::message::indent_d(crate::data::vocab::message::message_join_sep(
            lean_types::ListApi::from_vec(fails),
            s("\n\n"),
        )),
    );
    crate::elab::port_util::throw_error_at(m, stx, msg)
}

/// The expression-tree elaborators (`binrel% f a b` and the like): the function and both
/// operands.
fn precheck_tree(m: &mut PrecheckM<'_>, stx: &Syntax, kind: &str, operands: usize) -> R<()> {
    if !is_of_kind(stx, &["Lean", "Parser", "Term", kind]) {
        return unsupported();
    }
    for i in 1..=operands + 1 {
        precheck(m, &arg(stx, i))?;
    }
    Ok(())
}

/// `elabPrecheckedQuot._lam_0 singleQuot _`: the quotation itself (`adaptExpander`'s expander).
#[lean_obj::lean_export(
    "Lean.Elab.Term.Quotation.elabPrecheckedQuot._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn entry_elab_prechecked_quot_lam_0(
    _m: &mut TermM<'_>,
    single_quot: Obj,
    _stx: &Obj,
) -> R<Obj> {
    Ok(single_quot)
}

lean_obj::import! {
    /// `elabPrecheckedQuot._lam_0` over the quotation.
    pap fn prechecked_quot_expander(single_quot: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_Term_Quotation_elabPrecheckedQuot___lam__0___boxed" / 9;
}

/// `elabPrecheckedQuot stx expectedType?`: the quotation `stx[1]` prechecked, then elaborated.
pub fn elab_prechecked_quot(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> R<Expr> {
    let single_quot = arg(&stx, 1);
    let exp = prechecked_quot_expander(single_quot.clone().into_obj());
    run_precheck(
        m,
        &crate::data::vocab::syntax::get_quot_content(single_quot),
    )?;
    crate::elab::term::term_elab_m::adapt_expander(m, exp.into_obj(), stx, expected_type_q)
}

/// Port entries of the quotation precheck.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheck", boxed)]
    pub fn precheck(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        super::precheck(m, &stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.precheck.hasQuotedIdent",
        boxed
    )]
    pub fn has_quoted_ident(stx: Syntax) -> bool {
        super::has_quoted_ident(&stx)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.runPrecheck", boxed)]
    pub fn run_precheck(m: &mut TermM<'_>, stx: Syntax) -> R<()> {
        super::run_precheck(m, &stx)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.isSectionVariable", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn is_section_variable(m: &mut TermM<'_>, e: &Expr) -> R<bool> {
        Ok(super::is_section_variable(m, e))
    }
    /// `isQuotLocal quotLCtx n` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.isQuotLocal",
        boxed
    )]
    pub fn is_quot_local(
        quot_l_ctx: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        n: Name,
    ) -> bool {
        super::is_quot_local(quot_l_ctx, n)
    }
    /// `isQuotLocal.loop quotLCtx view n` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.isQuotLocal.loop",
        boxed
    )]
    pub fn is_quot_local_loop(
        quot_l_ctx: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        view: &lean_types::init::prelude::MacroScopesView,
        n: Name,
    ) -> bool {
        super::is_quot_local_loop(quot_l_ctx, view, n)
    }
    #[lean_obj::builtin_quot_precheck(
        "ident",
        decl = "Lean.Elab.Term.Quotation.precheckIdent",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:99"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckIdent", boxed)]
    pub fn precheck_ident(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        super::precheck_ident(m, &stx)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.app",
        decl = "Lean.Elab.Term.Quotation.precheckApp",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:126"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckApp", boxed)]
    pub fn precheck_app(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        super::precheck_app(m, &stx)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.typeAscription",
        decl = "Lean.Elab.Term.Quotation.precheckTypeAscription",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:136"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckTypeAscription", boxed)]
    pub fn precheck_type_ascription(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        super::precheck_type_ascription(m, &stx)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.explicit",
        decl = "Lean.Elab.Term.Quotation.precheckExplicit",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:143"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckExplicit", boxed)]
    pub fn precheck_explicit(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        super::precheck_explicit(m, &stx)
    }
    #[lean_obj::builtin_quot_precheck(
        "choice",
        decl = "Lean.Elab.Term.Quotation.precheckChoice",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:148"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckChoice", boxed)]
    pub fn precheck_choice(m: &mut PrecheckM<'_>, stx: &Syntax) -> R<()> {
        super::precheck_choice(m, stx)
    }
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.precheckedQuot",
        decl = "Lean.Elab.Term.Quotation.elabPrecheckedQuot",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:139",
        range = "139:36-142:60",
        selection = "139:40-139:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.elabPrecheckedQuot", boxed)]
    pub fn elab_prechecked_quot(
        m: &mut TermM<'_>,
        stx: Syntax,
        expected_type_q: lean_types::Option<Expr>,
    ) -> R<Expr> {
        super::elab_prechecked_quot(m, stx, expected_type_q)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.binrel",
        decl = "Lean.Elab.Term.Quotation.precheckBinrel",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:163"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckBinrel", boxed)]
    pub fn precheck_binrel(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "binrel", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.binrel_no_prop",
        decl = "Lean.Elab.Term.Quotation.precheckBinrelNoProp",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:167"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckBinrelNoProp", boxed)]
    pub fn precheck_binrel_no_prop(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "binrel_no_prop", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.binop",
        decl = "Lean.Elab.Term.Quotation.precheckBinop",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:171"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckBinop", boxed)]
    pub fn precheck_binop(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "binop", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.binop_lazy",
        decl = "Lean.Elab.Term.Quotation.precheckBinopLazy",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:175"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckBinopLazy", boxed)]
    pub fn precheck_binop_lazy(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "binop_lazy", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.leftact",
        decl = "Lean.Elab.Term.Quotation.precheckLeftact",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:179"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckLeftact", boxed)]
    pub fn precheck_leftact(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "leftact", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.rightact",
        decl = "Lean.Elab.Term.Quotation.precheckRightact",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:183"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckRightact", boxed)]
    pub fn precheck_rightact(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "rightact", 2)
    }
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.unop",
        decl = "Lean.Elab.Term.Quotation.precheckUnop",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:187"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.precheckUnop", boxed)]
    pub fn precheck_unop(m: &mut PrecheckM<'_>, stx: Syntax) -> R<()> {
        precheck_tree(m, &stx, "unop", 1)
    }
    /// `precheckHygieneInfo`: nothing to check.
    #[lean_obj::builtin_quot_precheck(
        "Lean.Parser.Term.hygieneInfo",
        decl = "Lean.Elab.Term.Quotation.precheckHygieneInfo",
        lean_src = "Lean/Elab/Quotation/Precheck.lean:191"
    )]
    #[lean_obj::lean_export(
        "Lean.Elab.Term.Quotation.precheckHygieneInfo",
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn precheck_hygiene_info(_m: &mut PrecheckM<'_>, _stx: &Syntax) -> R<()> {
        Ok(())
    }
}
