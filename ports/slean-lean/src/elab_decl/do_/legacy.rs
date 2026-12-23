//! Port of Lean v4.35.0's `src/Lean/Elab/Do/Legacy.lean` (Copyright (c) 2020 Microsoft
//! Corporation, Apache 2.0; authors Leonardo de Moura, Sebastian Ullrich), the legacy `do`
//! elaborator that `backward.do.legacy` selects: its syntax queries, the monad extraction, and
//! the `Code` queries and constructors that build no syntax. Everything that builds syntax by
//! quotation (`ToTerm`, most of `ToCodeBlock`, the join-point and exit-point rewriting) stays
//! compiled, as do the derived instances and the `assert!`-guarded getters.

use crate::elab_decl::dm::{self, R, name_of, text};
use crate::elab_decl::do_::basic::{arg, kind, num_args, term_throw_error, term_throw_error_at};
use crate::elab_decl::do_::pattern_var::is_kind;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::r#do::legacy::{
    AltApi, AltExpr, AltExprApi, Code, CodeApi, CodeBlock, CodeBlockApi, CodeView, DoIfView,
    DoIfViewApi, ExtractMonadResult, ExtractMonadResultApi, JPDecl, JPDeclApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};
use slean_base::names::NameLit;
use slean_rt::containers::TreeMapExt;

type VarSet = TreeMap<Name, Syntax>;

static K_DO_SEQ_BRACKETED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqBracketed"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "do"]));
static K_TERM_RETURN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termReturn"]));
static K_TERM_UNLESS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termUnless"]));
static K_TERM_TRY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termTry"]));
static K_TERM_FOR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termFor"]));
static K_LET_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letPatDecl"]));
static K_LET_EQNS_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letEqnsDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_LET_ID_DECL_NO_BINDERS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDeclNoBinders"]));
static K_FUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "fun"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_DO_LET_REC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetRec"]));
static K_LETREC: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letrec"]));
static K_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "let"]));
static K_DO_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLet"]));
static K_DO_LET_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetArrow"]));
static K_DO_LET_ELSE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetElse"]));
static K_NESTED_ACTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "nestedAction"]));
static K_TERM_DEP_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termDepIfThenElse"]));
static K_TERM_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termIfThenElse"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));

fn name_is(k: &Name, n: &'static LeanLazy<Name>) -> bool {
    dm::name_eq(k, n.get())
}

fn larray<T: Value>(v: Vec<T>) -> LArray<T> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

/// `getDoSeqElems doSeq` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.getDoSeqElems")]
pub fn get_do_seq_elems(do_seq: Syntax) -> List<Syntax> {
    let k = kind(&do_seq);
    let items = if name_is(&k, &K_DO_SEQ_BRACKETED) {
        arg(&do_seq, 1)
    } else if name_is(&k, &K_DO_SEQ_INDENT) {
        arg(&do_seq, 0)
    } else {
        return List::nil();
    };
    List::from_vec(
        slean_init::core_data::init::prelude::syntax_get_args(&items)
            .iter()
            .map(|a| arg(a, 0))
            .collect(),
    )
}

/// `getDoSeq doStx` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.getDoSeq", boxed)]
pub fn get_do_seq(do_stx: &Syntax) -> Syntax {
    arg(do_stx, 1)
}

/// `elabNestedAction`: a nested action outside of a `do` block is an error.
#[lean_obj::lean_export("Lean.Elab.Term.elabNestedAction", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_nested_action(m: &mut TermM<'_>, stx: &Syntax, _ty: &LOption<Expr>) -> R<Expr> {
    term_throw_error_at(
        m,
        stx,
        text("invalid use of `(<- ...)`, must be nested inside a 'do' expression"),
    )
}

/// `nestedActionDelimiter k` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.nestedActionDelimiter",
    boxed
)]
pub fn nested_action_delimiter(k: &Name) -> bool {
    [
        &K_DO,
        &K_DO_SEQ_INDENT,
        &K_DO_SEQ_BRACKETED,
        &K_TERM_RETURN,
        &K_TERM_UNLESS,
        &K_TERM_TRY,
        &K_TERM_FOR,
    ]
    .iter()
    .any(|n| name_is(k, n))
}

/// `letDeclArgHasBinders letDeclArg` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.letDeclArgHasBinders",
    boxed
)]
pub fn let_decl_arg_has_binders(let_decl_arg: Syntax) -> bool {
    let k = kind(&let_decl_arg);
    if name_is(&k, &K_LET_PAT_DECL) {
        false
    } else if name_is(&k, &K_LET_EQNS_DECL) {
        true
    } else if name_is(&k, &K_LET_ID_DECL) || name_is(&k, &K_LET_ID_DECL_NO_BINDERS) {
        num_args(&arg(&let_decl_arg, 1)) > 0
    } else {
        false
    }
}

/// `letDeclHasBinders letDecl` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.letDeclHasBinders",
    boxed
)]
pub fn let_decl_has_binders(let_decl: &Syntax) -> bool {
    let_decl_arg_has_binders(arg(let_decl, 0))
}

/// `nestedActionForbiddenBinder stx` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.nestedActionForbiddenBinder",
    boxed
)]
pub fn nested_action_forbidden_binder(stx: Syntax) -> bool {
    let k = kind(&stx);
    if name_is(&k, &K_FUN)
        || name_is(&k, &K_MATCH_ALTS)
        || name_is(&k, &K_DO_LET_REC)
        || name_is(&k, &K_LETREC)
    {
        true
    } else if name_is(&k, &K_LET) {
        let_decl_has_binders(&arg(&stx, 1))
    } else if name_is(&k, &K_DO_LET) {
        let_decl_has_binders(&arg(&stx, 3))
    } else if name_is(&k, &K_DO_LET_ARROW) {
        let_decl_arg_has_binders(arg(&stx, 3))
    } else {
        false
    }
}

/// `hasNestedAction stx` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.hasNestedAction", boxed)]
pub fn has_nested_action(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind: k, args, .. } => {
            if nested_action_delimiter(k) {
                false
            } else if name_is(k, &K_NESTED_ACTION) {
                true
            } else if name_is(k, &K_TERM_DEP_IF_THEN_ELSE) || name_is(k, &K_TERM_IF_THEN_ELSE) {
                args.len() >= 2 && has_nested_action(args.get(1).expect("args[1]"))
            } else {
                args.iter().any(has_nested_action)
            }
        }
        _ => false,
    }
}

/// `mkUnknownMonadResult` (private): a fresh monad and result type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.mkUnknownMonadResult",
    boxed
)]
pub fn mk_unknown_monad_result(m: &mut MetaM<'_>) -> R<ExtractMonadResult> {
    let u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)?;
    let v = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m)?;
    let arrow = crate::env::core_m_ops::mk_arrow(
        m.inner_mut(),
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u.clone())),
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(v)),
    )?;
    let mm = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        LOption::some(arrow),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let return_type = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        LOption::some(crate::data::vocab::expr::mk_sort(
            crate::data::vocab::level::mk_level_succ(u),
        )),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let expected_type = crate::data::vocab::expr::mk_app(mm.clone(), return_type.clone());
    Ok(ExtractMonadResult::mk(mm, return_type, expected_type))
}

/// `extractBind expectedType?` (private): the monad of a `do` block's expected type.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.extractBind", boxed)]
pub fn extract_bind(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> R<ExtractMonadResult> {
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return mk_unknown_monad_result(m.inner_mut());
    };
    let et = expected_type.clone();
    let extract_step =
        Closure::from_monadic_fn_local::<lean_types::monad::MetaFamily>(1, move |m, args| {
            let r = extract_step_q(m, &et, &Expr::from_obj(args[0].clone()))
                .map_err(|e| e.into_obj())?;
            Ok(LOption::from_option(r).into_obj())
        });
    match extract_bind_extract_q(
        m.inner_mut(),
        extract_step.into_obj(),
        expected_type.clone(),
    )?
    .get()
    {
        Some(r) => Ok(r.clone()),
        None => term_throw_error(
            m,
            dm::msg(vec![
                text("invalid `do` notation, expected type is not a monad application"),
                crate::data::vocab::message_format::indent_expr_port(expected_type),
                text(
                    "\nYou can use the `do` notation in pure code by writing `Id.run do` instead of `do`, where `Id` is the identity monad.",
                ),
            ]),
        ),
    }
}

/// `extractBind`'s `extractStep? type`: `type` as `m returnType` when `m` has a `Bind` instance.
fn extract_step_q(
    m: &mut MetaM<'_>,
    expected_type: &Expr,
    ty: &Expr,
) -> R<Option<ExtractMonadResult>> {
    let lean_types::lean::expr::ExprView::App { r#fn, arg } = ty.view() else {
        return Ok(None);
    };
    let (mm, return_type) = (r#fn.clone(), arg.clone());
    let r = (|| -> R<()> {
        let bind_inst_type = crate::meta::app_builder::exports::mk_app_m(
            m,
            name_of(&["Bind"]),
            LArray::new().push(mm.clone()),
        )?;
        crate::meta::synth_instance::exports::synth_instance(m, bind_inst_type, LOption::none())?;
        Ok(())
    })();
    match r {
        Ok(()) => Ok(Some(ExtractMonadResult::mk(
            mm,
            return_type,
            expected_type.clone(),
        ))),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                Ok(None)
            }
        }
    }
}

/// `extractBind.extract? extractStep? type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.extractBind.extract?",
    boxed
)]
pub fn extract_bind_extract_q(
    m: &mut MetaM<'_>,
    extract_step_q: lean_obj::Obj,
    ty: Expr,
) -> R<LOption<ExtractMonadResult>> {
    let mut ty = ty;
    loop {
        let r = Closure::cast_ref(&extract_step_q)
            .call(m, vec![ty.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        let r = LOption::<ExtractMonadResult>::from_obj(r);
        if r.get().is_some() {
            return Ok(r);
        }
        let type_new = crate::meta::whnf::exports::whnf_core(m, ty.clone())?;
        if !slean_leanobj::expr_eq::expr_eqv(&type_new, &ty) {
            ty = type_new;
            continue;
        }
        if crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn(&type_new)) {
            return Ok(LOption::some(mk_unknown_monad_result(m)?));
        }
        match crate::meta::whnf::exports::unfold_definition_q(m, type_new, false)?.get() {
            Some(t) => ty = t.clone(),
            None => return Ok(LOption::none()),
        }
    }
}

/// `AltExpr.vars alt`: the variables an `match_expr` alternative binds.
#[lean_obj::lean_export("Lean.Elab.Term.Do.AltExpr.vars", erased = [0], red_arg(x1))]
pub fn alt_expr_vars(alt: AltExpr<lean_obj::Obj>) -> LArray<Syntax> {
    let mut vars = Vec::new();
    if let Some(var) = alt.var_q().get() {
        vars.push(var.clone());
    }
    for pvar in alt.pvars().iter() {
        // `(_)`
        if !is_kind(pvar, &K_HOLE) {
            vars.push(pvar.clone());
        }
    }
    larray(vars)
}

/// `Code.getRef? c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.Code.getRef?", boxed)]
pub fn code_get_ref_q(c: &Code) -> LOption<Syntax> {
    match c.view() {
        CodeView::Decl { do_elem, .. } | CodeView::Reassign { do_elem, .. } => {
            LOption::some(do_elem.clone())
        }
        CodeView::Joinpoint { .. } => LOption::none(),
        CodeView::Seq { action, .. } | CodeView::Action { action } => LOption::some(action.clone()),
        CodeView::Break { r#ref }
        | CodeView::Continue { r#ref }
        | CodeView::Return { r#ref, .. }
        | CodeView::Ite { r#ref, .. }
        | CodeView::Match { r#ref, .. }
        | CodeView::MatchExpr { r#ref, .. }
        | CodeView::Jmp { r#ref, .. } => LOption::some(r#ref.clone()),
        _ => unreachable!("Code has twelve constructors"),
    }
}

/// `varSetToArray s` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.varSetToArray")]
pub fn var_set_to_array(s: VarSet) -> LArray<Syntax> {
    s.foldl(LArray::new(), |xs, _, x| xs.push(x.clone()))
}

/// `varsToMessageData vars` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.varsToMessageData")]
pub fn vars_to_message_data(vars: LArray<Syntax>) -> MessageData {
    let msgs: Vec<MessageData> = vars
        .iter()
        .map(|n| {
            crate::data::vocab::message::message_of_name(
                slean_init::core_data::init::prelude::name_simp_macro_scopes(
                    crate::elab_decl::do_::basic::get_id(n),
                ),
            )
        })
        .collect();
    crate::data::vocab::message::message_join_sep(List::from_vec(msgs), text(" "))
}

/// `hasExitPointPred c p`: some exit point of `c` satisfies `p`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasExitPointPred", boxed)]
pub fn has_exit_point_pred(c: Code, p: lean_obj::Obj) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        lean_types::Boxed::<bool>::from_obj(Closure::cast_ref(&p).apply1(c.clone().into_obj()))
            .get()
    })
}

/// `hasExitPointPred.loop p c`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.hasExitPointPred.loop",
    boxed
)]
pub fn has_exit_point_pred_loop(p: lean_obj::Obj, c: Code) -> bool {
    has_exit_point_pred(c, p)
}

fn has_exit_point_pred_r(c: &Code, p: &dyn Fn(&Code) -> bool) -> bool {
    match c.view() {
        CodeView::Decl { k, .. } | CodeView::Reassign { k, .. } | CodeView::Seq { k, .. } => {
            has_exit_point_pred_r(k, p)
        }
        CodeView::Joinpoint { body, k, .. } => {
            has_exit_point_pred_r(body, p) || has_exit_point_pred_r(k, p)
        }
        CodeView::Ite {
            then_branch,
            else_branch,
            ..
        } => has_exit_point_pred_r(then_branch, p) || has_exit_point_pred_r(else_branch, p),
        CodeView::Match { alts, .. } => alts.iter().any(|alt| has_exit_point_pred_r(alt.rhs(), p)),
        CodeView::MatchExpr {
            alts, else_branch, ..
        } => {
            alts.iter().any(|alt| has_exit_point_pred_r(alt.rhs(), p))
                || has_exit_point_pred_r(else_branch, p)
        }
        CodeView::Jmp { .. } => false,
        _ => p(c),
    }
}

/// `hasExitPoint c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasExitPoint", boxed)]
pub fn has_exit_point(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|_| true)
}

/// `hasReturn c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasReturn", boxed)]
pub fn has_return(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| matches!(c.view(), CodeView::Return { .. }))
}

/// `hasTerminalAction c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasTerminalAction", boxed)]
pub fn has_terminal_action(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| matches!(c.view(), CodeView::Action { .. }))
}

/// `hasBreakContinue c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasBreakContinue", boxed)]
pub fn has_break_continue(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        matches!(c.view(), CodeView::Break { .. } | CodeView::Continue { .. })
    })
}

/// `hasBreakContinueReturn c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.hasBreakContinueReturn", boxed)]
pub fn has_break_continue_return(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        matches!(
            c.view(),
            CodeView::Break { .. } | CodeView::Continue { .. } | CodeView::Return { .. }
        )
    })
}

/// `attachJP jpDecl k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.attachJP", boxed)]
pub fn attach_jp(jp_decl: &JPDecl, k: Code) -> Code {
    Code::joinpoint(
        jp_decl.name().clone(),
        jp_decl.params().clone(),
        jp_decl.body().clone(),
        k,
    )
}

/// `attachJPs jpDecls k`: `jpDecls.foldr attachJP k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.attachJPs", boxed)]
pub fn attach_j_ps(jp_decls: &LArray<JPDecl>, k: Code) -> Code {
    let decls: Vec<JPDecl> = jp_decls.iter().cloned().collect();
    decls.iter().rev().fold(k, |k, d| attach_jp(d, k))
}

/// The order of a set of variables (`Name.cmp`).
use slean_leanobj::form::name_cmp;

/// `insertVars rs xs`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.insertVars", boxed)]
pub fn insert_vars(rs: VarSet, xs: &LArray<Syntax>) -> VarSet {
    xs.iter().fold(rs, |rs, x| {
        rs.insert(name_cmp, crate::elab_decl::do_::basic::get_id(x), x.clone())
    })
}

/// `eraseVars rs xs`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.eraseVars", boxed)]
pub fn erase_vars(rs: VarSet, xs: &LArray<Syntax>) -> VarSet {
    xs.iter().fold(rs, |rs, x| {
        rs.erase(name_cmp, &crate::elab_decl::do_::basic::get_id(x))
    })
}

/// `eraseOptVar rs x?`: despite its name, `x?` inserted.
#[lean_obj::lean_export("Lean.Elab.Term.Do.eraseOptVar")]
pub fn erase_opt_var(rs: VarSet, x_q: LOption<Syntax>) -> VarSet {
    match x_q.get() {
        None => rs,
        Some(x) => rs.insert(name_cmp, crate::elab_decl::do_::basic::get_id(x), x.clone()),
    }
}

/// `union s₁ s₂` (private).
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.union")]
pub fn union(s1: VarSet, s2: VarSet) -> VarSet {
    s1.foldl(s2, |acc, k, v| acc.insert(name_cmp, k.clone(), v.clone()))
}

/// `mkVarDeclCore xs stx c`: `let xs := …` before `c`, which no longer updates `xs`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkVarDeclCore")]
pub fn mk_var_decl_core(xs: LArray<Syntax>, stx: Syntax, c: CodeBlock) -> CodeBlock {
    let uvars = erase_vars(c.uvars().clone(), &xs);
    CodeBlock::mk(Code::decl(xs, stx, c.code().clone()), uvars)
}

/// `mkSeq action c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkSeq", boxed)]
pub fn mk_seq(action: Syntax, c: &CodeBlock) -> CodeBlock {
    c.clone().with_code(Code::seq(action, c.code().clone()))
}

/// `mkTerminalAction action`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkTerminalAction")]
pub fn mk_terminal_action(action: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::action(action), VarSet::empty())
}

/// `mkReturn ref val`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkReturn")]
pub fn mk_return(r: Syntax, val: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#return(r, val), VarSet::empty())
}

/// `mkBreak ref`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkBreak")]
pub fn mk_break(r: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#break(r), VarSet::empty())
}

/// `mkContinue ref`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkContinue")]
pub fn mk_continue(r: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#continue(r), VarSet::empty())
}

/// `getDoIdDeclVar doIdDecl`: `ident >> optType >> leftArrow >> termParser`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoIdDeclVar", boxed)]
pub fn get_do_id_decl_var(do_id_decl: &Syntax) -> Syntax {
    arg(do_id_decl, 0)
}

/// `mkDoSeq doElems`: a `doSeqIndent` of the elements.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkDoSeq")]
pub fn mk_do_seq(do_elems: LArray<Syntax>) -> Syntax {
    let items: Vec<Syntax> = do_elems
        .iter()
        .map(|e| {
            slean_init::core_data::init::prelude::mk_null_node(LArray::new().push(e.clone()).push(
                slean_init::core_data::init::prelude::mk_null_node(LArray::new()),
            ))
        })
        .collect();
    Syntax::from_obj(
        slean_init::core_data::init::prelude::mk_node(
            name_of(&["Lean", "Parser", "Term", "doSeqIndent"]),
            LArray::new().push(slean_init::core_data::init::prelude::mk_null_node(larray(
                items,
            ))),
        )
        .into_obj(),
    )
}

/// `mkDoIfView doIf` (private): assumes `expandDoIf?` is not applicable.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.mkDoIfView")]
pub fn mk_do_if_view(do_if: Syntax) -> DoIfView {
    DoIfView::mk(
        do_if.clone(),
        arg(&arg(&do_if, 1), 0),
        arg(&arg(&do_if, 1), 1),
        arg(&do_if, 3),
        arg(&arg(&do_if, 5), 1),
    )
}

/// `isDoExpr? doElem`: the action of a `doExpr`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.isDoExpr?")]
pub fn is_do_expr_q(do_elem: Syntax) -> LOption<Syntax> {
    if name_is(&kind(&do_elem), &K_DO_EXPR) {
        LOption::some(arg(&do_elem, 0))
    } else {
        LOption::none()
    }
}

/// `isMutableLet doElem`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.isMutableLet", boxed)]
pub fn is_mutable_let(do_elem: Syntax) -> bool {
    let k = kind(&do_elem);
    (name_is(&k, &K_DO_LET_ARROW) || name_is(&k, &K_DO_LET) || name_is(&k, &K_DO_LET_ELSE))
        && !slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_elem, 1))
}

/// `ToCodeBlock.getTryCatchUpdatedVars tryCode catches finallyCode?`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.getTryCatchUpdatedVars", boxed)]
pub fn get_try_catch_updated_vars(
    try_code: CodeBlock,
    catches: &LArray<lean_types::lean::elab::r#do::legacy::Catch>,
    finally_code_q: LOption<CodeBlock>,
) -> VarSet {
    use lean_types::lean::elab::r#do::legacy::CatchApi;
    let ws = try_code.uvars().clone();
    let ws = catches
        .iter()
        .fold(ws, |ws, alt| union(alt.code_block().uvars().clone(), ws));
    match finally_code_q.get() {
        None => ws,
        Some(c) => union(c.uvars().clone(), ws),
    }
}

/// `ToCodeBlock.tryCatchPred tryCode catches finallyCode? p`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.tryCatchPred", boxed)]
pub fn try_catch_pred(
    try_code: CodeBlock,
    catches: &LArray<lean_types::lean::elab::r#do::legacy::Catch>,
    finally_code_q: LOption<CodeBlock>,
    p: lean_obj::Obj,
) -> bool {
    use lean_types::lean::elab::r#do::legacy::CatchApi;
    let p = |c: &Code| {
        lean_types::Boxed::<bool>::from_obj(Closure::cast_ref(&p).apply1(c.clone().into_obj()))
            .get()
    };
    p(try_code.code())
        || catches.iter().any(|c| p(c.code_block().code()))
        || match finally_code_q.get() {
            None => false,
            Some(f) => p(f.code()),
        }
}

/// `ToTerm.Kind.isRegular k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.Kind.isRegular", boxed, repr(x0 = u8))]
pub fn to_term_kind_is_regular(k: lean_types::lean::elab::r#do::legacy::Kind) -> bool {
    matches!(k, lean_types::lean::elab::r#do::legacy::Kind::Regular)
}

/// `ToTerm.mkJmp ref j args`: `j args`, the jump to a join point.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkJmp", boxed)]
pub fn to_term_mk_jmp(r: &Syntax, j: Name, args: LArray<Syntax>) -> Syntax {
    let f = slean_init::core_data::init::meta::defs::mk_ident_from(r, j, false);
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_app(f, args.into_obj()).into_obj(),
    )
}

// ---- `ToCodeBlock`: the quotation-free parts of the code-block builder (`ToCodeBlock.M`). ----

use lean_types::lean::elab::r#do::legacy::{ToCodeBlockContext, ToCodeBlockContextApi};
use lean_types::monad::ToCodeBlockM;

/// `ToCodeBlock.M`'s reader context.
fn tcb_ctx<'a>(m: &ToCodeBlockM<'a>) -> &'a ToCodeBlockContext {
    lean_obj::monad::ReaderLayer::ctx(m)
}

/// `withReader f x` at the `ToCodeBlock` layer.
fn tcb_with_ctx<T>(
    m: &mut ToCodeBlockM<'_>,
    ctx: ToCodeBlockContext,
    x: impl FnOnce(&mut ToCodeBlockM<'_>) -> T,
) -> T {
    m.with_ctx(&ctx, |m| x(m))
}

/// `x` (a `ToCodeBlock.M α` closure) run here.
fn tcb_run(m: &mut ToCodeBlockM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
    Closure::from_obj(x)
        .into_call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `throwError msg` in `ToCodeBlock.M`: slean-core's (its `AddErrorMessageContext` is the default
/// one: `MetaM`'s `addMessageContextFull`, lifted).
fn tcb_throw_error<T>(m: &mut ToCodeBlockM<'_>, msg: MessageData) -> R<T> {
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `withRef ref x` in `ToCodeBlock.M`.
fn tcb_with_ref<T>(
    m: &mut ToCodeBlockM<'_>,
    r: &Syntax,
    x: impl FnOnce(&mut ToCodeBlockM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::ContextApi;
    let core = m.inner().inner().inner().ctx();
    let r = slean_init::core_data::init::prelude::replace_ref(r, core.r#ref());
    let ctx = crate::core::rt::core_m::copy_of(core).with_ref(r);
    let mut t = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|c| c.rebind(&ctx))));
    x(&mut t)
}

/// `liftMacroM x` (a `MacroM α` closure) in `ToCodeBlock.M`.
fn tcb_lift_macro(
    m: &mut ToCodeBlockM<'_>,
    x: impl Fn(&lean_types::init::prelude::Context, lean_types::init::prelude::State) -> lean_obj::Obj
    + 'static,
) -> R<lean_obj::Obj> {
    let c = Closure::from_fn_local(2, move |args| {
        x(
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
    });
    crate::elab::util::lift_macro_m(m.inner_mut(), &c.into_obj())
}

/// `ToCodeBlock.withNewMutableVars newVars mutable x`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.withNewMutableVars", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_new_mutable_vars(
    m: &mut ToCodeBlockM<'_>,
    new_vars: &LArray<Syntax>,
    mutable: bool,
    x: lean_obj::Obj,
) -> R<lean_obj::Obj> {
    let ctx = tcb_ctx(m).clone();
    let ctx = if mutable {
        let vars = insert_vars(ctx.mutable_vars().clone(), new_vars);
        ctx.with_mutable_vars(vars)
    } else {
        ctx
    };
    tcb_with_ctx(m, ctx, |m| tcb_run(m, x))
}

/// `ToCodeBlock.checkReassignable xs`: every `x` is a `let mut` variable.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.checkReassignable", boxed)]
pub fn check_reassignable(m: &mut ToCodeBlockM<'_>, xs: &LArray<Syntax>) -> R<()> {
    let mutable_vars = tcb_ctx(m).mutable_vars().clone();
    for x in xs.iter() {
        let n = crate::elab_decl::do_::basic::get_id(x);
        if !mutable_vars.contains(name_cmp, &n) {
            let s = slean_init::core_data::init::prelude::name_simp_macro_scopes(n);
            let of = || crate::data::vocab::message::message_of_name(s.clone());
            let msg = dm::msg(vec![
                text("`"),
                of(),
                text(
                    "` cannot be mutated, only variables declared using `let mut` can be mutated. If you did not intend to mutate but define `",
                ),
                of(),
                text("`, consider using `let "),
                of(),
                text("` instead"),
            ]);
            return tcb_throw_error(m, msg);
        }
    }
    Ok(())
}

/// `ToCodeBlock.checkNotShadowingMutable xs`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.checkNotShadowingMutable", boxed)]
pub fn check_not_shadowing_mutable(m: &mut ToCodeBlockM<'_>, xs: &LArray<Syntax>) -> R<()> {
    let mutable_vars = tcb_ctx(m).mutable_vars().clone();
    for x in xs.iter() {
        let n = crate::elab_decl::do_::basic::get_id(x);
        if mutable_vars.contains(name_cmp, &n) {
            let msg = dm::msg(vec![
                text("mutable variable `"),
                crate::data::vocab::message::message_of_name(
                    slean_init::core_data::init::prelude::name_simp_macro_scopes(n),
                ),
                text("` cannot be shadowed"),
            ]);
            return tcb_with_ref(m, x, |m| tcb_throw_error(m, msg));
        }
    }
    Ok(())
}

/// `ToCodeBlock.withFor x`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.withFor", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_for(m: &mut ToCodeBlockM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
    let ctx = tcb_ctx(m).clone().with_inside_for(true);
    tcb_with_ctx(m, ctx, |m| tcb_run(m, x))
}

/// `ToCodeBlock.ensureInsideFor`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.ensureInsideFor", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn ensure_inside_for(m: &mut ToCodeBlockM<'_>) -> R<()> {
    if !tcb_ctx(m).inside_for() {
        return tcb_throw_error(m, text("invalid `do` element, it must be inside `for`"));
    }
    Ok(())
}

/// `ToCodeBlock.ensureEOS doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.ensureEOS", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn ensure_eos(m: &mut ToCodeBlockM<'_>, do_elems: &List<Syntax>) -> R<()> {
    if !do_elems.is_nil() {
        return tcb_throw_error(m, text("must be last element in a `do` sequence"));
    }
    Ok(())
}

static K_DO_LET_REC2: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetRec"]));
static K_DO_HAVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doHave"]));
static K_DO_REASSIGN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReassign"]));
static K_DO_REASSIGN_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReassignArrow"]));

/// `ToCodeBlock.checkLetArrowRHS doElem`: a declaration is no value.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.checkLetArrowRHS", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn check_let_arrow_rhs(m: &mut ToCodeBlockM<'_>, do_elem: Syntax) -> R<()> {
    let k = kind(&do_elem);
    if [
        &K_DO_LET_ARROW,
        &K_DO_LET,
        &K_DO_LET_REC2,
        &K_DO_HAVE,
        &K_DO_REASSIGN,
        &K_DO_REASSIGN_ARROW,
    ]
    .iter()
    .any(|n| name_is(&k, n))
    {
        let msg = dm::msg(vec![
            text("invalid kind of value `"),
            crate::data::vocab::message::message_of_name(k),
            text("` in an assignment"),
        ]);
        return tcb_with_ref(m, &do_elem, |m| tcb_throw_error(m, msg));
    }
    Ok(())
}

/// `ToCodeBlock.concatWith c doElems`: `c`, then the rest of the block.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.concatWith", boxed)]
pub fn concat_with(m: &mut ToCodeBlockM<'_>, c: CodeBlock, do_elems: List<Syntax>) -> R<CodeBlock> {
    let Some(next_do_elem) = do_elems.iter().next().cloned() else {
        return Ok(c);
    };
    let k = crate::elab_decl::do_::legacy::do_seq_to_code(m, do_elems)?;
    let r = next_do_elem;
    crate::elab_decl::do_::legacy::concat(m.inner_mut(), c, &r, LOption::none(), k)
}

/// `ToCodeBlock.doIfToCode doIf doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doIfToCode", boxed)]
pub fn do_if_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_if: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let view = mk_do_if_view(do_if);
    let then_branch = crate::elab_decl::do_::legacy::do_seq_to_code(
        m,
        get_do_seq_elems(view.then_branch().clone()),
    )?;
    let else_branch = crate::elab_decl::do_::legacy::do_seq_to_code(
        m,
        get_do_seq_elems(view.else_branch().clone()),
    )?;
    let ite = crate::elab_decl::do_::legacy::mk_ite(
        m.inner_mut(),
        view.r#ref().clone(),
        view.opt_ident().clone(),
        view.cond().clone(),
        then_branch,
        else_branch,
    )?;
    concat_with(m, ite, do_elems)
}

/// `ToCodeBlock.doUnlessToCode doUnless doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doUnlessToCode", boxed)]
pub fn do_unless_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_unless: &Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let du = do_unless.clone();
    tcb_with_ref(m, do_unless, |m| {
        let cond = arg(&du, 1);
        let do_seq = arg(&du, 3);
        let body = crate::elab_decl::do_::legacy::do_seq_to_code(m, get_do_seq_elems(do_seq))?;
        let unless_code = CodeBlock::from_obj(tcb_lift_macro(m, move |ctx, st| {
            crate::elab_decl::do_::legacy::mk_unless(cond.clone(), &body, ctx, st).into_obj()
        })?);
        concat_with(m, unless_code, do_elems)
    })
}

/// `ToCodeBlock.doMatchToCode doMatch doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doMatchToCode", boxed)]
pub fn do_match_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_match: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let r = do_match.clone();
    let gen_param = arg(&do_match, 2);
    let opt_motive = arg(&do_match, 3);
    let discrs = arg(&do_match, 4);
    // Array of `doMatchAlt`
    let match_alts: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&arg(&do_match, 6), 0))
            .iter()
            .flat_map(|a| {
                let alt = lean_types::init::prelude::TSyntax::from_obj(a.clone().into_obj());
                crate::elab::binders_util::expand_match_alt(alt)
                    .iter()
                    .map(|t| Syntax::cast_ref(t.as_obj()).clone())
                    .collect::<Vec<_>>()
            })
            .collect();
    let mut alts = Vec::with_capacity(match_alts.len());
    for match_alt in match_alts {
        let patterns = arg(&arg(&match_alt, 1), 0);
        let pats = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&patterns);
        let vars = crate::elab_decl::do_::legacy::get_patterns_vars_ex(m.inner_mut(), &pats)?;
        tcb_with_ref(m, &patterns, |m| check_not_shadowing_mutable(m, &vars))?;
        let rhs = arg(&match_alt, 3);
        let rhs = crate::elab_decl::do_::legacy::do_seq_to_code(m, get_do_seq_elems(rhs))?;
        alts.push(lean_types::lean::elab::r#do::legacy::Alt::<CodeBlock>::mk(
            match_alt, vars, patterns, rhs,
        ));
    }
    let match_code = crate::elab_decl::do_::legacy::mk_match(
        m.inner_mut(),
        r,
        gen_param,
        discrs,
        opt_motive,
        larray(alts),
    )?;
    concat_with(m, match_code, do_elems)
}

/// `ToCodeBlock.run doStx m returnType`: the code block of a `do` term.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.run", boxed)]
pub fn to_code_block_run(
    m: &mut TermM<'_>,
    do_stx: Syntax,
    mm: Syntax,
    return_type: Syntax,
) -> R<CodeBlock> {
    let ctx = ToCodeBlockContext::mk(do_stx.clone(), mm, return_type, VarSet::empty(), false);
    let mut t = lean_obj::monad::ReaderLayer::new(&ctx, lean_obj::monad::MonadHandle::reborrow(m));
    crate::elab_decl::do_::legacy::do_seq_to_code(&mut t, get_do_seq_elems(get_do_seq(&do_stx)))
}

static ELAB_DO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "do"]));

/// `elabDo`: the legacy `do` elaborator.
#[lean_obj::lean_export("Lean.Elab.Term.Do.elabDo", boxed)]
pub fn elab_do(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let bind_info = extract_bind(m, expected_type_q)?;
    let mm = Syntax::from_obj(
        crate::elab::term::term_elab_m::expr_to_syntax(m, bind_info.m().clone())?.into_obj(),
    );
    let return_type = Syntax::from_obj(
        crate::elab::term::term_elab_m::expr_to_syntax(m, bind_info.return_type().clone())?
            .into_obj(),
    );
    let code_block = to_code_block_run(m, stx.clone(), mm.clone(), return_type.clone())?;
    let code = code_block.code().clone();
    let x = Closure::from_fn_local(2, move |args| {
        crate::elab_decl::do_::legacy::to_term_run(
            code.clone(),
            mm.clone(),
            return_type.clone(),
            LArray::new(),
            lean_types::lean::elab::r#do::legacy::Kind::from_repr(0),
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let stx_new = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_DO.get()) {
        crate::core::rt::trace::add_trace(m, ELAB_DO.get(), dm::of_syntax(&stx_new))?;
    }
    let (sn, et) = (stx_new.clone(), bind_info.expected_type().clone());
    let body = dm::term_closure(0, move |m, _| {
        Ok(crate::elab::term::term_elab_m::elab_term_ensuring_type(
            m,
            sn.clone(),
            LOption::some(et.clone()),
            true,
            true,
            LOption::none(),
        )?
        .into_obj())
    });
    Ok(Expr::from_obj(
        crate::elab::term::term_elab_m::with_macro_expansion(m, stx, stx_new, body.into_obj())?,
    ))
}

// ---- `Code` rewriting that builds no syntax, and the variable getters. ----

/// `extendUpdatedVarsAux c ws`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.extendUpdatedVarsAux", boxed)]
pub fn extend_updated_vars_aux(m: &mut TermM<'_>, c: Code, ws: &VarSet) -> R<Code> {
    extend_updated_vars_aux_update(m, ws, c)
}

fn ws_has(ws: &VarSet, x: &Syntax) -> bool {
    ws.contains(name_cmp, &crate::elab_decl::do_::basic::get_id(x))
}

/// `extendUpdatedVarsAux.update ws c`: `c` with its exit points pulled where a declaration
/// shadows a variable of `ws`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.extendUpdatedVarsAux.update",
    boxed
)]
pub fn extend_updated_vars_aux_update(m: &mut TermM<'_>, ws: &VarSet, c: Code) -> R<Code> {
    use lean_types::lean::elab::r#do::legacy::{Alt, AltApi};
    match c.view() {
        CodeView::Joinpoint {
            name,
            params,
            body,
            k,
        } => {
            let (name, params, body, k) = (name.clone(), params.clone(), body.clone(), k.clone());
            let b = extend_updated_vars_aux_update(m, ws, body)?;
            let k = extend_updated_vars_aux_update(m, ws, k)?;
            Ok(Code::joinpoint(name, params, b, k))
        }
        CodeView::Seq { action, k } => {
            let (action, k) = (action.clone(), k.clone());
            Ok(Code::seq(action, extend_updated_vars_aux_update(m, ws, k)?))
        }
        CodeView::Match {
            r#ref,
            r#gen,
            discrs,
            opt_motive,
            alts,
        } => {
            if alts
                .iter()
                .any(|alt| alt.vars().iter().any(|x| ws_has(ws, x)))
            {
                // If a pattern variable is shadowing a variable in ws, we `pullExitPoints`
                return crate::elab_decl::do_::legacy::pull_exit_points(m, c.clone());
            }
            let (r, g, ds, t) = (
                r#ref.clone(),
                r#gen.clone(),
                discrs.clone(),
                opt_motive.clone(),
            );
            let alts: Vec<Alt<Code>> = alts.iter().cloned().collect();
            let mut new_alts = Vec::with_capacity(alts.len());
            for alt in alts {
                let rhs = extend_updated_vars_aux_update(m, ws, alt.rhs().clone())?;
                new_alts.push(alt.with_rhs(rhs));
            }
            Ok(Code::r#match(r, g, ds, t, larray(new_alts)))
        }
        CodeView::MatchExpr {
            r#ref,
            meta,
            discr,
            alts,
            else_branch,
        } => {
            use lean_types::lean::elab::r#do::legacy::AltExpr;
            if alts.iter().any(|alt| {
                alt_expr_vars(AltExpr::from_obj(alt.clone().into_obj()))
                    .iter()
                    .any(|x| ws_has(ws, x))
            }) {
                return crate::elab_decl::do_::legacy::pull_exit_points(m, c.clone());
            }
            let (r, d, e) = (r#ref.clone(), discr.clone(), else_branch.clone());
            let alts: Vec<AltExpr<Code>> = alts.iter().cloned().collect();
            let mut new_alts = Vec::with_capacity(alts.len());
            for alt in alts {
                let rhs = extend_updated_vars_aux_update(m, ws, alt.rhs().clone())?;
                new_alts.push(alt.with_rhs(rhs));
            }
            let e = extend_updated_vars_aux_update(m, ws, e)?;
            Ok(Code::match_expr(r, meta, d, larray(new_alts), e))
        }
        CodeView::Ite {
            r#ref,
            h_q,
            opt_ident,
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(h) = h_q.get() {
                if ws_has(ws, h) {
                    // if the `h` at `if h : c then t else e` shadows a variable in `ws`, we
                    // `pullExitPoints`
                    return crate::elab_decl::do_::legacy::pull_exit_points(m, c.clone());
                }
            }
            let (r, h, o, cnd, t, e) = (
                r#ref.clone(),
                h_q.clone(),
                opt_ident.clone(),
                cond.clone(),
                then_branch.clone(),
                else_branch.clone(),
            );
            let t = extend_updated_vars_aux_update(m, ws, t)?;
            let e = extend_updated_vars_aux_update(m, ws, e)?;
            Ok(Code::ite(r, h, o, cnd, t, e))
        }
        CodeView::Reassign { xs, do_elem, k } => {
            let (xs, stx, k) = (xs.clone(), do_elem.clone(), k.clone());
            Ok(Code::reassign(
                xs,
                stx,
                extend_updated_vars_aux_update(m, ws, k)?,
            ))
        }
        CodeView::Decl { xs, do_elem, k } => {
            if xs.iter().any(|x| ws_has(ws, x)) {
                // One the declared variables is shadowing a variable in `ws`
                return crate::elab_decl::do_::legacy::pull_exit_points(m, c.clone());
            }
            let (xs, stx, k) = (xs.clone(), do_elem.clone(), k.clone());
            Ok(Code::decl(
                xs,
                stx,
                extend_updated_vars_aux_update(m, ws, k)?,
            ))
        }
        _ => Ok(c.clone()),
    }
}

/// `extendUpdatedVars c ws`: `c` updating `ws` (a superset of `c.uvars`).
#[lean_obj::lean_export("Lean.Elab.Term.Do.extendUpdatedVars", boxed)]
pub fn extend_updated_vars(m: &mut TermM<'_>, c: CodeBlock, ws: VarSet) -> R<CodeBlock> {
    let uvars = c.uvars().clone();
    let shadowed = ws.foldl(false, |acc, x, _| acc || !uvars.contains(name_cmp, x));
    if shadowed {
        // `ws` contains a variable that is not in `c.uvars`, but in `c.dvars` (i.e., it has been
        // shadowed)
        let code = extend_updated_vars_aux(m, c.code().clone(), &ws)?;
        Ok(CodeBlock::mk(code, ws))
    } else {
        Ok(c.with_uvars(ws))
    }
}

/// `homogenize c₁ c₂`: both code blocks updating the union of their updated variables.
#[lean_obj::lean_export("Lean.Elab.Term.Do.homogenize", boxed)]
pub fn homogenize(
    m: &mut TermM<'_>,
    c1: CodeBlock,
    c2: CodeBlock,
) -> R<lean_types::Prod<CodeBlock, CodeBlock>> {
    let ws = union(c1.uvars().clone(), c2.uvars().clone());
    let c1 = extend_updated_vars(m, c1, ws.clone())?;
    let c2 = extend_updated_vars(m, c2, ws)?;
    Ok(lean_types::Prod::new(c1, c2))
}

/// `mkReassignCore xs stx c`: the reassignment `xs := …` before `c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkReassignCore", boxed)]
pub fn mk_reassign_core(
    m: &mut TermM<'_>,
    xs: LArray<Syntax>,
    stx: Syntax,
    c: CodeBlock,
) -> R<CodeBlock> {
    let us = c.uvars().clone();
    let ws = insert_vars(us.clone(), &xs);
    // If `xs` contains a new updated variable, then we must use `extendUpdatedVars`.
    let code = if xs.iter().any(|x| !ws_has(&us, x)) {
        extend_updated_vars_aux(m, c.code().clone(), &ws)?
    } else {
        c.code().clone()
    };
    Ok(CodeBlock::mk(Code::reassign(xs, stx, code), ws))
}

/// `mkIte ref optIdent cond thenBranch elseBranch`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkIte", boxed)]
pub fn mk_ite(
    m: &mut TermM<'_>,
    r: Syntax,
    opt_ident: Syntax,
    cond: Syntax,
    then_branch: CodeBlock,
    else_branch: CodeBlock,
) -> R<CodeBlock> {
    let x_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&opt_ident);
    let p = homogenize(m, then_branch, else_branch)?;
    let (then_branch, else_branch) = (p.view().0.clone(), p.view().1.clone());
    Ok(CodeBlock::mk(
        Code::ite(
            r,
            x_q,
            opt_ident,
            cond,
            then_branch.code().clone(),
            else_branch.code().clone(),
        ),
        then_branch.uvars().clone(),
    ))
}

/// `mkMatch ref genParam discrs optMotive alts`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkMatch", boxed)]
pub fn mk_match(
    m: &mut TermM<'_>,
    r: Syntax,
    gen_param: Syntax,
    discrs: Syntax,
    opt_motive: Syntax,
    alts: LArray<lean_types::lean::elab::r#do::legacy::Alt<CodeBlock>>,
) -> R<CodeBlock> {
    use lean_types::lean::elab::r#do::legacy::{Alt, AltApi};
    // nary version of homogenize
    let ws = alts.iter().fold(VarSet::empty(), |ws, alt| {
        union(ws, alt.rhs().uvars().clone())
    });
    let mut new_alts = Vec::with_capacity(alts.len());
    for alt in alts.iter() {
        let rhs = extend_updated_vars(m, alt.rhs().clone(), ws.clone())?;
        new_alts.push(Alt::<Code>::mk(
            alt.r#ref().clone(),
            alt.vars().clone(),
            alt.patterns().clone(),
            rhs.code().clone(),
        ));
    }
    Ok(CodeBlock::mk(
        Code::r#match(r, gen_param, discrs, opt_motive, larray(new_alts)),
        ws,
    ))
}

/// `mkMatchExpr ref meta discr alts elseBranch`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkMatchExpr", boxed)]
pub fn mk_match_expr(
    m: &mut TermM<'_>,
    r: Syntax,
    meta: bool,
    discr: Syntax,
    alts: LArray<AltExpr<CodeBlock>>,
    else_branch: CodeBlock,
) -> R<CodeBlock> {
    // nary version of homogenize
    let ws = alts.iter().fold(VarSet::empty(), |ws, alt| {
        union(ws, alt.rhs().uvars().clone())
    });
    let ws = union(ws, else_branch.uvars().clone());
    let mut new_alts = Vec::with_capacity(alts.len());
    for alt in alts.iter() {
        let rhs = extend_updated_vars(m, alt.rhs().clone(), ws.clone())?;
        new_alts.push(AltExpr::<Code>::mk(
            alt.r#ref().clone(),
            alt.var_q().clone(),
            alt.fun_name().clone(),
            alt.pvars().clone(),
            rhs.code().clone(),
        ));
    }
    let else_branch = extend_updated_vars(m, else_branch, ws.clone())?;
    Ok(CodeBlock::mk(
        Code::match_expr(r, meta, discr, larray(new_alts), else_branch.code().clone()),
        ws,
    ))
}

// ---- The variables `do` elements declare (`getLetDeclVars` and friends). ----

/// `x <|> y` in `TermElabM` (`Meta.orElse` through the readers).
fn term_or_else<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
    y: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    let s = crate::meta::basic_state::exports::save_state(m.inner_mut())?;
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                crate::meta::basic_state::exports::saved_state_restore(m.inner_mut(), &s)?;
                y(m)
            }
        }
    }
}

/// `getPatternVarsEx pattern` (legacy): term pattern variables first, then syntax-match ones.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getPatternVarsEx", boxed)]
pub fn get_pattern_vars_ex(m: &mut TermM<'_>, pattern: Syntax) -> R<LArray<Syntax>> {
    let p2 = pattern.clone();
    term_or_else(
        m,
        |m| crate::elab_decl::pattern_var::get_pattern_vars(m, pattern),
        |m| crate::elab::quotation::util::get_pattern_vars(m, p2),
    )
}

/// `getPatternsVarsEx patterns` (legacy).
#[lean_obj::lean_export("Lean.Elab.Term.Do.getPatternsVarsEx", boxed)]
pub fn get_patterns_vars_ex(m: &mut TermM<'_>, patterns: &LArray<Syntax>) -> R<LArray<Syntax>> {
    term_or_else(
        m,
        |m| crate::elab_decl::pattern_var::get_patterns_vars(m, patterns),
        |m| crate::elab::quotation::util::get_patterns_vars(m, patterns),
    )
}

/// `getLetPatDeclVars letPatDecl` (legacy).
#[lean_obj::lean_export("Lean.Elab.Term.Do.getLetPatDeclVars", boxed)]
pub fn get_let_pat_decl_vars(m: &mut TermM<'_>, let_pat_decl: &Syntax) -> R<LArray<Syntax>> {
    get_pattern_vars_ex(m, arg(let_pat_decl, 0))
}

/// `getLetDeclVars letDecl` (legacy).
#[lean_obj::lean_export("Lean.Elab.Term.Do.getLetDeclVars", boxed)]
pub fn get_let_decl_vars(m: &mut TermM<'_>, let_decl: &Syntax) -> R<LArray<Syntax>> {
    let a = arg(let_decl, 0);
    let k = kind(&a);
    if name_is(&k, &K_LET_ID_DECL) || name_is(&k, &K_LET_ID_DECL_NO_BINDERS) {
        Ok(get_let_id_decl_vars(a))
    } else if name_is(&k, &K_LET_PAT_DECL) {
        get_let_pat_decl_vars(m, &a)
    } else if name_is(&k, &K_LET_EQNS_DECL) {
        Ok(get_let_eqns_decl_vars(a))
    } else {
        term_throw_error(m, text("unexpected kind of let declaration"))
    }
}

/// `getDoLetVars doLet`: `"let " >> optional "mut " >> letConfig >> letDecl`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoLetVars", boxed)]
pub fn get_do_let_vars(m: &mut TermM<'_>, do_let: &Syntax) -> R<LArray<Syntax>> {
    get_let_decl_vars(m, &arg(do_let, 3))
}

/// `getDoHaveVars doHave`: `"have" >> letConfig >> letDecl`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoHaveVars", boxed)]
pub fn get_do_have_vars(m: &mut TermM<'_>, do_have: &Syntax) -> R<LArray<Syntax>> {
    get_let_decl_vars(m, &arg(do_have, 2))
}

/// `getDoLetRecVars doLetRec`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoLetRecVars", boxed)]
pub fn get_do_let_rec_vars(m: &mut TermM<'_>, do_let_rec: &Syntax) -> R<LArray<Syntax>> {
    // letRecDecls is an array of `(group (optional attributes >> letDecl))`
    let let_rec_decls =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&arg(do_let_rec, 1), 0));
    let mut all_vars: Vec<Syntax> = Vec::new();
    for p in let_rec_decls.iter() {
        let vars = get_let_decl_vars(m, &arg(p, 2))?;
        all_vars.extend(vars.iter().cloned());
    }
    Ok(larray(all_vars))
}

/// `getDoPatDeclVars doPatDecl`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoPatDeclVars", boxed)]
pub fn get_do_pat_decl_vars(m: &mut TermM<'_>, do_pat_decl: &Syntax) -> R<LArray<Syntax>> {
    get_pattern_vars_ex(m, arg(do_pat_decl, 0))
}

static K_DO_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIdDecl"]));
static K_DO_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doPatDecl"]));

/// `getDoLetArrowVars doLetArrow`: `"let " >> optional "mut " >> letConfig >> (doIdDecl <|> doPatDecl)`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoLetArrowVars", boxed)]
pub fn get_do_let_arrow_vars(m: &mut TermM<'_>, do_let_arrow: &Syntax) -> R<LArray<Syntax>> {
    let decl = arg(do_let_arrow, 3);
    let k = kind(&decl);
    if name_is(&k, &K_DO_ID_DECL) {
        Ok(LArray::new().push(get_do_id_decl_var(&decl)))
    } else if name_is(&k, &K_DO_PAT_DECL) {
        get_do_pat_decl_vars(m, &decl)
    } else {
        term_throw_error(m, text("unexpected kind of `do` declaration"))
    }
}

/// `getDoReassignVars doReassign`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getDoReassignVars", boxed)]
pub fn get_do_reassign_vars(m: &mut TermM<'_>, do_reassign: &Syntax) -> R<LArray<Syntax>> {
    let a = arg(do_reassign, 0);
    let k = kind(&a);
    if name_is(&k, &K_LET_ID_DECL) || name_is(&k, &K_LET_ID_DECL_NO_BINDERS) {
        Ok(get_let_id_decl_vars(a))
    } else if name_is(&k, &K_LET_PAT_DECL) {
        get_let_pat_decl_vars(m, &a)
    } else {
        term_throw_error(m, text("unexpected kind of reassignment"))
    }
}

// ---- `ToCodeBlock`: the element dispatcher and the remaining quotation-free builders. ----

/// `getRef` in `ToCodeBlock.M`.
fn tcb_get_ref(m: &ToCodeBlockM<'_>) -> Syntax {
    use lean_types::lean::core_m::ContextApi;
    m.inner().inner().inner().ctx().r#ref().clone()
}

/// `withIncRecDepth x` in `ToCodeBlock.M`.
fn tcb_with_inc_rec_depth<T>(
    m: &mut ToCodeBlockM<'_>,
    x: impl FnOnce(&mut ToCodeBlockM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let c = m.inner().inner().inner().ctx();
    let curr = c.curr_rec_depth().clone();
    let max = c.to_cold().max_rec_depth().clone();
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if !max.is_zero() && curr == max {
        return Err(crate::core::rt::core_m::max_rec_depth_error(
            c.r#ref().clone(),
        ));
    }
    let ctx = crate::core::rt::core_m::copy_of(c)
        .with_curr_rec_depth(lean_obj::Nat::add(&curr, &lean_obj::Nat::small(1)));
    let mut t = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|core| core.rebind(&ctx))));
    x(&mut t)
}

/// `withFreshMacroScope x` in `ToCodeBlock.M`.
fn tcb_with_fresh_macro_scope<T>(
    m: &mut ToCodeBlockM<'_>,
    x: impl FnOnce(&mut ToCodeBlockM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
    let fresh = {
        let core = m.inner_mut().inner_mut().inner_mut();
        let mut st = core.state();
        let fresh = st.next_macro_scope().clone();
        let next = lean_obj::Nat::add(&fresh, &lean_obj::Nat::small(1));
        st.update(|s| s.with_next_macro_scope(next));
        fresh
    };
    let c = m.inner().inner().inner().ctx();
    let cold = c.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = crate::core::rt::core_m::copy_of(c).with_to_cold(cold);
    let mut t = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|core| core.rebind(&ctx))));
    x(&mut t)
}

/// `ToCodeBlock.mkForInBody _ forInBody`: the `forIn` body term and the variables it updates.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.mkForInBody", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn mk_for_in_body(
    m: &mut ToCodeBlockM<'_>,
    _x: &Syntax,
    for_in_body: CodeBlock,
) -> R<lean_types::lean::elab::r#do::legacy::ToForInTermResult> {
    use lean_types::lean::elab::r#do::legacy::{
        Kind as TKind, ToForInTermResult, ToForInTermResultApi,
    };
    let ctx = tcb_ctx(m).clone();
    let uvars = var_set_to_array(for_in_body.uvars().clone());
    let kind = if has_return(for_in_body.code().clone()) {
        TKind::ForInWithReturn
    } else {
        TKind::ForIn
    };
    let (code, mm, rt, uv) = (
        for_in_body.code().clone(),
        ctx.m().clone(),
        ctx.return_type().clone(),
        uvars.clone(),
    );
    let term = Syntax::from_obj(tcb_lift_macro(m, move |c, st| {
        crate::elab_decl::do_::legacy::to_term_run(
            code.clone(),
            mm.clone(),
            rt.clone(),
            uv.clone(),
            kind,
            c,
            st,
        )
        .into_obj()
    })?);
    Ok(ToForInTermResult::mk(uvars, term))
}

/// `ToCodeBlock.doReturnToCode doReturn doElems`: `return e?` (the last element).
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doReturnToCode", boxed)]
pub fn do_return_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_return: &Syntax,
    do_elems: &List<Syntax>,
) -> R<CodeBlock> {
    let dr = do_return.clone();
    tcb_with_ref(m, do_return, |m| {
        ensure_eos(m, do_elems)?;
        let arg_opt = arg(&dr, 1);
        let a = if slean_init::core_data::init::meta::defs::syntax_is_none(&arg_opt) {
            Syntax::from_obj(tcb_lift_macro(m, |c, st| {
                crate::elab_decl::do_::legacy::mk_unit(c, st).into_obj()
            })?)
        } else {
            arg(&arg_opt, 0)
        };
        Ok(mk_return(tcb_get_ref(m), a))
    })
}

/// `ToCodeBlock.doMatchExprToCode doMatchExpr doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doMatchExprToCode", boxed)]
pub fn do_match_expr_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_match_expr: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let r = do_match_expr.clone();
    let meta = slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_match_expr, 1));
    let discr = arg(&do_match_expr, 2);
    // Array of `doMatchExprAlt`
    let alts: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&arg(&do_match_expr, 4), 0))
            .iter()
            .cloned()
            .collect();
    let mut new_alts = Vec::with_capacity(alts.len());
    for alt in alts {
        let pat = arg(&alt, 1);
        let var_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&pat, 0)) {
            None
        } else {
            Some(arg(&arg(&pat, 0), 0))
        };
        let fun_name = arg(&pat, 1);
        let pvars = slean_init::core_data::init::prelude::syntax_get_args(&arg(&pat, 2));
        let rhs = arg(&alt, 3);
        let rhs = crate::elab_decl::do_::legacy::do_seq_to_code(m, get_do_seq_elems(rhs))?;
        new_alts.push(AltExpr::<CodeBlock>::mk(
            r.clone(),
            LOption::from_option(var_q),
            fun_name,
            pvars,
            rhs,
        ));
    }
    let else_seq = arg(&arg(&arg(&do_match_expr, 4), 1), 3);
    let else_branch = crate::elab_decl::do_::legacy::do_seq_to_code(m, get_do_seq_elems(else_seq))?;
    let match_code = mk_match_expr(m.inner_mut(), r, meta, discr, larray(new_alts), else_branch)?;
    concat_with(m, match_code, do_elems)
}

static K_DO_IF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIf"]));
static K_DO_UNLESS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doUnless"]));
static K_DO_REPEAT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doRepeat"]));
static K_DO_FOR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doFor"]));
static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_DO_MATCH_EXPR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatchExpr"]));
static K_DO_TRY: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doTry"]));
static K_DO_BREAK: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doBreak"]));
static K_DO_CONTINUE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doContinue"]));
static K_DO_RETURN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doReturn"]));
static K_DO_DBG_TRACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doDbgTrace"]));
static K_DO_ASSERT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doAssert"]));
static K_DO_DEBUG_ASSERT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doDebugAssert"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));
static K_DO_SKIP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "InternalSyntax", "doSkip"]));

/// `ToCodeBlock.doSeqToCode doElems`: the code block of a `do` sequence. A `repeat` or `skip`
/// head element is rewritten by quotation, so such a sequence goes to the compiled original
/// before any effect (a macro that expands to one reaches it through the recursive call).
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doSeqToCode", owned_slots = [5], boxed)]
pub fn do_seq_to_code(m: &mut ToCodeBlockM<'_>, do_elems: List<Syntax>) -> R<CodeBlock> {
    // version-diff 4.34..4.35 (V4_35): v4.35 reworks the experimental loop clauses (`doLoopInvariant`
    // for `doForInvariant`, `decreasing`); other loops elaborate the same (DIFFERENCES.md).
    let elems: Vec<Syntax> = do_elems.iter().cloned().collect();
    let Some((do_elem, rest)) = elems.split_first() else {
        return Ok(CodeBlock::from_obj(tcb_lift_macro(m, |c, st| {
            crate::elab_decl::do_::legacy::mk_pure_unit_action(c, st).into_obj()
        })?));
    };
    let do_elem = do_elem.clone();
    let do_elems_rest = List::from_vec(rest.to_vec());
    let de = do_elem.clone();
    tcb_with_inc_rec_depth(m, move |m| {
        tcb_with_ref(m, &de.clone(), move |m| {
            use crate::core::rt::core_m::CoreOps;
            m.inner_mut()
                .inner_mut()
                .inner_mut()
                .check_system("`do`-expander")?;
            let d1 = do_elem.clone();
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                slean_init::core_data::init::prelude::macro_expand_macro_q(d1.clone(), c, st)
                    .into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::cons(d.clone(), do_elems_rest));
            }
            let d2 = do_elem.clone();
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                expand_do_if_q(d2.clone(), c, st).into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::cons(d.clone(), do_elems_rest));
            }
            let (d3, rest3) = (do_elem.clone(), do_elems_rest.clone());
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                expand_do_let_expr_q(d3.clone(), rest3.clone(), c, st).into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::from_vec(vec![d.clone()]));
            }
            let p = expand_nested_action(m, do_elem.clone())?;
            let (lifted, do_elem) = (p.view().0.clone(), p.view().1.clone());
            if !lifted.is_nil() {
                let mut all: Vec<Syntax> = lifted.iter().cloned().collect();
                all.push(do_elem);
                all.extend(do_elems_rest.iter().cloned());
                return do_seq_to_code(m, List::from_vec(all));
            }
            do_elem_to_code(m, do_elem, do_elems_rest)
        })
    })
}

/// The `doSeqToCode` dispatch on the (expanded) head element's kind.
fn do_elem_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_elem: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let r = do_elem.clone();
    let k = kind(&do_elem);
    if name_is(&k, &K_DO_LET) {
        let vars = get_do_let_vars(m.inner_mut(), &do_elem)?;
        check_not_shadowing_mutable(m, &vars)?;
        let mutable = is_mutable_let(do_elem.clone());
        let rest = do_elems.clone();
        let x = Closure::from_monadic_fn_local::<lean_types::monad::ToCodeBlockFamily>(
            0,
            move |m, _| {
                do_seq_to_code(m, rest.clone())
                    .map(|c| c.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let c = CodeBlock::from_obj(with_new_mutable_vars(m, &vars, mutable, x.into_obj())?);
        Ok(mk_var_decl_core(vars, do_elem, c))
    } else if name_is(&k, &K_DO_HAVE) {
        let vars = get_do_have_vars(m.inner_mut(), &do_elem)?;
        check_not_shadowing_mutable(m, &vars)?;
        let c = do_seq_to_code(m, do_elems)?;
        Ok(mk_var_decl_core(vars, do_elem, c))
    } else if name_is(&k, &K_DO_LET_REC2) {
        let vars = get_do_let_rec_vars(m.inner_mut(), &do_elem)?;
        check_not_shadowing_mutable(m, &vars)?;
        let c = do_seq_to_code(m, do_elems)?;
        Ok(mk_var_decl_core(vars, do_elem, c))
    } else if name_is(&k, &K_DO_REASSIGN) {
        let vars = get_do_reassign_vars(m.inner_mut(), &do_elem)?;
        check_reassignable(m, &vars)?;
        let c = do_seq_to_code(m, do_elems)?;
        mk_reassign_core(m.inner_mut(), vars, do_elem, c)
    } else if name_is(&k, &K_DO_LET_ARROW) {
        do_let_arrow_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_LET_ELSE) {
        do_let_else_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_REASSIGN_ARROW) {
        do_reassign_arrow_to_code(m, &do_elem, do_elems)
    } else if name_is(&k, &K_DO_IF) {
        do_if_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_UNLESS) {
        do_unless_to_code(m, &do_elem, do_elems)
    } else if name_is(&k, &K_DO_REPEAT) {
        if !(slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_elem, 1))
            && slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_elem, 2)))
        {
            return crate::elab_decl::do_::basic::throw_unsupported_syntax();
        }
        let seq = arg(&do_elem, 3);
        // `(doElem| for _ in Loop.mk do $seq)`
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        let decl = q.node(
            K_DO_FOR_DECL_L.get(),
            vec![
                q.null(vec![]),
                q.node(QK_HOLE.get(), vec![q.atom("_")]),
                q.atom("in"),
                q_const(&q, "Loop.mk", name!("Lean.Loop.mk"), true),
            ],
        );
        let expanded = q.node(
            K_DO_FOR.get(),
            vec![
                q.atom("for"),
                q.null(vec![decl]),
                q.null(vec![]),
                q.null(vec![]),
                q.atom("do"),
                seq,
            ],
        );
        let mut all = vec![expanded];
        all.extend(do_elems.iter().cloned());
        do_seq_to_code(m, List::from_vec(all))
    } else if name_is(&k, &K_DO_FOR) {
        tcb_with_fresh_macro_scope(m, |m| do_for_to_code(m, do_elem, do_elems))
    } else if name_is(&k, &K_DO_MATCH) {
        do_match_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_MATCH_EXPR) {
        do_match_expr_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_TRY) {
        do_try_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_BREAK) {
        ensure_inside_for(m)?;
        ensure_eos(m, &do_elems)?;
        Ok(mk_break(r))
    } else if name_is(&k, &K_DO_CONTINUE) {
        ensure_inside_for(m)?;
        ensure_eos(m, &do_elems)?;
        Ok(mk_continue(r))
    } else if name_is(&k, &K_DO_RETURN) {
        do_return_to_code(m, &do_elem, &do_elems)
    } else if name_is(&k, &K_DO_DBG_TRACE)
        || name_is(&k, &K_DO_ASSERT)
        || name_is(&k, &K_DO_DEBUG_ASSERT)
    {
        let c = do_seq_to_code(m, do_elems)?;
        Ok(mk_seq(do_elem, &c))
    } else if name_is(&k, &K_DO_NESTED) {
        let nested_do_seq = arg(&do_elem, 1);
        let mut all: Vec<Syntax> = get_do_seq_elems(nested_do_seq).iter().cloned().collect();
        all.extend(do_elems.iter().cloned());
        do_seq_to_code(m, List::from_vec(all))
    } else if name_is(&k, &K_DO_EXPR) {
        let term = arg(&do_elem, 0);
        if do_elems.is_nil() {
            Ok(mk_terminal_action(term))
        } else {
            let c = do_seq_to_code(m, do_elems)?;
            Ok(mk_seq(term, &c))
        }
    } else if name_is(&k, &K_DO_SKIP) {
        // In the legacy elaborator, `skip` is treated as `pure PUnit.unit`.
        let term = tcb_with_ref(m, &do_elem, |m| {
            // `(pure PUnit.unit)`
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            let pure = q.ident(
                "pure",
                name_of(&["pure"]),
                vec![crate::elab_decl::quote::pre_decl(name!("Pure.pure"))],
            );
            q_app_n(
                &q,
                pure,
                vec![q_const(&q, "PUnit.unit", name!("PUnit.unit"), true)],
            )
        });
        if do_elems.is_nil() {
            Ok(mk_terminal_action(term))
        } else {
            let c = do_seq_to_code(m, do_elems)?;
            Ok(mk_seq(term, &c))
        }
    } else {
        let msg = dm::msg(vec![
            text("unexpected do-element of kind "),
            crate::data::vocab::message::message_of_name(k),
            text(":\n"),
            dm::of_syntax(&do_elem),
        ]);
        tcb_throw_error(m, msg)
    }
}

// ---- Quotation-built helpers in `MacroM` (`crate::elab_decl::quote`). ----

type MCtx = lean_types::init::prelude::Context;
type MSt = lean_types::init::prelude::State;
type MRes<T> = lean_types::init::prelude::Result<lean_types::init::prelude::Exception, MSt, T>;

/// The current namespace and `open`s of `Lean/Elab/Do/Legacy.lean`, latest first.
/// The namespaces a quotation's `(` carries: the file's `open`s after the namespace it stands in.
macro_rules! quotation_ns {
    ($($id:ident = $ns:literal;)*) => {
        $(const $id: &[NameLit] = &[
            name!($ns),
            name!("Lean.TSyntax.Compat"),
            name!("Lean.Meta"),
            name!("Lean.Parser.Term"),
        ];)*
    };
}
quotation_ns! {
    DO_NS = "Lean.Elab.Term.Do";
    TO_TERM_NS = "Lean.Elab.Term.Do.ToTerm";
    TO_CODE_BLOCK_NS = "Lean.Elab.Term.Do.ToCodeBlock";
}

macro_rules! lkinds {
    ($($id:ident = [$($p:literal),*];)*) => {
        $(static $id: LeanLazy<Name> = LeanLazy::new(|| name_of(&[$($p),*]));)*
    };
}
lkinds! {
    QK_ANONYMOUS_CTOR = ["Lean", "Parser", "Term", "anonymousCtor"];
    QK_APP = ["Lean", "Parser", "Term", "app"];
    QK_ITE = ["termIfThenElse"];
    QK_DITE = ["termDepIfThenElse"];
    QK_BINDER_IDENT = ["Lean", "binderIdent"];
}

fn mres_ok<T: Value>(v: T, st: MSt) -> MRes<T> {
    use lean_types::init::prelude::ResultApi;
    MRes::ok(v, st)
}

/// `mkUnit` (private): ``((⟨⟩ : PUnit))``.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.mkUnit", boxed)]
pub fn mk_unit(ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let q = crate::elab_decl::quote::Q::of_macro(ctx);
    let unit = q.node(
        QK_ANONYMOUS_CTOR.get(),
        vec![q.atom("⟨"), q.null(vec![]), q.atom("⟩")],
    );
    let ty = q.ident(
        "PUnit",
        name_of(&["PUnit"]),
        vec![
            crate::elab_decl::quote::pre_decl(name!("PUnit")),
            crate::elab_decl::quote::pre_ns(name!("PUnit")),
        ],
    );
    mres_ok(q.type_ascription(unit, ty, DO_NS), st)
}

/// `mkPureUnit` (private): ``(pure PUnit.unit)``.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.mkPureUnit", boxed)]
pub fn mk_pure_unit(ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let q = crate::elab_decl::quote::Q::of_macro(ctx);
    let pure = q.ident(
        "pure",
        name_of(&["pure"]),
        vec![crate::elab_decl::quote::pre_decl(name!("Pure.pure"))],
    );
    let unit = q.ident(
        "PUnit.unit",
        name_of(&["PUnit", "unit"]),
        vec![
            crate::elab_decl::quote::pre_decl(name!("PUnit.unit")),
            crate::elab_decl::quote::pre_ns(name!("PUnit.unit")),
        ],
    );
    mres_ok(q.node(QK_APP.get(), vec![pure, q.null(vec![unit])]), st)
}

/// `mkPureUnitAction`: the code block `pure PUnit.unit`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkPureUnitAction", boxed)]
pub fn mk_pure_unit_action(ctx: &MCtx, st: MSt) -> MRes<CodeBlock> {
    use lean_types::init::prelude::{ResultApi, ResultView};
    match mk_pure_unit(ctx, st).view() {
        ResultView::Ok { a0, a1 } => MRes::ok(mk_terminal_action(a0.clone()), a1.clone()),
        ResultView::Error { a0, a1 } => MRes::error(a0.clone(), a1.clone()),
    }
}

/// `mkUnless cond c`: `if cond then pure PUnit.unit else c`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkUnless", boxed)]
pub fn mk_unless(cond: Syntax, c: &CodeBlock, ctx: &MCtx, st: MSt) -> MRes<CodeBlock> {
    use lean_types::init::prelude::{ContextApi as _, ResultApi, ResultView};
    let (then_branch, st) = match mk_pure_unit_action(ctx, st).view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        ResultView::Error { a0, a1 } => return MRes::error(a0.clone(), a1.clone()),
    };
    let null = {
        use lean_types::init::prelude::SyntaxApi;
        Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            name_of(&["null"]),
            LArray::new(),
        )
    };
    let code = Code::ite(
        ctx.r#ref().clone(),
        LOption::none(),
        null,
        cond,
        then_branch.code().clone(),
        c.code().clone(),
    );
    MRes::ok(c.clone().with_code(code), st)
}

/// `mkTuple elems` (private): `MProd.mk e₁ (MProd.mk e₂ …)`, the unit for no elements.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.mkTuple", boxed)]
pub fn mk_tuple(elems: &LArray<Syntax>, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    match elems.len() {
        0 => mk_unit(ctx, st),
        1 => mres_ok(elems.iter().next().unwrap().clone(), st),
        n => {
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            let mk = || {
                q.ident(
                    "MProd.mk",
                    name_of(&["MProd", "mk"]),
                    vec![
                        crate::elab_decl::quote::pre_decl(name!("MProd.mk")),
                        crate::elab_decl::quote::pre_ns(name!("MProd.mk")),
                    ],
                )
            };
            let v: Vec<Syntax> = elems.iter().cloned().collect();
            let mut tuple = v[n - 1].clone();
            for i in (0..n - 1).rev() {
                // ``(MProd.mk $elem $tuple)``
                tuple = q.node(QK_APP.get(), vec![mk(), q.null(vec![v[i].clone(), tuple])]);
            }
            mres_ok(tuple, st)
        }
    }
}

/// `ToTerm.mkIte optIdent cond thenBranch elseBranch`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkIte", boxed)]
pub fn to_term_mk_ite(
    opt_ident: &Syntax,
    cond: Syntax,
    then_branch: Syntax,
    else_branch: Syntax,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let q = crate::elab_decl::quote::Q::of_macro(ctx);
    if slean_init::core_data::init::meta::defs::syntax_is_none(opt_ident) {
        // ``(if $cond then $thenBranch else $elseBranch)``
        return mres_ok(
            q.node(
                QK_ITE.get(),
                vec![
                    q.atom("if"),
                    cond,
                    q.atom("then"),
                    then_branch,
                    q.atom("else"),
                    else_branch,
                ],
            ),
            st,
        );
    }
    // ``(if $h:ident : $cond then $thenBranch else $elseBranch)``
    let h = arg(opt_ident, 0);
    mres_ok(
        q.node(
            QK_DITE.get(),
            vec![
                q.atom("if"),
                q.node(QK_BINDER_IDENT.get(), vec![h]),
                q.atom(":"),
                cond,
                q.atom("then"),
                then_branch,
                q.atom("else"),
                else_branch,
            ],
        ),
        st,
    )
}

// ---- `ToTerm`'s exit-point terms (`ToTerm.M := ReaderT Context MacroM`). ----

use lean_types::lean::elab::r#do::legacy::{Kind as TKind, ToTermContext, ToTermContextApi};

lkinds! {
    QK_PAREN = ["Lean", "Parser", "Term", "paren"];
    QK_HYG_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    QK_FUN = ["Lean", "Parser", "Term", "fun"];
    QK_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    QK_HOLE = ["Lean", "Parser", "Term", "hole"];
    QK_DBG_TRACE = ["Lean", "Parser", "Term", "dbgTrace"];
    QK_ASSERT = ["Lean", "Parser", "Term", "assert"];
    QK_DEBUG_ASSERT = ["Lean", "Parser", "Term", "debugAssert"];
    QK_DO_DBG_TRACE = ["Lean", "Parser", "Term", "doDbgTrace"];
    QK_DO_ASSERT = ["Lean", "Parser", "Term", "doAssert"];
    QK_DO_DEBUG_ASSERT = ["Lean", "Parser", "Term", "doDebugAssert"];
}

/// An identifier for the constant `decl` written `raw`.
fn q_const(q: &crate::elab_decl::quote::Q, raw: &str, decl: NameLit, with_ns: bool) -> Syntax {
    let mut pre = vec![crate::elab_decl::quote::pre_decl(decl)];
    if with_ns {
        pre.push(crate::elab_decl::quote::pre_ns(decl));
    }
    q.ident(raw, lean_types::names::printed(raw), pre)
}

/// `(e)` (`Term.paren`) in `ToTerm`.
fn q_paren(q: &crate::elab_decl::quote::Q, e: Syntax) -> Syntax {
    q_paren_in(q, TO_TERM_NS, e)
}

/// `(e)` (`Term.paren`) in the namespace `ns`.
fn q_paren_in(q: &crate::elab_decl::quote::Q, ns: &[NameLit], e: Syntax) -> Syntax {
    let lp = q.node(QK_HYG_LPAREN.get(), vec![q.atom("("), q.hygiene_info(ns)]);
    q.node(QK_PAREN.get(), vec![lp, e, q.atom(")")])
}

/// `f a₁ … aₙ`.
fn q_app_n(q: &crate::elab_decl::quote::Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(QK_APP.get(), vec![f, q.null(args)])
}

/// `Pure.pure (C a…)`, `C` a constructor of a `do` result type.
fn q_pure_of(
    q: &crate::elab_decl::quote::Q,
    ctor_raw: &str,
    ctor: NameLit,
    args: Vec<Syntax>,
) -> Syntax {
    let pure = q_const(q, "Pure.pure", name!("Pure.pure"), false);
    let inner = q_app_n(q, q_const(q, ctor_raw, ctor, true), args);
    q_app_n(q, pure, vec![q_paren(q, inner)])
}

/// `MProd.mk a b`.
fn q_mprod(q: &crate::elab_decl::quote::Q, a: Syntax, b: Syntax) -> Syntax {
    q_app_n(
        q,
        q_const(q, "MProd.mk", name!("MProd.mk"), true),
        vec![a, b],
    )
}

/// `unreachable!` in `MacroM`: its report, then the result's default.
fn macro_unreachable<T: Value>(default: T, decl: &str, line: u64, col: u64, st: MSt) -> MRes<T> {
    let decl = format!("Lean.Elab.Term.Do.{decl}");
    mres_ok(
        crate::data::panic::unreachable_at(default, "Lean.Elab.Do.Legacy", &decl, line, col),
        st,
    )
}

/// Runs `f` on the result of `r`, threading the macro state.
fn mbind<A: Value, B: Value>(r: MRes<A>, f: impl FnOnce(A, MSt) -> MRes<B>) -> MRes<B> {
    use lean_types::init::prelude::{ResultApi, ResultView};
    match r.view() {
        ResultView::Ok { a0, a1 } => f(a0.clone(), a1.clone()),
        ResultView::Error { a0, a1 } => MRes::error(a0.clone(), a1.clone()),
    }
}

/// `ToTerm.mkUVarTuple`: the tuple of the updated variables.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkUVarTuple", boxed)]
pub fn mk_u_var_tuple(c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    mk_tuple(c.uvars(), ctx, st)
}

/// `ToTerm.returnToTerm val`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.returnToTerm", boxed)]
pub fn return_to_term(val: Syntax, c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let (kind, no_uvars) = (c.kind(), c.uvars().len() == 0);
    mbind(mk_u_var_tuple(c, ctx, st), |u, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let r = match kind {
            TKind::Regular => {
                if no_uvars {
                    q_app_n(
                        &q,
                        q_const(&q, "Pure.pure", name!("Pure.pure"), false),
                        vec![val],
                    )
                } else {
                    let p = q_paren(&q, q_mprod(&q, val, u));
                    q_app_n(
                        &q,
                        q_const(&q, "Pure.pure", name!("Pure.pure"), false),
                        vec![p],
                    )
                }
            }
            TKind::ForIn => q_pure_of(&q, "ForInStep.done", name!("ForInStep.done"), vec![u]),
            TKind::ForInWithReturn => {
                let some = q_app_n(
                    &q,
                    q_const(&q, "some", name!("Option.some"), false),
                    vec![val],
                );
                let m = q_mprod(&q, q_paren(&q, some), u);
                q_pure_of(
                    &q,
                    "ForInStep.done",
                    name!("ForInStep.done"),
                    vec![q_paren(&q, m)],
                )
            }
            TKind::NestedBC => {
                return macro_unreachable(Syntax::missing(), "ToTerm.returnToTerm", 1006, 24, st);
            }
            TKind::NestedPR => q_pure_of(
                &q,
                "DoResultPR.«return»",
                name!("DoResultPR.return"),
                vec![val, u],
            ),
            TKind::NestedSBC => q_pure_of(
                &q,
                "DoResultSBC.«pureReturn»",
                name!("DoResultSBC.pureReturn"),
                vec![val, u],
            ),
            TKind::NestedPRBC => q_pure_of(
                &q,
                "DoResultPRBC.«return»",
                name!("DoResultPRBC.return"),
                vec![val, u],
            ),
        };
        mres_ok(r, st)
    })
}

/// `ToTerm.continueToTerm`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.continueToTerm", boxed)]
pub fn continue_to_term(c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let kind = c.kind();
    mbind(mk_u_var_tuple(c, ctx, st), |u, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let r = match kind {
            TKind::Regular => {
                return macro_unreachable(Syntax::missing(), "ToTerm.continueToTerm", 1015, 24, st);
            }
            TKind::NestedPR => {
                return macro_unreachable(Syntax::missing(), "ToTerm.continueToTerm", 1019, 24, st);
            }
            TKind::ForIn => q_pure_of(&q, "ForInStep.yield", name!("ForInStep.yield"), vec![u]),
            TKind::ForInWithReturn => {
                let m = q_mprod(&q, q_const(&q, "none", name!("Option.none"), false), u);
                q_pure_of(
                    &q,
                    "ForInStep.yield",
                    name!("ForInStep.yield"),
                    vec![q_paren(&q, m)],
                )
            }
            TKind::NestedBC => q_pure_of(
                &q,
                "DoResultBC.«continue»",
                name!("DoResultBC.continue"),
                vec![u],
            ),
            TKind::NestedSBC => q_pure_of(
                &q,
                "DoResultSBC.«continue»",
                name!("DoResultSBC.continue"),
                vec![u],
            ),
            TKind::NestedPRBC => q_pure_of(
                &q,
                "DoResultPRBC.«continue»",
                name!("DoResultPRBC.continue"),
                vec![u],
            ),
        };
        mres_ok(r, st)
    })
}

/// `ToTerm.breakToTerm`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.breakToTerm", boxed)]
pub fn break_to_term(c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let kind = c.kind();
    mbind(mk_u_var_tuple(c, ctx, st), |u, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let r = match kind {
            TKind::Regular => {
                return macro_unreachable(Syntax::missing(), "ToTerm.breakToTerm", 1027, 24, st);
            }
            TKind::NestedPR => {
                return macro_unreachable(Syntax::missing(), "ToTerm.breakToTerm", 1031, 24, st);
            }
            TKind::ForIn => q_pure_of(&q, "ForInStep.done", name!("ForInStep.done"), vec![u]),
            TKind::ForInWithReturn => {
                let m = q_mprod(&q, q_const(&q, "none", name!("Option.none"), false), u);
                q_pure_of(
                    &q,
                    "ForInStep.done",
                    name!("ForInStep.done"),
                    vec![q_paren(&q, m)],
                )
            }
            TKind::NestedBC => {
                q_pure_of(&q, "DoResultBC.«break»", name!("DoResultBC.break"), vec![u])
            }
            TKind::NestedSBC => q_pure_of(
                &q,
                "DoResultSBC.«break»",
                name!("DoResultSBC.break"),
                vec![u],
            ),
            TKind::NestedPRBC => q_pure_of(
                &q,
                "DoResultPRBC.«break»",
                name!("DoResultPRBC.break"),
                vec![u],
            ),
        };
        mres_ok(r, st)
    })
}

/// `withRef r <| withFreshMacroScope x` in `MacroM`.
fn macro_with_ref_fresh<T: Value>(
    r: &Syntax,
    ctx: &MCtx,
    st: MSt,
    x: impl FnOnce(&MCtx, MSt) -> MRes<T>,
) -> MRes<T> {
    use lean_types::init::prelude::{ContextApi as _, StateApi as _};
    let rr = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    let fresh = st.macro_scope().clone();
    let st = st.with_macro_scope(lean_obj::Nat::add(&fresh, &lean_obj::Nat::small(1)));
    let c2 = ctx.clone().with_ref(rr).with_curr_macro_scope(fresh);
    x(&c2, st)
}

/// `fun $binder => $body`.
fn q_fun(q: &crate::elab_decl::quote::Q, binder: Syntax, body: Syntax) -> Syntax {
    q.node(
        QK_FUN.get(),
        vec![
            q.atom("fun"),
            q.node(
                QK_BASIC_FUN.get(),
                vec![q.null(vec![binder]), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

/// `(_ : PUnit)`.
fn q_unit_binder(q: &crate::elab_decl::quote::Q) -> Syntax {
    let hole = q.node(QK_HOLE.get(), vec![q.atom("_")]);
    q.type_ascription(hole, q_const(q, "PUnit", name!("PUnit"), true), TO_TERM_NS)
}

/// `ToTerm.actionTerminalToTerm action`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.actionTerminalToTerm", boxed)]
pub fn action_terminal_to_term(
    action: Syntax,
    c: &ToTermContext,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let a2 = action.clone();
    macro_with_ref_fresh(&action, ctx, st, move |ctx, st| {
        let (kind, no_uvars) = (c.kind(), c.uvars().len() == 0);
        mbind(mk_u_var_tuple(c, ctx, st), |u, st| {
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            let bind = || q_const(&q, "Bind.bind", name!("Bind.bind"), false);
            let y = || q.ident("y", name_of(&["y"]), vec![]);
            // `Bind.bind $action fun y => (Pure.pure (C y $u))`
            let bind_y = |ctor_raw: &str, ctor: NameLit| {
                let p = q_paren(&q, q_pure_of(&q, ctor_raw, ctor, vec![y(), u.clone()]));
                q_app_n(&q, bind(), vec![a2.clone(), q_fun(&q, y(), p)])
            };
            let r = match kind {
                TKind::Regular => {
                    if no_uvars {
                        a2.clone()
                    } else {
                        let body = q_app_n(
                            &q,
                            q_const(&q, "Pure.pure", name!("Pure.pure"), false),
                            vec![q_paren(&q, q_mprod(&q, y(), u.clone()))],
                        );
                        q_app_n(&q, bind(), vec![a2.clone(), q_fun(&q, y(), body)])
                    }
                }
                TKind::ForIn => {
                    let body = q_pure_of(
                        &q,
                        "ForInStep.yield",
                        name!("ForInStep.yield"),
                        vec![u.clone()],
                    );
                    q_app_n(
                        &q,
                        bind(),
                        vec![a2.clone(), q_fun(&q, q_unit_binder(&q), body)],
                    )
                }
                TKind::ForInWithReturn => {
                    let m = q_mprod(
                        &q,
                        q_const(&q, "none", name!("Option.none"), false),
                        u.clone(),
                    );
                    let body = q_pure_of(
                        &q,
                        "ForInStep.yield",
                        name!("ForInStep.yield"),
                        vec![q_paren(&q, m)],
                    );
                    q_app_n(
                        &q,
                        bind(),
                        vec![a2.clone(), q_fun(&q, q_unit_binder(&q), body)],
                    )
                }
                TKind::NestedBC => {
                    return macro_unreachable(
                        Syntax::missing(),
                        "ToTerm.actionTerminalToTerm",
                        1042,
                        24,
                        st,
                    );
                }
                TKind::NestedPR => bind_y("DoResultPR.«pure»", name!("DoResultPR.pure")),
                TKind::NestedSBC => {
                    bind_y("DoResultSBC.«pureReturn»", name!("DoResultSBC.pureReturn"))
                }
                TKind::NestedPRBC => bind_y("DoResultPRBC.«pure»", name!("DoResultPRBC.pure")),
            };
            mres_ok(r, st)
        })
    })
}

/// `ToTerm.seqToTerm action k`: `action; k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.seqToTerm", boxed)]
pub fn seq_to_term(
    action: Syntax,
    k: Syntax,
    c: &ToTermContext,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let a2 = action.clone();
    macro_with_ref_fresh(&action, ctx, st, move |ctx, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let ak = slean_init::core_data::init::prelude::syntax_get_kind(a2.clone());
        let prefixed = |kind: &'static LeanLazy<Name>, kw: &str| {
            q.node(
                kind.get(),
                vec![q.atom(kw), arg(&a2, 1), q.atom(";"), k.clone()],
            )
        };
        if crate::elab_decl::dm::name_eq(&ak, QK_DO_DBG_TRACE.get()) {
            return mres_ok(prefixed(&QK_DBG_TRACE, "dbg_trace"), st);
        }
        if crate::elab_decl::dm::name_eq(&ak, QK_DO_ASSERT.get()) {
            return mres_ok(prefixed(&QK_ASSERT, "assert!"), st);
        }
        if crate::elab_decl::dm::name_eq(&ak, QK_DO_DEBUG_ASSERT.get()) {
            return mres_ok(prefixed(&QK_DEBUG_ASSERT, "debug_assert!"), st);
        }
        // `withRef action ``(($action : $((←read).m) PUnit))`
        let action = {
            use lean_types::init::prelude::ContextApi as _;
            let rr = slean_init::core_data::init::prelude::replace_ref(&a2, ctx.r#ref());
            let c2 = ctx.clone().with_ref(rr);
            let q2 = crate::elab_decl::quote::Q::of_macro(&c2);
            let ty = q_app_n(
                &q2,
                c.m().clone(),
                vec![q_const(&q2, "PUnit", name!("PUnit"), true)],
            );
            q2.type_ascription(a2.clone(), ty, TO_TERM_NS)
        };
        // ``(Bind.bind $action (fun (_ : PUnit) => $k))``
        let f = q_paren(&q, q_fun(&q, q_unit_binder(&q), k.clone()));
        mres_ok(
            q_app_n(
                &q,
                q_const(&q, "Bind.bind", name!("Bind.bind"), false),
                vec![action, f],
            ),
            st,
        )
    })
}

lkinds! {
    QK_LET = ["Lean", "Parser", "Term", "let"];
    QK_LETREC = ["Lean", "Parser", "Term", "letrec"];
    QK_HAVE = ["Lean", "Parser", "Term", "have"];
    QK_LET_DECL = ["Lean", "Parser", "Term", "letDecl"];
    QK_LET_ID_DECL = ["Lean", "Parser", "Term", "letIdDecl"];
    QK_LET_PAT_DECL = ["Lean", "Parser", "Term", "letPatDecl"];
    QK_LET_ID = ["Lean", "Parser", "Term", "letId"];
    QK_LET_CONFIG = ["Lean", "Parser", "Term", "letConfig"];
    QK_ENSURE_TYPE_OF = ["Lean", "Parser", "Term", "ensureTypeOf"];
    QK_DO_LET = ["Lean", "Parser", "Term", "doLet"];
    QK_DO_LET_REC = ["Lean", "Parser", "Term", "doLetRec"];
    QK_DO_LET_ARROW = ["Lean", "Parser", "Term", "doLetArrow"];
    QK_DO_HAVE = ["Lean", "Parser", "Term", "doHave"];
    QK_DO_ID_DECL = ["Lean", "Parser", "Term", "doIdDecl"];
    QK_DO_REASSIGN = ["Lean", "Parser", "Term", "doReassign"];
    QK_LET_ID_DECL_NO_BINDERS = ["Lean", "Parser", "Term", "letIdDeclNoBinders"];
    QK_IDENT = ["ident"];
    QK_LET_DELAYED = ["Lean", "Parser", "Term", "let_delayed"];
    QK_EXPLICIT_BINDER = ["Lean", "Parser", "Term", "explicitBinder"];
    QK_TYPE_SPEC = ["Lean", "Parser", "Term", "typeSpec"];
    QK_TYPE_OF = ["Lean", "Parser", "Term", "typeOf"];
    QK_WITH_ANNOTATE_TERM = ["Lean", "withAnnotateTerm"];
    QK_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    QK_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    QK_MATCH = ["Lean", "Parser", "Term", "match"];
    QK_MATCH_EXPR_PAT = ["Lean", "Parser", "Term", "matchExprPat"];
    QK_MATCH_EXPR_ALT = ["Lean", "Parser", "Term", "matchExprAlt"];
    QK_MATCH_EXPR_ELSE_ALT = ["Lean", "Parser", "Term", "matchExprElseAlt"];
    QK_MATCH_EXPR_ALTS = ["Lean", "Parser", "Term", "matchExprAlts"];
    QK_MATCH_EXPR = ["Lean", "Parser", "Term", "matchExpr"];
}

fn macro_error<T: Value>(r: &Syntax, msg: &str, st: MSt) -> MRes<T> {
    use lean_types::init::prelude::{ExceptionApi, ResultApi};
    MRes::error(
        lean_types::init::prelude::Exception::error(r.clone(), lean_obj::LString::new(msg)),
        st,
    )
}

/// `withRef r x` in `MacroM`.
fn macro_with_ref<T: Value>(r: &Syntax, ctx: &MCtx, x: impl FnOnce(&MCtx) -> MRes<T>) -> MRes<T> {
    use lean_types::init::prelude::ContextApi as _;
    let rr = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    x(&ctx.clone().with_ref(rr))
}

/// `mkNode k args` (`SourceInfo.none`).
fn mk_node_none(k: &Name, args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        k.clone(),
        LArray::from_vec(args),
    )
}

/// `mkAtomFrom src val`.
fn mk_atom_from(src: &Syntax, val: &str) -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::atom(
        slean_init::core_data::init::prelude::source_info_from_ref(src, false),
        lean_obj::LString::new(val),
    )
}

/// `ToTerm.declToTerm decl k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.declToTerm", boxed)]
pub fn decl_to_term(
    decl: Syntax,
    k: Syntax,
    c: &ToTermContext,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let d = decl.clone();
    macro_with_ref_fresh(&decl, ctx, st, move |ctx, st| {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(d.clone());
        let is = |kk: &'static LeanLazy<Name>| crate::elab_decl::dm::name_eq(&kind, kk.get());
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        if is(&QK_DO_LET) {
            // `(let $letConfig:letConfig $letDecl:letDecl; $k)`
            return mres_ok(
                q.node(
                    QK_LET.get(),
                    vec![q.atom("let"), arg(&d, 2), arg(&d, 3), q.atom(";"), k],
                ),
                st,
            );
        }
        if is(&QK_DO_LET_REC) {
            let null = mk_node_none(&name_of(&["null"]), vec![]);
            return mres_ok(
                mk_node_none(QK_LETREC.get(), vec![arg(&d, 0), arg(&d, 1), null, k]),
                st,
            );
        }
        if is(&QK_DO_LET_ARROW) {
            let a = arg(&d, 3);
            if crate::elab_decl::dm::name_eq(
                &slean_init::core_data::init::prelude::syntax_get_kind(a.clone()),
                QK_DO_ID_DECL.get(),
            ) {
                let id = arg(&a, 0);
                let ty = crate::elab::binders_util::expand_opt_type(&id, &arg(&a, 1));
                // `doElem` must be a `doExpr action`. See `doLetArrowToCode`
                return match is_do_expr_q(arg(&a, 3)).get() {
                    Some(action) => {
                        // `withRef action `(($action : $((← read).m) $type))`
                        let action = {
                            let rr = slean_init::core_data::init::prelude::replace_ref(action, {
                                use lean_types::init::prelude::ContextApi as _;
                                ctx.r#ref()
                            });
                            let c2 = {
                                use lean_types::init::prelude::ContextApi as _;
                                ctx.clone().with_ref(rr)
                            };
                            let q2 = crate::elab_decl::quote::Q::of_macro(&c2);
                            q2.type_ascription(
                                action.clone(),
                                q_app_n(&q2, c.m().clone(), vec![ty.clone()]),
                                TO_TERM_NS,
                            )
                        };
                        // ``(Bind.bind $action (fun ($id:ident : $type) => $k))``
                        let binder = q.type_ascription(id, ty, TO_TERM_NS);
                        let f = q_paren(&q, q_fun(&q, binder, k));
                        mres_ok(
                            q_app_n(
                                &q,
                                q_const(&q, "Bind.bind", name!("Bind.bind"), false),
                                vec![action, f],
                            ),
                            st,
                        )
                    }
                    None => macro_error(&d, "unexpected kind of `do` declaration", st),
                };
            }
            return macro_error(&d, "unexpected kind of `do` declaration", st);
        }
        if is(&QK_DO_HAVE) {
            // The `have` term is of the form  `"have " >> letDecl >> optSemicolon termParser`
            let mut args: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&d)
                .iter()
                .cloned()
                .collect();
            args.push(mk_node_none(&name_of(&["null"]), vec![]));
            args.push(k);
            return mres_ok(mk_node_none(QK_HAVE.get(), args), st);
        }
        macro_error(&d, "unexpected kind of `do` declaration", st)
    })
}

/// `quote s` of a string literal (`Syntax.mkStrLit`).
fn mk_str_lit(s: &str) -> Syntax {
    let quoted = slean_init::core_data::init::data::repr::string_quote(lean_obj::LString::new(s));
    use lean_types::init::prelude::SyntaxApi;
    let atom = Syntax::atom(lean_types::init::prelude::SourceInfo::none(), quoted);
    mk_node_none(&name_of(&["str"]), vec![atom])
}

/// `ToTerm.reassignToTerm reassign k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.reassignToTerm", boxed)]
pub fn reassign_to_term(reassign: Syntax, k: Syntax, ctx: &MCtx, st: &MSt) -> MRes<Syntax> {
    let st = st.clone();
    let r = reassign.clone();
    macro_with_ref_fresh(&reassign, ctx, st, move |ctx, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let ensure = |e: Syntax, rhs: Syntax| {
            q.node(
                QK_ENSURE_TYPE_OF.get(),
                vec![
                    q.atom("ensure_type_of%"),
                    e,
                    mk_str_lit("invalid reassignment, value"),
                    rhs,
                ],
            )
        };
        let let_ = |decl: Syntax| {
            q.node(
                QK_LET.get(),
                vec![
                    q.atom("let"),
                    q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node(QK_LET_DECL.get(), vec![decl]),
                    q.atom(";"),
                    k.clone(),
                ],
            )
        };
        if crate::elab_decl::dm::name_eq(
            &slean_init::core_data::init::prelude::syntax_get_kind(r.clone()),
            QK_DO_REASSIGN.get(),
        ) {
            let d = arg(&r, 0);
            let dk = slean_init::core_data::init::prelude::syntax_get_kind(d.clone());
            // `(doElem| $x:ident := $rhs)`
            if crate::elab_decl::dm::name_eq(&dk, QK_LET_ID_DECL_NO_BINDERS.get()) {
                let x = arg(&arg(&d, 0), 0);
                if crate::elab_decl::dm::name_eq(
                    &slean_init::core_data::init::prelude::syntax_get_kind(arg(&d, 0)),
                    QK_LET_ID.get(),
                ) && crate::elab_decl::dm::name_eq(
                    &slean_init::core_data::init::prelude::syntax_get_kind(x.clone()),
                    QK_IDENT.get(),
                ) && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&d, 1),
                    &lean_obj::Nat::small(0),
                ) && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&d, 2),
                    &lean_obj::Nat::small(0),
                ) {
                    let rhs = arg(&d, 4);
                    let decl = q.node(
                        QK_LET_ID_DECL.get(),
                        vec![
                            q.node(QK_LET_ID.get(), vec![x.clone()]),
                            q.null(vec![]),
                            q.null(vec![]),
                            q.atom(":="),
                            ensure(x, rhs),
                        ],
                    );
                    return mres_ok(let_(decl), st);
                }
            }
            // `(doElem| $e:term := $rhs)`
            if crate::elab_decl::dm::name_eq(&dk, QK_LET_PAT_DECL.get())
                && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&d, 1),
                    &lean_obj::Nat::small(0),
                )
                && slean_init::core_data::init::prelude::syntax_matches_null(
                    arg(&d, 2),
                    &lean_obj::Nat::small(0),
                )
            {
                let (e, rhs) = (arg(&d, 0), arg(&d, 4));
                let decl = q.node(
                    QK_LET_PAT_DECL.get(),
                    vec![
                        e.clone(),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        ensure(e, rhs),
                    ],
                );
                return mres_ok(let_(decl), st);
            }
        }
        // Note that `doReassignArrow` is expanded by `doReassignArrowToCode
        macro_error(&r, "unexpected kind of `do` reassignment", st)
    })
}

/// `ToTerm.mkJoinPoint j ps body k`: `let_delayed j (ps : τs) : m _ := body; k`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkJoinPoint", boxed)]
pub fn mk_join_point(
    j: Name,
    ps: LArray<lean_types::Prod<Syntax, lean_types::Boxed<bool>>>,
    body: Syntax,
    k: Syntax,
    c: &ToTermContext,
    ctx: &MCtx,
    st: &MSt,
) -> MRes<Syntax> {
    use lean_types::BoxedApi;
    let st = st.clone();
    let b2 = body.clone();
    macro_with_ref_fresh(&body, ctx, st, move |ctx, st| {
        use lean_types::init::prelude::ContextApi as _;
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let binders: Vec<Syntax> = ps
            .iter()
            .map(|p| {
                let (id, use_type_of) = (p.view().0.clone(), p.view().1.get());
                // `(type_of% $id)` or `(_)`
                let ty = if use_type_of {
                    q.node(QK_TYPE_OF.get(), vec![q.atom("type_of%"), id.clone()])
                } else {
                    q.node(QK_HOLE.get(), vec![q.atom("_")])
                };
                q.node(
                    QK_EXPLICIT_BINDER.get(),
                    vec![
                        q.atom("("),
                        q.null(vec![id]),
                        q.null(vec![q.atom(":"), ty]),
                        q.null(vec![]),
                        q.atom(")"),
                    ],
                )
            })
            .collect();
        // `mkIdentFromRef j`
        let jid = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident_from(ctx.r#ref(), j.clone(), false)
                .into_obj(),
        );
        let ty = q_app_n(
            &q,
            c.m().clone(),
            vec![q.node(QK_HOLE.get(), vec![q.atom("_")])],
        );
        let decl = q.node(
            QK_LET_ID_DECL.get(),
            vec![
                q.node(QK_LET_ID.get(), vec![jid]),
                q.null(binders),
                q.null(vec![q.node(QK_TYPE_SPEC.get(), vec![q.atom(":"), ty])]),
                q.atom(":="),
                b2.clone(),
            ],
        );
        let r = q.node(
            QK_LET_DELAYED.get(),
            vec![
                q.atom("let_delayed"),
                q.node(QK_LET_DECL.get(), vec![decl]),
                q.atom(";"),
                k.clone(),
            ],
        );
        mres_ok(r, st)
    })
}

/// `ToTerm.toTerm c`: the term of a code block.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.toTerm", boxed)]
pub fn to_term(code: Code, c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    let r = to_term_go(code.clone(), c, ctx, st);
    mbind(r, |term, st| match code_get_ref_q(&code).get() {
        // `annotate ref term`: `withRef term `(with_annotate_term $ref $term)`
        Some(rf) => {
            let (rf, t2) = (rf.clone(), term.clone());
            macro_with_ref(&term, ctx, move |ctx| {
                let q = crate::elab_decl::quote::Q::of_macro(ctx);
                mres_ok(
                    q.node(
                        QK_WITH_ANNOTATE_TERM.get(),
                        vec![q.atom("with_annotate_term"), rf, t2],
                    ),
                    st,
                )
            })
        }
        None => mres_ok(term, st),
    })
}

/// `ToTerm.toTerm.go c`.
fn to_term_go(code: Code, c: &ToTermContext, ctx: &MCtx, st: MSt) -> MRes<Syntax> {
    use lean_types::lean::elab::r#do::legacy::{AltApi, AltExprApi};
    match code.view() {
        CodeView::Return { r#ref, val } => {
            let val = val.clone();
            macro_with_ref(r#ref, ctx, |ctx| return_to_term(val, c, ctx, st))
        }
        CodeView::Continue { r#ref } => {
            macro_with_ref(r#ref, ctx, |ctx| continue_to_term(c, ctx, st))
        }
        CodeView::Break { r#ref } => macro_with_ref(r#ref, ctx, |ctx| break_to_term(c, ctx, st)),
        CodeView::Action { action } => action_terminal_to_term(action.clone(), c, ctx, st),
        CodeView::Joinpoint {
            name,
            params,
            body,
            k,
        } => {
            let (name, params, k) = (name.clone(), params.clone(), k.clone());
            mbind(to_term(body.clone(), c, ctx, st), |b, st| {
                mbind(to_term(k, c, ctx, st), |k, st| {
                    mk_join_point(name, params, b, k, c, ctx, &st)
                })
            })
        }
        CodeView::Jmp {
            r#ref,
            jp_name,
            args,
        } => mres_ok(to_term_mk_jmp(r#ref, jp_name.clone(), args.clone()), st),
        CodeView::Decl { do_elem, k, .. } => {
            let d = do_elem.clone();
            mbind(to_term(k.clone(), c, ctx, st), |k, st| {
                decl_to_term(d, k, c, ctx, st)
            })
        }
        CodeView::Reassign { do_elem, k, .. } => {
            let d = do_elem.clone();
            mbind(to_term(k.clone(), c, ctx, st), |k, st| {
                reassign_to_term(d, k, ctx, &st)
            })
        }
        CodeView::Seq { action, k } => {
            let a = action.clone();
            mbind(to_term(k.clone(), c, ctx, st), |k, st| {
                seq_to_term(a, k, c, ctx, st)
            })
        }
        CodeView::Ite {
            r#ref,
            opt_ident,
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            let (o, cnd, t, e) = (
                opt_ident.clone(),
                cond.clone(),
                then_branch.clone(),
                else_branch.clone(),
            );
            macro_with_ref(r#ref, ctx, move |ctx| {
                mbind(to_term(t, c, ctx, st), |t, st| {
                    mbind(to_term(e, c, ctx, st), |e, st| {
                        to_term_mk_ite(&o, cnd, t, e, ctx, st)
                    })
                })
            })
        }
        CodeView::Match {
            r#ref,
            r#gen,
            discrs,
            opt_motive,
            alts,
        } => {
            let mut term_alts = Vec::with_capacity(alts.len());
            let mut st = st;
            for alt in alts.iter() {
                let (rhs, st2) = match to_term(alt.rhs().clone(), c, ctx, st).view() {
                    lean_types::init::prelude::ResultView::Ok { a0, a1 } => {
                        (a0.clone(), a1.clone())
                    }
                    lean_types::init::prelude::ResultView::Error { a0, a1 } => {
                        use lean_types::init::prelude::ResultApi;
                        return MRes::error(a0.clone(), a1.clone());
                    }
                };
                st = st2;
                let null = mk_node_none(&name_of(&["null"]), vec![alt.patterns().clone()]);
                term_alts.push(mk_node_none(
                    QK_MATCH_ALT.get(),
                    vec![
                        mk_atom_from(alt.r#ref(), "|"),
                        null,
                        mk_atom_from(alt.r#ref(), "=>"),
                        rhs,
                    ],
                ));
            }
            let term_match_alts = mk_node_none(
                QK_MATCH_ALTS.get(),
                vec![mk_node_none(&name_of(&["null"]), term_alts)],
            );
            mres_ok(
                mk_node_none(
                    QK_MATCH.get(),
                    vec![
                        mk_atom_from(r#ref, "match"),
                        r#gen.clone(),
                        opt_motive.clone(),
                        discrs.clone(),
                        mk_atom_from(r#ref, "with"),
                        term_match_alts,
                    ],
                ),
                st,
            )
        }
        CodeView::MatchExpr {
            r#ref,
            meta,
            discr,
            alts,
            else_branch,
        } => {
            use lean_types::init::prelude::{ContextApi as _, StateApi as _};
            // `withFreshMacroScope do …`
            let fresh = st.macro_scope().clone();
            let st = st.with_macro_scope(lean_obj::Nat::add(&fresh, &lean_obj::Nat::small(1)));
            let ctx = &ctx.clone().with_curr_macro_scope(fresh);
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            let discr_id = || q.ident("discr", name_of(&["discr"]), vec![]);
            // `(discr)`
            let d2 = discr_id();
            let mut term_alts = Vec::with_capacity(alts.len());
            let mut st = st;
            for alt in alts.iter() {
                let (rhs, st2) = match to_term(alt.rhs().clone(), c, ctx, st).view() {
                    lean_types::init::prelude::ResultView::Ok { a0, a1 } => {
                        (a0.clone(), a1.clone())
                    }
                    lean_types::init::prelude::ResultView::Error { a0, a1 } => {
                        use lean_types::init::prelude::ResultApi;
                        return MRes::error(a0.clone(), a1.clone());
                    }
                };
                st = st2;
                // `(($(← toTerm alt.rhs) : $((← read).m) _))`
                let ty = q_app_n(
                    &q,
                    c.m().clone(),
                    vec![q.node(QK_HOLE.get(), vec![q.atom("_")])],
                );
                let rhs = q.type_ascription(rhs, ty, TO_TERM_NS);
                let opt_var = match alt.var_q().get() {
                    Some(var) => mk_node_none(
                        &name_of(&["null"]),
                        vec![var.clone(), mk_atom_from(var, "@")],
                    ),
                    None => mk_node_none(&name_of(&["null"]), vec![]),
                };
                let pat = mk_node_none(
                    QK_MATCH_EXPR_PAT.get(),
                    vec![
                        opt_var,
                        alt.fun_name().clone(),
                        mk_node_none(&name_of(&["null"]), alt.pvars().iter().cloned().collect()),
                    ],
                );
                term_alts.push(mk_node_none(
                    QK_MATCH_EXPR_ALT.get(),
                    vec![
                        mk_atom_from(alt.r#ref(), "|"),
                        pat,
                        mk_atom_from(alt.r#ref(), "=>"),
                        rhs,
                    ],
                ));
            }
            let (else_term, st) = match to_term(else_branch.clone(), c, ctx, st).view() {
                lean_types::init::prelude::ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
                lean_types::init::prelude::ResultView::Error { a0, a1 } => {
                    use lean_types::init::prelude::ResultApi;
                    return MRes::error(a0.clone(), a1.clone());
                }
            };
            let hole = slean_init::core_data::init::meta::defs::mk_hole(r#ref, false);
            let else_alt = mk_node_none(
                QK_MATCH_EXPR_ELSE_ALT.get(),
                vec![
                    mk_atom_from(r#ref, "|"),
                    Syntax::from_obj(hole.into_obj()),
                    mk_atom_from(r#ref, "=>"),
                    else_term,
                ],
            );
            let term_match_expr_alts = mk_node_none(
                QK_MATCH_EXPR_ALTS.get(),
                vec![mk_node_none(&name_of(&["null"]), term_alts), else_alt],
            );
            let body = mk_node_none(
                QK_MATCH_EXPR.get(),
                vec![
                    mk_atom_from(r#ref, "match_expr"),
                    d2,
                    mk_atom_from(r#ref, "with"),
                    term_match_expr_alts,
                ],
            );
            let r = if meta {
                // `(Bind.bind (instantiateMVarsIfMVarApp $d) fun discr => $body)`
                let f = q.ident(
                    "instantiateMVarsIfMVarApp",
                    name_of(&["instantiateMVarsIfMVarApp"]),
                    vec![crate::elab_decl::quote::pre_decl(name!(
                        "Lean.Meta.instantiateMVarsIfMVarApp"
                    ))],
                );
                let inst = q_paren(&q, q_app_n(&q, f, vec![discr.clone()]));
                q_app_n(
                    &q,
                    q_const(&q, "Bind.bind", name!("Bind.bind"), false),
                    vec![inst, q_fun(&q, discr_id(), body)],
                )
            } else {
                // `(let discr := $d; $body)`
                let decl = q.node(
                    QK_LET_ID_DECL.get(),
                    vec![
                        q.node(QK_LET_ID.get(), vec![discr_id()]),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        discr.clone(),
                    ],
                );
                q.node(
                    QK_LET.get(),
                    vec![
                        q.atom("let"),
                        q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                        q.node(QK_LET_DECL.get(), vec![decl]),
                        q.atom(";"),
                        body,
                    ],
                )
            };
            let _ = ctx.r#ref();
            mres_ok(r, st)
        }
        _ => unreachable!("Code has twelve constructors"),
    }
}

/// `ToTerm.run code m returnType uvars kind`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.run", boxed, repr(x4 = u8))]
pub fn to_term_run(
    code: Code,
    m: Syntax,
    return_type: Syntax,
    uvars: LArray<Syntax>,
    kind: TKind,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let c = ToTermContext::mk(m, return_type, uvars, kind);
    to_term(code, &c, ctx, st)
}

/// `ToTerm.mkNestedKind a r bc`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkNestedKind", boxed, ret_repr = u8)]
pub fn mk_nested_kind(a: bool, r: bool, bc: bool) -> TKind {
    match (a, r, bc) {
        (true, false, false) | (false, true, false) => TKind::Regular,
        (false, false, true) => TKind::NestedBC,
        (true, true, false) => TKind::NestedPR,
        (true, false, true) | (false, true, true) => TKind::NestedSBC,
        (true, true, true) => TKind::NestedPRBC,
        (false, false, false) => {
            crate::data::panic::unreachable_at(
                lean_obj::Obj::boxed(0),
                "Lean.Elab.Do.Legacy",
                "Lean.Elab.Term.Do.ToTerm.mkNestedKind",
                1202,
                27,
            );
            TKind::Regular
        }
    }
}

/// `ToTerm.mkNestedTerm code m returnType uvars a r bc`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.mkNestedTerm", boxed)]
pub fn mk_nested_term(
    code: Code,
    m: Syntax,
    return_type: Syntax,
    uvars: LArray<Syntax>,
    a: bool,
    r: bool,
    bc: bool,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    to_term_run(
        code,
        m,
        return_type,
        uvars,
        mk_nested_kind(a, r, bc),
        ctx,
        st,
    )
}

lkinds! {
    QK_TERM_DO = ["Lean", "Parser", "Term", "do"];
    QK_DO_SEQ_INDENT = ["Lean", "Parser", "Term", "doSeqIndent"];
    QK_DO_SEQ_ITEM = ["Lean", "Parser", "Term", "doSeqItem"];
    QK_DO_EXPR = ["Lean", "Parser", "Term", "doExpr"];
    QK_DO_RETURN = ["Lean", "Parser", "Term", "doReturn"];
    QK_DO_BREAK = ["Lean", "Parser", "Term", "doBreak"];
    QK_DO_CONTINUE = ["Lean", "Parser", "Term", "doContinue"];
    QK_DO_MATCH = ["Lean", "Parser", "Term", "doMatch"];
    QK_MATCH_DISCR = ["Lean", "Parser", "Term", "matchDiscr"];
    QK_PROJ = ["Lean", "Parser", "Term", "proj"];
    QK_FIELD_IDX = ["fieldIdx"];
    QK_DOT_IDENT = ["Lean", "Parser", "Term", "dotIdent"];
}

/// The `do` blocks `matchNestedTermResult` builds.
struct NestedQ<'a> {
    q: crate::elab_decl::quote::Q,
    u: &'a Syntax,
}

impl NestedQ<'_> {
    fn id(&self, n: &str) -> Syntax {
        self.q.ident(n, name_of(&[n]), vec![])
    }
    fn item(&self, e: Syntax, semi: bool) -> Syntax {
        let q = &self.q;
        q.node(
            QK_DO_SEQ_ITEM.get(),
            vec![e, q.null(if semi { vec![q.atom(";")] } else { vec![] })],
        )
    }
    /// `do e₁; …; eₙ` (`;` after all but the last).
    fn do_block(&self, elems: Vec<Syntax>) -> Syntax {
        let n = elems.len();
        let items = elems
            .into_iter()
            .enumerate()
            .map(|(i, e)| self.item(e, i + 1 < n))
            .collect();
        let q = &self.q;
        q.node(
            QK_TERM_DO.get(),
            vec![
                q.atom("do"),
                q.node(QK_DO_SEQ_INDENT.get(), vec![q.null(items)]),
            ],
        )
    }
    fn seq(&self, elems: Vec<Syntax>) -> Syntax {
        let n = elems.len();
        let items = elems
            .into_iter()
            .enumerate()
            .map(|(i, e)| self.item(e, i + 1 < n))
            .collect();
        self.q
            .node(QK_DO_SEQ_INDENT.get(), vec![self.q.null(items)])
    }
    /// `let r ← $term:term`.
    fn let_r(&self, term: &Syntax) -> Syntax {
        let q = &self.q;
        q.node(
            QK_DO_LET_ARROW.get(),
            vec![
                q.atom("let"),
                q.null(vec![]),
                q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                q.node(
                    QK_DO_ID_DECL.get(),
                    vec![
                        self.id("r"),
                        q.null(vec![]),
                        q.atom("←"),
                        q.node(QK_DO_EXPR.get(), vec![term.clone()]),
                    ],
                ),
            ],
        )
    }
    /// `r.i`.
    fn proj(&self, i: &str) -> Syntax {
        let q = &self.q;
        q.node(
            QK_PROJ.get(),
            vec![
                self.id("r"),
                q.atom("."),
                q.node(QK_FIELD_IDX.get(), vec![q.atom(i)]),
            ],
        )
    }
    /// `$u:term := e`.
    fn reassign_u(&self, e: Syntax) -> Syntax {
        let q = &self.q;
        q.node(
            QK_DO_REASSIGN.get(),
            vec![q.node(
                QK_LET_PAT_DECL.get(),
                vec![
                    self.u.clone(),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    e,
                ],
            )],
        )
    }
    fn pure_of(&self, e: Syntax) -> Syntax {
        let q = &self.q;
        let pure = q.ident(
            "pure",
            name_of(&["pure"]),
            vec![crate::elab_decl::quote::pre_decl(name!("Pure.pure"))],
        );
        q.node(QK_DO_EXPR.get(), vec![q_app_n(q, pure, vec![e])])
    }
    fn ret(&self, e: Syntax) -> Syntax {
        self.q.node(
            QK_DO_RETURN.get(),
            vec![self.q.atom("return"), self.q.null(vec![e])],
        )
    }
    /// `| .ctor x… => $u:term := u; rest`.
    fn alt(&self, ctor: &str, vars: &[&str], rest: Syntax) -> Syntax {
        let q = &self.q;
        let dot = q.node(QK_DOT_IDENT.get(), vec![q.atom("."), self.id(ctor)]);
        let pat = q_app_n(q, dot, vars.iter().map(|v| self.id(v)).collect());
        let rhs = self.seq(vec![self.reassign_u(self.id("u")), rest]);
        q.node(
            QK_MATCH_ALT.get(),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![pat])]),
                q.atom("=>"),
                rhs,
            ],
        )
    }
    /// `match r with alts`.
    fn match_r(&self, alts: Vec<Syntax>) -> Syntax {
        let q = &self.q;
        q.node(
            QK_DO_MATCH.get(),
            vec![
                q.atom("match"),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![]),
                q.null(vec![q.node(
                    QK_MATCH_DISCR.get(),
                    vec![q.null(vec![]), self.id("r")],
                )]),
                q.atom("with"),
                q.node(QK_MATCH_ALTS.get(), vec![q.null(alts)]),
            ],
        )
    }
    fn brk(&self) -> Syntax {
        self.q.node(QK_DO_BREAK.get(), vec![self.q.atom("break")])
    }
    fn cont(&self) -> Syntax {
        self.q
            .node(QK_DO_CONTINUE.get(), vec![self.q.atom("continue")])
    }
}

/// `ToTerm.matchNestedTermResult term uvars a r bc`: the `do` elements that match on a nested
/// term's result.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToTerm.matchNestedTermResult", boxed)]
pub fn match_nested_term_result(
    term: Syntax,
    uvars: &LArray<Syntax>,
    a: bool,
    r: bool,
    bc: bool,
    ctx: &MCtx,
    st: MSt,
) -> MRes<List<Syntax>> {
    let to_do_elems = |aux: Syntax| get_do_seq_elems(get_do_seq(&aux));
    mbind(mk_tuple(uvars, ctx, st), |u, st| {
        let n = NestedQ {
            q: crate::elab_decl::quote::Q::of_macro(ctx),
            u: &u,
        };
        let no_uvars = uvars.len() == 0;
        let block = match (a, r, bc) {
            (true, false, false) => {
                if no_uvars {
                    // `(do $term:term)`
                    n.do_block(vec![n.q.node(QK_DO_EXPR.get(), vec![term])])
                } else {
                    // `(do let r ← $term:term; $u:term := r.2; pure r.1)`
                    n.do_block(vec![
                        n.let_r(&term),
                        n.reassign_u(n.proj("2")),
                        n.pure_of(n.proj("1")),
                    ])
                }
            }
            (false, true, false) => {
                if no_uvars {
                    // `(do let r ← $term:term; return r)`
                    n.do_block(vec![n.let_r(&term), n.ret(n.id("r"))])
                } else {
                    // `(do let r ← $term:term; $u:term := r.2; return r.1)`
                    n.do_block(vec![
                        n.let_r(&term),
                        n.reassign_u(n.proj("2")),
                        n.ret(n.proj("1")),
                    ])
                }
            }
            (false, false, true) => n.do_block(vec![
                n.let_r(&term),
                n.match_r(vec![
                    n.alt("break", &["u"], n.brk()),
                    n.alt("continue", &["u"], n.cont()),
                ]),
            ]),
            (true, true, false) => n.do_block(vec![
                n.let_r(&term),
                n.match_r(vec![
                    n.alt("pure", &["a", "u"], n.pure_of(n.id("a"))),
                    n.alt("return", &["b", "u"], n.ret(n.id("b"))),
                ]),
            ]),
            (true, false, true) => n.do_block(vec![
                n.let_r(&term),
                n.match_r(vec![
                    n.alt("pureReturn", &["a", "u"], n.pure_of(n.id("a"))),
                    n.alt("break", &["u"], n.brk()),
                    n.alt("continue", &["u"], n.cont()),
                ]),
            ]),
            (false, true, true) => n.do_block(vec![
                n.let_r(&term),
                n.match_r(vec![
                    n.alt("pureReturn", &["a", "u"], n.ret(n.id("a"))),
                    n.alt("break", &["u"], n.brk()),
                    n.alt("continue", &["u"], n.cont()),
                ]),
            ]),
            (true, true, true) => n.do_block(vec![
                n.let_r(&term),
                n.match_r(vec![
                    n.alt("pure", &["a", "u"], n.pure_of(n.id("a"))),
                    n.alt("return", &["a", "u"], n.ret(n.id("a"))),
                    n.alt("break", &["u"], n.brk()),
                    n.alt("continue", &["u"], n.cont()),
                ]),
            ]),
            (false, false, false) => {
                return macro_unreachable(
                    List::nil(),
                    "ToTerm.matchNestedTermResult",
                    1258,
                    27,
                    st,
                );
            }
        };
        mres_ok(to_do_elems(block), st)
    })
}

// ---- Join points (`mkAuxDeclFor`, `convertTerminalActionIntoJmp`, `pullExitPoints`). ----

lkinds! {
    QK_ENSURE_EXPECTED_TYPE = ["Lean", "Parser", "Term", "ensureExpectedType"];
}

/// The syntax `mkAuxDeclFor e` builds: `y`, `let y ← e` and `ensure_expected_type% "…" y`.
fn aux_decl_syntax(q: &crate::elab_decl::quote::Q, e: Syntax) -> (Syntax, Syntax) {
    let y = q.ident("y", name_of(&["y"]), vec![]);
    // `(doElem| let y ← $e:term)`
    let do_elem = q.node(
        QK_DO_LET_ARROW.get(),
        vec![
            q.atom("let"),
            q.null(vec![]),
            q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
            q.node(
                QK_DO_ID_DECL.get(),
                vec![
                    y.clone(),
                    q.null(vec![]),
                    q.atom("←"),
                    q.node(QK_DO_EXPR.get(), vec![e]),
                ],
            ),
        ],
    );
    // `(ensure_expected_type% "type mismatch, result value" $y)`
    let msg = q.node(
        &name_of(&["str"]),
        vec![q.atom("\"type mismatch, result value\"")],
    );
    let y = q.node(
        QK_ENSURE_EXPECTED_TYPE.get(),
        vec![q.atom("ensure_expected_type%"), msg, y],
    );
    (do_elem, y)
}

/// `mkAuxDeclFor e mkCont` in `MacroM`: `let y ← e; mkCont y`.
fn mk_aux_decl_for_macro(
    e: &Syntax,
    ctx: &MCtx,
    st: MSt,
    mk_cont: impl FnOnce(Syntax, &MCtx, MSt) -> MRes<Code>,
) -> MRes<Code> {
    let e2 = e.clone();
    macro_with_ref_fresh(e, ctx, st, move |ctx, st| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        let (do_elem, y) = aux_decl_syntax(&q, e2);
        mbind(mk_cont(y.clone(), ctx, st), |k, st| {
            mres_ok(Code::decl(LArray::from_vec(vec![y]), do_elem, k), st)
        })
    })
}

/// `mkAuxDeclFor e mkCont` in `TermElabM`.
fn mk_aux_decl_for_term(
    m: &mut TermM<'_>,
    e: &Syntax,
    mk_cont: impl FnOnce(&mut TermM<'_>, Syntax) -> R<Code>,
) -> R<Code> {
    let e2 = e.clone();
    dm::term_with_ref(m, e, move |m| {
        dm::term_with_fresh_macro_scope(m, move |m| {
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().ctx());
            let (do_elem, y) = aux_decl_syntax(&q, e2);
            let k = mk_cont(m, y.clone())?;
            Ok(Code::decl(LArray::from_vec(vec![y]), do_elem, k))
        })
    })
}

/// Unwraps a `MacroM` result into a Rust result, keeping the state.
fn mtry<T: Value>(r: MRes<T>) -> Result<(T, MSt), MRes<T>> {
    use lean_types::init::prelude::ResultView;
    match r.view() {
        ResultView::Ok { a0, a1 } => Ok((a0.clone(), a1.clone())),
        ResultView::Error { .. } => Err(r.clone()),
    }
}

fn merr<A: Value, B: Value>(r: MRes<A>) -> MRes<B> {
    use lean_types::init::prelude::{ResultApi, ResultView};
    match r.view() {
        ResultView::Error { a0, a1 } => MRes::error(a0.clone(), a1.clone()),
        ResultView::Ok { .. } => unreachable!("merr of an Ok result"),
    }
}

/// `convertTerminalActionIntoJmp code jp xs`: `action e` exit points become
/// `let y ← e; jmp jp (xs y)`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.convertTerminalActionIntoJmp", boxed)]
pub fn convert_terminal_action_into_jmp(
    code: Code,
    jp: Name,
    xs: LArray<Syntax>,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Code> {
    convert_terminal_action_into_jmp_loop(&jp, &xs, code, ctx, st)
}

/// `convertTerminalActionIntoJmp.loop`.
fn convert_terminal_action_into_jmp_loop(
    jp: &Name,
    xs: &LArray<Syntax>,
    code: Code,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Code> {
    use lean_types::lean::elab::r#do::legacy::{AltApi, AltExprApi};
    let lp = |c: &Code, st: MSt| convert_terminal_action_into_jmp_loop(jp, xs, c.clone(), ctx, st);
    match code.view() {
        CodeView::Decl { xs: vs, do_elem, k } => mbind(lp(k, st), |k, st| {
            mres_ok(Code::decl(vs.clone(), do_elem.clone(), k), st)
        }),
        CodeView::Reassign { xs: vs, do_elem, k } => mbind(lp(k, st), |k, st| {
            mres_ok(Code::reassign(vs.clone(), do_elem.clone(), k), st)
        }),
        CodeView::Joinpoint {
            name,
            params,
            body,
            k,
        } => mbind(lp(body, st), |b, st| {
            mbind(lp(k, st), |k, st| {
                mres_ok(Code::joinpoint(name.clone(), params.clone(), b, k), st)
            })
        }),
        CodeView::Seq { action, k } => {
            mbind(lp(k, st), |k, st| mres_ok(Code::seq(action.clone(), k), st))
        }
        CodeView::Ite {
            r#ref,
            h_q,
            opt_ident,
            cond,
            then_branch,
            else_branch,
        } => mbind(lp(then_branch, st), |t, st| {
            mbind(lp(else_branch, st), |e, st| {
                mres_ok(
                    Code::ite(
                        r#ref.clone(),
                        h_q.clone(),
                        opt_ident.clone(),
                        cond.clone(),
                        t,
                        e,
                    ),
                    st,
                )
            })
        }),
        CodeView::Action { action } => {
            let r = action.clone();
            mk_aux_decl_for_macro(action, ctx, st, move |y, _ctx, st| {
                // We jump to `jp` with xs **and** y
                let args = xs.clone().push(y);
                mres_ok(Code::jmp(r, jp.clone(), args), st)
            })
        }
        CodeView::Match {
            r#ref,
            r#gen,
            discrs,
            opt_motive,
            alts,
        } => {
            let mut out = Vec::with_capacity(alts.len());
            let mut st = st;
            for alt in alts.iter() {
                let (rhs, st2) = match mtry(lp(alt.rhs(), st)) {
                    Ok(p) => p,
                    Err(e) => return merr(e),
                };
                st = st2;
                out.push(alt.clone().with_rhs(rhs));
            }
            mres_ok(
                Code::r#match(
                    r#ref.clone(),
                    r#gen.clone(),
                    discrs.clone(),
                    opt_motive.clone(),
                    LArray::from_vec(out),
                ),
                st,
            )
        }
        CodeView::MatchExpr {
            r#ref,
            meta,
            discr,
            alts,
            else_branch,
        } => {
            let mut out = Vec::with_capacity(alts.len());
            let mut st = st;
            for alt in alts.iter() {
                let (rhs, st2) = match mtry(lp(alt.rhs(), st)) {
                    Ok(p) => p,
                    Err(e) => return merr(e),
                };
                st = st2;
                out.push(alt.clone().with_rhs(rhs));
            }
            mbind(lp(else_branch, st), |e, st| {
                mres_ok(
                    Code::match_expr(r#ref.clone(), meta, discr.clone(), LArray::from_vec(out), e),
                    st,
                )
            })
        }
        _ => mres_ok(code.clone(), st),
    }
}

/// `mkFreshJP ps body`: a join point named `__do_jp` (fresh), with parameter `y` when `ps` is empty.
#[lean_obj::lean_export("Lean.Elab.Term.Do.mkFreshJP", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn mk_fresh_jp(
    m: &mut TermM<'_>,
    ps: LArray<lean_types::Prod<Syntax, lean_types::Boxed<bool>>>,
    body: Code,
) -> R<JPDecl> {
    use lean_types::BoxedApi;
    let ps = if ps.len() == 0 {
        // `(y)`
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().ctx());
        let y = q.ident("y", name_of(&["y"]), vec![]);
        LArray::from_vec(vec![
            <lean_types::Prod<Syntax, lean_types::Boxed<bool>> as lean_types::ProdApi<_, _>>::new(
                y,
                lean_types::Boxed::new(false),
            ),
        ])
    } else {
        ps
    };
    // Remark: the compiler frontend implemented in C++ currently detects join points created by
    // the "do" notation by testing the name. See hack at method `visit_let` at `lcnf.cpp`
    let name = crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut().inner_mut(),
        name_of(&["__do_jp"]),
    )?;
    Ok(JPDecl::mk(name, ps, body))
}

/// `addFreshJP ps body` (`StateRefT (Array JPDecl) TermElabM`): the join point's name.
fn add_fresh_jp(
    m: &mut TermM<'_>,
    jps: &mut Vec<JPDecl>,
    ps: LArray<lean_types::Prod<Syntax, lean_types::Boxed<bool>>>,
    body: Code,
) -> R<Name> {
    let jp = mk_fresh_jp(m, ps, body)?;
    let name = jp.name().clone();
    jps.push(jp);
    Ok(name)
}

fn jp_params(xs: &LArray<Syntax>) -> Vec<lean_types::Prod<Syntax, lean_types::Boxed<bool>>> {
    use lean_types::BoxedApi;
    xs.iter()
        .map(|x| {
            <lean_types::Prod<Syntax, lean_types::Boxed<bool>> as lean_types::ProdApi<_, _>>::new(
                x.clone(),
                lean_types::Boxed::new(true),
            )
        })
        .collect()
}

/// `mkSimpleJmp ref rs c`: a new join point for `c`, jumped to with the variables `rs`.
fn mk_simple_jmp(
    m: &mut TermM<'_>,
    jps: &mut Vec<JPDecl>,
    r: Syntax,
    rs: VarSet,
    c: Code,
) -> R<Code> {
    let xs = var_set_to_array(rs);
    let jp = add_fresh_jp(m, jps, LArray::from_vec(jp_params(&xs)), c)?;
    if xs.len() == 0 {
        // ``(Unit.unit)``
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().ctx());
        let unit = q_const(&q, "Unit.unit", name!("Unit.unit"), false);
        return Ok(Code::jmp(r, jp, LArray::from_vec(vec![unit])));
    }
    Ok(Code::jmp(r, jp, xs))
}

/// `mkJmp ref rs val mkJPBody`: a new join point taking `rs` and `val`, its body `mkJPBody yFresh`.
fn mk_jmp(
    m: &mut TermM<'_>,
    jps: &mut Vec<JPDecl>,
    r: Syntax,
    rs: VarSet,
    val: Syntax,
    mk_jp_body: impl Fn(Syntax, &MCtx, MSt) -> MRes<Code> + 'static,
) -> R<Code> {
    use lean_types::BoxedApi;
    let xs = var_set_to_array(rs);
    let args = xs.clone().push(val);
    // `withRef ref `(y)`
    let y_fresh = dm::term_with_ref(m, &r, |m| {
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().ctx());
        q.ident("y", name_of(&["y"]), vec![])
    });
    let mut ps = jp_params(&xs);
    ps.push(
        <lean_types::Prod<Syntax, lean_types::Boxed<bool>> as lean_types::ProdApi<_, _>>::new(
            y_fresh.clone(),
            lean_types::Boxed::new(false),
        ),
    );
    let x = Closure::from_fn_local(2, move |args| {
        let ctx = MCtx::cast_ref(&args[0]);
        let st = MSt::from_obj(args[1].clone());
        mk_jp_body(y_fresh.clone(), ctx, st).into_obj()
    });
    let jp_body = Code::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
    let jp = add_fresh_jp(m, jps, LArray::from_vec(ps), jp_body)?;
    Ok(Code::jmp(r, jp, args))
}

/// `pullExitPointsAux rs c`; `rs` is the set of updated variables on the current path.
fn pull_exit_points_aux(m: &mut TermM<'_>, jps: &mut Vec<JPDecl>, rs: VarSet, c: Code) -> R<Code> {
    use lean_types::lean::elab::r#do::legacy::{AltApi, AltExprApi};
    match c.view() {
        CodeView::Decl { xs, do_elem, k } => {
            let k = pull_exit_points_aux(m, jps, erase_vars(rs, xs), k.clone())?;
            Ok(Code::decl(xs.clone(), do_elem.clone(), k))
        }
        CodeView::Reassign { xs, do_elem, k } => {
            let k = pull_exit_points_aux(m, jps, insert_vars(rs, xs), k.clone())?;
            Ok(Code::reassign(xs.clone(), do_elem.clone(), k))
        }
        CodeView::Joinpoint {
            name,
            params,
            body,
            k,
        } => {
            let b = pull_exit_points_aux(m, jps, rs.clone(), body.clone())?;
            let k = pull_exit_points_aux(m, jps, rs, k.clone())?;
            Ok(Code::joinpoint(name.clone(), params.clone(), b, k))
        }
        CodeView::Seq { action, k } => {
            let k = pull_exit_points_aux(m, jps, rs, k.clone())?;
            Ok(Code::seq(action.clone(), k))
        }
        CodeView::Ite {
            r#ref,
            h_q,
            opt_ident,
            cond,
            then_branch,
            else_branch,
        } => {
            let t = pull_exit_points_aux(
                m,
                jps,
                erase_opt_var(rs.clone(), h_q.clone()),
                then_branch.clone(),
            )?;
            let e =
                pull_exit_points_aux(m, jps, erase_opt_var(rs, h_q.clone()), else_branch.clone())?;
            Ok(Code::ite(
                r#ref.clone(),
                h_q.clone(),
                opt_ident.clone(),
                cond.clone(),
                t,
                e,
            ))
        }
        CodeView::Jmp { .. } => Ok(c.clone()),
        CodeView::Break { r#ref } => {
            mk_simple_jmp(m, jps, r#ref.clone(), rs, Code::r#break(r#ref.clone()))
        }
        CodeView::Continue { r#ref } => {
            mk_simple_jmp(m, jps, r#ref.clone(), rs, Code::r#continue(r#ref.clone()))
        }
        CodeView::Return { r#ref, val } => {
            let r = r#ref.clone();
            mk_jmp(
                m,
                jps,
                r#ref.clone(),
                rs,
                val.clone(),
                move |y, _ctx, st| mres_ok(Code::r#return(r.clone(), y), st),
            )
        }
        CodeView::Action { action } => {
            // We use `mkAuxDeclFor` because `e` is not pure.
            let r = action.clone();
            mk_aux_decl_for_term(m, action, move |m, y| {
                mk_jmp(m, jps, r, rs, y, |y_fresh, ctx, st| {
                    // ``(Pure.pure $yFresh)``
                    let q = crate::elab_decl::quote::Q::of_macro(ctx);
                    let a = q_app_n(
                        &q,
                        q_const(&q, "Pure.pure", name!("Pure.pure"), false),
                        vec![y_fresh],
                    );
                    mres_ok(Code::action(a), st)
                })
            })
        }
        CodeView::Match {
            r#ref,
            r#gen,
            discrs,
            opt_motive,
            alts,
        } => {
            let mut out = Vec::with_capacity(alts.len());
            for alt in alts.iter() {
                let rs2 = erase_vars(rs.clone(), alt.vars());
                out.push(alt.clone().with_rhs(pull_exit_points_aux(
                    m,
                    jps,
                    rs2,
                    alt.rhs().clone(),
                )?));
            }
            Ok(Code::r#match(
                r#ref.clone(),
                r#gen.clone(),
                discrs.clone(),
                opt_motive.clone(),
                LArray::from_vec(out),
            ))
        }
        CodeView::MatchExpr {
            r#ref,
            meta,
            discr,
            alts,
            else_branch,
        } => {
            let mut out = Vec::with_capacity(alts.len());
            for alt in alts.iter() {
                let vars = alt_expr_vars(AltExpr::from_obj(alt.clone().into_obj()));
                let rs2 = erase_vars(rs.clone(), &vars);
                out.push(alt.clone().with_rhs(pull_exit_points_aux(
                    m,
                    jps,
                    rs2,
                    alt.rhs().clone(),
                )?));
            }
            let e = pull_exit_points_aux(m, jps, rs, else_branch.clone())?;
            Ok(Code::match_expr(
                r#ref.clone(),
                meta,
                discr.clone(),
                LArray::from_vec(out),
                e,
            ))
        }
        _ => Ok(c.clone()),
    }
}

/// `pullExitPoints c`: the exit points of `c` moved into join points (see Lean's docstring).
#[lean_obj::lean_export("Lean.Elab.Term.Do.pullExitPoints", boxed)]
pub fn pull_exit_points(m: &mut TermM<'_>, c: Code) -> R<Code> {
    if has_exit_point(c.clone()) {
        let mut jps = Vec::new();
        let c = pull_exit_points_aux(m, &mut jps, TreeMap::empty(), c)?;
        return Ok(attach_j_ps(&LArray::from_vec(jps), c));
    }
    Ok(c)
}

// ---- `concat` and the quotation-built `ToCodeBlock` builders. ----

static K_DO_FOR_DECL_L: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doForDecl"]));
lkinds! {
    QK_DO_PAT_DECL = ["Lean", "Parser", "Term", "doPatDecl"];
}

/// `concat terminal kRef y? k`: `terminal`, then `k` with the value `terminal` produced.
#[lean_obj::lean_export("Lean.Elab.Term.Do.concat", boxed)]
pub fn concat(
    m: &mut TermM<'_>,
    terminal: CodeBlock,
    k_ref: &Syntax,
    y_q: LOption<Syntax>,
    k: CodeBlock,
) -> R<CodeBlock> {
    use lean_types::BoxedApi;
    if !has_terminal_action(terminal.code().clone()) {
        return term_throw_error_at(m, k_ref, text("`do` element is unreachable"));
    }
    let p = homogenize(m, terminal, k)?;
    let (terminal, k) = (p.view().0.clone(), p.view().1.clone());
    let xs = var_set_to_array(k.uvars().clone());
    let y = match y_q.get() {
        Some(y) => y.clone(),
        None => {
            // `(y)`
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().ctx());
            q.ident("y", name_of(&["y"]), vec![])
        }
    };
    let mut ps = jp_params(&xs);
    ps.push(
        <lean_types::Prod<Syntax, lean_types::Boxed<bool>> as lean_types::ProdApi<_, _>>::new(
            y,
            lean_types::Boxed::new(false),
        ),
    );
    let jp_decl = mk_fresh_jp(m, LArray::from_vec(ps), k.code().clone())?;
    let jp = jp_decl.name().clone();
    let tc = terminal.code().clone();
    let x = Closure::from_fn_local(2, move |args| {
        convert_terminal_action_into_jmp(
            tc.clone(),
            jp.clone(),
            xs.clone(),
            MCtx::cast_ref(&args[0]),
            MSt::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let terminal = Code::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
    Ok(CodeBlock::mk(
        attach_jp(&jp_decl, terminal),
        k.uvars().clone(),
    ))
}

/// A `do` block's elements (`getDoSeqElems (getDoSeq auxDo)`).
fn aux_do_elems(aux: &Syntax) -> Vec<Syntax> {
    get_do_seq_elems(get_do_seq(aux)).iter().cloned().collect()
}

/// The `doSeqItem`s of `elems` (`;` after all but the last), as a `do` block.
fn q_do_of(q: &crate::elab_decl::quote::Q, elems: Vec<Syntax>) -> Syntax {
    let n = elems.len();
    let items = elems
        .into_iter()
        .enumerate()
        .map(|(i, e)| {
            q.node(
                QK_DO_SEQ_ITEM.get(),
                vec![
                    e,
                    q.null(if i + 1 < n { vec![q.atom(";")] } else { vec![] }),
                ],
            )
        })
        .collect();
    q.node(
        QK_TERM_DO.get(),
        vec![
            q.atom("do"),
            q.node(QK_DO_SEQ_INDENT.get(), vec![q.null(items)]),
        ],
    )
}

/// `let%$tk __discr $[: $ty]? ← $doElem`.
fn q_let_discr(
    q: &crate::elab_decl::quote::Q,
    tk: Option<&Syntax>,
    ty: Option<Syntax>,
    do_elem: Syntax,
) -> Syntax {
    let let_ = match tk {
        Some(t) => crate::elab_decl::quote::tk_atom(t, "let"),
        None => q.atom("let"),
    };
    let ty = match ty {
        Some(ty) => q.null(vec![q.node(QK_TYPE_SPEC.get(), vec![q.atom(":"), ty])]),
        None => q.null(vec![]),
    };
    q.node(
        QK_DO_LET_ARROW.get(),
        vec![
            let_,
            q.null(vec![]),
            q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
            q.node(
                QK_DO_ID_DECL.get(),
                vec![
                    q.ident("__discr", name_of(&["__discr"]), vec![]),
                    ty,
                    q.atom("←"),
                    do_elem,
                ],
            ),
        ],
    )
}

/// `match%$tk $d with | $pattern:term => $contSeq | _ => $elseSeq` (`doMatch`).
fn q_match_else(
    q: &crate::elab_decl::quote::Q,
    tk: Option<&Syntax>,
    d: Syntax,
    pattern: Syntax,
    cont_seq: Syntax,
    else_seq: Syntax,
) -> Syntax {
    let match_ = match tk {
        Some(t) => crate::elab_decl::quote::tk_atom(t, "match"),
        None => q.atom("match"),
    };
    let alt = |p: Syntax, rhs: Syntax| {
        q.node(
            QK_MATCH_ALT.get(),
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![p])]),
                q.atom("=>"),
                rhs,
            ],
        )
    };
    q.node(
        QK_DO_MATCH.get(),
        vec![
            match_,
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![q.node(QK_MATCH_DISCR.get(), vec![q.null(vec![]), d])]),
            q.atom("with"),
            q.node(
                QK_MATCH_ALTS.get(),
                vec![q.null(vec![
                    alt(pattern, cont_seq),
                    alt(q.node(QK_HOLE.get(), vec![q.atom("_")]), else_seq),
                ])],
            ),
        ],
    )
}

/// `(doElem| let mut $var := $var)` for each pattern variable.
fn mut_rebinds(m: &mut ToCodeBlockM<'_>, pattern: &Syntax) -> R<Vec<Syntax>> {
    let vars = get_pattern_vars_ex(m.inner_mut(), pattern.clone())?;
    let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
    Ok(vars
        .iter()
        .map(|var| {
            let decl = q.node(
                QK_LET_ID_DECL.get(),
                vec![
                    q.node(QK_LET_ID.get(), vec![var.clone()]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    var.clone(),
                ],
            );
            q.node(
                QK_DO_LET.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![q.atom("mut")]),
                    q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node(QK_LET_DECL.get(), vec![decl]),
                ],
            )
        })
        .collect())
}

fn with_elems(mut first: Vec<Syntax>, rest: &List<Syntax>) -> List<Syntax> {
    first.extend(rest.iter().cloned());
    List::from_vec(first)
}

/// `ToCodeBlock.doLetArrowToCode doLetArrow doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doLetArrowToCode", boxed)]
pub fn do_let_arrow_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_let_arrow: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let decl = arg(&do_let_arrow, 3);
    let dk = kind(&decl);
    if name_is(&dk, &QK_DO_ID_DECL) {
        let y = arg(&decl, 0);
        let ys = LArray::from_vec(vec![y.clone()]);
        check_not_shadowing_mutable(m, &ys)?;
        let do_elem = arg(&decl, 3);
        let de = do_elems.clone();
        let x = Closure::from_monadic_fn_local::<lean_types::monad::ToCodeBlockFamily>(
            0,
            move |m, _| {
                do_seq_to_code(m, de.clone())
                    .map(|c| c.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let k = CodeBlock::from_obj(with_new_mutable_vars(
            m,
            &ys,
            is_mutable_let(do_let_arrow.clone()),
            x.into_obj(),
        )?);
        return match is_do_expr_q(do_elem.clone()).get() {
            Some(_) => Ok(mk_var_decl_core(ys, do_let_arrow, k)),
            None => {
                check_let_arrow_rhs(m, do_elem.clone())?;
                let c = do_seq_to_code(m, List::from_vec(vec![do_elem]))?;
                match do_elems.iter().next() {
                    None => Ok(c),
                    Some(k_ref) => concat(m.inner_mut(), c, k_ref, LOption::some(y), k),
                }
            }
        };
    }
    if name_is(&dk, &QK_DO_PAT_DECL) {
        let (pattern, opt_type, do_elem, opt_else) =
            (arg(&decl, 0), arg(&decl, 1), arg(&decl, 3), arg(&decl, 4));
        let ty = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_type) {
            None
        } else {
            Some(arg(&arg(&opt_type, 0), 1))
        };
        let is_mut = is_mutable_let(do_let_arrow.clone());
        if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_else) {
            let aux = tcb_with_fresh_macro_scope(m, |m| {
                let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
                // `(do let%$doLetArrow __discr $[: $ty]? ← $doElem; let%$doLetArrow $[mut]? $pattern:term := __discr)`
                let discr = q.ident("__discr", name_of(&["__discr"]), vec![]);
                let pat_decl = q.node(
                    QK_LET_PAT_DECL.get(),
                    vec![
                        pattern.clone(),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        discr,
                    ],
                );
                let let_ = q.node(
                    QK_DO_LET.get(),
                    vec![
                        crate::elab_decl::quote::tk_atom(&do_let_arrow, "let"),
                        q.null(if is_mut { vec![q.atom("mut")] } else { vec![] }),
                        q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                        q.node(QK_LET_DECL.get(), vec![pat_decl]),
                    ],
                );
                let aux = q_do_of(
                    &q,
                    vec![
                        q_let_discr(&q, Some(&do_let_arrow), ty.clone(), do_elem.clone()),
                        let_,
                    ],
                );
                do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems))
            });
            return aux;
        }
        let else_seq = arg(&opt_else, 1);
        // 0 unwraps the optional; if none then getDoSeqElems is empty
        let cont_seq = arg(&arg(&opt_else, 2), 0);
        let mut cont: Vec<Syntax> = if is_mut {
            mut_rebinds(m, &pattern)?
        } else {
            vec![]
        };
        cont.extend(get_do_seq_elems(cont_seq).iter().cloned());
        let cont_seq = mk_do_seq(LArray::from_vec(cont));
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        // `(do let%$doLetArrow __discr $[: $ty]? ← $doElem; match%$doLetArrow __discr with | $pattern:term => $contSeq | _ => $elseSeq)`
        let discr = q.ident("__discr", name_of(&["__discr"]), vec![]);
        let aux = q_do_of(
            &q,
            vec![
                q_let_discr(&q, Some(&do_let_arrow), ty, do_elem),
                q_match_else(&q, Some(&do_let_arrow), discr, pattern, cont_seq, else_seq),
            ],
        );
        return do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems));
    }
    tcb_throw_error(m, text("unexpected kind of `do` declaration"))
}

/// `ToCodeBlock.doLetElseToCode doLetElse doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doLetElseToCode", boxed)]
pub fn do_let_else_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_let_else: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    // "let " >> optional "mut " >> letConfig >> termParser >> " := " >> termParser >> (checkColGt >> " | " >> doSeq) >> optional doSeq
    let (pattern, val, else_seq, body_seq) = (
        arg(&do_let_else, 3),
        arg(&do_let_else, 5),
        arg(&do_let_else, 7),
        arg(&arg(&do_let_else, 8), 0),
    );
    let mut cont: Vec<Syntax> = if is_mutable_let(do_let_else.clone()) {
        mut_rebinds(m, &pattern)?
    } else {
        vec![]
    };
    cont.extend(get_do_seq_elems(body_seq).iter().cloned());
    let cont_seq = mk_do_seq(LArray::from_vec(cont));
    // `(doElem| match $val:term with | $pattern:term => $contSeq | _ => $elseSeq)`
    let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
    let aux = q_match_else(&q, None, val, pattern, cont_seq, else_seq);
    do_seq_to_code(m, with_elems(vec![aux], &do_elems))
}

/// `ToCodeBlock.doReassignArrowToCode doReassignArrow doElems` (`doIdDecl <|> doPatDecl`).
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doReassignArrowToCode", boxed)]
pub fn do_reassign_arrow_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_reassign_arrow: &Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let decl = arg(do_reassign_arrow, 0);
    let dk = kind(&decl);
    if name_is(&dk, &QK_DO_ID_DECL) {
        let (do_elem, y) = (arg(&decl, 3), arg(&decl, 0));
        // `(do let r ← $doElem; $y:ident := r)`
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        let r = || q.ident("r", name_of(&["r"]), vec![]);
        let let_r = q.node(
            QK_DO_LET_ARROW.get(),
            vec![
                q.atom("let"),
                q.null(vec![]),
                q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                q.node(
                    QK_DO_ID_DECL.get(),
                    vec![r(), q.null(vec![]), q.atom("←"), do_elem],
                ),
            ],
        );
        let reassign = q.node(
            QK_DO_REASSIGN.get(),
            vec![q.node(
                QK_LET_ID_DECL_NO_BINDERS.get(),
                vec![
                    q.node(QK_LET_ID.get(), vec![y]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom(":="),
                    r(),
                ],
            )],
        );
        let aux = q_do_of(&q, vec![let_r, reassign]);
        return do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems));
    }
    if name_is(&dk, &QK_DO_PAT_DECL) {
        let (pattern, opt_type, do_elem, opt_else) =
            (arg(&decl, 0), arg(&decl, 1), arg(&decl, 3), arg(&decl, 4));
        if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_else) {
            let ty = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_type) {
                None
            } else {
                Some(arg(&arg(&opt_type, 0), 1))
            };
            let aux = tcb_with_fresh_macro_scope(m, |m| {
                // `(do let __discr $[: $ty]? ← $doElem; $pattern:term := __discr)`
                let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
                let discr = q.ident("__discr", name_of(&["__discr"]), vec![]);
                let reassign = q.node(
                    QK_DO_REASSIGN.get(),
                    vec![q.node(
                        QK_LET_PAT_DECL.get(),
                        vec![
                            pattern.clone(),
                            q.null(vec![]),
                            q.null(vec![]),
                            q.atom(":="),
                            discr,
                        ],
                    )],
                );
                let aux = q_do_of(
                    &q,
                    vec![q_let_discr(&q, None, ty.clone(), do_elem.clone()), reassign],
                );
                do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems))
            });
            return aux;
        }
        return tcb_throw_error(
            m,
            text("reassignment with `|` (i.e., \"else clause\") is not currently supported"),
        );
    }
    tcb_throw_error(m, text("unexpected kind of `do` reassignment"))
}

// ---- `destructTuple` and `doForToCode`. ----

lkinds! {
    QK_EXPLICIT = ["Lean", "Parser", "Term", "explicit"];
    QK_TUPLE = ["Lean", "Parser", "Term", "tuple"];
    QK_DO_NESTED = ["Lean", "Parser", "Term", "doNested"];
    QK_FOR_IN_MACRO = ["Lean", "Parser", "Term", "forInMacro"];
    QK_FOR_IN_MACRO2 = ["Lean", "Parser", "Term", "forInMacro'"];
}

/// `let $a:ident := $v; $body` (`Term.let`).
fn q_let_ident(q: &crate::elab_decl::quote::Q, a: Syntax, v: Syntax, body: Syntax) -> Syntax {
    let decl = q.node(
        QK_LET_ID_DECL.get(),
        vec![
            q.node(QK_LET_ID.get(), vec![a]),
            q.null(vec![]),
            q.null(vec![]),
            q.atom(":="),
            v,
        ],
    );
    q.node(
        QK_LET.get(),
        vec![
            q.atom("let"),
            q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
            q.node(QK_LET_DECL.get(), vec![decl]),
            q.atom(";"),
            body,
        ],
    )
}

/// `$x.i`.
fn q_proj(q: &crate::elab_decl::quote::Q, x: Syntax, i: &str) -> Syntax {
    q.node(
        QK_PROJ.get(),
        vec![x, q.atom("."), q.node(QK_FIELD_IDX.get(), vec![q.atom(i)])],
    )
}

/// `destructTuple uvars x body` (private): `body` with the updated variables bound to the
/// components of the tuple `x`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.destructTuple",
    boxed
)]
pub fn destruct_tuple(
    uvars: LArray<Syntax>,
    x: Syntax,
    body: Syntax,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    let us: Vec<Syntax> = uvars.iter().cloned().collect();
    match us.len() {
        0 => mres_ok(body, st),
        1 => {
            // `(let $(uvars[0]):ident := $x; $body)`
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            mres_ok(q_let_ident(&q, us[0].clone(), x, body), st)
        }
        _ => destruct_tuple_destruct(&us, x, body, ctx, st),
    }
}

/// `destructTuple.destruct as x body`.
fn destruct_tuple_destruct(
    us: &[Syntax],
    x: Syntax,
    body: Syntax,
    ctx: &MCtx,
    st: MSt,
) -> MRes<Syntax> {
    match us {
        [a, b] => {
            // `(let $a:ident := $x.1; let $b:ident := $x.2; $body)`
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            let inner = q_let_ident(&q, b.clone(), q_proj(&q, x.clone(), "2"), body);
            mres_ok(q_let_ident(&q, a.clone(), q_proj(&q, x, "1"), inner), st)
        }
        [a, rest @ ..] if !rest.is_empty() => {
            use lean_types::init::prelude::{ContextApi as _, StateApi as _};
            // `withFreshMacroScope do …`
            let fresh = st.macro_scope().clone();
            let st = st.with_macro_scope(lean_obj::Nat::add(&fresh, &lean_obj::Nat::small(1)));
            let ctx = &ctx.clone().with_curr_macro_scope(fresh);
            let q = crate::elab_decl::quote::Q::of_macro(ctx);
            let xid = || q.ident("x", name_of(&["x"]), vec![]);
            mbind(
                destruct_tuple_destruct(rest, xid(), body, ctx, st),
                |r, st| {
                    // `(let $a:ident := $x.1; let x := $x.2; $rest)`
                    let inner = q_let_ident(&q, xid(), q_proj(&q, x.clone(), "2"), r);
                    mres_ok(
                        q_let_ident(&q, a.clone(), q_proj(&q, x.clone(), "1"), inner),
                        st,
                    )
                },
            )
        }
        _ => macro_unreachable(Syntax::missing(), "destructTuple.destruct", 862, 13, st),
    }
}

/// Runs a `MacroM` computation in `ToCodeBlockM` (`liftMacroM`).
fn tcb_macro<T: Value>(
    m: &mut ToCodeBlockM<'_>,
    x: impl Fn(&MCtx, MSt) -> MRes<T> + 'static,
) -> R<T> {
    Ok(T::from_obj(tcb_lift_macro(m, move |c, st| {
        x(c, st).into_obj()
    })?))
}

/// The `doSeqItem`s of `items` (each with its `;` or none), as a `do` block.
fn q_do_items(q: &crate::elab_decl::quote::Q, items: Vec<(Syntax, bool)>) -> Syntax {
    let items = items
        .into_iter()
        .map(|(e, semi)| {
            q.node(
                QK_DO_SEQ_ITEM.get(),
                vec![e, q.null(if semi { vec![q.atom(";")] } else { vec![] })],
            )
        })
        .collect();
    q.node(
        QK_TERM_DO.get(),
        vec![
            q.atom("do"),
            q.node(QK_DO_SEQ_INDENT.get(), vec![q.null(items)]),
        ],
    )
}

fn q_seq_items(q: &crate::elab_decl::quote::Q, items: Vec<(Syntax, bool)>) -> Syntax {
    let items = items
        .into_iter()
        .map(|(e, semi)| {
            q.node(
                QK_DO_SEQ_ITEM.get(),
                vec![e, q.null(if semi { vec![q.atom(";")] } else { vec![] })],
            )
        })
        .collect();
    q.node(QK_DO_SEQ_INDENT.get(), vec![q.null(items)])
}

/// `let r ← $t:term` (`doLetArrow`).
fn q_let_r(q: &crate::elab_decl::quote::Q, t: Syntax) -> Syntax {
    q.node(
        QK_DO_LET_ARROW.get(),
        vec![
            q.atom("let"),
            q.null(vec![]),
            q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
            q.node(
                QK_DO_ID_DECL.get(),
                vec![
                    q.ident("r", name_of(&["r"]), vec![]),
                    q.null(vec![]),
                    q.atom("←"),
                    q.node(QK_DO_EXPR.get(), vec![t]),
                ],
            ),
        ],
    )
}

/// `$u:term := e` (`doReassign` of a `letPatDecl`).
fn q_reassign_pat(q: &crate::elab_decl::quote::Q, u: Syntax, e: Syntax) -> Syntax {
    q.node(
        QK_DO_REASSIGN.get(),
        vec![q.node(
            QK_LET_PAT_DECL.get(),
            vec![u, q.null(vec![]), q.null(vec![]), q.atom(":="), e],
        )],
    )
}

/// `ensure_expected_type% "type mismatch, `for`" $e`.
fn q_ensure_for(q: &crate::elab_decl::quote::Q, e: Syntax) -> Syntax {
    let msg = q.node(&name_of(&["str"]), vec![q.atom("\"type mismatch, `for`\"")]);
    q.node(
        QK_ENSURE_EXPECTED_TYPE.get(),
        vec![q.atom("ensure_expected_type%"), msg, e],
    )
}

/// `Pure.pure (ensure_expected_type% "type mismatch, `for`" PUnit.unit)` (`doExpr`).
fn q_pure_unit_for(q: &crate::elab_decl::quote::Q) -> Syntax {
    let unit = q_const(q, "PUnit.unit", name!("PUnit.unit"), true);
    let e = q_paren_in(q, TO_CODE_BLOCK_NS, q_ensure_for(q, unit));
    q.node(
        QK_DO_EXPR.get(),
        vec![q_app_n(
            q,
            q_const(q, "Pure.pure", name!("Pure.pure"), false),
            vec![e],
        )],
    )
}

/// `annotate ref term` in `ToCodeBlockM`: `withRef term `(with_annotate_term $ref $term)`.
fn tcb_annotate(m: &mut ToCodeBlockM<'_>, r: &Syntax, term: Syntax) -> Syntax {
    let t2 = term.clone();
    tcb_with_ref(m, &term, move |m| {
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        q.node(
            QK_WITH_ANNOTATE_TERM.get(),
            vec![q.atom("with_annotate_term"), r.clone(), t2],
        )
    })
}

/// `ToCodeBlock.doForToCode doFor doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doForToCode", boxed)]
pub fn do_for_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_for: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    // version-diff 4.33..4.34 (V4_34): v4.34 adds the experimental `invariant` clause (DIFFERENCES.md).
    // version-diff 4.34..4.35 (V4_35): v4.35 reworks the experimental loop clauses (`doLoopInvariant`
    // for `doForInvariant`, `decreasing`); other loops elaborate the same (DIFFERENCES.md).
    // The `invariant` and `decreasing` clauses elaborate to `vcgen` gadgets, which only the new
    // `do` elaborator builds.
    if !(slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_for, 2))
        && slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&do_for, 3)))
    {
        return crate::elab_decl::do_::basic::throw_unsupported_syntax();
    }
    let decls: Vec<Syntax> =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&do_for, 1))
            .iter()
            .cloned()
            .collect();
    if decls.len() > 1 {
        // Extract second element
        let decl = decls[1].clone();
        if !slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&decl, 0)) {
            return crate::core::rt::monad_env::throw_error_at(
                m,
                &arg(&decl, 0),
                text("the proof annotation here has not been implemented yet"),
            );
        }
        let (y, ys) = (arg(&decl, 1), arg(&decl, 3));
        let mut rest_decls = decls.clone();
        rest_decls.remove(1);
        let body = arg(&do_for, 5);
        return tcb_with_fresh_macro_scope(m, move |m| {
            // `withRef ys `(@Std.toStream _ _ _ $ys)`
            let to_stream_app = tcb_with_ref(m, &ys, |m| {
                let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
                let f = q.node(
                    QK_EXPLICIT.get(),
                    vec![
                        q.atom("@"),
                        q_const(&q, "Std.toStream", name!("Std.ToStream.toStream"), false),
                    ],
                );
                let hole = || q.node(QK_HOLE.get(), vec![q.atom("_")]);
                q_app_n(&q, f, vec![hole(), hole(), hole(), ys.clone()])
            });
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            let id = |n: &str| q.ident(n, name_of(&[n]), vec![]);
            let hole = || q.node(QK_HOLE.get(), vec![q.atom("_")]);
            // `let mut s := $toStreamApp:term`
            let let_s = q.node(
                QK_DO_LET.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![q.atom("mut")]),
                    q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node(
                        QK_LET_DECL.get(),
                        vec![q.node(
                            QK_LET_ID_DECL.get(),
                            vec![
                                q.node(QK_LET_ID.get(), vec![id("s")]),
                                q.null(vec![]),
                                q.null(vec![]),
                                q.atom(":="),
                                to_stream_app,
                            ],
                        )],
                    ),
                ],
            );
            // `match @Std.Stream.next? _ _ _ s with | none => break | some ($y, s') => s := s'; do $body`
            let next = q.node(
                QK_EXPLICIT.get(),
                vec![
                    q.atom("@"),
                    q_const(&q, "Std.Stream.next?", name!("Std.Stream.next?"), false),
                ],
            );
            let discr = q_app_n(&q, next, vec![hole(), hole(), hole(), id("s")]);
            let alt = |p: Syntax, rhs: Syntax| {
                q.node(
                    QK_MATCH_ALT.get(),
                    vec![
                        q.atom("|"),
                        q.null(vec![q.null(vec![p])]),
                        q.atom("=>"),
                        rhs,
                    ],
                )
            };
            let brk = q_seq_items(
                &q,
                vec![(q.node(QK_DO_BREAK.get(), vec![q.atom("break")]), false)],
            );
            let lp = q.node(
                QK_HYG_LPAREN.get(),
                vec![q.atom("("), q.hygiene_info(TO_CODE_BLOCK_NS)],
            );
            let tuple = q.node(
                QK_TUPLE.get(),
                vec![
                    lp,
                    q.null(vec![y.clone(), q.atom(","), q.null(vec![id("s'")])]),
                    q.atom(")"),
                ],
            );
            let some_pat = q_app_n(
                &q,
                q_const(&q, "some", name!("Option.some"), false),
                vec![tuple],
            );
            let reassign_s = q.node(
                QK_DO_REASSIGN.get(),
                vec![q.node(
                    QK_LET_ID_DECL_NO_BINDERS.get(),
                    vec![
                        q.node(QK_LET_ID.get(), vec![id("s")]),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        id("s'"),
                    ],
                )],
            );
            let nested = q.node(QK_DO_NESTED.get(), vec![q.atom("do"), body.clone()]);
            let some_rhs = q_seq_items(&q, vec![(reassign_s, false), (nested, false)]);
            let mtch = q.node(
                QK_DO_MATCH.get(),
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![
                        q.node(QK_MATCH_DISCR.get(), vec![q.null(vec![]), discr]),
                    ]),
                    q.atom("with"),
                    q.node(
                        QK_MATCH_ALTS.get(),
                        vec![q.null(vec![
                            alt(q_const(&q, "none", name!("Option.none"), false), brk),
                            alt(some_pat, some_rhs),
                        ])],
                    ),
                ],
            );
            // `for $doForDecls:doForDecl,* do …`
            let mut sep = Vec::new();
            for (i, d) in rest_decls.iter().enumerate() {
                if i > 0 {
                    sep.push(slean_init::core_data::init::prelude::mk_atom(
                        lean_obj::LString::new(","),
                    ));
                }
                sep.push(d.clone());
            }
            let for_ = q.node(
                K_DO_FOR.get(),
                vec![
                    q.atom("for"),
                    q.null(sep),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.atom("do"),
                    q_seq_items(&q, vec![(mtch, false)]),
                ],
            );
            let aux = q_do_items(&q, vec![(let_s, false), (for_, false)]);
            do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems))
        });
    }
    let df = do_for.clone();
    tcb_with_ref(m, &df, move |m| {
        let d0 = crate::data::panic::elem(&decls, 0, lean_types::init::prelude::SyntaxApi::missing);
        let h_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&arg(&d0, 0)) {
            None
        } else {
            Some(arg(&arg(&d0, 0), 0))
        };
        let x = arg(&d0, 1);
        let vars = get_pattern_vars_ex(m.inner_mut(), x.clone())?;
        tcb_with_ref(m, &x, |m| check_not_shadowing_mutable(m, &vars))?;
        let xs = arg(&d0, 3);
        let for_elems = get_do_seq_elems(arg(&do_for, 5));
        let fe = for_elems.clone();
        let body_fn = Closure::from_monadic_fn_local::<lean_types::monad::ToCodeBlockFamily>(
            0,
            move |m, _| {
                do_seq_to_code(m, fe.clone())
                    .map(|c| c.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let for_in_body_code_block = CodeBlock::from_obj(with_for(m, body_fn.into_obj())?);
        let r = mk_for_in_body(m, &x, for_in_body_code_block.clone())?;
        use lean_types::lean::elab::r#do::legacy::ToForInTermResultApi;
        let (uvars, for_in_body) = (r.uvars().clone(), r.term().clone());
        // semantic no-op that replaces the `uvars`' position information (which all point inside the loop)
        // with that of the respective mutable declarations outside the loop
        let mutable_vars = tcb_ctx(m).mutable_vars().clone();
        let uvars = LArray::from_vec(
            uvars
                .iter()
                .map(|v| {
                    mutable_vars
                        .get(name_cmp, &crate::elab_decl::do_::basic::get_id(v))
                        .cloned()
                        .unwrap_or_else(|| v.clone())
                })
                .collect(),
        );
        let uv = uvars.clone();
        let uvars_tuple = tcb_macro(m, move |c, st| mk_tuple(&uv, c, st))?;
        let r_id = {
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            q.ident("r", name_of(&["r"]), vec![])
        };
        let (uv, rid, fib) = (uvars.clone(), r_id.clone(), for_in_body.clone());
        let for_in_body = tcb_macro(m, move |c, st| {
            destruct_tuple(uv.clone(), rid.clone(), fib.clone(), c, st)
        })?;
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        let id = |n: &str| q.ident(n, name_of(&[n]), vec![]);
        let for_in = |binders: Vec<Syntax>, init: Syntax, body: Syntax| {
            let fun = q_fun_n(&q, binders, body);
            match &h_q {
                Some(_) => q.node(
                    QK_FOR_IN_MACRO2.get(),
                    vec![q.atom("for_in'%"), xs.clone(), init, fun],
                ),
                None => q.node(
                    QK_FOR_IN_MACRO.get(),
                    vec![q.atom("for_in%"), xs.clone(), init, fun],
                ),
            }
        };
        let with_h = |mut bs: Vec<Syntax>, last: Syntax| {
            if let Some(h) = &h_q {
                bs.push(h.clone());
            }
            bs.push(last);
            bs
        };
        if has_return(for_in_body_code_block.code().clone()) {
            // `(Option $((← read).returnType))`
            let opt_type = q_app_n(&q, q_option(&q), vec![tcb_ctx(m).return_type().clone()]);
            // `(MProd.mk (none : $optType) $uvarsTuple)`
            let none_t = q.type_ascription(
                q_const(&q, "none", name!("Option.none"), false),
                opt_type.clone(),
                TO_CODE_BLOCK_NS,
            );
            let init = q_paren_in(
                &q,
                TO_CODE_BLOCK_NS,
                q_mprod(&q, none_t, uvars_tuple.clone()),
            );
            // `(r : MProd $optType _)`
            let mprod_ty = q_app_n(
                &q,
                q_const(&q, "MProd", name!("MProd"), true),
                vec![opt_type, q.node(QK_HOLE.get(), vec![q.atom("_")])],
            );
            let r_binder = q.type_ascription(id("r"), mprod_ty, TO_CODE_BLOCK_NS);
            // `let r := r.2; $forInBody`
            let body = q_let_ident(&q, id("r"), q_proj(&q, id("r"), "2"), for_in_body);
            let term = for_in(with_h(vec![x.clone()], r_binder), init, body);
            let for_in_term = tcb_annotate(m, &do_for, term);
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            let id = |n: &str| q.ident(n, name_of(&[n]), vec![]);
            let alt = |p: Syntax, rhs: Syntax| {
                q.node(
                    QK_MATCH_ALT.get(),
                    vec![
                        q.atom("|"),
                        q.null(vec![q.null(vec![p])]),
                        q.atom("=>"),
                        rhs,
                    ],
                )
            };
            let none_rhs = q_seq_items(&q, vec![(q_pure_unit_for(&q), false)]);
            let ret = q.node(
                QK_DO_RETURN.get(),
                vec![q.atom("return"), q.null(vec![q_ensure_for(&q, id("a"))])],
            );
            let some_rhs = q_seq_items(&q, vec![(ret, false)]);
            let some_pat = q_app_n(
                &q,
                q_const(&q, "some", name!("Option.some"), false),
                vec![id("a")],
            );
            let mtch = q.node(
                QK_DO_MATCH.get(),
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![q.node(
                        QK_MATCH_DISCR.get(),
                        vec![q.null(vec![]), q_proj(&q, id("r"), "1")],
                    )]),
                    q.atom("with"),
                    q.node(
                        QK_MATCH_ALTS.get(),
                        vec![q.null(vec![
                            alt(q_const(&q, "none", name!("Option.none"), false), none_rhs),
                            alt(some_pat, some_rhs),
                        ])],
                    ),
                ],
            );
            let aux = q_do_items(
                &q,
                vec![
                    (q_let_r(&q, for_in_term), true),
                    (
                        q_reassign_pat(&q, uvars_tuple, q_proj(&q, id("r"), "2")),
                        true,
                    ),
                    (mtch, false),
                ],
            );
            return do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems));
        }
        let term = for_in(
            with_h(vec![x.clone()], id("r")),
            uvars_tuple.clone(),
            for_in_body,
        );
        let for_in_term = tcb_annotate(m, &do_for, term);
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        let id = |n: &str| q.ident(n, name_of(&[n]), vec![]);
        if do_elems.is_nil() {
            let aux = q_do_items(
                &q,
                vec![
                    (q_let_r(&q, for_in_term), true),
                    (q_reassign_pat(&q, uvars_tuple, id("r")), true),
                    (q_pure_unit_for(&q), false),
                ],
            );
            return do_seq_to_code(m, List::from_vec(aux_do_elems(&aux)));
        }
        let aux = q_do_items(
            &q,
            vec![
                (q_let_r(&q, for_in_term), true),
                (q_reassign_pat(&q, uvars_tuple, id("r")), false),
            ],
        );
        do_seq_to_code(m, with_elems(aux_do_elems(&aux), &do_elems))
    })
}

/// `fun $b₁ … $bₙ => $body`.
fn q_fun_n(q: &crate::elab_decl::quote::Q, binders: Vec<Syntax>, body: Syntax) -> Syntax {
    q.node(
        QK_FUN.get(),
        vec![
            q.atom("fun"),
            q.node(
                QK_BASIC_FUN.get(),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

/// `Option` as `Lean/Elab/Do/Legacy.lean` resolves it.
fn q_option(q: &crate::elab_decl::quote::Q) -> Syntax {
    q.ident(
        "Option",
        name_of(&["Option"]),
        vec![
            crate::elab_decl::quote::pre_decl(name!("Option")),
            crate::elab_decl::quote::pre_ns(name!("Lean.Option")),
        ],
    )
}

// ---- `doTryToCode`. ----

lkinds! {
    QK_DO_CATCH = ["Lean", "Parser", "Term", "doCatch"];
    QK_DO_CATCH_MATCH = ["Lean", "Parser", "Term", "doCatchMatch"];
}

/// `tryCatchPred tryCode catches finallyCode? p` with a Rust predicate.
fn try_catch_pred_rs(
    try_code: &CodeBlock,
    catches: &[lean_types::lean::elab::r#do::legacy::Catch],
    finally_q: &Option<CodeBlock>,
    p: fn(Code) -> bool,
) -> bool {
    use lean_types::lean::elab::r#do::legacy::CatchApi;
    p(try_code.code().clone())
        || catches.iter().any(|c| p(c.code_block().code().clone()))
        || finally_q.as_ref().is_some_and(|f| p(f.code().clone()))
}

/// `ToCodeBlock.doTryToCode doTry doElems`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.doTryToCode", boxed)]
pub fn do_try_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_try: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    use lean_types::lean::elab::r#do::legacy::{Catch, CatchApi};
    let try_code = do_seq_to_code(m, get_do_seq_elems(arg(&do_try, 1)))?;
    let opt_finally = arg(&do_try, 3);
    let mut catches: Vec<Catch> = Vec::new();
    for catch_stx in slean_init::core_data::init::prelude::syntax_get_args(&arg(&do_try, 2)).iter()
    {
        let ck = kind(catch_stx);
        if name_is(&ck, &QK_DO_CATCH) {
            let x = arg(catch_stx, 1);
            if slean_init::core_data::init::prelude::syntax_is_ident(&x) {
                let xs = LArray::from_vec(vec![x.clone()]);
                tcb_with_ref(m, &x, |m| check_not_shadowing_mutable(m, &xs))?;
            }
            let opt_type = arg(catch_stx, 2);
            let c = do_seq_to_code(m, get_do_seq_elems(arg(catch_stx, 4)))?;
            catches.push(Catch::mk(x, opt_type, c));
        } else if name_is(&ck, &QK_DO_CATCH_MATCH) {
            let match_alts = arg(catch_stx, 1);
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            // `(ex)`, `(do match ex with $matchAlts)`
            let x = q.ident("ex", name_of(&["ex"]), vec![]);
            let mtch = q.node(
                QK_DO_MATCH.get(),
                vec![
                    q.atom("match"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![q.node(
                        QK_MATCH_DISCR.get(),
                        vec![q.null(vec![]), q.ident("ex", name_of(&["ex"]), vec![])],
                    )]),
                    q.atom("with"),
                    match_alts,
                ],
            );
            let aux = q_do_items(&q, vec![(mtch, false)]);
            let c = do_seq_to_code(m, List::from_vec(aux_do_elems(&aux)))?;
            let null = mk_node_none(&name_of(&["null"]), vec![]);
            catches.push(Catch::mk(x, null, c));
        } else {
            return tcb_throw_error(m, text("unexpected kind of `catch`"));
        }
    }
    let finally_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_finally) {
        None
    } else {
        Some(do_seq_to_code(
            m,
            get_do_seq_elems(arg(&arg(&opt_finally, 0), 1)),
        )?)
    };
    if catches.is_empty() && finally_q.is_none() {
        return tcb_throw_error(
            m,
            text("invalid `try`, it must have a `catch` or `finally`"),
        );
    }
    let ctx = tcb_ctx(m).clone();
    let catches_arr = LArray::from_vec(catches.clone());
    let ws = get_try_catch_updated_vars(
        try_code.clone(),
        &catches_arr,
        LOption::from_option(finally_q.clone()),
    );
    let uvars = var_set_to_array(ws.clone());
    let a = try_catch_pred_rs(&try_code, &catches, &finally_q, has_terminal_action);
    let r = try_catch_pred_rs(&try_code, &catches, &finally_q, has_return);
    let bc = try_catch_pred_rs(&try_code, &catches, &finally_q, has_break_continue);
    let (cm, crt) = (ctx.m().clone(), ctx.return_type().clone());
    let to_term = |m: &mut ToCodeBlockM<'_>, code_block: CodeBlock| -> R<Syntax> {
        let code_block = extend_updated_vars(m.inner_mut(), code_block, ws.clone())?;
        let (code, cm, crt, uv) = (
            code_block.code().clone(),
            cm.clone(),
            crt.clone(),
            uvars.clone(),
        );
        tcb_macro(m, move |c, st| {
            mk_nested_term(
                code.clone(),
                cm.clone(),
                crt.clone(),
                uv.clone(),
                a,
                r,
                bc,
                c,
                st,
            )
        })
    };
    let mut term = to_term(m, try_code)?;
    for c in catches.iter() {
        let catch_term = to_term(m, c.code_block().clone())?;
        let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
        // `(fun $(«catch».x):ident => $catchTerm)`
        let f = q_paren_in(
            &q,
            TO_CODE_BLOCK_NS,
            q_fun_n(&q, vec![c.x().clone()], catch_term),
        );
        let t = if slean_init::core_data::init::meta::defs::syntax_is_none(c.opt_type()) {
            // ``(MonadExcept.tryCatch $term (fun $(«catch».x):ident => $catchTerm))``
            q_app_n(
                &q,
                q_const(
                    &q,
                    "MonadExcept.tryCatch",
                    name!("MonadExcept.tryCatch"),
                    false,
                ),
                vec![term, f],
            )
        } else {
            // ``(tryCatchThe $type $term (fun $(«catch».x):ident => $catchTerm))``
            let ty = arg(c.opt_type(), 1);
            q_app_n(
                &q,
                q_const(&q, "tryCatchThe", name!("tryCatchThe"), false),
                vec![ty, term, f],
            )
        };
        term = tcb_annotate(m, &do_try, t);
    }
    if let Some(finally_code) = finally_q {
        let (dt, term0) = (do_try.clone(), term.clone());
        term = tcb_with_ref(m, &opt_finally, move |m| -> R<Syntax> {
            if var_set_to_array(finally_code.uvars().clone()).len() != 0 {
                return tcb_throw_error(
                    m,
                    text("`finally` currently does not support reassignments"),
                );
            }
            if has_break_continue_return(finally_code.code().clone()) {
                return tcb_throw_error(
                    m,
                    text("`finally` currently does `return`, `break`, nor `continue`"),
                );
            }
            let (code, cm, crt) = (
                finally_code.code().clone(),
                ctx.m().clone(),
                ctx.return_type().clone(),
            );
            let finally_term = tcb_macro(m, move |c, st| {
                to_term_run(
                    code.clone(),
                    cm.clone(),
                    crt.clone(),
                    LArray::new(),
                    TKind::Regular,
                    c,
                    st,
                )
            })?;
            // ``(tryFinally $term $finallyTerm)``
            let q = crate::elab_decl::quote::Q::of_core(m.inner().inner().inner().ctx());
            let t = q_app_n(
                &q,
                q_const(&q, "tryFinally", name!("tryFinally"), false),
                vec![term0, finally_term],
            );
            Ok(tcb_annotate(m, &dt, t))
        })?;
    }
    let (t2, uv) = (term.clone(), uvars.clone());
    let do_elems_new = tcb_macro(m, move |c, st| {
        match_nested_term_result(t2.clone(), &uv, a, r, bc, c, st)
    })?;
    let mut all: Vec<Syntax> = do_elems_new.iter().cloned().collect();
    all.extend(do_elems.iter().cloned());
    do_seq_to_code(m, List::from_vec(all))
}

// ---- `expandNestedAction` (`StateT (List Syntax) M`). ----

lkinds! {
    QK_CHOICE = ["choice"];
    QK_NESTED_ACTION = ["Lean", "Parser", "Term", "nestedAction"];
    QK_DO_ELEM_CAT = ["doElem"];
}

/// `expandNestedActionAux baseId inQuot inBinder stx` (private), its `List Syntax` state in `st`.
fn expand_nested_action_aux(
    m: &mut ToCodeBlockM<'_>,
    base_id: &Name,
    in_quot: bool,
    in_binder: bool,
    stx: Syntax,
    st: &mut Vec<Syntax>,
) -> R<Syntax> {
    use lean_types::init::prelude::{SyntaxApi, SyntaxView};
    let (info, k, args) = match stx.view() {
        SyntaxView::Node { info, kind, args } => (info.clone(), kind.clone(), args.clone()),
        _ => return Ok(stx),
    };
    if dm::name_eq(&k, QK_CHOICE.get()) {
        // choice node: check that lifts are consistent
        let mut alts = Vec::with_capacity(args.len());
        for a in args.iter() {
            let mut s2 = Vec::new();
            let r = expand_nested_action_aux(m, base_id, in_quot, in_binder, a.clone(), &mut s2)?;
            alts.push((r, s2));
        }
        let lifts = alts.first().map(|a| a.1.clone()).unwrap_or_default();
        let same = |a: &Vec<Syntax>| {
            a.len() == lifts.len()
                && a.iter()
                    .zip(lifts.iter())
                    .all(|(x, y)| slean_init::core_data::init::meta::defs::syntax_struct_eq(x, y))
        };
        if !alts.iter().all(|a| same(&a.1)) {
            return crate::core::rt::monad_env::throw_error_at(
                m,
                &stx,
                text(
                    "cannot lift `(<- ...)` over inconsistent syntax variants, consider lifting out the binding manually",
                ),
            );
        }
        st.extend(lifts);
        return Ok(Syntax::node(
            info,
            k,
            LArray::from_vec(alts.into_iter().map(|a| a.0).collect()),
        ));
    }
    if nested_action_delimiter(&k) {
        return Ok(stx);
    }
    let in_antiquot = crate::data::vocab::syntax::is_antiquot(&stx)
        && !crate::data::vocab::syntax::is_escaped_antiquot(&stx);
    let in_quot2 = in_quot && !in_antiquot || crate::data::vocab::syntax::is_quot(&stx);
    // For `pure` if-then-else, we only lift `(<- ...)` occurring in the condition.
    if args.len() >= 2 && (dm::name_eq(&k, QK_DITE.get()) || dm::name_eq(&k, QK_ITE.get())) {
        let a1 = expand_nested_action_aux(
            m,
            base_id,
            in_quot2,
            in_binder,
            args.iter().nth(1).cloned().unwrap_or_else(Syntax::missing),
            st,
        )?;
        return Ok(Syntax::node(info, k, args.set(1, a1)));
    }
    if dm::name_eq(&k, QK_NESTED_ACTION.get()) && !in_quot {
        return tcb_with_fresh_macro_scope(m, |m| {
            if in_binder {
                return crate::core::rt::monad_env::throw_error_at(
                    m,
                    &stx,
                    text(
                        "cannot lift `(<- ...)` over a binder, this error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`",
                    ),
                );
            }
            let a = args.iter().nth(1).cloned().unwrap_or_else(Syntax::missing);
            // The parser has been extended to accept arbitrary `doElem`s, but the legacy `do` elaborator
            // only supports a term after `←`.
            let is_do_elem = {
                use lean_types::lean::parser::basic::ParserCategoryApi;
                let env = {
                    use lean_types::lean::core_m::StateApi as _;
                    m.inner().inner().inner().with_state(|s| s.env().clone())
                };
                let ak = slean_init::core_data::init::prelude::syntax_get_kind(a.clone());
                crate::parser::safe::entries2::get_parser_category(env, QK_DO_ELEM_CAT.get())
                    .get()
                    .map(|c| crate::elab_decl::do_::basic::kinds_contains(c.kinds().as_obj(), &ak))
                    .unwrap_or(false)
            };
            let term_arg = if crate::elab_decl::dm::name_eq(&kind(&a), QK_DO_EXPR.get()) {
                arg(&a, 0)
            } else if is_do_elem {
                return crate::core::rt::monad_env::throw_error_at(
                    m,
                    &a,
                    text(
                        "the legacy `do` elaborator only supports a term after `←`; use `set_option backward.do.legacy false` to enable the new elaborator with full `doElem` support",
                    ),
                );
            } else {
                a
            };
            let term = expand_nested_action_aux(m, base_id, in_quot, in_binder, term_arg, st)?;
            // keep name deterministic across choice branches
            let core = m.inner().inner().inner().ctx();
            use lean_types::lean::core_m::ContextApi as _;
            let n = <Name as lean_types::init::prelude::NameApi>::num(
                base_id.clone(),
                lean_obj::Nat::small(st.len()),
            );
            let id = Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident_from(core.r#ref(), n, false)
                    .into_obj(),
            );
            // `(doElem| let $id:ident ← $term:term)`
            let q = crate::elab_decl::quote::Q::of_core(core);
            let aux = q.node(
                QK_DO_LET_ARROW.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![]),
                    q.node(QK_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node(
                        QK_DO_ID_DECL.get(),
                        vec![
                            id.clone(),
                            q.null(vec![]),
                            q.atom("←"),
                            q.node(QK_DO_EXPR.get(), vec![term]),
                        ],
                    ),
                ],
            );
            st.push(aux);
            Ok(id)
        });
    }
    let in_binder = in_binder || (!in_quot && nested_action_forbidden_binder(stx.clone()));
    let mut new_args = Vec::with_capacity(args.len());
    for a in args.iter() {
        new_args.push(expand_nested_action_aux(
            m,
            base_id,
            in_quot2,
            in_binder,
            a.clone(),
            st,
        )?);
    }
    Ok(Syntax::node(info, k, LArray::from_vec(new_args)))
}

/// `ToCodeBlock.expandNestedAction doElem`: the `(← …)` actions of `doElem` lifted to
/// `let` elements before it.
#[lean_obj::lean_export("Lean.Elab.Term.Do.ToCodeBlock.expandNestedAction", boxed)]
pub fn expand_nested_action(
    m: &mut ToCodeBlockM<'_>,
    do_elem: Syntax,
) -> R<lean_types::Prod<List<Syntax>, Syntax>> {
    use lean_types::ProdApi;
    if !has_nested_action(&do_elem) {
        return Ok(lean_types::Prod::new(List::from_vec(vec![]), do_elem));
    }
    // `withFreshMacroScope (MonadQuotation.addMacroScope `__do_lift)`
    let base_id = tcb_with_fresh_macro_scope(m, |m| {
        let cold = m.inner().inner().inner().ctx().to_cold().clone();
        slean_init::core_data::init::prelude::add_macro_scope(
            cold.quot_context().clone(),
            name_of(&["__do_lift"]),
            cold.curr_macro_scope().clone(),
        )
    });
    let mut st = Vec::new();
    let do_elem = expand_nested_action_aux(m, &base_id, false, false, do_elem, &mut st)?;
    Ok(lean_types::Prod::new(List::from_vec(st), do_elem))
}

// ---- `expandDoIf?` and `expandDoLetExpr?` (`MacroM (Option Syntax)`). ----

lkinds! {
    QK_DO_IF = ["Lean", "Parser", "Term", "doIf"];
    QK_DO_IF_PROP = ["Lean", "Parser", "Term", "doIfProp"];
    QK_DO_IF_LET = ["Lean", "Parser", "Term", "doIfLet"];
    QK_DO_IF_LET_PURE = ["Lean", "Parser", "Term", "doIfLetPure"];
    QK_DO_IF_LET_BIND = ["Lean", "Parser", "Term", "doIfLetBind"];
    QK_GROUP = ["group"];
    QK_DO_LET_EXPR = ["Lean", "Parser", "Term", "doLetExpr"];
    QK_DO_LET_META_EXPR = ["Lean", "Parser", "Term", "doLetMetaExpr"];
}

fn lmatches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &lean_obj::Nat::small(n))
}

/// `expandDoIf? stx` (private): an `if` with `else if`s or `if let`s as nested `if`s and
/// `match`es.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.expandDoIf?", boxed)]
pub fn expand_do_if_q(stx: Syntax, ctx: &MCtx, st: MSt) -> MRes<LOption<Syntax>> {
    let stx = &stx;
    use crate::elab_decl::builtin_do::r#if::{match_else, seq_of_elem};
    let none = |st| mres_ok(LOption::none(), st);
    if !is_kind(stx, &QK_DO_IF) {
        return none(st);
    }
    let cond = arg(stx, 1);
    // `(doElem|if $_:doIfProp then $_ else $_)`
    if is_kind(&cond, &QK_DO_IF_PROP)
        && lmatches_null(&arg(stx, 4), 0)
        && lmatches_null(&arg(stx, 5), 2)
    {
        return none(st);
    }
    // `(doElem|if $cond:doIfCond then $t $[else if $conds:doIfCond then $ts]* $[else $e?]?)`
    let mut conds = Vec::new();
    let mut ts = Vec::new();
    for v in slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 4)).iter() {
        if !(is_kind(v, &QK_GROUP) && is_kind(&arg(v, 0), &QK_GROUP)) {
            return none(st);
        }
        conds.push(arg(v, 1));
        ts.push(arg(v, 3));
    }
    let opt = arg(stx, 5);
    let e_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else if lmatches_null(&opt, 2) {
        Some(arg(&opt, 1))
    } else {
        return none(st);
    };
    let t = arg(stx, 3);
    macro_with_ref(stx, ctx, move |ctx| {
        let q = crate::elab_decl::quote::Q::of_macro(ctx);
        // `(doSeq|pure PUnit.unit)`
        let mut e = e_q.unwrap_or_else(|| {
            let pure = q.ident(
                "pure",
                name_of(&["pure"]),
                vec![crate::elab_decl::quote::pre_decl(name!("Pure.pure"))],
            );
            let a = q_app_n(
                &q,
                pure,
                vec![q_const(&q, "PUnit.unit", name!("PUnit.unit"), true)],
            );
            seq_of_elem(&q, q.node(QK_DO_EXPR.get(), vec![a]))
        });
        let mut e_is_seq = true;
        conds.reverse();
        conds.push(cond);
        ts.reverse();
        ts.push(t);
        for (cond, t) in conds.into_iter().zip(ts) {
            if !e_is_seq {
                e = seq_of_elem(&q, e);
            }
            e = if is_kind(&cond, &QK_DO_IF_LET) && is_kind(&arg(&cond, 2), &QK_DO_IF_LET_PURE) {
                // `(doIfCond|let $pat := $d)`
                let (pat, d) = (arg(&cond, 1), arg(&arg(&cond, 2), 1));
                match_else(&q, d, pat, t, e)
            } else if is_kind(&cond, &QK_DO_IF_LET) && is_kind(&arg(&cond, 2), &QK_DO_IF_LET_BIND) {
                // `(doIfCond|let $pat ← $d)`: `match ← $d:term with …`
                let (pat, d) = (arg(&cond, 1), arg(&arg(&cond, 2), 1));
                let discr = q.node(
                    QK_NESTED_ACTION.get(),
                    vec![q.atom("←"), q.node(QK_DO_EXPR.get(), vec![d])],
                );
                match_else(&q, discr, pat, t, e)
            } else {
                // `(doElem| if $cond:doIfProp then $t else $e)`, and `$(Syntax.missing)` for any other
                // condition
                let cond = if is_kind(&cond, &QK_DO_IF_PROP) {
                    cond
                } else {
                    q.node(QK_DO_IF_PROP.get(), vec![q.null(vec![]), Syntax::missing()])
                };
                q.node(
                    QK_DO_IF.get(),
                    vec![
                        q.atom("if"),
                        cond,
                        q.atom("then"),
                        t,
                        q.null(vec![]),
                        q.null(vec![q.atom("else"), e]),
                    ],
                )
            };
            e_is_seq = false;
        }
        mres_ok(LOption::some(e), st)
    })
}

/// `expandDoLetExpr? stx doElems` (private): a `let_expr` element as a `match_expr` whose
/// alternative continues with `doElems`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Legacy.0.Lean.Elab.Term.Do.expandDoLetExpr?",
    boxed
)]
pub fn expand_do_let_expr_q(
    stx: Syntax,
    do_elems: List<Syntax>,
    ctx: &MCtx,
    st: MSt,
) -> MRes<LOption<Syntax>> {
    let stx = &stx;
    let meta_false = if is_kind(stx, &QK_DO_LET_EXPR) {
        true
    } else if is_kind(stx, &QK_DO_LET_META_EXPR) {
        false
    } else {
        return mres_ok(LOption::none(), st);
    };
    // `(doElem| let_expr $pat:matchExprPat := $discr:term | $elseBranch $thenBranch)`
    if !(is_kind(&arg(stx, 1), &QK_MATCH_EXPR_PAT) && lmatches_null(&arg(stx, 6), 1)) {
        return mres_ok(LOption::none(), st);
    }
    let (pat, discr, else_branch, then_branch) =
        (arg(stx, 1), arg(stx, 3), arg(stx, 5), arg(&arg(stx, 6), 0));
    let mut elems: Vec<Syntax> = get_do_seq_elems(then_branch).iter().cloned().collect();
    elems.extend(do_elems.iter().cloned());
    let then_seq = mk_do_seq(LArray::from_vec(elems));
    let q = crate::elab_decl::quote::Q::of_macro(ctx);
    mres_ok(
        LOption::some(crate::elab_decl::builtin_do::match_expr::q_match_expr(
            &q,
            meta_false,
            discr,
            pat,
            then_seq,
            else_branch,
        )),
        st,
    )
}

// ---- The `assert!`-guarded let-declaration getters. ----

lkinds! {
    QK_HYGIENE_INFO = ["hygieneInfo"];
    QK_LET_EQNS_DECL = ["Lean", "Parser", "Term", "letEqnsDecl"];
}

/// The `panic!` an `assert!` in `Lean/Elab/Do/Legacy.lean` raises: Lean's message, then `#[]`.
fn legacy_assert_panic(decl: &str, line: u64, msg: &str) -> LArray<Syntax> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.Do.Legacy"),
        &lean_obj::LString::new(decl),
        lean_obj::Nat::small(line as usize),
        lean_obj::Nat::small(2),
        &lean_obj::LString::new(msg),
    );
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(LArray::<Syntax>::new()),
        msg,
    )
}

/// `getLetIdVars letId`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getLetIdVars")]
pub fn get_let_id_vars(let_id: Syntax) -> LArray<Syntax> {
    if !is_kind(&let_id, &QK_LET_ID) {
        return legacy_assert_panic(
            "Lean.Elab.Term.Do.getLetIdVars",
            657,
            "assertion violation: letId.isOfKind ``Parser.Term.letId\n  -- def letId := leading_parser binderIdent <|> hygieneInfo\n  ",
        );
    }
    // def letId := leading_parser binderIdent <|> hygieneInfo
    let a = arg(&let_id, 0);
    if slean_init::core_data::init::prelude::syntax_is_ident(&a) {
        LArray::from_vec(vec![a])
    } else if is_kind(&a, &QK_HYGIENE_INFO) {
        let t = lean_types::init::prelude::TSyntax::from_obj(a.into_obj());
        let id = slean_init::core_data::init::meta::defs::hygiene_info_mk_ident(
            &t,
            name_of(&["this"]),
            true,
        );
        LArray::from_vec(vec![Syntax::from_obj(id.into_obj())])
    } else {
        LArray::new()
    }
}

/// `getLetIdDeclVars letIdDecl`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getLetIdDeclVars")]
pub fn get_let_id_decl_vars(let_id_decl: Syntax) -> LArray<Syntax> {
    if !(is_kind(&let_id_decl, &QK_LET_ID_DECL)
        || is_kind(&let_id_decl, &QK_LET_ID_DECL_NO_BINDERS))
    {
        return legacy_assert_panic(
            "Lean.Elab.Term.Do.getLetIdDeclVars",
            667,
            "assertion violation: letIdDecl.isOfKind ``Parser.Term.letIdDecl || letIdDecl.isOfKind ``Parser.Term.letIdDeclNoBinders\n  -- def letIdLhs : Parser := letId >> many (ppSpace >> letIdBinder) >> optType\n  -- def letIdDecl := leading_parser letIdLhs >> \" := \" >> termParser\n  ",
        );
    }
    get_let_id_vars(arg(&let_id_decl, 0))
}

/// `getLetEqnsDeclVars letEqnsDecl`.
#[lean_obj::lean_export("Lean.Elab.Term.Do.getLetEqnsDeclVars")]
pub fn get_let_eqns_decl_vars(let_eqns_decl: Syntax) -> LArray<Syntax> {
    if !is_kind(&let_eqns_decl, &QK_LET_EQNS_DECL) {
        return legacy_assert_panic(
            "Lean.Elab.Term.Do.getLetEqnsDeclVars",
            687,
            "assertion violation: letEqnsDecl.isOfKind ``Parser.Term.letEqnsDecl\n  -- def letIdLhs : Parser := letId >> many (ppSpace >> letIdBinder) >> optType\n  -- def letEqnsDecl := leading_parser letIdLhs >> matchAlts\n  ",
        );
    }
    get_let_id_vars(arg(&let_eqns_decl, 0))
}

// ---- `CodeBlock.toMessageData`. ----

/// `CodeBlock.toMessageData codeBlock`: the code block for traces.
#[lean_obj::lean_export("Lean.Elab.Term.Do.CodeBlock.toMessageData")]
pub fn code_block_to_message_data(code_block: CodeBlock) -> MessageData {
    let us_list: Vec<MessageData> = var_set_to_array(code_block.uvars().clone())
        .iter()
        .map(dm::of_syntax)
        .collect();
    let us = crate::data::vocab::message::message_of_list(List::from_vec(us_list));
    code_block_to_message_data_loop(&us, code_block.code().clone())
}

/// `CodeBlock.toMessageData.loop`.
fn code_block_to_message_data_loop(us: &MessageData, c: Code) -> MessageData {
    use lean_types::lean::elab::r#do::legacy::{AltApi, AltExprApi};
    let lp = |c: &Code| code_block_to_message_data_loop(us, c.clone());
    let simp = |n: &Name| {
        crate::data::vocab::message::message_of_name(
            slean_init::core_data::init::prelude::name_simp_macro_scopes(n.clone()),
        )
    };
    match c.view() {
        CodeView::Decl { xs, k, .. } => dm::msg(vec![
            text("let "),
            vars_to_message_data(xs.clone()),
            text(" := ...\n"),
            lp(k),
        ]),
        CodeView::Reassign { xs, k, .. } => dm::msg(vec![
            vars_to_message_data(xs.clone()),
            text(" := ...\n"),
            lp(k),
        ]),
        CodeView::Joinpoint {
            name,
            params,
            body,
            k,
        } => {
            let ps = LArray::from_vec(params.iter().map(|p| p.view().0.clone()).collect());
            dm::msg(vec![
                text("let "),
                simp(name),
                text(" "),
                vars_to_message_data(ps),
                text(" := "),
                crate::data::vocab::message::indent_d(lp(body)),
                text("\n"),
                lp(k),
            ])
        }
        CodeView::Seq { action, k } => dm::msg(vec![dm::of_syntax(action), text("\n"), lp(k)]),
        CodeView::Action { action } => dm::of_syntax(action),
        CodeView::Ite {
            cond,
            then_branch,
            else_branch,
            ..
        } => dm::msg(vec![
            text("if "),
            dm::of_syntax(cond),
            text(" then "),
            crate::data::vocab::message::indent_d(lp(then_branch)),
            text("\nelse"),
            lp(else_branch),
        ]),
        CodeView::Jmp { jp_name, args, .. } => {
            let xs = crate::data::vocab::message::message_of_list(List::from_vec(
                args.iter().map(dm::of_syntax).collect(),
            ));
            dm::msg(vec![text("jmp "), simp(jp_name), text(" "), xs])
        }
        CodeView::Break { .. } => dm::msg(vec![text("break "), us.clone()]),
        CodeView::Continue { .. } => dm::msg(vec![text("continue "), us.clone()]),
        CodeView::Return { val, .. } => dm::msg(vec![
            text("return "),
            dm::of_syntax(val),
            text(" "),
            us.clone(),
        ]),
        CodeView::Match { discrs, alts, .. } => {
            let mut acc = text("");
            for alt in alts.iter() {
                let m = dm::msg(vec![
                    text("\n| "),
                    dm::of_syntax(alt.patterns()),
                    text(" => "),
                    lp(alt.rhs()),
                ]);
                acc = dm::compose(acc, m);
            }
            dm::compose(
                dm::msg(vec![text("match "), dm::of_syntax(discrs), text(" with")]),
                acc,
            )
        }
        CodeView::MatchExpr {
            meta,
            discr,
            alts,
            else_branch,
            ..
        } => {
            let r = dm::msg(vec![
                text("match_expr "),
                text(if meta { "" } else { "(meta := false)" }),
                text(" "),
                dm::of_syntax(discr),
                text(" with"),
            ]);
            let mut acc = text("");
            for alt in alts.iter() {
                let var = match alt.var_q().get() {
                    Some(var) => dm::msg(vec![dm::of_syntax(var), text("@")]),
                    None => text(""),
                };
                acc = dm::compose(acc, dm::msg(vec![text("\n| "), var]));
                acc = dm::compose(acc, dm::msg(vec![dm::of_syntax(alt.fun_name())]));
                let mut pv = text("");
                for pvar in alt.pvars().iter() {
                    pv = dm::compose(pv, dm::msg(vec![text(" "), dm::of_syntax(pvar)]));
                }
                acc = dm::compose(acc, pv);
                acc = dm::compose(acc, dm::msg(vec![text(" => "), lp(alt.rhs())]));
            }
            let r = dm::compose(r, acc);
            dm::compose(r, dm::msg(vec![text("| _ => "), lp(else_branch)]))
        }
        _ => text(""),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `Lean.Elab.Term.Do.ToTerm.instInhabitedKind`
    #[lean_obj::lean_export(
        "Lean.Elab.Term.Do.ToTerm.instInhabitedKind",
        module = "Lean.Elab.Do.Legacy"
    )]
    pub fn c_l_lean_elab_term_do_toterm_instinhabitedkind() -> u8 {
        0u8
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "legacy/derived.rs"]
pub mod derived;
