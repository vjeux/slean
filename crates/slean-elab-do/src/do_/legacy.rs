//! Port of Lean v4.36.0's `src/Lean/Elab/Do/Legacy.lean` (Copyright (c) 2020 Microsoft
//! Corporation, Apache 2.0; authors Leonardo de Moura, Sebastian Ullrich), the legacy `do`
//! elaborator that `backward.do.legacy` selects: its syntax queries, the monad extraction, and
//! the `Code` queries and constructors that build no syntax. Everything that builds syntax by
//! quotation (`ToTerm`, most of `ToCodeBlock`, the join-point and exit-point rewriting) stays
//! compiled, as do the derived instances and the `assert!`-guarded getters.

use crate::dm::{self, R, name_of, text};
use crate::do_::basic::{arg, kind, num_args, term_throw_error, term_throw_error_at};
use crate::do_::pattern_var::is_kind;
use lean_containers::TreeMapExt;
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
        lean_calls::init::prelude::get_args(&items)
            .iter()
            .map(|a| arg(a, 0))
            .collect(),
    )
}

/// `getDoSeq doStx` (private).
pub fn get_do_seq(do_stx: &Syntax) -> Syntax {
    arg(do_stx, 1)
}

/// `elabNestedAction`: a nested action outside of a `do` block is an error.
pub fn elab_nested_action(m: &mut TermM<'_>, stx: &Syntax, _ty: &LOption<Expr>) -> R<Expr> {
    term_throw_error_at(
        m,
        stx,
        text("invalid use of `(<- ...)`, must be nested inside a 'do' expression"),
    )
}

/// `nestedActionDelimiter k` (private).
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
pub fn let_decl_has_binders(let_decl: &Syntax) -> bool {
    let_decl_arg_has_binders(arg(let_decl, 0))
}

/// `nestedActionForbiddenBinder stx` (private).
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
pub fn mk_unknown_monad_result(m: &mut MetaM<'_>) -> R<ExtractMonadResult> {
    use lean_calls::lean::expr::mk_sort;
    use lean_calls::lean::level::mk_level_succ;
    let u = lean_calls::lean::meta::basic::mk_fresh_level_m_var(m)?;
    let v = lean_calls::lean::meta::basic::mk_fresh_level_m_var(m)?;
    let arrow = lean_calls::lean::core_m::mk_arrow(
        m.inner_mut(),
        mk_sort(mk_level_succ(u.clone())),
        mk_sort(mk_level_succ(v)),
    )?;
    let mm = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
        m,
        LOption::some(arrow),
        0,
        Name::anonymous(),
    )?;
    let return_type = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
        m,
        LOption::some(mk_sort(mk_level_succ(u))),
        0,
        Name::anonymous(),
    )?;
    let expected_type = lean_calls::lean::expr::mk_app(mm.clone(), return_type.clone());
    Ok(ExtractMonadResult::mk(mm, return_type, expected_type))
}

/// `extractBind expectedType?` (private): the monad of a `do` block's expected type.
pub fn extract_bind(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> R<ExtractMonadResult> {
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return mk_unknown_monad_result(m.inner_mut());
    };
    let et = expected_type.clone();
    let extract_step =
        Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, move |m, args| {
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
                lean_calls::lean::message::indent_expr(expected_type),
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
        let bind_inst_type = lean_calls::lean::meta::app_builder::mk_app_m(
            m,
            name_of(&["Bind"]),
            LArray::new().push(mm.clone()),
        )?;
        lean_calls::lean::meta::synth_instance::meta_synth_instance(
            m,
            bind_inst_type,
            LOption::none(),
        )?;
        Ok(())
    })();
    match r {
        Ok(()) => Ok(Some(ExtractMonadResult::mk(
            mm,
            return_type,
            expected_type.clone(),
        ))),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                Ok(None)
            }
        }
    }
}

/// `extractBind.extract? extractStep? type`.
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
        let type_new = lean_calls::lean::meta::whnf::whnf_core(m, ty.clone())?;
        if !lean_calls::lean::expr::eqv(&type_new, &ty) {
            ty = type_new;
            continue;
        }
        if lean_calls::lean::expr::is_m_var(&lean_calls::lean::expr::get_app_fn(&type_new)) {
            return Ok(LOption::some(mk_unknown_monad_result(m)?));
        }
        match lean_calls::lean::meta::whnf::unfold_definition_q(m, type_new, false)?.get() {
            Some(t) => ty = t.clone(),
            None => return Ok(LOption::none()),
        }
    }
}

/// `AltExpr.vars alt`: the variables an `match_expr` alternative binds.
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
pub fn var_set_to_array(s: VarSet) -> LArray<Syntax> {
    s.foldl(LArray::new(), |xs, _, x| xs.push(x.clone()))
}

/// `varsToMessageData vars` (private).
pub fn vars_to_message_data(vars: LArray<Syntax>) -> MessageData {
    let msgs: Vec<MessageData> = vars
        .iter()
        .map(|n| {
            lean_calls::lean::message::of_name(lean_calls::init::prelude::simp_macro_scopes(
                crate::do_::basic::get_id(n),
            ))
        })
        .collect();
    lean_calls::lean::message::join_sep(List::from_vec(msgs), text(" "))
}

/// `hasExitPointPred c p`: some exit point of `c` satisfies `p`.
pub fn has_exit_point_pred(c: Code, p: lean_obj::Obj) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        lean_types::Boxed::<bool>::from_obj(Closure::cast_ref(&p).apply1(c.clone().into_obj()))
            .get()
    })
}

/// `hasExitPointPred.loop p c`.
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
pub fn has_exit_point(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|_| true)
}

/// `hasReturn c`.
pub fn has_return(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| matches!(c.view(), CodeView::Return { .. }))
}

/// `hasTerminalAction c`.
pub fn has_terminal_action(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| matches!(c.view(), CodeView::Action { .. }))
}

/// `hasBreakContinue c`.
pub fn has_break_continue(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        matches!(c.view(), CodeView::Break { .. } | CodeView::Continue { .. })
    })
}

/// `hasBreakContinueReturn c`.
pub fn has_break_continue_return(c: Code) -> bool {
    has_exit_point_pred_r(&c, &|c| {
        matches!(
            c.view(),
            CodeView::Break { .. } | CodeView::Continue { .. } | CodeView::Return { .. }
        )
    })
}

/// `attachJP jpDecl k`.
pub fn attach_jp(jp_decl: &JPDecl, k: Code) -> Code {
    Code::joinpoint(
        jp_decl.name().clone(),
        jp_decl.params().clone(),
        jp_decl.body().clone(),
        k,
    )
}

/// `attachJPs jpDecls k`: `jpDecls.foldr attachJP k`.
pub fn attach_j_ps(jp_decls: &LArray<JPDecl>, k: Code) -> Code {
    let decls: Vec<JPDecl> = jp_decls.iter().cloned().collect();
    decls.iter().rev().fold(k, |k, d| attach_jp(d, k))
}

fn name_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    lean_containers::name::cmp(a, b)
}

/// `insertVars rs xs`.
pub fn insert_vars(rs: VarSet, xs: &LArray<Syntax>) -> VarSet {
    xs.iter().fold(rs, |rs, x| {
        rs.insert(name_cmp, crate::do_::basic::get_id(x), x.clone())
    })
}

/// `eraseVars rs xs`.
pub fn erase_vars(rs: VarSet, xs: &LArray<Syntax>) -> VarSet {
    xs.iter().fold(rs, |rs, x| {
        rs.erase(name_cmp, &crate::do_::basic::get_id(x))
    })
}

/// `eraseOptVar rs x?`: despite its name, `x?` inserted.
pub fn erase_opt_var(rs: VarSet, x_q: LOption<Syntax>) -> VarSet {
    match x_q.get() {
        None => rs,
        Some(x) => rs.insert(name_cmp, crate::do_::basic::get_id(x), x.clone()),
    }
}

/// `union s₁ s₂` (private).
pub fn union(s1: VarSet, s2: VarSet) -> VarSet {
    s1.foldl(s2, |acc, k, v| acc.insert(name_cmp, k.clone(), v.clone()))
}

/// `mkVarDeclCore xs stx c`: `let xs := …` before `c`, which no longer updates `xs`.
pub fn mk_var_decl_core(xs: LArray<Syntax>, stx: Syntax, c: CodeBlock) -> CodeBlock {
    let uvars = erase_vars(c.uvars().clone(), &xs);
    CodeBlock::mk(Code::decl(xs, stx, c.code().clone()), uvars)
}

/// `mkSeq action c`.
pub fn mk_seq(action: Syntax, c: &CodeBlock) -> CodeBlock {
    c.clone().with_code(Code::seq(action, c.code().clone()))
}

/// `mkTerminalAction action`.
pub fn mk_terminal_action(action: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::action(action), VarSet::empty())
}

/// `mkReturn ref val`.
pub fn mk_return(r: Syntax, val: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#return(r, val), VarSet::empty())
}

/// `mkBreak ref`.
pub fn mk_break(r: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#break(r), VarSet::empty())
}

/// `mkContinue ref`.
pub fn mk_continue(r: Syntax) -> CodeBlock {
    CodeBlock::mk(Code::r#continue(r), VarSet::empty())
}

/// `getDoIdDeclVar doIdDecl`: `ident >> optType >> leftArrow >> termParser`.
pub fn get_do_id_decl_var(do_id_decl: &Syntax) -> Syntax {
    arg(do_id_decl, 0)
}

/// `mkDoSeq doElems`: a `doSeqIndent` of the elements.
pub fn mk_do_seq(do_elems: LArray<Syntax>) -> Syntax {
    use lean_calls::init::prelude::mk_null_node;
    let items: Vec<Syntax> = do_elems
        .iter()
        .map(|e| {
            mk_null_node(
                LArray::new()
                    .push(e.clone())
                    .push(mk_null_node(LArray::new())),
            )
        })
        .collect();
    Syntax::from_obj(
        lean_calls::init::prelude::mk_node(
            name_of(&["Lean", "Parser", "Term", "doSeqIndent"]),
            LArray::new().push(mk_null_node(larray(items))),
        )
        .into_obj(),
    )
}

/// `mkDoIfView doIf` (private): assumes `expandDoIf?` is not applicable.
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
pub fn is_do_expr_q(do_elem: Syntax) -> LOption<Syntax> {
    if name_is(&kind(&do_elem), &K_DO_EXPR) {
        LOption::some(arg(&do_elem, 0))
    } else {
        LOption::none()
    }
}

/// `isMutableLet doElem`.
pub fn is_mutable_let(do_elem: Syntax) -> bool {
    let k = kind(&do_elem);
    (name_is(&k, &K_DO_LET_ARROW) || name_is(&k, &K_DO_LET) || name_is(&k, &K_DO_LET_ELSE))
        && !lean_calls::init::meta::defs::is_none(&arg(&do_elem, 1))
}

/// `ToCodeBlock.getTryCatchUpdatedVars tryCode catches finallyCode?`.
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
pub fn to_term_kind_is_regular(k: lean_types::lean::elab::r#do::legacy::Kind) -> bool {
    matches!(k, lean_types::lean::elab::r#do::legacy::Kind::Regular)
}

/// `ToTerm.mkJmp ref j args`: `j args`, the jump to a join point.
pub fn to_term_mk_jmp(r: &Syntax, j: Name, args: LArray<Syntax>) -> Syntax {
    let f = lean_calls::init::meta::defs::mk_ident_from(r, j, false);
    Syntax::from_obj(lean_calls::init::meta::defs::mk_app(f, args.into_obj()).into_obj())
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
fn tcb_run(m: &mut ToCodeBlockM<'_>, x: &lean_obj::Obj) -> R<lean_obj::Obj> {
    Closure::cast_ref(x)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `throwError msg` in `ToCodeBlock.M`.
fn tcb_throw_error<T>(m: &mut ToCodeBlockM<'_>, msg: MessageData) -> R<T> {
    lean_calls::lean::elab::r#do::legacy::throw_error_tcb(m, msg)?;
    unreachable!("throwError returns no value")
}

/// `withRef ref x` in `ToCodeBlock.M`.
fn tcb_with_ref<T>(
    m: &mut ToCodeBlockM<'_>,
    r: &Syntax,
    x: impl FnOnce(&mut ToCodeBlockM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::ContextApi;
    let core = m.inner().inner().inner().ctx();
    let r = lean_calls::init::prelude::replace_ref(r, core.r#ref());
    let ctx = slean_core::rt::core_m::copy_of(core).with_ref(r);
    let mut t = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|c| c.rebind(&ctx))));
    x(&mut t)
}

/// `liftMacroM x` (a `MacroM α` closure) in `ToCodeBlock.M`.
fn tcb_lift_macro(
    m: &mut ToCodeBlockM<'_>,
    x: impl Fn(&lean_types::init::prelude::Context, lean_types::init::prelude::State) -> lean_obj::Obj
    + 'static,
) -> R<lean_obj::Obj> {
    let c = Closure::from_fn(2, move |args| {
        x(
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
    });
    lean_calls::lean::elab::r#do::legacy::lift_macro_m_tcb(m, c.into_obj())
}

/// `ToCodeBlock.withNewMutableVars newVars mutable x`.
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
    tcb_with_ctx(m, ctx, |m| tcb_run(m, &x))
}

/// `ToCodeBlock.checkReassignable xs`: every `x` is a `let mut` variable.
pub fn check_reassignable(m: &mut ToCodeBlockM<'_>, xs: &LArray<Syntax>) -> R<()> {
    let mutable_vars = tcb_ctx(m).mutable_vars().clone();
    for x in xs.iter() {
        let n = crate::do_::basic::get_id(x);
        if !mutable_vars.contains(name_cmp, &n) {
            let s = lean_calls::init::prelude::simp_macro_scopes(n);
            let of = || lean_calls::lean::message::of_name(s.clone());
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
pub fn check_not_shadowing_mutable(m: &mut ToCodeBlockM<'_>, xs: &LArray<Syntax>) -> R<()> {
    let mutable_vars = tcb_ctx(m).mutable_vars().clone();
    for x in xs.iter() {
        let n = crate::do_::basic::get_id(x);
        if mutable_vars.contains(name_cmp, &n) {
            let msg = dm::msg(vec![
                text("mutable variable `"),
                lean_calls::lean::message::of_name(lean_calls::init::prelude::simp_macro_scopes(n)),
                text("` cannot be shadowed"),
            ]);
            return tcb_with_ref(m, x, |m| tcb_throw_error(m, msg));
        }
    }
    Ok(())
}

/// `ToCodeBlock.withFor x`.
pub fn with_for(m: &mut ToCodeBlockM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
    let ctx = tcb_ctx(m).clone().with_inside_for(true);
    tcb_with_ctx(m, ctx, |m| tcb_run(m, &x))
}

/// `ToCodeBlock.ensureInsideFor`.
pub fn ensure_inside_for(m: &mut ToCodeBlockM<'_>) -> R<()> {
    if !tcb_ctx(m).inside_for() {
        return tcb_throw_error(m, text("invalid `do` element, it must be inside `for`"));
    }
    Ok(())
}

/// `ToCodeBlock.ensureEOS doElems`.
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
            lean_calls::lean::message::of_name(k),
            text("` in an assignment"),
        ]);
        return tcb_with_ref(m, &do_elem, |m| tcb_throw_error(m, msg));
    }
    Ok(())
}

/// `ToCodeBlock.concatWith c doElems`: `c`, then the rest of the block.
pub fn concat_with(m: &mut ToCodeBlockM<'_>, c: CodeBlock, do_elems: List<Syntax>) -> R<CodeBlock> {
    let Some(next_do_elem) = do_elems.iter().next().cloned() else {
        return Ok(c);
    };
    let k = lean_calls::lean::elab::r#do::legacy::do_seq_to_code(m, do_elems)?;
    let r = next_do_elem;
    lean_calls::lean::elab::r#do::legacy::concat(m.inner_mut(), c, &r, LOption::none(), k)
}

/// `ToCodeBlock.doIfToCode doIf doElems`.
pub fn do_if_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_if: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let view = mk_do_if_view(do_if);
    let then_branch = lean_calls::lean::elab::r#do::legacy::do_seq_to_code(
        m,
        get_do_seq_elems(view.then_branch().clone()),
    )?;
    let else_branch = lean_calls::lean::elab::r#do::legacy::do_seq_to_code(
        m,
        get_do_seq_elems(view.else_branch().clone()),
    )?;
    let ite = lean_calls::lean::elab::r#do::legacy::r_do_mk_ite(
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
pub fn do_unless_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_unless: &Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let du = do_unless.clone();
    tcb_with_ref(m, do_unless, |m| {
        let cond = arg(&du, 1);
        let do_seq = arg(&du, 3);
        let body =
            lean_calls::lean::elab::r#do::legacy::do_seq_to_code(m, get_do_seq_elems(do_seq))?;
        let unless_code = CodeBlock::from_obj(tcb_lift_macro(m, move |ctx, st| {
            lean_calls::lean::elab::r#do::legacy::mk_unless(cond.clone(), &body, ctx, st).into_obj()
        })?);
        concat_with(m, unless_code, do_elems)
    })
}

/// `ToCodeBlock.doMatchToCode doMatch doElems`.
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
    let match_alts: Vec<Syntax> = lean_calls::init::prelude::get_args(&arg(&arg(&do_match, 6), 0))
        .iter()
        .flat_map(|a| {
            let alt = lean_types::init::prelude::TSyntax::from_obj(a.clone().into_obj());
            lean_calls::lean::elab::binders_util::expand_match_alt(alt)
                .iter()
                .map(|t| Syntax::cast_ref(t.as_obj()).clone())
                .collect::<Vec<_>>()
        })
        .collect();
    let mut alts = Vec::with_capacity(match_alts.len());
    for match_alt in match_alts {
        let patterns = arg(&arg(&match_alt, 1), 0);
        let pats = lean_calls::init::meta::defs::get_sep_args(&patterns);
        let vars =
            lean_calls::lean::elab::r#do::legacy::get_patterns_vars_ex(m.inner_mut(), &pats)?;
        tcb_with_ref(m, &patterns, |m| check_not_shadowing_mutable(m, &vars))?;
        let rhs = arg(&match_alt, 3);
        let rhs = lean_calls::lean::elab::r#do::legacy::do_seq_to_code(m, get_do_seq_elems(rhs))?;
        alts.push(lean_types::lean::elab::r#do::legacy::Alt::<CodeBlock>::mk(
            match_alt, vars, patterns, rhs,
        ));
    }
    let match_code = lean_calls::lean::elab::r#do::legacy::mk_match(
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
pub fn to_code_block_run(
    m: &mut TermM<'_>,
    do_stx: Syntax,
    mm: Syntax,
    return_type: Syntax,
) -> R<CodeBlock> {
    let ctx = ToCodeBlockContext::mk(do_stx.clone(), mm, return_type, VarSet::empty(), false);
    let mut t = lean_obj::monad::ReaderLayer::new(&ctx, lean_obj::monad::MonadHandle::reborrow(m));
    lean_calls::lean::elab::r#do::legacy::do_seq_to_code(
        &mut t,
        get_do_seq_elems(get_do_seq(&do_stx)),
    )
}

static ELAB_DO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "do"]));

/// `elabDo`: the legacy `do` elaborator.
pub fn elab_do(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    lean_calls::lean::elab::term::term_elab_m::try_postpone_if_none_or_m_var(
        m,
        expected_type_q.clone(),
    )?;
    let bind_info = extract_bind(m, expected_type_q)?;
    let mm = Syntax::from_obj(
        lean_calls::lean::elab::term::term_elab_m::expr_to_syntax(m, bind_info.m().clone())?
            .into_obj(),
    );
    let return_type = Syntax::from_obj(
        lean_calls::lean::elab::term::term_elab_m::expr_to_syntax(
            m,
            bind_info.return_type().clone(),
        )?
        .into_obj(),
    );
    let code_block = to_code_block_run(m, stx.clone(), mm.clone(), return_type.clone())?;
    let code = code_block.code().clone();
    let x = Closure::from_fn(2, move |args| {
        lean_calls::lean::elab::r#do::legacy::to_term_run(
            code.clone(),
            mm.clone(),
            return_type.clone(),
            LArray::new(),
            0,
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let stx_new = Syntax::from_obj(lean_calls::lean::elab::r#do::legacy::lift_macro_m_legacy(
        m,
        x.into_obj(),
    )?);
    if slean_core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_DO.get()) {
        slean_core::rt::trace::add_trace(m, ELAB_DO.get(), dm::of_syntax(&stx_new))?;
    }
    let (sn, et) = (stx_new.clone(), bind_info.expected_type().clone());
    let body = dm::term_closure(0, move |m, _| {
        Ok(
            lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
                m,
                sn.clone(),
                LOption::some(et.clone()),
                true,
                true,
                LOption::none(),
            )?
            .into_obj(),
        )
    });
    Ok(Expr::from_obj(
        lean_calls::lean::elab::r#do::legacy::with_macro_expansion_legacy(
            m,
            stx,
            stx_new,
            body.into_obj(),
        )?,
    ))
}

// ---- `Code` rewriting that builds no syntax, and the variable getters. ----

/// `extendUpdatedVarsAux c ws`.
pub fn extend_updated_vars_aux(m: &mut TermM<'_>, c: Code, ws: &VarSet) -> R<Code> {
    extend_updated_vars_aux_update(m, ws, c)
}

fn ws_has(ws: &VarSet, x: &Syntax) -> bool {
    ws.contains(name_cmp, &crate::do_::basic::get_id(x))
}

/// `extendUpdatedVarsAux.update ws c`: `c` with its exit points pulled where a declaration
/// shadows a variable of `ws`.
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
                return lean_calls::lean::elab::r#do::legacy::pull_exit_points(m, c.clone());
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
                return lean_calls::lean::elab::r#do::legacy::pull_exit_points(m, c.clone());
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
                    return lean_calls::lean::elab::r#do::legacy::pull_exit_points(m, c.clone());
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
                return lean_calls::lean::elab::r#do::legacy::pull_exit_points(m, c.clone());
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
pub fn mk_ite(
    m: &mut TermM<'_>,
    r: Syntax,
    opt_ident: Syntax,
    cond: Syntax,
    then_branch: CodeBlock,
    else_branch: CodeBlock,
) -> R<CodeBlock> {
    let x_q = lean_calls::init::prelude::get_optional_q(&opt_ident);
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
    let s = lean_calls::lean::meta::basic::save_state(m.inner_mut())?;
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                lean_calls::lean::meta::basic::restore(m.inner_mut(), s)?;
                y(m)
            }
        }
    }
}

/// `getPatternVarsEx pattern` (legacy): term pattern variables first, then syntax-match ones.
pub fn get_pattern_vars_ex(m: &mut TermM<'_>, pattern: Syntax) -> R<LArray<Syntax>> {
    let p2 = pattern.clone();
    term_or_else(
        m,
        |m| lean_calls::lean::elab::pattern_var::get_pattern_vars(m, pattern),
        |m| lean_calls::lean::elab::quotation::util::get_pattern_vars(m, p2),
    )
}

/// `getPatternsVarsEx patterns` (legacy).
pub fn get_patterns_vars_ex(m: &mut TermM<'_>, patterns: &LArray<Syntax>) -> R<LArray<Syntax>> {
    term_or_else(
        m,
        |m| lean_calls::lean::elab::pattern_var::get_patterns_vars(m, patterns),
        |m| lean_calls::lean::elab::quotation::util::get_patterns_vars(m, patterns),
    )
}

/// `getLetPatDeclVars letPatDecl` (legacy).
pub fn get_let_pat_decl_vars(m: &mut TermM<'_>, let_pat_decl: &Syntax) -> R<LArray<Syntax>> {
    get_pattern_vars_ex(m, arg(let_pat_decl, 0))
}

/// `getLetDeclVars letDecl` (legacy).
pub fn get_let_decl_vars(m: &mut TermM<'_>, let_decl: &Syntax) -> R<LArray<Syntax>> {
    let a = arg(let_decl, 0);
    let k = kind(&a);
    if name_is(&k, &K_LET_ID_DECL) || name_is(&k, &K_LET_ID_DECL_NO_BINDERS) {
        Ok(lean_calls::lean::elab::r#do::legacy::get_let_id_decl_vars(
            a,
        ))
    } else if name_is(&k, &K_LET_PAT_DECL) {
        get_let_pat_decl_vars(m, &a)
    } else if name_is(&k, &K_LET_EQNS_DECL) {
        Ok(lean_calls::lean::elab::r#do::legacy::get_let_eqns_decl_vars(a))
    } else {
        term_throw_error(m, text("unexpected kind of let declaration"))
    }
}

/// `getDoLetVars doLet`: `"let " >> optional "mut " >> letConfig >> letDecl`.
pub fn get_do_let_vars(m: &mut TermM<'_>, do_let: &Syntax) -> R<LArray<Syntax>> {
    get_let_decl_vars(m, &arg(do_let, 3))
}

/// `getDoHaveVars doHave`: `"have" >> letConfig >> letDecl`.
pub fn get_do_have_vars(m: &mut TermM<'_>, do_have: &Syntax) -> R<LArray<Syntax>> {
    get_let_decl_vars(m, &arg(do_have, 2))
}

/// `getDoLetRecVars doLetRec`.
pub fn get_do_let_rec_vars(m: &mut TermM<'_>, do_let_rec: &Syntax) -> R<LArray<Syntax>> {
    // letRecDecls is an array of `(group (optional attributes >> letDecl))`
    let let_rec_decls = lean_calls::init::meta::defs::get_sep_args(&arg(&arg(do_let_rec, 1), 0));
    let mut all_vars: Vec<Syntax> = Vec::new();
    for p in let_rec_decls.iter() {
        let vars = get_let_decl_vars(m, &arg(p, 2))?;
        all_vars.extend(vars.iter().cloned());
    }
    Ok(larray(all_vars))
}

/// `getDoPatDeclVars doPatDecl`.
pub fn get_do_pat_decl_vars(m: &mut TermM<'_>, do_pat_decl: &Syntax) -> R<LArray<Syntax>> {
    get_pattern_vars_ex(m, arg(do_pat_decl, 0))
}

static K_DO_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIdDecl"]));
static K_DO_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doPatDecl"]));

/// `getDoLetArrowVars doLetArrow`: `"let " >> optional "mut " >> letConfig >> (doIdDecl <|> doPatDecl)`.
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
pub fn get_do_reassign_vars(m: &mut TermM<'_>, do_reassign: &Syntax) -> R<LArray<Syntax>> {
    let a = arg(do_reassign, 0);
    let k = kind(&a);
    if name_is(&k, &K_LET_ID_DECL) || name_is(&k, &K_LET_ID_DECL_NO_BINDERS) {
        Ok(lean_calls::lean::elab::r#do::legacy::get_let_id_decl_vars(
            a,
        ))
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
    if curr == max {
        return Err(slean_core::rt::core_m::max_rec_depth_error(
            c.r#ref().clone(),
        ));
    }
    let ctx = slean_core::rt::core_m::copy_of(c)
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
    let ctx = slean_core::rt::core_m::copy_of(c).with_to_cold(cold);
    let mut t = m.map_inner(|t| t.map_inner(|meta| meta.map_inner(|core| core.rebind(&ctx))));
    x(&mut t)
}

/// `ToCodeBlock.mkForInBody _ forInBody`: the `forIn` body term and the variables it updates.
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
        lean_calls::lean::elab::r#do::legacy::to_term_run(
            code.clone(),
            mm.clone(),
            rt.clone(),
            uv.clone(),
            kind as u8,
            c,
            st,
        )
        .into_obj()
    })?);
    Ok(ToForInTermResult::mk(uvars, term))
}

/// `ToCodeBlock.doReturnToCode doReturn doElems`: `return e?` (the last element).
pub fn do_return_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_return: &Syntax,
    do_elems: &List<Syntax>,
) -> R<CodeBlock> {
    let dr = do_return.clone();
    tcb_with_ref(m, do_return, |m| {
        ensure_eos(m, do_elems)?;
        let arg_opt = arg(&dr, 1);
        let a = if lean_calls::init::meta::defs::is_none(&arg_opt) {
            Syntax::from_obj(tcb_lift_macro(m, |c, st| {
                lean_calls::lean::elab::r#do::legacy::mk_unit(c, st).into_obj()
            })?)
        } else {
            arg(&arg_opt, 0)
        };
        Ok(mk_return(tcb_get_ref(m), a))
    })
}

/// `ToCodeBlock.doMatchExprToCode doMatchExpr doElems`.
pub fn do_match_expr_to_code(
    m: &mut ToCodeBlockM<'_>,
    do_match_expr: Syntax,
    do_elems: List<Syntax>,
) -> R<CodeBlock> {
    let r = do_match_expr.clone();
    let meta = lean_calls::init::meta::defs::is_none(&arg(&do_match_expr, 1));
    let discr = arg(&do_match_expr, 2);
    // Array of `doMatchExprAlt`
    let alts: Vec<Syntax> = lean_calls::init::prelude::get_args(&arg(&arg(&do_match_expr, 4), 0))
        .iter()
        .cloned()
        .collect();
    let mut new_alts = Vec::with_capacity(alts.len());
    for alt in alts {
        let pat = arg(&alt, 1);
        let var_q = if lean_calls::init::meta::defs::is_none(&arg(&pat, 0)) {
            None
        } else {
            Some(arg(&arg(&pat, 0), 0))
        };
        let fun_name = arg(&pat, 1);
        let pvars = lean_calls::init::prelude::get_args(&arg(&pat, 2));
        let rhs = arg(&alt, 3);
        let rhs = lean_calls::lean::elab::r#do::legacy::do_seq_to_code(m, get_do_seq_elems(rhs))?;
        new_alts.push(AltExpr::<CodeBlock>::mk(
            r.clone(),
            LOption::from_option(var_q),
            fun_name,
            pvars,
            rhs,
        ));
    }
    let else_seq = arg(&arg(&arg(&do_match_expr, 4), 1), 3);
    let else_branch =
        lean_calls::lean::elab::r#do::legacy::do_seq_to_code(m, get_do_seq_elems(else_seq))?;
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
pub fn do_seq_to_code(m: &mut ToCodeBlockM<'_>, do_elems: List<Syntax>) -> R<CodeBlock> {
    let elems: Vec<Syntax> = do_elems.iter().cloned().collect();
    let Some((do_elem, rest)) = elems.split_first() else {
        return Ok(CodeBlock::from_obj(tcb_lift_macro(m, |c, st| {
            lean_calls::lean::elab::r#do::legacy::mk_pure_unit_action(c, st).into_obj()
        })?));
    };
    let head_kind = kind(do_elem);
    if name_is(&head_kind, &K_DO_REPEAT) || name_is(&head_kind, &K_DO_SKIP) {
        return crate::orig::do_seq_to_code(m, do_elems);
    }
    let do_elem = do_elem.clone();
    let do_elems_rest = List::from_vec(rest.to_vec());
    let de = do_elem.clone();
    tcb_with_inc_rec_depth(m, move |m| {
        tcb_with_ref(m, &de.clone(), move |m| {
            use slean_core::rt::core_m::CoreOps;
            m.inner_mut()
                .inner_mut()
                .inner_mut()
                .check_system("`do`-expander")?;
            let d1 = do_elem.clone();
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                lean_calls::init::prelude::expand_macro_q(d1.clone(), c, st).into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::cons(d.clone(), do_elems_rest));
            }
            let d2 = do_elem.clone();
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                lean_calls::lean::elab::r#do::legacy::expand_do_if_q(d2.clone(), c, st).into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::cons(d.clone(), do_elems_rest));
            }
            let (d3, rest3) = (do_elem.clone(), do_elems_rest.clone());
            let r = LOption::<Syntax>::from_obj(tcb_lift_macro(m, move |c, st| {
                lean_calls::lean::elab::r#do::legacy::expand_do_let_expr_q(
                    d3.clone(),
                    rest3.clone(),
                    c,
                    st,
                )
                .into_obj()
            })?);
            if let Some(d) = r.get() {
                return do_seq_to_code(m, List::from_vec(vec![d.clone()]));
            }
            let p = lean_calls::lean::elab::r#do::legacy::expand_nested_action(m, do_elem.clone())?;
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
    use lean_calls::lean::elab::r#do::legacy as lc;
    let r = do_elem.clone();
    let k = kind(&do_elem);
    if name_is(&k, &K_DO_LET) {
        let vars = get_do_let_vars(m.inner_mut(), &do_elem)?;
        check_not_shadowing_mutable(m, &vars)?;
        let mutable = is_mutable_let(do_elem.clone());
        let rest = do_elems.clone();
        let x = Closure::from_monadic_fn::<lean_types::monad::ToCodeBlockFamily>(0, move |m, _| {
            do_seq_to_code(m, rest.clone())
                .map(|c| c.into_obj())
                .map_err(|e| e.into_obj())
        });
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
        lc::do_let_arrow_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_LET_ELSE) {
        lc::do_let_else_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_REASSIGN_ARROW) {
        lc::do_reassign_arrow_to_code(m, &do_elem, do_elems)
    } else if name_is(&k, &K_DO_IF) {
        do_if_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_UNLESS) {
        do_unless_to_code(m, &do_elem, do_elems)
    } else if name_is(&k, &K_DO_FOR) {
        tcb_with_fresh_macro_scope(m, |m| lc::do_for_to_code(m, do_elem, do_elems))
    } else if name_is(&k, &K_DO_MATCH) {
        do_match_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_MATCH_EXPR) {
        do_match_expr_to_code(m, do_elem, do_elems)
    } else if name_is(&k, &K_DO_TRY) {
        lc::do_try_to_code(m, do_elem, do_elems)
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
    } else {
        let msg = dm::msg(vec![
            text("unexpected do-element of kind "),
            lean_calls::lean::message::of_name(k),
            text(":\n"),
            dm::of_syntax(&do_elem),
        ]);
        tcb_throw_error(m, msg)
    }
}
