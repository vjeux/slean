//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Misc.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `skip`, expression, nested, `unless`, `dbg_trace`, `assert!`
//! and `debug_assert!` elements (the quotations build their syntax through [`crate::elab_decl::quote`]).

use crate::elab_decl::dm::{self, DoElabM, R, name_of};
use crate::elab_decl::do_::basic::{
    arg, do_elem_cont_continue_with_unit, do_elem_cont_ensure_unit_at,
    do_elem_cont_mk_bind_unless_pure, elab_do_seq, mk_monad_app, throw_unsupported_syntax,
};
use crate::elab_decl::do_::pattern_var::is_kind;
use crate::elab_decl::quote::{Q, tk_atom};
use lean_obj::{LeanLazy, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::elab::r#do::basic::ContextApi;
use lean_types::lean::elab::r#do::basic::{DoElemCont, DoElemContApi};
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

static K_DO_SKIP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "InternalSyntax", "doSkip"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));

/// `elabDoSkip`: `skip`, `pure PUnit.unit` with the continuation's result type checked.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.InternalSyntax.doSkip",
    decl = "Lean.Elab.Do.elabDoSkip",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:21"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoSkip", boxed)]
pub fn elab_do_skip(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doSkip| skip%$tk)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_SKIP) {
        return throw_unsupported_syntax();
    }
    let tk = arg(&s, 0);
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    do_elem_cont_continue_with_unit(m, dec)
}

/// `elabDoExpr`: an action, bound to the continuation's result.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doExpr",
    decl = "Lean.Elab.Do.elabDoExpr",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:26"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoExpr", boxed)]
pub fn elab_do_expr(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doExpr| $e:term)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_EXPR) {
        return throw_unsupported_syntax();
    }
    let e = arg(&s, 0);
    let r = crate::elab_decl::builtin_do::forward::try_elab_forward_app_q(
        m,
        TSyntax::from_obj(e.clone().into_obj()),
        dec.clone(),
    )?;
    if let Some(r) = r.get() {
        return Ok(r.clone());
    }
    let m_alpha = mk_monad_app(m, dec.result_type().clone())?;
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        dm::term(m),
        e,
        LOption::some(m_alpha),
        true,
        true,
        LOption::none(),
    )?;
    do_elem_cont_mk_bind_unless_pure(m, dec, e)
}

/// `elabDoNested`: a nested `do` sequence.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doNested",
    decl = "Lean.Elab.Do.elabDoNested",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:34"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoNested", boxed)]
pub fn elab_do_nested(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doNested| do $doSeq)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_NESTED) {
        return throw_unsupported_syntax();
    }
    elab_do_seq(m, TSyntax::from_obj(arg(&s, 1).into_obj()), dec, true)
}

static K_DO_UNLESS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doUnless"]));
static K_DO_IF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIf"]));
static K_DO_IF_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfProp"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_DBG_TRACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doDbgTrace"]));
static K_DBG_TRACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "dbgTrace"]));
static K_DO_ASSERT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doAssert"]));
static K_ASSERT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "assert"]));
static K_DO_DEBUG_ASSERT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doDebugAssert"]));
static K_DEBUG_ASSERT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "debugAssert"]));

/// `elabDoUnless`: `unless c do b` elaborates `if c then skip else b`.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doUnless",
    decl = "Lean.Elab.Do.elabDoUnless",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:39"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoUnless", boxed)]
pub fn elab_do_unless(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doUnless| unless%$tk $cond do $body)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_UNLESS) {
        return throw_unsupported_syntax();
    }
    let (tk, cond, body) = (arg(&s, 0), arg(&s, 1), arg(&s, 3));
    // `(doElem| if $cond then skip%$tk else $body)`
    let q = Q::of_core(dm::core_ctx(m));
    let skip = q.node(K_DO_SKIP.get(), vec![tk_atom(&tk, "skip")]);
    let item = q.node(K_DO_SEQ_ITEM.get(), vec![skip, q.null(vec![])]);
    let then_seq = q.node(K_DO_SEQ_INDENT.get(), vec![q.null(vec![item])]);
    let cond = q.node(K_DO_IF_PROP.get(), vec![q.null(vec![]), cond]);
    let ite = q.node(
        K_DO_IF.get(),
        vec![
            q.atom("if"),
            cond,
            q.atom("then"),
            then_seq,
            q.null(vec![]),
            q.null(vec![q.atom("else"), body]),
        ],
    );
    crate::elab_decl::do_::basic::elab_do_elem(m, TSyntax::from_obj(ite.into_obj()), dec, true)
}

/// The `dbg_trace`, `assert!` and `debug_assert!` elements: `kw msg; body` around the rest.
fn elab_do_term_prefix(
    m: &mut DoElabM<'_>,
    stx: TSyntax,
    dec: DoElemCont,
    elem_kind: &'static LeanLazy<Name>,
    term_kind: &'static LeanLazy<Name>,
    kw: &'static str,
    hint: &'static str,
) -> R<Expr> {
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, elem_kind) {
        return throw_unsupported_syntax();
    }
    let (tk, a) = (arg(&s, 0), arg(&s, 1));
    let rt = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, rt)?;
    let dec = do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    let dec2 = dec.clone();
    let r = crate::elab_decl::do_::basic::do_elab_to_syntax_r(
        m,
        dm::text(hint),
        move |m| do_elem_cont_continue_with_unit(m, dec2.clone()),
        move |m, body| {
            // `(kw $a; $body)`
            let q = Q::of_core(dm::core_ctx(m));
            let body = Syntax::from_obj(body.into_obj());
            let t = q.node(
                term_kind.get(),
                vec![q.atom(kw), a.clone(), q.atom(";"), body],
            );
            Ok(crate::elab::term::term_elab_m::elab_term(
                dm::term(m),
                t,
                LOption::some(m_gamma.clone()),
                true,
                true,
            )?
            .into_obj())
        },
        &Syntax::missing(),
    )?;
    Ok(Expr::from_obj(r))
}

/// `elabDoDbgTrace`: `dbg_trace msg` before the rest of the block.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doDbgTrace",
    decl = "Lean.Elab.Do.elabDoDbgTrace",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:43"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoDbgTrace", boxed)]
pub fn elab_do_dbg_trace(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doDbgTrace| dbg_trace%$tk $msg:term)`, then `(dbg_trace $msg; $body)`
    elab_do_term_prefix(
        m,
        stx,
        dec,
        &K_DO_DBG_TRACE,
        &K_DBG_TRACE,
        "dbg_trace",
        "dbg_trace body",
    )
}

/// `elabDoAssert`: `assert! cond` before the rest of the block.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doAssert",
    decl = "Lean.Elab.Do.elabDoAssert",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:50"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoAssert", boxed)]
pub fn elab_do_assert(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doAssert| assert!%$tk $cond)`, then `(assert! $cond; $body)`
    elab_do_term_prefix(
        m,
        stx,
        dec,
        &K_DO_ASSERT,
        &K_ASSERT,
        "assert!",
        "assert! body",
    )
}

/// `elabDoDebugAssert`: `debug_assert! cond` before the rest of the block.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doDebugAssert",
    decl = "Lean.Elab.Do.elabDoDebugAssert",
    lean_src = "Lean/Elab/BuiltinDo/Misc.lean:57"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoDebugAssert", boxed)]
pub fn elab_do_debug_assert(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doDebugAssert| debug_assert!%$tk $cond)`, then `(debug_assert! $cond; $body)`
    elab_do_term_prefix(
        m,
        stx,
        dec,
        &K_DO_DEBUG_ASSERT,
        &K_DEBUG_ASSERT,
        "debug_assert!",
        "debug_assert! body",
    )
}
