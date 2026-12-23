//! Port of Lean v4.35.0's `src/Lean/Elab/BuiltinDo/Repeat.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): `repeat`, `while` and `repeat … until` elements (the
//! quotations build their syntax through [`crate::elab_decl::quote`]).

use crate::elab_decl::dm::{self, DoElabM, R, name_of};
use crate::elab_decl::do_::basic::{arg, mk_p_unit, throw_unsupported_syntax};
use crate::elab_decl::do_::infer_control_info::infer_control_info_seq;
use crate::elab_decl::do_::pattern_var::is_kind;
use crate::elab_decl::quote::{Q, pre_decl, pre_ns, tk_atom};
use lean_obj::{LeanLazy, Nat, Value};
use lean_types::init::prelude::{
    Context as MacroContext, Exception as MacroException, ExceptionApi, Name, ResultApi,
    State as MacroState, Syntax, TSyntax,
};
use lean_types::lean::elab::r#do::basic::{DoElemCont, DoElemContApi};
use lean_types::lean::elab::r#do::infer_control_info::ControlInfoApi;
use lean_types::lean::expr::Expr;

type MacroResult = lean_types::init::prelude::Result<MacroException, MacroState, Syntax>;

static K_DO_REPEAT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doRepeat"]));
static K_DO_WHILE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doWhile"]));
static K_DO_REPEAT_UNTIL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doRepeatUntil"]));
static K_DO_LOOP_INVARIANT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLoopInvariant"]));
static K_DO_LOOP_DECREASING: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLoopDecreasing"]));
static K_DO_FOR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doFor"]));
static K_DO_FOR_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doForDecl"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_EXPR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_UNREACHABLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "unreachable"]));
static K_DO_IF: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIf"]));
static K_DO_IF_PROP: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIfProp"]));
static K_DO_BREAK: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doBreak"]));

fn matches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `$[$x:k]?`: `Ok(None)` for an empty node, `Ok(Some x)` for one `k` node, `Err(())` otherwise.
fn opt_of_kind(s: &Syntax, k: &'static LeanLazy<Name>) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Ok(None)
    } else if matches_null(s, 1) && is_kind(&arg(s, 0), k) {
        Ok(Some(arg(s, 0)))
    } else {
        Err(())
    }
}

/// `(doSeq| $elems*)` with one item per element (no `;`).
fn q_seq(q: &Q, elems: Vec<Syntax>) -> Syntax {
    let items = elems
        .into_iter()
        .map(|e| q.node(K_DO_SEQ_ITEM.get(), vec![e, q.null(vec![])]))
        .collect();
    q.node(K_DO_SEQ_INDENT.get(), vec![q.null(items)])
}

/// Builtin do-element elaborator for `repeat` (syntax kind `Lean.Parser.Term.doRepeat`).
///
/// Expands to `for _ in Loop.mk do ...`. When the body cannot `break`, the loop's own expression
/// type is fixed to `PUnit`, yet the surrounding do block may require a different result type;
/// we append an `unreachable!` so the continuation has a polymorphic value of any type. The
/// `unreachable!` is never actually executed (the loop never terminates normally), and any
/// dead-code warning that fires on the surrounding continuation is actionable — the user can
/// remove the following code without breaking the do block's type.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doRepeat",
    decl = "Lean.Elab.Do.elabDoRepeat",
    lean_src = "Lean/Elab/BuiltinDo/Repeat.lean:29",
    doc,
    doc_end = "\n"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoRepeat", boxed)]
pub fn elab_do_repeat(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // version-diff 4.34..4.35 (V4_35): v4.35 reworks the experimental loop clauses (`doLoopInvariant`
    // for `doForInvariant`, `decreasing`); other loops elaborate the same (DIFFERENCES.md).
    // `(doElem| repeat%$tk $[$inv?:doLoopInvariant]? $[$var?:doLoopDecreasing]? $seq)`
    let s = Syntax::cast_ref(stx.as_obj()).clone();
    if !is_kind(&s, &K_DO_REPEAT) {
        return throw_unsupported_syntax();
    }
    let tk = arg(&s, 0);
    let (Ok(inv_q), Ok(var_q)) = (
        opt_of_kind(&arg(&s, 1), &K_DO_LOOP_INVARIANT),
        opt_of_kind(&arg(&s, 2), &K_DO_LOOP_DECREASING),
    ) else {
        return throw_unsupported_syntax();
    };
    let seq = arg(&s, 3);
    // `(doElem| for%$tk _ in Loop.mk $[$inv?:doLoopInvariant]? $[$var?:doLoopDecreasing]? do $seq)`
    let q = Q::of_core(dm::core_ctx(m));
    let loop_mk = q.ident(
        "Loop.mk",
        name_of(&["Loop", "mk"]),
        vec![
            pre_decl(name!("Lean.Loop.mk")),
            pre_ns(name!("Lean.Loop.mk")),
        ],
    );
    let decl = q.node(
        K_DO_FOR_DECL.get(),
        vec![
            q.null(vec![]),
            q.node(K_HOLE.get(), vec![q.atom("_")]),
            q.atom("in"),
            loop_mk,
        ],
    );
    let mut expanded = q.node(
        K_DO_FOR.get(),
        vec![
            tk_atom(&tk, "for"),
            q.null(vec![decl]),
            q.null(inv_q.into_iter().collect()),
            q.null(var_q.into_iter().collect()),
            q.atom("do"),
            seq.clone(),
        ],
    );
    let info = infer_control_info_seq(dm::term(m), TSyntax::from_obj(seq.into_obj()))?;
    if !info.breaks() {
        let pu = mk_p_unit(m)?;
        let rt = dec.result_type().clone();
        if !crate::meta::basic_misc::exports::is_def_eq_guarded(dm::meta(m), rt, pu)? {
            // `(doElem| do $expanded:doElem; unreachable!)`
            let q = Q::of_core(dm::core_ctx(m));
            let unreachable = q.node(
                K_DO_EXPR.get(),
                vec![q.node(K_UNREACHABLE.get(), vec![q.atom("unreachable!")])],
            );
            let seq = q.node(
                K_DO_SEQ_INDENT.get(),
                vec![q.null(vec![
                    q.node(
                        K_DO_SEQ_ITEM.get(),
                        vec![expanded, q.null(vec![q.atom(";")])],
                    ),
                    q.node(K_DO_SEQ_ITEM.get(), vec![unreachable, q.null(vec![])]),
                ])],
            );
            expanded = q.node(K_DO_NESTED.get(), vec![q.atom("do"), seq]);
        }
    }
    let e2 = expanded.clone();
    let k = dm::do_fn(0, move |m, _| {
        let e3 = e2.clone();
        let d = dec.clone();
        Ok(dm::with_ref(m, &e2, move |m| {
            crate::elab_decl::do_::basic::elab_do_elem(m, TSyntax::from_obj(e3.into_obj()), d, true)
        })?
        .into_obj())
    });
    Ok(Expr::from_obj(
        crate::elab::term::term_elab_m::with_macro_expansion_in_do(m, s, expanded, |m| {
            crate::elab_decl::dm::run(m, k.as_obj().clone(), vec![])
        })?,
    ))
}

/// `expandDoWhile`: `while cond do seq` is `repeat if cond then seq else break`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doWhile",
    decl = "Lean.Elab.Do.expandDoWhile",
    lean_src = "Lean/Elab/BuiltinDo/Repeat.lean:41"
)]
#[lean_obj::lean_export("Lean.Elab.Do.expandDoWhile", boxed)]
pub fn expand_do_while(stx: Syntax, ctx: &MacroContext, st: MacroState) -> MacroResult {
    // version-diff 4.34..4.35 (V4_35): v4.35 reworks the experimental loop clauses (`doLoopInvariant`
    // for `doForInvariant`, `decreasing`); other loops elaborate the same (DIFFERENCES.md).
    // `(doElem| while%$tk $cond:doIfCond $[$inv?:doLoopInvariant]? $[$dec?:doLoopDecreasing]? do $seq)`
    if !is_kind(&stx, &K_DO_WHILE) {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let (tk, cond, seq) = (arg(&stx, 0), arg(&stx, 1), arg(&stx, 5));
    let (Ok(inv_q), Ok(dec_q)) = (
        opt_of_kind(&arg(&stx, 2), &K_DO_LOOP_INVARIANT),
        opt_of_kind(&arg(&stx, 3), &K_DO_LOOP_DECREASING),
    ) else {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    };
    // `(doElem| repeat%$tk $[$inv?]? $[$dec?]? if $cond:doIfCond then $seq else break)`
    let q = Q::of_macro(ctx);
    let brk = q_seq(&q, vec![q.node(K_DO_BREAK.get(), vec![q.atom("break")])]);
    let ite = q.node(
        K_DO_IF.get(),
        vec![
            q.atom("if"),
            cond,
            q.atom("then"),
            seq,
            q.null(vec![]),
            q.null(vec![q.atom("else"), brk]),
        ],
    );
    let r = q.node(
        K_DO_REPEAT.get(),
        vec![
            tk_atom(&tk, "repeat"),
            q.null(inv_q.into_iter().collect()),
            q.null(dec_q.into_iter().collect()),
            q_seq(&q, vec![ite]),
        ],
    );
    MacroResult::ok(r, st)
}

/// `expandDoRepeatUntil`: `repeat seq until cond` is `repeat (do seq); if cond then break`.
#[lean_obj::builtin_macro(
    "Lean.Parser.Term.doRepeatUntil",
    decl = "Lean.Elab.Do.expandDoRepeatUntil",
    lean_src = "Lean/Elab/BuiltinDo/Repeat.lean:47"
)]
#[lean_obj::lean_export("Lean.Elab.Do.expandDoRepeatUntil", boxed)]
pub fn expand_do_repeat_until(stx: Syntax, ctx: &MacroContext, st: MacroState) -> MacroResult {
    // version-diff 4.34..4.35 (V4_35): v4.35 reworks the experimental loop clauses (`doLoopInvariant`
    // for `doForInvariant`, `decreasing`); other loops elaborate the same (DIFFERENCES.md).
    // `(doElem| repeat%$tk $[$inv?:doLoopInvariant]? $[$dec?:doLoopDecreasing]? $seq until $cond)`
    if !is_kind(&stx, &K_DO_REPEAT_UNTIL) {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let (tk, seq, cond) = (arg(&stx, 0), arg(&stx, 3), arg(&stx, 5));
    let (Ok(inv_q), Ok(dec_q)) = (
        opt_of_kind(&arg(&stx, 1), &K_DO_LOOP_INVARIANT),
        opt_of_kind(&arg(&stx, 2), &K_DO_LOOP_DECREASING),
    ) else {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    };
    // `(doElem| repeat%$tk $[$inv?]? $[$dec?]? do $seq:doSeq
    //     if $cond then break)`
    let q = Q::of_macro(ctx);
    let nested = q.node(K_DO_NESTED.get(), vec![q.atom("do"), seq]);
    let brk = q_seq(&q, vec![q.node(K_DO_BREAK.get(), vec![q.atom("break")])]);
    let ite = q.node(
        K_DO_IF.get(),
        vec![
            q.atom("if"),
            q.node(K_DO_IF_PROP.get(), vec![q.null(vec![]), cond]),
            q.atom("then"),
            brk,
            q.null(vec![]),
            q.null(vec![]),
        ],
    );
    let r = q.node(
        K_DO_REPEAT.get(),
        vec![
            tk_atom(&tk, "repeat"),
            q.null(inv_q.into_iter().collect()),
            q.null(dec_q.into_iter().collect()),
            q_seq(&q, vec![nested, ite]),
        ],
    );
    MacroResult::ok(r, st)
}
