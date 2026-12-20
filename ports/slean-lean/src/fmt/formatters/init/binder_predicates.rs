//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/BinderPredicates.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::fmt_with_binder_pred;
use crate::fmt::formatters::prelude::*;
use lean_types::init::prelude::{TSyntax, TSyntaxApi as _};
use lean_types::lean::fmt::fmt_m::attribute::{
    QuantifierBinders, QuantifierBindersApi as _, QuantifierComponents,
    QuantifierComponentsApi as _, QuantifierHeadComponents, QuantifierHeadComponentsApi as _,
};
use lean_types::{Option as LOption, OptionApi as _};

crate::static_name! {
    K_SATISFIES_BINDER_PRED = "Lean.termSatisfies_binder_pred%__";
    K_BINDER_PRED_GT = "Lean.binderPred>_";
    K_BINDER_PRED_GE = "Lean.binderPred≥_";
    K_BINDER_PRED_LT = "Lean.binderPred<_";
    K_BINDER_PRED_LE = "Lean.binderPred≤_";
    K_BINDER_PRED_NE = "Lean.binderPred≠_";
    K_BINDER_PRED_MEM = "Lean.binderPred∈_";
    K_BINDER_PRED_NOT_MEM = "Lean.binderPred∉_";
    K_BINDER_PRED_SUBSET = "Lean.binderPred⊆_";
    K_BINDER_PRED_SSUBSET = "Lean.binderPred⊂_";
    K_BINDER_PRED_SUPERSET = "Lean.binderPred⊇_";
    K_BINDER_PRED_SSUPERSET = "Lean.binderPred⊃_";
    K_FORALL_BINDER_PRED = "Lean.term∀__,_";
    K_EXISTS_BINDER_PRED = "Lean.term∃__,_";
    K_BINDER_IDENT = "Lean.binderIdent";
}

#[lean_obj::builtin_fmt(
    "Lean.termSatisfies_binder_pred%__",
    decl = "Lean.Fmt.fmtSatisfiesBinderPred",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSatisfiesBinderPred", boxed)]
pub fn fmt_satisfies_binder_pred(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SATISFIES_BINDER_PRED.get()))?;
        let satisfies_binder_pred_tk = fmt(m, arg(&stx, 0))?;
        let pred = fmt_with_binder_pred(m, arg(&stx, 1), arg(&stx, 2))?;
        Ok(l::pseudo_application(
            &[satisfies_binder_pred_tk, pred],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

/// `fmtBinderPredPrefix`
pub fn fmt_binder_pred_prefix(m: &mut FmtM<'_>, op_tk: Syntax, rhs: Syntax) -> R<TaggedDoc> {
    let op_tk = fmt(m, op_tk)?;
    let rhs = fmt(m, rhs)?;
    Ok(l::prefix_operator(
        op_tk,
        rhs,
        l::PrefixOperatorFormat::WithSpacing,
    ))
}

/// `<op>%$opTk $rhs:term`, the binder predicate of kind `k`.
fn binder_pred(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    fmt_binder_pred_prefix(m, arg(stx, 0), arg(stx, 1))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred>_",
    decl = "Lean.Fmt.fmtBinderPredGt",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:31"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredGt", boxed)]
pub fn fmt_binder_pred_gt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_GT.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred≥_",
    decl = "Lean.Fmt.fmtBinderPredGe",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredGe", boxed)]
pub fn fmt_binder_pred_ge(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_GE.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred<_",
    decl = "Lean.Fmt.fmtBinderPredLt",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredLt", boxed)]
pub fn fmt_binder_pred_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_LT.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred≤_",
    decl = "Lean.Fmt.fmtBinderPredLe",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredLe", boxed)]
pub fn fmt_binder_pred_le(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_LE.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred≠_",
    decl = "Lean.Fmt.fmtBinderPredNe",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:51"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredNe", boxed)]
pub fn fmt_binder_pred_ne(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_NE.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred∈_",
    decl = "Lean.Fmt.fmtBinderPredMem",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:56"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredMem", boxed)]
pub fn fmt_binder_pred_mem(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| binder_pred(m, &stx, K_BINDER_PRED_MEM.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred∉_",
    decl = "Lean.Fmt.fmtBinderPredNotMem",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:61"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredNotMem", boxed)]
pub fn fmt_binder_pred_not_mem(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        binder_pred(m, &stx, K_BINDER_PRED_NOT_MEM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred⊆_",
    decl = "Lean.Fmt.fmtBinderPredSubset",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredSubset", boxed)]
pub fn fmt_binder_pred_subset(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        binder_pred(m, &stx, K_BINDER_PRED_SUBSET.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred⊂_",
    decl = "Lean.Fmt.fmtBinderPredSSubset",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:71"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredSSubset", boxed)]
pub fn fmt_binder_pred_s_subset(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        binder_pred(m, &stx, K_BINDER_PRED_SSUBSET.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred⊇_",
    decl = "Lean.Fmt.fmtBinderPredSuperset",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:76"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredSuperset", boxed)]
pub fn fmt_binder_pred_superset(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        binder_pred(m, &stx, K_BINDER_PRED_SUPERSET.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.binderPred⊃_",
    decl = "Lean.Fmt.fmtBinderPredSSuperset",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:81"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBinderPredSSuperset", boxed)]
pub fn fmt_binder_pred_s_superset(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        binder_pred(m, &stx, K_BINDER_PRED_SSUPERSET.get())
    })
}

/// `<quantifier>%$tk $x:binderIdent $pred:binderPred ,%$commaTk $body:term`, the quantifier of kind
/// `k`: its components, with the binder predicate as its binders.
fn binder_pred_quantifier(stx: &Syntax, k: &Name) -> LOption<QuantifierComponents> {
    let x = arg(stx, 1);
    if !is_of_kind(stx, k) || !is_of_kind(&x, K_BINDER_IDENT.get()) {
        return LOption::none();
    }
    let binders = QuantifierBinders::pred(x, TSyntax::mk(arg(stx, 2)));
    let head = QuantifierHeadComponents::mk(
        arg(stx, 0),
        binders,
        LOption::none(),
        LOption::none(),
        arg(stx, 3),
    );
    LOption::some(QuantifierComponents::mk(head, arg(stx, 4)))
}

#[lean_obj::builtin_quantifier_fmt(
    "Lean.term∀__,_",
    decl = "Lean.Fmt.fmtForallBinderPred",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:86"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtForallBinderPred", boxed)]
pub fn fmt_forall_binder_pred(stx: Syntax) -> LOption<QuantifierComponents> {
    binder_pred_quantifier(&stx, K_FORALL_BINDER_PRED.get())
}

#[lean_obj::builtin_quantifier_fmt(
    "Lean.term∃__,_",
    decl = "Lean.Fmt.fmtExistsBinderPred",
    lean_src = "Lean/Fmt/Formatters/Init/BinderPredicates.lean:99"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExistsBinderPred", boxed)]
pub fn fmt_exists_binder_pred(stx: Syntax) -> LOption<QuantifierComponents> {
    binder_pred_quantifier(&stx, K_EXISTS_BINDER_PRED.get())
}
