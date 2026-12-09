//! Port of Lean v4.36.0's `src/Lean/PrettyPrinter/Parenthesizer.lean` (Copyright Sebastian
//! Ullrich, Apache 2.0) on lean-obj's safe API, in `ParenthesizerM` (lean-types' handle): the
//! traversal primitives and the combinator parenthesizers. Parenthesizers are Lean closures
//! (`Parenthesizer := ParenthesizerM Unit`), run with [`run`]. Functions that trace (`checkKind`,
//! `maybeParenthesize`, `symbolNoAntiquot`, `parenthesize`) and the category parenthesizers stay
//! compiled for now and are called through lean-calls.

#![forbid(unsafe_code)]

use lean_calls::lean::pretty_printer::parenthesizer as orig;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::pretty_printer::parenthesizer::{ContextApi as _, StateApi as _};
use lean_types::lean::syntax::{Traverser, TraverserApi};
use lean_types::monad::ParenthesizerM;
use lean_types::prelude::*;

/// A parenthesizer's result: Lean's `()`, or the exception it throws.
pub type PResult<T> = Result<T, Exception>;

fn unit() -> PResult<Obj> {
    Ok(Obj::boxed(0))
}

/// Runs a `Parenthesizer` closure.
pub fn run(m: &mut ParenthesizerM<'_>, p: &Closure) -> PResult<Obj> {
    p.call(m, Vec::new()).map_err(Exception::from_obj)
}

fn closure(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn kind(stx: &Syntax) -> Name {
    lean_calls::init::prelude::get_kind(stx.clone())
}

fn args_len(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

// ---------------------------------------------------------------------------------------------
// The syntax traverser (`Syntax.MonadTraverser ParenthesizerM`)

fn trav(m: &ParenthesizerM<'_>) -> Traverser {
    m.with_state(|st| st.stx_trav().clone())
}

fn set_trav(m: &mut ParenthesizerM<'_>, t: Traverser) {
    m.state().update(|st| st.with_stx_trav(t));
}

/// `getCur`.
pub fn get_cur(m: &ParenthesizerM<'_>) -> Syntax {
    m.with_state(|st| st.stx_trav().cur().clone())
}

/// `goDown idx`.
pub fn go_down(m: &mut ParenthesizerM<'_>, idx: usize) {
    let t = trav(m);
    set_trav(m, lean_calls::lean::syntax::down(t, Nat::small(idx)));
}

/// `goUp`.
pub fn go_up(m: &mut ParenthesizerM<'_>) {
    let t = trav(m);
    set_trav(m, lean_calls::lean::syntax::up(t));
}

/// `goLeft`.
pub fn go_left(m: &mut ParenthesizerM<'_>) {
    let t = trav(m);
    set_trav(m, lean_calls::lean::syntax::left(t));
}

// ---------------------------------------------------------------------------------------------
// Primitives

/// `addPrecCheck prec`.
pub fn add_prec_check(m: &mut ParenthesizerM<'_>, prec: &Nat) -> PResult<Obj> {
    let p = prec.clone();
    m.state().update(|st| {
        let cont = st.cont_prec().get().cloned().unwrap_or_else(|| p.clone());
        let min = st.min_prec().get().cloned().unwrap_or_else(|| p.clone());
        st.with_cont_prec(lean_types::Option::some(nat_min(cont, p.clone())))
            .with_min_prec(lean_types::Option::some(nat_min(min, p)))
    });
    unit()
}

fn nat_min(a: Nat, b: Nat) -> Nat {
    if a <= b { a } else { b }
}

/// `visitArgs x`: runs `x` at the last child, if any, then moves left.
pub fn visit_args_with(
    m: &mut ParenthesizerM<'_>,
    x: impl FnOnce(&mut ParenthesizerM<'_>) -> PResult<Obj>,
) -> PResult<Obj> {
    let n = args_len(&get_cur(m));
    if n > 0 {
        go_down(m, n - 1);
        x(m)?;
        go_up(m);
    }
    go_left(m);
    unit()
}

/// `visitArgs x`.
pub fn visit_args(m: &mut ParenthesizerM<'_>, x: Obj) -> PResult<Obj> {
    visit_args_with(m, |m| run(m, &closure(&x)))
}

/// `visitToken`.
pub fn visit_token(m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
    m.state().update(|st| {
        st.with_cont_prec(lean_types::Option::none())
            .with_cont_cat(Name::anonymous())
            .with_visited_token(true)
    });
    go_left(m);
    unit()
}

/// Whether `e` is the backtracking exception (`Exception.internal backtrackExceptionId`).
fn is_backtrack(e: &Exception) -> bool {
    match e.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == lean_calls::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}

/// `p₁ <|> p₂` (`ParenthesizerM.orElse`): runs `p₂` from `p₁`'s initial state when `p₁` backtracks.
fn or_else(
    m: &mut ParenthesizerM<'_>,
    p1: impl FnOnce(&mut ParenthesizerM<'_>) -> PResult<Obj>,
    p2: impl FnOnce(&mut ParenthesizerM<'_>) -> PResult<Obj>,
) -> PResult<Obj> {
    let s = m.get_state();
    match p1(m) {
        Err(e) if is_backtrack(&e) => {
            m.state().set(s);
            p2(m)
        }
        r => r,
    }
}

/// `orelse.parenthesizer p1 p2`.
pub fn orelse_parenthesizer(m: &mut ParenthesizerM<'_>, p1: Obj, p2: Obj) -> PResult<Obj> {
    let stx = get_cur(m);
    if kind(&stx) == name(&["choice"]) {
        let n = args_len(&stx);
        visit_args_with(m, |m| {
            for _ in 0..n {
                orelse_parenthesizer(m, p1.clone(), p2.clone())?;
            }
            unit()
        })
    } else {
        or_else(m, |m| run(m, &closure(&p1)), |m| run(m, &closure(&p2)))
    }
}

/// The parenthesizers that are their argument (`recover`, `recover'`, `atomic`, `withFn`,
/// `withForbiddens`, `withoutInfo`).
pub fn id_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    run(m, &closure(&p))
}

/// `withAntiquot.parenthesizer antiP p`.
pub fn with_antiquot_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    anti_p: Obj,
    p: Obj,
) -> PResult<Obj> {
    let stx = get_cur(m);
    if lean_calls::lean::syntax::is_antiquot(&stx)
        || lean_calls::lean::syntax::is_antiquot_splice(&stx)
    {
        orelse_parenthesizer(m, anti_p, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `withAntiquotSuffixSplice.parenthesizer _ p suffix`.
pub fn with_antiquot_suffix_splice_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    p: Obj,
    suffix: Obj,
) -> PResult<Obj> {
    let stx = get_cur(m);
    if lean_calls::lean::syntax::is_antiquot_suffix_splice(&stx) {
        visit_args_with(m, |m| {
            run(m, &closure(&suffix))?;
            run(m, &closure(&p))
        })
    } else {
        run(m, &closure(&p))
    }
}

/// `tokenWithAntiquot.parenthesizer p`.
pub fn token_with_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    let stx = get_cur(m);
    if lean_calls::lean::syntax::is_token_antiquot(stx) {
        visit_args(m, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `parserOfStack.parenthesizer offset _prec`.
pub fn parser_of_stack_parenthesizer(m: &mut ParenthesizerM<'_>, offset: &Nat) -> PResult<Obj> {
    let t = trav(m);
    let parent = t
        .parents()
        .iter()
        .last()
        .cloned()
        .unwrap_or_else(Syntax::missing);
    let idx = t
        .idxs()
        .iter()
        .last()
        .cloned()
        .unwrap_or_else(|| Nat::small(0));
    let i = idx
        .to_small()
        .unwrap_or(0)
        .saturating_sub(offset.to_small().unwrap_or(usize::MAX));
    let stx = lean_calls::init::prelude::get_arg(&parent, &Nat::small(i));
    orig::parenthesizer_for_kind_unsafe(m, kind(&stx))
}

/// The parenthesizers that do nothing: `pure ()`.
pub fn skip_parenthesizer(_m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
    unit()
}

/// `andthen.parenthesizer p1 p2`: `p2 *> p1`.
pub fn andthen_parenthesizer(m: &mut ParenthesizerM<'_>, p1: Obj, p2: Obj) -> PResult<Obj> {
    run(m, &closure(&p2))?;
    run(m, &closure(&p1))
}

/// `node.parenthesizer k p`.
pub fn node_parenthesizer(m: &mut ParenthesizerM<'_>, k: Name, p: Obj) -> PResult<Obj> {
    orig::check_kind(m, k)?;
    visit_args(m, p)
}

/// `leadingNode.parenthesizer k prec p`.
pub fn leading_node_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    k: Name,
    prec: &Nat,
    p: Obj,
) -> PResult<Obj> {
    node_parenthesizer(m, k, p)?;
    add_prec_check(m, prec)?;
    // `Nat.min (Parser.maxPrec - 1) prec`
    let cont = nat_min(Nat::small(1023), prec.clone());
    m.state()
        .update(|st| st.with_cont_prec(lean_types::Option::some(cont)));
    unit()
}

/// `trailingNode.parenthesizer k prec lhsPrec p`.
pub fn trailing_node_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    k: Name,
    prec: &Nat,
    lhs_prec: &Nat,
    p: Obj,
) -> PResult<Obj> {
    orig::check_kind(m, k)?;
    visit_args_with(m, |m| {
        run(m, &closure(&p))?;
        add_prec_check(m, prec)?;
        let cat = m.ctx().cat().clone();
        let c = cat.clone();
        m.state().update(|st| st.with_cont_cat(c));
        orig::category_parser_parenthesizer(m, cat, lhs_prec.clone())
    })
}

/// `identNoAntiquot.parenthesizer`: `checkKind identKind; visitToken`.
pub fn ident_no_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
    orig::check_kind(m, name(&["ident"]))?;
    visit_token(m)
}

/// `manyNoAntiquot.parenthesizer p`, `many1NoAntiquot.parenthesizer p`.
pub fn many_no_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    let n = args_len(&get_cur(m));
    let p = closure(&p);
    visit_args_with(m, |m| {
        for _ in 0..n {
            run(m, &p)?;
        }
        unit()
    })
}

/// `many1Unbox.parenthesizer p`.
pub fn many1_unbox_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    if kind(&get_cur(m)) == name(&["null"]) {
        many_no_antiquot_parenthesizer(m, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `sepByNoAntiquot.parenthesizer p pSep`, `sepBy1NoAntiquot.parenthesizer`.
pub fn sep_by_no_antiquot_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    p: Obj,
    p_sep: Obj,
) -> PResult<Obj> {
    let n = args_len(&get_cur(m));
    let (p, p_sep) = (closure(&p), closure(&p_sep));
    visit_args_with(m, |m| {
        for i in (0..n).rev() {
            run(m, if i % 2 == 0 { &p } else { &p_sep })?;
        }
        unit()
    })
}

/// `withPosition.parenthesizer p`, `withPositionAfterLinebreak.parenthesizer p`.
pub fn with_position_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    m.state()
        .update(|st| st.with_cont_prec(lean_types::Option::none()));
    run(m, &closure(&p))
}

/// `pushNone.parenthesizer`, `hygieneInfoNoAntiquot.parenthesizer`: `goLeft`.
pub fn go_left_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
    go_left(m);
    unit()
}

/// `interpolatedStr.parenthesizer p`: literal chunks are skipped, the others run `p`.
pub fn interpolated_str_parenthesizer(m: &mut ParenthesizerM<'_>, p: Obj) -> PResult<Obj> {
    let stx = get_cur(m);
    let chunks: Vec<Syntax> = match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    };
    let lit_kind = name(&["interpolatedStrLitKind"]);
    let p = closure(&p);
    visit_args_with(m, |m| {
        for chunk in chunks.iter().rev() {
            if kind(chunk) == lit_kind {
                go_left(m);
            } else {
                run(m, &p)?;
            }
        }
        unit()
    })
}
