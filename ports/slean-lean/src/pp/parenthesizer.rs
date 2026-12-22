//! Port of Lean v4.36.0's `src/Lean/PrettyPrinter/Parenthesizer.lean` (Copyright Sebastian
//! Ullrich, Apache 2.0) on lean-obj's safe API, in `ParenthesizerM` (lean-types' handle): the
//! traversal primitives and the combinator parenthesizers. Parenthesizers are Lean closures
//! (`Parenthesizer := ParenthesizerM Unit`), run with [`run`]. Traces go through slean-core's
//! TraceM on the CoreM underneath. `parenthesize` stays compiled (running a ParenthesizerM from
//! CoreM needs a reader-and-state layer entry in lean-obj), as do `checkKind` and
//! `symbolNoAntiquot`.

#![forbid(unsafe_code)]

use crate::core::rt::names::name as name_of;
use crate::core::rt::names::name;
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

/// Runs a `Parenthesizer` closure: a registered persistent one's body directly
/// (`crate::pp::direct`), any other through Lean's closure application.
pub fn run(m: &mut ParenthesizerM<'_>, p: &Closure) -> PResult<Obj> {
    if let Some(d) = crate::pp::direct::parenthesizer(p.as_obj()) {
        return d(m).map(|()| Obj::boxed(0));
    }
    p.call(m, Vec::new()).map_err(Exception::from_obj)
}

fn closure(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

/// A name built once per call site (compiled code hoists such names as closed terms; the
/// coordinator's perf item, Dec 11).
macro_rules! static_name {
    ($($p:literal),+) => {{
        static N: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&[$($p),+]));
        N.get()
    }};
}

fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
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

/// Moves the traverser with `g` (`Traverser.down`/`up`/`left`, pure functions) in place: the
/// traverser (object field 0 of `Parenthesizer.State`) is taken out of the exclusive state, as
/// Lean's compiled `modify` does. Reading it with a clone and setting it back made every move
/// copy the current node's arguments: quadratic on wide syntax (perf/OPPORTUNITIES.md).
fn move_trav(m: &mut ParenthesizerM<'_>, g: impl FnOnce(Traverser) -> Traverser) {
    const STX_TRAV: usize = 0;
    m.state().update(|st| {
        let mut o = st.into_obj();
        {
            let mut fields = o.make_mut().expect("a Parenthesizer.State");
            let t = Traverser::from_obj(fields.take(STX_TRAV));
            fields.set(STX_TRAV, g(t).into_obj());
        }
        lean_types::lean::pretty_printer::parenthesizer::State::from_obj(o)
    });
}

/// `getCur`.
pub fn get_cur(m: &ParenthesizerM<'_>) -> Syntax {
    m.with_state(|st| st.stx_trav().cur().clone())
}

/// `goDown idx`.
pub fn go_down(m: &mut ParenthesizerM<'_>, idx: usize) {
    move_trav(m, |t| {
        crate::data::vocab::syntax::traverser_down(t, Nat::small(idx))
    });
}

/// `goUp`.
pub fn go_up(m: &mut ParenthesizerM<'_>) {
    move_trav(m, crate::data::vocab::syntax::traverser_up);
}

/// `goLeft`.
pub fn go_left(m: &mut ParenthesizerM<'_>) {
    move_trav(m, crate::data::vocab::syntax::traverser_left);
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
                == crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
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
    if kind(&stx) == static_name!("choice").clone() {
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

/// `orelse.parenthesizer p1 p2` over parenthesizers given as Rust code (the generated
/// parenthesizers' inline arguments: no closure object for either).
pub fn orelse_parenthesizer_with(
    m: &mut ParenthesizerM<'_>,
    p1: &dyn Fn(&mut ParenthesizerM<'_>) -> PResult<()>,
    p2: &dyn Fn(&mut ParenthesizerM<'_>) -> PResult<()>,
) -> PResult<()> {
    let stx = get_cur(m);
    if kind(&stx) == static_name!("choice").clone() {
        let n = args_len(&stx);
        visit_args_with(m, |m| {
            for _ in 0..n {
                orelse_parenthesizer_with(m, p1, p2)?;
            }
            unit()
        })
        .map(drop)
    } else {
        or_else(
            m,
            |m| p1(m).map(|()| Obj::boxed(0)),
            |m| p2(m).map(|()| Obj::boxed(0)),
        )
        .map(drop)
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
    if crate::data::vocab::syntax::is_antiquot(&stx)
        || crate::data::vocab::syntax::is_antiquot_splice(&stx)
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
    if crate::data::vocab::syntax::is_antiquot_suffix_splice(&stx) {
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
    if crate::data::vocab::syntax::is_token_antiquot(stx) {
        visit_args(m, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `parserOfStack.parenthesizer offset _prec`.
pub fn parser_of_stack_parenthesizer(m: &mut ParenthesizerM<'_>, offset: &Nat) -> PResult<Obj> {
    // Read in a block: a clone of the traverser alive across the parenthesizer below would make
    // its moves copy.
    let stx = {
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
        slean_init::core_data::init::prelude::syntax_get_arg(&parent, &Nat::small(i))
    };
    crate::pp::for_kind::entries::parenthesizer_for_kind_unsafe(m, kind(&stx))
        .map(|()| Obj::boxed(0))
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
    check_kind(m, &k)?;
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
    check_kind(m, &k)?;
    visit_args_with(m, |m| {
        run(m, &closure(&p))?;
        add_prec_check(m, prec)?;
        let cat = m.ctx().cat().clone();
        let c = cat.clone();
        m.state().update(|st| st.with_cont_cat(c));
        crate::pp::parenthesizer::entries2::category_parser_parenthesizer(m, cat, lhs_prec.clone())
    })
}

/// `identNoAntiquot.parenthesizer`: `checkKind identKind; visitToken`.
pub fn ident_no_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
    check_kind(m, &static_name!("ident").clone())?;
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
    if kind(&get_cur(m)) == static_name!("null").clone() {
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
#[lean_obj::lean_export(
    "Lean.Syntax.MonadTraverser.goLeft._at_.Lean.PrettyPrinter.Parenthesizer.visitArgs.spec_1",
    via = "Lean.PrettyPrinter.ParenthesizerM",
    boxed
)]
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
    let lit_kind = static_name!("interpolatedStrLitKind").clone();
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

// ---------------------------------------------------------------------------------------------
// Precedence checks: `maybeParenthesize` and the category parenthesizers

use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{
    SourceInfo, SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi};

/// `Parser.maxPrec`.
const MAX_PREC: usize = 1024;

fn fmt(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn fmt_cat(parts: Vec<Format>) -> Format {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| fmt(""));
    it.fold(first, Format::append)
}

/// `format (o : Option Nat)`.
fn fmt_opt_nat(o: &lean_types::Option<Nat>) -> Format {
    match o.get() {
        Some(n) => fmt_cat(vec![fmt("some "), fmt(&n.to_string())]),
        None => fmt("none"),
    }
}

/// `format (n : Name)`.
fn fmt_name(n: &Name) -> Format {
    Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
    )
}

/// `format (a, b)`.
fn fmt_pair(a: Format, b: Format) -> Format {
    slean_init::core_data::init::data::format::basic::paren(fmt_cat(vec![
        a,
        fmt(","),
        Format::line(),
        b,
    ]))
}

fn msg(f: Format) -> MessageData {
    crate::core::rt::message::of_format(f)
}

fn msg_cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| msg(fmt("")));
    it.fold(first, MessageData::compose)
}

/// `format stx` (`ToFormat Syntax`).
fn fmt_stx(stx: &Syntax) -> Format {
    slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        stx.clone(),
        lean_types::Option::none(),
        false,
    )
}

fn trace_parenthesize(m: &mut ParenthesizerM<'_>, f: impl FnOnce() -> MessageData) -> PResult<()> {
    let cls = static_name!("PrettyPrinter", "parenthesize").clone();
    crate::core::rt::trace::trace(m.inner_mut(), &cls, f)
}

/// `getIdx`.
fn get_idx(m: &ParenthesizerM<'_>) -> usize {
    m.with_state(|st| {
        st.stx_trav()
            .idxs()
            .iter()
            .last()
            .and_then(|n| n.to_small())
            .unwrap_or(0)
    })
}

/// `goRight`.
fn go_right(m: &mut ParenthesizerM<'_>) {
    move_trav(m, crate::data::vocab::syntax::traverser_right);
}

/// `setCur stx`.
fn set_cur(m: &mut ParenthesizerM<'_>, stx: Syntax) {
    move_trav(m, |t| t.with_cur(stx));
}

fn empty_substring() -> SubstringRaw {
    SubstringRaw::mk(
        LString::new(""),
        lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
        lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
    )
}

/// `maybeParenthesize cat canJuxtapose mkParen prec x`: runs `x`, then wraps the syntax it
/// visited with `mkParen` when its precedences require it.
pub fn maybe_parenthesize(
    m: &mut ParenthesizerM<'_>,
    cat: &Name,
    can_juxtapose: bool,
    mk_paren: impl FnOnce(Syntax) -> Syntax,
    prec: &Nat,
    x: impl FnOnce(&mut ParenthesizerM<'_>) -> PResult<Obj>,
) -> PResult<Obj> {
    let stx = get_cur(m);
    let idx = get_idx(m);
    let st = m.get_state();
    m.state().update(|s| {
        s.with_cont_prec(lean_types::Option::none())
            .with_cont_cat(Name::anonymous())
            .with_min_prec(lean_types::Option::none())
            .with_trail_prec(lean_types::Option::none())
            .with_trail_cat(Name::anonymous())
            .with_visited_token(false)
    });
    trace_parenthesize(m, || {
        msg_cat(vec![
            msg(fmt("parenthesizing (cont := ")),
            msg(fmt_pair(
                fmt_opt_nat(st.cont_prec()),
                fmt_name(st.cont_cat()),
            )),
            msg(fmt(")")),
            MessageData::nest(
                Nat::small(2),
                msg_cat(vec![msg(Format::line()), msg(fmt_stx(&stx))]),
            ),
        ])
    })?;
    x(m)?;
    let (min_prec, trail_prec, trail_cat) = m.with_state(|s| {
        (
            s.min_prec().get().cloned(),
            s.trail_prec().clone(),
            s.trail_cat().clone(),
        )
    });
    let Some(min_prec) = min_prec else {
        trace_parenthesize(m, || {
            msg_cat(vec![
                msg(fmt("visited a syntax tree without precedences?!")),
                msg(fmt_cat(vec![Format::line(), fmt_stx(&stx)])),
            ])
        })?;
        return unit();
    };
    trace_parenthesize(m, || {
        let mut parts = vec![
            msg(fmt("...precedences are ")),
            msg(fmt(&prec.to_string())),
            msg(fmt(" >? ")),
            msg(fmt(&min_prec.to_string())),
        ];
        if can_juxtapose {
            parts.push(msg(fmt(", ")));
            parts.push(msg(fmt_pair(
                fmt_opt_nat(&trail_prec),
                fmt_name(&trail_cat),
            )));
            parts.push(msg(fmt(" <=? ")));
            parts.push(msg(fmt_pair(
                fmt_opt_nat(st.cont_prec()),
                fmt_name(st.cont_cat()),
            )));
        } else {
            parts.push(msg(fmt("")));
        }
        msg_cat(parts)
    })?;
    let force_parens = m.ctx().force_parens();
    let parents_empty = st.stx_trav().parents().len() == 0;
    let juxt = can_juxtapose
        && match (trail_prec.get(), st.cont_prec().get()) {
            (Some(tp), Some(cp)) => trail_cat == *st.cont_cat() && tp <= cp,
            _ => false,
        };
    if (force_parens && !parents_empty && min_prec < Nat::small(MAX_PREC))
        || *prec > min_prec
        || juxt
    {
        if idx > 0 {
            go_right(m);
        }
        let mut stx = get_cur(m);
        if let SourceInfoView::Original {
            pos,
            trailing,
            end_pos,
            ..
        } = slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view()
        {
            let info = SourceInfo::original(
                empty_substring(),
                pos.clone(),
                trailing.clone(),
                end_pos.clone(),
            );
            stx = slean_init::core_data::init::meta::defs::syntax_set_head_info(stx.clone(), info);
        }
        if let SourceInfoView::Original {
            leading,
            pos,
            end_pos,
            ..
        } = slean_init::core_data::init::meta::defs::syntax_get_tail_info(&stx).view()
        {
            let info = SourceInfo::original(
                leading.clone(),
                pos.clone(),
                empty_substring(),
                end_pos.clone(),
            );
            stx = slean_init::core_data::init::meta::defs::syntax_set_tail_info(stx.clone(), info);
        }
        let mut stx2 = mk_paren(stx.clone());
        if let SourceInfoView::Original {
            leading,
            pos,
            end_pos,
            ..
        } = slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view()
        {
            let info = SourceInfo::original(
                leading.clone(),
                pos.clone(),
                empty_substring(),
                end_pos.clone(),
            );
            stx2 =
                slean_init::core_data::init::meta::defs::syntax_set_head_info(stx2.clone(), info);
        }
        if let SourceInfoView::Original {
            pos,
            trailing,
            end_pos,
            ..
        } = slean_init::core_data::init::meta::defs::syntax_get_tail_info(&stx).view()
        {
            let info = SourceInfo::original(
                empty_substring(),
                pos.clone(),
                trailing.clone(),
                end_pos.clone(),
            );
            stx2 =
                slean_init::core_data::init::meta::defs::syntax_set_tail_info(stx2.clone(), info);
        }
        trace_parenthesize(m, || {
            msg_cat(vec![msg(fmt("parenthesized: ")), msg(fmt_stx(&stx2))])
        })?;
        set_cur(m, stx2);
        go_left(m);
        let cat2 = cat.clone();
        m.state().update(|s| {
            s.with_cont_prec(lean_types::Option::some(Nat::small(MAX_PREC)))
                .with_cont_cat(cat2)
                .with_trail_prec(lean_types::Option::none())
        });
    }
    let trail_prec = m.with_state(|s| s.trail_prec().get().cloned());
    if st.visited_token() {
        let (tp, tc) = (st.trail_prec().clone(), st.trail_cat().clone());
        m.state()
            .update(|s| s.with_trail_prec(tp).with_trail_cat(tc));
    } else {
        let tp = match trail_prec {
            Some(t) => nat_min(t, prec.clone()),
            None => prec.clone(),
        };
        let cat2 = cat.clone();
        m.state().update(|s| {
            s.with_trail_prec(lean_types::Option::some(tp))
                .with_trail_cat(cat2)
        });
    }
    let mp = st.min_prec().clone();
    m.state().update(|s| s.with_min_prec(mp));
    unit()
}

lean_obj::import! {
    /// `mkAntiquot.parenthesizer' name kind anonymous isPseudoKind`, as the closure compiled code
    /// builds.
    pap fn mk_antiquot_parenthesizer_pap(name: Obj, kind: Obj, anonymous: Obj, is_pseudo_kind: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_mkAntiquot_parenthesizer_x27___boxed" / 9;
    /// `parenthesizerForKind k`, as the closure compiled code builds.
    pap fn parenthesizer_for_kind_pap(k: Obj) -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_parenthesizerForKindUnsafe___boxed" / 6;
}

/// `parenthesizeCategoryCore cat _prec`.
pub fn parenthesize_category_core(
    m: &mut ParenthesizerM<'_>,
    cat: &Name,
    prec: &Nat,
) -> PResult<Obj> {
    let ctx = m.ctx().clone().with_cat(cat.clone());
    m.with_ctx(&ctx, |m| {
        let stx = get_cur(m);
        if kind(&stx) == static_name!("choice").clone() {
            let n = args_len(&stx);
            visit_args_with(m, |m| {
                for _ in 0..n {
                    parenthesize_category_core(m, cat, prec)?;
                }
                unit()
            })?;
        } else if crate::data::vocab::syntax::is_antiquot(&stx)
            || crate::data::vocab::syntax::is_antiquot_splice(&stx)
        {
            let s = slean_init::core_data::init::data::to_string::name::name_to_string(
                cat.clone(),
                true,
            );
            let anti = mk_antiquot_parenthesizer_pap(
                s.into_obj(),
                cat.clone().into_obj(),
                Obj::boxed(1),
                Obj::boxed(1),
            );
            let p = parenthesizer_for_kind_pap(kind(&stx).into_obj());
            orelse_parenthesizer(m, anti.into_obj(), p.into_obj())?;
        } else {
            crate::pp::for_kind::entries::parenthesizer_for_kind_unsafe(m, kind(&stx))?;
        }
        let cat2 = cat.clone();
        m.state().update(|s| s.with_cont_cat(cat2));
        unit()
    })
}

/// `categoryParser.parenthesizer cat prec`: the category's registered parenthesizer, or
/// `parenthesizeCategoryCore`.
pub fn category_parser_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    cat: &Name,
    prec: &Nat,
) -> PResult<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().with_state(|s| s.env().clone());
    let vals = crate::env::keyed_decls_attribute::get_values(
        crate::lean_globals::lean::pretty_printer::parenthesizer::CATEGORY_PARENTHESIZER_ATTRIBUTE
            .get(),
        env,
        cat,
    );
    match vals.iter().next() {
        Some(p) => closure(p)
            .call(m, vec![prec.clone().into_obj()])
            .map_err(Exception::from_obj),
        None => parenthesize_category_core(m, cat, prec),
    }
}

/// `term.parenthesizer prec`.
#[lean_obj::builtin_category_parenthesizer(
    "term",
    decl = "Lean.PrettyPrinter.Parenthesizer.term.parenthesizer",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:380"
)]
pub fn term_parenthesizer(m: &mut ParenthesizerM<'_>, prec: &Nat) -> PResult<Obj> {
    let cat = static_name!("term").clone();
    maybe_parenthesize(m, &cat, true, wrap_parens, prec, |m| {
        parenthesize_category_core(m, &cat, prec)
    })
}

/// `term.parenthesizer.wrapParens stx` (private, Parenthesizer.lean:391): ``Unhygienic.run
/// `(($stx))`` with `stx`'s source info moved from it to the parentheses' node. The quotation is
/// the compiled closed term: `(` hygienic (`hygienicLParen`, its `hygieneInfo` identifier in
/// `UnhygienicMain`'s first macro scope, preresolved to the namespaces open at the quotation in
/// Parenthesizer.lean), every token without source info.
fn wrap_parens(stx: Syntax) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _, SourceInfo};
    let n = |parts: &[&str]| {
        parts
            .iter()
            .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
    };
    let stx_info = slean_init::core_data::init::prelude::source_info_from_ref(&stx, false);
    let stx = slean_init::core_data::init::meta::defs::syntax_set_info(SourceInfo::none(), stx);
    // `SourceInfo.fromRef Syntax.missing`: `Unhygienic.run`'s reference
    let info =
        slean_init::core_data::init::prelude::source_info_from_ref(&Syntax::missing(), false);
    let pre = [
        &["Lean", "PrettyPrinter", "Parenthesizer", "term"][..],
        &["Lean", "Syntax", "MonadTraverser"],
        &["Std", "Format"],
        &["Lean", "Parser"],
        &["Lean", "Core"],
    ]
    .iter()
    .map(|p| Preresolved::namespace(n(p)))
    .collect();
    let ident = Syntax::ident(
        info.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("")),
        slean_init::core_data::init::prelude::add_macro_scope(
            n(&["UnhygienicMain"]),
            Name::anonymous(),
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .clone(),
        ),
        lean_types::List::from_vec(pre),
    );
    let node = |k: Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k, lean_obj::LArray::from_vec(args))
    };
    let lparen = node(
        n(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![
            Syntax::atom(info.clone(), LString::new("(")),
            node(n(&["hygieneInfo"]), vec![ident]),
        ],
    );
    let paren = node(
        n(&["Lean", "Parser", "Term", "paren"]),
        vec![lparen, stx, Syntax::atom(info.clone(), LString::new(")"))],
    );
    slean_init::core_data::init::meta::defs::syntax_set_info(stx_info, paren)
}

fn paren_node(k: Name, stx: Syntax) -> Syntax {
    let none = SourceInfo::none();
    Syntax::node(
        none.clone(),
        k,
        lean_obj::LArray::from_vec(vec![
            Syntax::atom(none.clone(), LString::new("(")),
            stx,
            Syntax::atom(none, LString::new(")")),
        ]),
    )
}

/// `tactic.parenthesizer prec`.
#[lean_obj::builtin_category_parenthesizer(
    "tactic",
    decl = "Lean.PrettyPrinter.Parenthesizer.tactic.parenthesizer",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:397"
)]
pub fn tactic_parenthesizer(m: &mut ParenthesizerM<'_>, prec: &Nat) -> PResult<Obj> {
    let cat = static_name!("tactic").clone();
    let k = static_name!("Lean", "Parser", "Tactic", "paren").clone();
    maybe_parenthesize(
        m,
        &cat,
        false,
        |stx| paren_node(k, stx),
        prec,
        |m| parenthesize_category_core(m, &cat, prec),
    )
}

/// `level.parenthesizer prec`.
#[lean_obj::builtin_category_parenthesizer(
    "level",
    decl = "Lean.PrettyPrinter.Parenthesizer.level.parenthesizer",
    lean_src = "Lean/PrettyPrinter/Parenthesizer.lean:402"
)]
pub fn level_parenthesizer(m: &mut ParenthesizerM<'_>, prec: &Nat) -> PResult<Obj> {
    let cat = static_name!("level").clone();
    let k = static_name!("Lean", "Parser", "Level", "paren").clone();
    maybe_parenthesize(
        m,
        &cat,
        false,
        |stx| paren_node(k, stx),
        prec,
        |m| parenthesize_category_core(m, &cat, prec),
    )
}

/// `throwBacktrack`.
pub fn throw_backtrack<T>() -> PResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// Port entries of the precedence checks.
pub mod entries2 {
    use super::*;

    /// `throwBacktrack`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.throwBacktrack", erased = [0], boxed, red_arg(void), red_arg_boxed)]
    pub fn throw_backtrack(_m: &mut ParenthesizerM<'_>) -> PResult<Obj> {
        super::throw_backtrack()
    }
    /// `maybeParenthesize`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.maybeParenthesize",
        boxed,
        types(ret = "()")
    )]
    pub fn maybe_parenthesize(
        m: &mut ParenthesizerM<'_>,
        cat: Name,
        can_juxtapose: bool,
        mk_paren: Obj,
        prec: Nat,
        x: Obj,
    ) -> PResult<Obj> {
        let mk = closure(&mk_paren);
        super::maybe_parenthesize(
            m,
            &cat,
            can_juxtapose,
            |stx| Syntax::from_obj(mk.apply(vec![stx.into_obj()])),
            &prec,
            |m| run(m, &closure(&x)),
        )
    }
    /// `parenthesizeCategoryCore`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.parenthesizeCategoryCore",
        boxed,
        types(ret = "()")
    )]
    pub fn parenthesize_category_core(
        m: &mut ParenthesizerM<'_>,
        cat: Name,
        prec: Nat,
    ) -> PResult<Obj> {
        super::parenthesize_category_core(m, &cat, &prec)
    }
    /// `categoryParser.parenthesizer`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.categoryParser.parenthesizer",
        boxed,
        types(ret = "()")
    )]
    pub fn category_parser_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        cat: Name,
        prec: Nat,
    ) -> PResult<Obj> {
        super::category_parser_parenthesizer(m, &cat, &prec)
    }
    /// `term.parenthesizer`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.term.parenthesizer",
        boxed,
        types(ret = "()")
    )]
    pub fn term_parenthesizer(m: &mut ParenthesizerM<'_>, prec: Nat) -> PResult<Obj> {
        super::term_parenthesizer(m, &prec)
    }
    /// `tactic.parenthesizer`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.tactic.parenthesizer",
        boxed,
        types(ret = "()")
    )]
    pub fn tactic_parenthesizer(m: &mut ParenthesizerM<'_>, prec: Nat) -> PResult<Obj> {
        super::tactic_parenthesizer(m, &prec)
    }
    /// `level.parenthesizer`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.level.parenthesizer",
        boxed,
        types(ret = "()")
    )]
    pub fn level_parenthesizer(m: &mut ParenthesizerM<'_>, prec: Nat) -> PResult<Obj> {
        super::level_parenthesizer(m, &prec)
    }
}

fn trace_backtrack(m: &mut ParenthesizerM<'_>, f: impl FnOnce() -> MessageData) -> PResult<()> {
    let cls = static_name!("PrettyPrinter", "parenthesize", "backtrack").clone();
    crate::core::rt::trace::trace(m.inner_mut(), &cls, f)
}

/// `checkKind k`: a backtrack when the current node is of another kind.
pub fn check_kind(m: &mut ParenthesizerM<'_>, k: &Name) -> PResult<Obj> {
    let stx = get_cur(m);
    let sk = kind(&stx);
    if *k != sk {
        trace_backtrack(m, || {
            msg_cat(vec![
                msg(fmt("unexpected node kind '")),
                msg(fmt_name(&sk)),
                msg(fmt("', expected '")),
                msg(fmt_name(k)),
                msg(fmt("'")),
            ])
        })?;
        return throw_backtrack();
    }
    unit()
}

fn unexpected_symbol(
    m: &mut ParenthesizerM<'_>,
    stx: &Syntax,
    expected: &[&LString],
) -> PResult<Obj> {
    trace_backtrack(m, || {
        let mut parts = vec![
            msg(fmt("unexpected syntax '")),
            msg(fmt_stx(stx)),
            msg(fmt("', expected symbol '")),
        ];
        for (i, s) in expected.iter().enumerate() {
            if i > 0 {
                parts.push(msg(fmt("' or '")));
            }
            parts.push(msg(fmt(s.as_str())));
        }
        parts.push(msg(fmt("'")));
        msg_cat(parts)
    })?;
    throw_backtrack()
}

/// `symbolNoAntiquot.parenthesizer sym`.
pub fn symbol_no_antiquot_parenthesizer(m: &mut ParenthesizerM<'_>, sym: LString) -> PResult<Obj> {
    let stx = get_cur(m);
    if slean_init::core_data::init::meta::defs::syntax_is_token(sym.clone(), stx.clone()) {
        visit_token(m)
    } else {
        unexpected_symbol(m, &stx, &[&sym])
    }
}

/// `unicodeSymbolNoAntiquot.parenthesizer sym asciiSym _preserveForPP`.
pub fn unicode_symbol_no_antiquot_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    sym: LString,
    ascii_sym: LString,
) -> PResult<Obj> {
    let stx = get_cur(m);
    if slean_init::core_data::init::meta::defs::syntax_is_token(sym.clone(), stx.clone())
        || slean_init::core_data::init::meta::defs::syntax_is_token(ascii_sym.clone(), stx.clone())
    {
        visit_token(m)
    } else {
        unexpected_symbol(m, &stx, &[&sym, &ascii_sym])
    }
}

/// Port entries of `checkKind` and the symbol parenthesizers.
pub mod entries3 {
    use super::*;

    /// `checkKind`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.checkKind", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn check_kind(m: &mut ParenthesizerM<'_>, k: Name) -> PResult<Obj> {
        super::check_kind(m, &k)
    }
    /// `symbolNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.symbolNoAntiquot.parenthesizer", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn symbol_no_antiquot_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        sym: LString,
    ) -> PResult<Obj> {
        super::symbol_no_antiquot_parenthesizer(m, sym)
    }
    /// `nonReservedSymbolNoAntiquot.parenthesizer`: `symbolNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.nonReservedSymbolNoAntiquot.parenthesizer", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn non_reserved_symbol_no_antiquot_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        sym: LString,
    ) -> PResult<Obj> {
        super::symbol_no_antiquot_parenthesizer(m, sym)
    }
    /// `unicodeSymbolNoAntiquot.parenthesizer`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.unicodeSymbolNoAntiquot.parenthesizer", boxed, red_arg(x0, x1, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn unicode_symbol_no_antiquot_parenthesizer(
        m: &mut ParenthesizerM<'_>,
        sym: LString,
        ascii_sym: LString,
        _preserve_for_pp: bool,
    ) -> PResult<Obj> {
        super::unicode_symbol_no_antiquot_parenthesizer(m, sym, ascii_sym)
    }
}

// ---------------------------------------------------------------------------------------------
// Running a parenthesizer (Parenthesizer.lean: parenthesize, parenthesizeCategory)

use crate::core::rt::monad_env::throw_error as throw_error_core;

/// The backtrack exception's index.
fn backtrack_idx() -> usize {
    crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
        .get()
        .idx()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `parenthesize parenthesizer stx`: runs the parenthesizer (a compiled `Parenthesizer` closure)
/// over `stx`, with `pp.parens` as `forceParens`.
pub fn parenthesize(
    m: &mut lean_types::monad::CoreM<'_>,
    parenthesizer: &Obj,
    stx: Syntax,
) -> PResult<Syntax> {
    use lean_types::lean::pretty_printer::parenthesizer::{Context, ContextApi, State, StateApi};
    let cls = name_of(&["PrettyPrinter", "parenthesize", "input"]);
    let s2 = stx.clone();
    crate::core::rt::trace::trace(m, &cls, move || {
        crate::core::rt::message::of_format(
            slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                s2,
                lean_types::Option::none(),
                false,
            ),
        )
    })?;
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let ctx = Context::mk(
        Name::anonymous(),
        crate::pp::delab_options::get_pp_parens(&opts),
    );
    let init = State::mk(
        crate::data::vocab::syntax::traverser_from_syntax(stx),
        lean_types::Option::none(),
        Name::anonymous(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        Name::anonymous(),
        false,
    );
    lean_obj::except::catch_internal_id(
        m,
        backtrack_idx(),
        |m| {
            use lean_obj::monad::MonadHandle;
            let (r, st) = lean_obj::monad::Layer::run(&ctx, init, m.reborrow(), |pm| {
                Closure::from_obj(parenthesizer.clone()).into_call(pm, Vec::new())
            });
            r.map_err(Exception::from_obj)?;
            Ok(st.stx_trav().cur().clone())
        },
        |m, _| {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("parenthesize: uncaught backtrack exception"),
            );
            throw_error_core(m, msg).map(Syntax::from_obj)
        },
    )
}

/// Port entries of `parenthesize`.
pub mod entries4 {
    use super::*;

    /// `parenthesize`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.parenthesize", boxed)]
    pub fn parenthesize(
        m: &mut lean_types::monad::CoreM<'_>,
        parenthesizer: Obj,
        stx: Syntax,
    ) -> PResult<Syntax> {
        super::parenthesize(m, &parenthesizer, stx)
    }
}

mod paren_paps {
    lean_obj::import! {
        /// `categoryParser.parenthesizer cat prec`, as a `Parenthesizer` closure.
        pub pap fn category_parser_parenthesizer(cat: lean_obj::Obj, prec: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_PrettyPrinter_Parenthesizer_categoryParser_parenthesizer___boxed" / 7;
    }
}

/// `parenthesizeCategory cat stx`.
pub fn parenthesize_category(
    m: &mut lean_types::monad::CoreM<'_>,
    cat: Name,
    stx: Syntax,
) -> PResult<Syntax> {
    let p = paren_paps::category_parser_parenthesizer(cat.into_obj(), Nat::small(0).into_obj());
    parenthesize(m, &p.into_obj(), stx)
}

/// Port entries of `parenthesizeCategory` and its instances.
pub mod entries5 {
    use super::*;

    /// `parenthesizeCategory`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.parenthesizeCategory", boxed)]
    pub fn parenthesize_category(
        m: &mut lean_types::monad::CoreM<'_>,
        cat: Name,
        stx: Syntax,
    ) -> PResult<Syntax> {
        super::parenthesize_category(m, cat, stx)
    }
    /// `parenthesizeTerm`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.parenthesizeTerm", boxed)]
    pub fn parenthesize_term(m: &mut lean_types::monad::CoreM<'_>, stx: Syntax) -> PResult<Syntax> {
        super::parenthesize_category(m, name_of(&["term"]), stx)
    }
    /// `parenthesizeTactic`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.parenthesizeTactic", boxed)]
    pub fn parenthesize_tactic(
        m: &mut lean_types::monad::CoreM<'_>,
        stx: Syntax,
    ) -> PResult<Syntax> {
        super::parenthesize_category(m, name_of(&["tactic"]), stx)
    }
    /// `parenthesizeCommand`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.parenthesizeCommand", boxed)]
    pub fn parenthesize_command(
        m: &mut lean_types::monad::CoreM<'_>,
        stx: Syntax,
    ) -> PResult<Syntax> {
        super::parenthesize_category(m, name_of(&["command"]), stx)
    }
}

/// `Parenthesizer.registerAlias aliasName v`: `Parser.registerAliasCore parenthesizerAliasesRef
/// aliasName v`.
pub fn register_alias(
    alias_name: Name,
    v: lean_types::lean::parser::extension::AliasValue<Obj>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    crate::parser::safe::extension::alias_entries::register_alias_core(
        crate::lean_globals::lean::pretty_printer::parenthesizer::PARENTHESIZER_ALIASES_REF.get(),
        alias_name,
        v,
    )
    .map(|_| ())
}

/// Port entries of `registerAlias`.
pub mod entries6 {
    use super::*;

    /// `Parenthesizer.registerAlias`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.registerAlias", io, boxed)]
    pub fn register_alias(
        alias_name: Name,
        v: lean_types::lean::parser::extension::AliasValue<Obj>,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::register_alias(alias_name, v)
    }
}

/// Port entries of `ParenthesizerM.orElse`, its `OrElse` instance and `liftCoreM` (Lean source:
/// src/Lean/PrettyPrinter/Parenthesizer.lean; elab-decl: the module whole).
pub mod entries_or_else {
    use super::*;

    /// `ParenthesizerM.orElse p₁ p₂`: `p₂ ()` from `p₁`'s initial state when `p₁` backtracks.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ParenthesizerM.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn parenthesizer_m_or_else(m: &mut ParenthesizerM<'_>, p1: Obj, p2: Obj) -> PResult<Obj> {
        or_else(
            m,
            |m| run(m, &closure(&p1)),
            |m| {
                let p = Closure::from_obj(p2).into_apply1(Obj::boxed(0));
                run(m, &closure(&p))
            },
        )
    }

    lean_obj::import! {
        /// `ParenthesizerM.orElse` (its type argument given).
        pap fn parenthesizer_m_or_else_pap(alpha: Obj) -> Closure =
            "l_Lean_PrettyPrinter_ParenthesizerM_orElse___boxed" / 8;
    }

    static INST_OR_ELSE: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| parenthesizer_m_or_else_pap(Obj::boxed(0)).into_obj());

    /// `instOrElseParenthesizerM`: `⟨ParenthesizerM.orElse⟩` (one closure for every result type,
    /// built once, spec 002 FR16).
    #[lean_obj::lean_export("Lean.PrettyPrinter.instOrElseParenthesizerM", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_or_else_parenthesizer_m() -> Obj {
        INST_OR_ELSE.get().clone()
    }

    /// `liftCoreM x`: the `CoreM` action run on the parenthesizer's core context and state.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.liftCoreM", erased = [0], boxed, red_arg(x1, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn lift_core_m(m: &mut ParenthesizerM<'_>, x: Obj) -> PResult<Obj> {
        Closure::from_obj(x)
            .into_call(m.inner_mut().inner_mut(), Vec::new())
            .map_err(Exception::from_obj)
    }
}

/// Port entries of the parenthesizer's `MonadQuotation` instance (Lean source:
/// src/Lean/PrettyPrinter/Parenthesizer.lean; elab-decl: the module whole): macro scopes are
/// ignored by the pretty printer, so `getCurrMacroScope := pure default`, `getContext := pure
/// default` and `withFreshMacroScope := fun x => x`, over the `MonadRef` the instance lifts from
/// `CoreM`'s, built once (spec 002 FR16) as the compiled closed terms build it.
pub mod entries_quotation {
    use super::*;

    /// `withFreshMacroScope := fun x => x` (`instMonadQuotationParenthesizerM._lam_0`): `x` run on
    /// the parenthesizer's context, state ref and core context and state (an `EST.Out` back).
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.instMonadQuotationParenthesizerM._lam_0", erased = [0], world, boxed)]
    pub fn with_fresh_macro_scope(
        x: Obj,
        ctx: &Obj,
        st: &Obj,
        core_ctx: &Obj,
        core_st: &Obj,
    ) -> Obj {
        Closure::from_obj(x).into_apply(vec![
            ctx.clone(),
            st.clone(),
            core_ctx.clone(),
            core_st.clone(),
            Obj::boxed(0),
        ])
    }

    lean_obj::import! {
        /// `instMonadQuotationParenthesizerM._lam_0` (the field takes the type argument).
        pap fn with_fresh_macro_scope_pap() -> Closure =
            "l_Lean_PrettyPrinter_Parenthesizer_instMonadQuotationParenthesizerM___lam__0___boxed" / 7;
        /// `ReaderT.pure a` over the monad `inst` (its type arguments given).
        pap fn reader_t_pure_pap(rho: Obj, m: Obj, inst: Obj, alpha: Obj, a: Obj) -> Closure =
            "l_ReaderT_pure___boxed" / 6;
    }

    static INSTANCE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{MonadQuotation, MonadQuotationApi as _};
        let e = || Obj::boxed(0);
        // `MonadQuotation ParenthesizerM` lifted from `CoreM`'s through `StateRefT` and `ReaderT`:
        // the instance's `MonadRef`.
        let core = crate::lean_globals::lean::core_m::INST_MONAD_QUOTATION_CORE_M
            .get()
            .clone();
        let st_q = slean_init::core_data::init::prelude::inst_monad_quotation_of_monad_functor_of_monad_lift(
            slean_init::system::init::control::state_ref::inst_monad_functor(),
            slean_init::core_data::init::control::state_ref::inst_monad_lift(),
            core,
        );
        let rd_q = slean_init::core_data::init::prelude::inst_monad_quotation_of_monad_functor_of_monad_lift(
            slean_init::core_data::init::prelude::reader_t_inst_monad_functor(),
            slean_init::core_data::init::prelude::reader_t_inst_monad_lift(),
            st_q,
        );
        let to_monad_ref = rd_q.to_monad_ref().clone();
        // `pure default` in `ReaderT Context (StateRefT State CoreM)`
        let st_monad = slean_init::system::init::control::state_ref::inst_monad(
            crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
                .get()
                .clone(),
        )
        .into_obj();
        let get_curr = reader_t_pure_pap(e(), e(), st_monad.clone(), e(), Obj::boxed(0));
        let get_ctx = reader_t_pure_pap(e(), e(), st_monad, e(), Name::anonymous().into_obj());
        MonadQuotation::<Obj>::mk(
            to_monad_ref,
            get_curr.into_obj(),
            get_ctx.into_obj(),
            with_fresh_macro_scope_pap().into_obj(),
        )
        .into_obj()
    });

    /// `instMonadQuotationParenthesizerM`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instMonadQuotationParenthesizerM",
        module = "Lean.PrettyPrinter.Parenthesizer"
    )]
    pub fn inst_monad_quotation_parenthesizer_m() -> Obj {
        INSTANCE.get().clone()
    }
}
