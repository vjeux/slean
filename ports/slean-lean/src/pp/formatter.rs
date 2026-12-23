//! Port of Lean v4.37.0's `src/Lean/PrettyPrinter/Formatter.lean` (Copyright Sebastian Ullrich,
//! Apache 2.0) on lean-obj's safe API, in `FormatterM` (lean-types' handle): the formatter's state
//! operations and its combinator formatters. Formatters are Lean closures (`Formatter :=
//! FormatterM Unit`), run with [`run`]. Traces go through slean-core's TraceM on the CoreM
//! underneath; `checkKind`, `categoryFormatterCore`, `format` and `parseToken` stay compiled for
//! now.

#![forbid(unsafe_code)]

use crate::core::rt::names::name as name_of;
use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi, FormatView};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoView, SubstringRaw, Syntax, SyntaxView,
};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::pretty_printer::formatter::{
    ContextApi as _, FormatterState, FormatterStateApi,
};
use lean_types::lean::syntax::{Traverser, TraverserApi};
use lean_types::monad::FormatterM;
use lean_types::prelude::*;

/// A formatter's result: Lean's `()`, or the exception it throws.
pub type FResult<T> = Result<T, Exception>;

fn unit() -> FResult<Obj> {
    Ok(Obj::boxed(0))
}

/// Runs a `Formatter` closure: a registered persistent one's body directly (`crate::pp::direct`),
/// any other through Lean's closure application.
pub fn run(m: &mut FormatterM<'_>, f: &Closure) -> FResult<Obj> {
    if let Some(d) = crate::pp::direct::formatter(f.as_obj()) {
        return d(m).map(|()| Obj::boxed(0));
    }
    f.call(m, Vec::new()).map_err(Exception::from_obj)
}

fn closure(o: &Obj) -> Closure {
    Closure::from_obj(o.clone())
}

// ---------------------------------------------------------------------------------------------
// The syntax traverser (`Syntax.MonadTraverser FormatterM`)

fn trav(m: &FormatterM<'_>) -> Traverser {
    m.with_state(|st| st.stx_trav().clone())
}

/// `Formatter.State`'s object fields, in order (`stxTrav`, `leadWord`, `stack`).
const STX_TRAV: usize = 0;
const STACK: usize = 2;

/// `{ st with f := g st.f }` for object field `i` of a `Formatter.State`, with the field taken
/// out of the (exclusive) state first, so that `g` updates an exclusive field in place, as
/// Lean's compiled `modify` does. A clone of the field (`st.stack().clone().push(f)`, or the
/// traverser read and set back around each move) made every push and every move copy the
/// whole stack or the current node's arguments: quadratic on large syntax
/// (perf/OPPORTUNITIES.md, `lake translate-config` of a 20,000-option file).
fn update_field<T: Value>(st: FormatterState, i: usize, g: impl FnOnce(T) -> T) -> FormatterState {
    let mut o = st.into_obj();
    {
        let mut fields = o.make_mut().expect("a Formatter.State");
        let v = T::from_obj(fields.take(i));
        fields.set(i, g(v).into_obj());
    }
    FormatterState::from_obj(o)
}

/// Moves the traverser with `g` (`Traverser.down`/`up`/`left`, pure functions) in place.
fn move_trav(m: &mut FormatterM<'_>, g: impl FnOnce(Traverser) -> Traverser) {
    m.state().update(|st| update_field(st, STX_TRAV, g));
}

/// `getCur`.
pub fn get_cur(m: &FormatterM<'_>) -> Syntax {
    m.with_state(|st| st.stx_trav().cur().clone())
}

/// `goDown idx`.
pub fn go_down(m: &mut FormatterM<'_>, idx: Nat) {
    move_trav(m, |t| crate::data::vocab::syntax::traverser_down(t, idx));
}

/// `goUp`.
pub fn go_up(m: &mut FormatterM<'_>) {
    move_trav(m, crate::data::vocab::syntax::traverser_up);
}

/// `goLeft`.
pub fn go_left(m: &mut FormatterM<'_>) {
    move_trav(m, crate::data::vocab::syntax::traverser_left);
}

pub fn args_len(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
}

// The names the formatters compare with on every call, built once (compiled code hoists them as
// closed terms; the coordinator's perf item, Dec 11).
static CHOICE_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&["choice"]));
static NULL_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&["null"]));
static IDENT_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&["ident"]));
#[allow(dead_code)]
static FOO_CAT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&["foo"]));
static RAW_STX_CAT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name(&["rawStx"]));
static INTERPOLATED_STR_LIT_KIND: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name(&["interpolatedStrLitKind"]));
static TRACE_FORMAT_BACKTRACK: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name(&["PrettyPrinter", "format", "backtrack"]));
static TRACE_FORMAT: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name(&["PrettyPrinter", "format"]));

// ---------------------------------------------------------------------------------------------
// The format stack

/// `getStack`.
pub fn get_stack(m: &FormatterM<'_>) -> LArray<Format> {
    m.with_state(|st| st.stack().clone())
}

/// `getStackSize`.
pub fn get_stack_size(m: &FormatterM<'_>) -> Nat {
    Nat::small(m.with_state(|st| st.stack().len()))
}

/// `setStack stack`.
pub fn set_stack(m: &mut FormatterM<'_>, stack: LArray<Format>) -> FResult<Obj> {
    m.state().update(|st| st.with_stack(stack));
    unit()
}

/// `push f`.
pub fn push(m: &mut FormatterM<'_>, f: Format) -> FResult<Obj> {
    m.state().update(|st| {
        update_field(st, STACK, |stack: LArray<Format>| stack.push(f)).with_is_ungrouped(false)
    });
    unit()
}

fn push_text(m: &mut FormatterM<'_>, s: LString) {
    push(m, Format::text(s)).expect("push does not throw");
}

/// `resetLeadWord`: no automatic whitespace between the next tokens.
pub fn reset_lead_word(m: &mut FormatterM<'_>) -> FResult<Obj> {
    m.state().update(|st| {
        st.with_lead_word(LString::new(""))
            .with_lead_word_ident(false)
    });
    unit()
}

/// `pushWhitespace f`.
pub fn push_whitespace(m: &mut FormatterM<'_>, f: Format) -> FResult<Obj> {
    push(m, f)?;
    m.state().update(|st| {
        st.with_lead_word(LString::new(""))
            .with_lead_word_ident(false)
            .with_is_ungrouped(false)
    });
    unit()
}

/// `pushLine`.
pub fn push_line(m: &mut FormatterM<'_>) -> FResult<Obj> {
    push_whitespace(m, Format::line())
}

/// `pushAlign force`.
pub fn push_align(m: &mut FormatterM<'_>, force: bool) -> FResult<Obj> {
    push_whitespace(m, Format::align(force))
}

/// `visitArgs x`: runs `x` at the right-most child of the current node, then moves left.
pub fn visit_args_with(
    m: &mut FormatterM<'_>,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    // `stx.getArgs.size - 1` in Nat: 0 when there are no arguments (read borrowed: a clone of
    // the current node kept across `x` would make the move down copy its arguments)
    let n = m.with_state(|st| args_len(st.stx_trav().cur()));
    go_down(m, Nat::small(n.saturating_sub(1)));
    x(m)?;
    go_up(m);
    go_left(m);
    unit()
}

/// `visitArgs x`.
pub fn visit_args(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    visit_args_with(m, |m| run(m, &closure(&x)))
}

/// `fold fn x`: runs `x`, then replaces the formats it pushed with `fn` of them. The stack is
/// shrunk and pushed in place (`(stack.shrink sp).push f`): only the formats `x` pushed are read.
fn fold_with(
    m: &mut FormatterM<'_>,
    f: impl FnOnce(&[Format]) -> Format,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    let sp = m.with_state(|st| st.stack().len());
    x(m)?;
    let mut pushed: Vec<Format> = Vec::new();
    m.state().update(|st| {
        update_field(st, STACK, |mut stack: LArray<Format>| {
            let sp = sp.min(stack.len());
            {
                let mut s = stack.make_mut();
                while s.len() > sp {
                    pushed.push(s.pop().expect("above sp"));
                }
            }
            stack
        })
    });
    pushed.reverse();
    let r = f(&pushed);
    m.state()
        .update(|st| update_field(st, STACK, |stack: LArray<Format>| stack.push(r)));
    unit()
}

/// `concat x`: the formats `x` pushed, concatenated (the stack is reversed: right to left).
pub fn concat_with(
    m: &mut FormatterM<'_>,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    fold_with(
        m,
        |fs| {
            fs.iter().fold(Format::nil(), |acc, f| {
                if is_nil(&acc) {
                    f.clone()
                } else {
                    Format::append(f.clone(), acc)
                }
            })
        },
        x,
    )
}

/// `concat x`.
pub fn concat(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    concat_with(m, |m| run(m, &closure(&x)))
}

fn is_nil(f: &Format) -> bool {
    matches!(f.view(), FormatView::Nil)
}

/// Applies `f` to the format on top of the stack (`st.stack.modify (st.stack.size - 1) f`), in
/// place.
fn modify_top(st: FormatterState, f: impl FnOnce(Format) -> Format) -> FormatterState {
    update_field(st, STACK, |mut stack: LArray<Format>| {
        if let Some(i) = stack.len().checked_sub(1) {
            let mut s = stack.make_mut();
            let top = s.take(i);
            s.set(i, f(top));
        }
        stack
    })
}

/// `Std.Format.getIndent` of the formatter's options.
fn ctx_indent(m: &FormatterM<'_>) -> Int {
    Int::of_nat(&crate::data::data::options::format_get_indent(
        m.ctx().options(),
    ))
}

/// `indent x indent?`.
pub fn indent_with(
    m: &mut FormatterM<'_>,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
    indent: Option<Int>,
) -> FResult<Obj> {
    concat_with(m, x)?;
    let indent = indent.unwrap_or_else(|| ctx_indent(m));
    m.state()
        .update(|st| modify_top(st, |f| Format::nest(indent, f)));
    unit()
}

/// `indent x indent?`.
pub fn indent(m: &mut FormatterM<'_>, x: Obj, indent: lean_types::Option<Int>) -> FResult<Obj> {
    let indent = indent.get().cloned();
    indent_with(m, |m| run(m, &closure(&x)), indent)
}

/// `fill x`.
pub fn fill(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    concat(m, x)?;
    m.state().update(|st| {
        modify_top(st, |f| Format::group(f, FlattenBehavior::Fill)).with_is_ungrouped(false)
    });
    unit()
}

/// `group x` with a Rust action.
pub fn group_with(
    m: &mut FormatterM<'_>,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    concat_with(m, x)?;
    m.state().update(|st| {
        modify_top(st, |f| Format::group(f, FlattenBehavior::AllOrNone)).with_is_ungrouped(false)
    });
    unit()
}

/// `group x`.
pub fn group(m: &mut FormatterM<'_>, x: Obj) -> FResult<Obj> {
    group_with(m, |m| run(m, &closure(&x)))
}

/// `withMaybeTag pos? x`: tags `x`'s output with the position, unless it is tagged already.
pub fn with_maybe_tag_with(
    m: &mut FormatterM<'_>,
    pos: Option<PosRaw>,
    x: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    match pos {
        Some(p) => {
            concat_with(m, x)?;
            m.state().update(|st| {
                modify_top(st, |f| {
                    if matches!(f.view(), FormatView::Tag { .. }) {
                        f
                    } else {
                        Format::tag(p.byte_idx().clone(), f)
                    }
                })
            });
            unit()
        }
        None => x(m),
    }
}

/// `withMaybeTag pos? x`.
pub fn with_maybe_tag(
    m: &mut FormatterM<'_>,
    pos: &lean_types::Option<PosRaw>,
    x: Obj,
) -> FResult<Obj> {
    with_maybe_tag_with(m, pos.get().cloned(), |m| run(m, &closure(&x)))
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

/// `p₁ <|> p₂` (`FormatterM.orElse`): runs `p₂` from `p₁`'s initial state when `p₁` backtracks.
pub fn or_else(
    m: &mut FormatterM<'_>,
    p1: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
    p2: impl FnOnce(&mut FormatterM<'_>) -> FResult<Obj>,
) -> FResult<Obj> {
    let s = m.get_state();
    match p1(m) {
        Err(e) if is_backtrack(&e) => {
            m.state().set(s);
            p2(m)
        }
        r => r,
    }
}

/// `orelse.formatter p1 p2`.
pub fn orelse_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    let stx = get_cur(m);
    if kind(&stx) == *CHOICE_KIND.get() {
        visit_args_with(m, |m| orelse_formatter(m, p1, p2))
    } else {
        or_else(m, |m| run(m, &closure(&p1)), |m| run(m, &closure(&p2)))
    }
}

/// `orelse.formatter p1 p2` over formatters given as Rust code (the generated formatters'
/// inline arguments: no closure object for either).
pub fn orelse_formatter_with(
    m: &mut FormatterM<'_>,
    p1: &dyn Fn(&mut FormatterM<'_>) -> FResult<()>,
    p2: &dyn Fn(&mut FormatterM<'_>) -> FResult<()>,
) -> FResult<()> {
    let stx = get_cur(m);
    if kind(&stx) == *CHOICE_KIND.get() {
        visit_args_with(m, |m| {
            orelse_formatter_with(m, p1, p2).map(|()| Obj::boxed(0))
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

/// `recover.formatter fmt`, `recover'.formatter fmt`, `withFn.formatter _ p`,
/// `withForbiddens.formatter _ p _`, `withoutInfo.formatter p`: the formatter itself.
pub fn id_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    run(m, &closure(&p))
}

/// `getExprPos? stx`: the position of synthetic source info.
pub fn get_expr_pos(stx: &Syntax) -> Option<PosRaw> {
    let info = match stx.view() {
        SyntaxView::Node { info, .. } => info.clone(),
        SyntaxView::Atom { info, .. } => info.clone(),
        SyntaxView::Ident { info, .. } => info.clone(),
        SyntaxView::Missing => return None,
    };
    source_info_get_expr_pos(&info)
}

/// `SourceInfo.getExprPos? info` (private): the position of synthetic source info.
pub fn source_info_get_expr_pos(info: &lean_types::init::prelude::SourceInfo) -> Option<PosRaw> {
    match info.view() {
        SourceInfoView::Synthetic { pos, .. } => Some(pos.clone()),
        _ => None,
    }
}

/// `withAntiquot.formatter antiP p`: `orelse.formatter antiP p`.
pub fn with_antiquot_formatter(m: &mut FormatterM<'_>, anti_p: Obj, p: Obj) -> FResult<Obj> {
    orelse_formatter(m, anti_p, p)
}

/// `withAntiquotSuffixSplice.formatter _ p suffix`.
pub fn with_antiquot_suffix_splice_formatter(
    m: &mut FormatterM<'_>,
    p: Obj,
    suffix: Obj,
) -> FResult<Obj> {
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

/// `tokenWithAntiquot.formatter p`.
pub fn token_with_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let stx = get_cur(m);
    if crate::data::vocab::syntax::is_token_antiquot(stx) {
        visit_args(m, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `categoryParser.formatter cat`.
pub fn category_parser_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    concat_with(m, |m| category_formatter_core(m, &cat))?;
    let ungrouped = m.with_state(|st| st.is_ungrouped());
    if !ungrouped {
        let indent = ctx_indent(m);
        m.state().update(|st| {
            modify_top(st, |f| {
                Format::group(Format::nest(indent, f), FlattenBehavior::Fill)
            })
        });
    }
    unit()
}

/// `categoryFormatter cat`: `fill <| indent <| categoryFormatterCore cat`.
pub fn category_formatter(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
    concat_with(m, |m| {
        indent_with(m, |m| category_formatter_core(m, &cat), None)
    })?;
    m.state().update(|st| {
        modify_top(st, |f| Format::group(f, FlattenBehavior::Fill)).with_is_ungrouped(false)
    });
    unit()
}

/// `parserOfStack.formatter offset _prec`.
pub fn parser_of_stack_formatter(m: &mut FormatterM<'_>, offset: &Nat) -> FResult<Obj> {
    // The traverser is read in a block: a clone alive across the formatter below would make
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
    crate::pp::for_kind::entries::formatter_for_kind_unsafe(m, kind(&stx)).map(|()| Obj::boxed(0))
}

/// The formatters that do nothing (`error.formatter`, `lookahead.formatter`, `checkPrec.formatter`,
/// ...): `pure ()`.
pub fn skip_formatter(_m: &mut FormatterM<'_>) -> FResult<Obj> {
    unit()
}

/// `andthen.formatter p1 p2`: `p2 *> p1` (the traversal runs right to left).
pub fn andthen_formatter(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
    run(m, &closure(&p2))?;
    run(m, &closure(&p1))
}

/// `node.formatter k p`.
pub fn node_formatter(m: &mut FormatterM<'_>, k: Name, p: Obj) -> FResult<Obj> {
    check_kind(m, &k)?;
    visit_args(m, p)
}

/// `trailingNode.formatter k _ _ p`.
pub fn trailing_node_formatter(m: &mut FormatterM<'_>, k: Name, p: Obj) -> FResult<Obj> {
    check_kind(m, &k)?;
    visit_args_with(m, |m| {
        run(m, &closure(&p))?;
        // The leading term, not produced by `p`: `categoryParser.formatter `foo` up to v4.36,
        // the category `categoryFormatterCore` recorded from v4.37 (spec 036 FR4).
        let cat = m.ctx().cat().clone();
        category_parser_formatter(m, cat)
    })
}

/// `pushNone.formatter`, `hygieneInfoNoAntiquot.formatter`: `goLeft`.
#[lean_obj::lean_export(
    "Lean.Syntax.MonadTraverser.goLeft._at_.Lean.PrettyPrinter.Formatter.visitArgs.spec_3",
    via = "Lean.PrettyPrinter.FormatterM",
    boxed
)]
pub fn go_left_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    go_left(m);
    unit()
}

/// `checkWsBefore.formatter`: a line break when a word is pending.
pub fn check_ws_before_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    if m.with_state(|st| st.lead_word().as_str() != "") {
        push_line(m)?;
    }
    unit()
}

/// `manyNoAntiquot.formatter p`, `many1NoAntiquot.formatter p`.
pub fn many_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let n = args_len(&get_cur(m));
    let p = closure(&p);
    visit_args_with(m, |m| {
        for _ in 0..n {
            run(m, &p)?;
        }
        unit()
    })
}

/// `optionalNoAntiquot.formatter p`.
pub fn optional_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let empty = args_len(&get_cur(m)) == 0;
    visit_args_with(m, |m| if empty { unit() } else { run(m, &closure(&p)) })
}

/// `many1Unbox.formatter p`.
pub fn many1_unbox_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    if kind(&get_cur(m)) == *NULL_KIND.get() {
        many_no_antiquot_formatter(m, p)
    } else {
        run(m, &closure(&p))
    }
}

/// `sepByNoAntiquot.formatter p pSep`, `sepBy1NoAntiquot.formatter`: from the last argument down.
pub fn sep_by_no_antiquot_formatter(m: &mut FormatterM<'_>, p: Obj, p_sep: Obj) -> FResult<Obj> {
    let n = args_len(&get_cur(m));
    let (p, p_sep) = (closure(&p), closure(&p_sep));
    visit_args_with(m, |m| {
        for i in (0..n).rev() {
            run(m, if i % 2 == 0 { &p } else { &p_sep })?;
        }
        unit()
    })
}

/// `interpolatedStr.formatter p`: literal chunks as text, the others with `p`.
pub fn interpolated_str_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let stx = get_cur(m);
    let chunks: Vec<Syntax> = match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    };
    let lit_kind = INTERPOLATED_STR_LIT_KIND.get().clone();
    let p = closure(&p);
    visit_args_with(m, |m| {
        for chunk in chunks.iter().rev() {
            match slean_init::core_data::init::meta::defs::syntax_is_lit_q(&lit_kind, chunk)
                .get()
                .cloned()
            {
                Some(s) => {
                    push_text(m, s);
                    go_left(m);
                }
                None => {
                    run(m, &p)?;
                }
            }
        }
        unit()
    })
}

// ---------------------------------------------------------------------------------------------
// Tokens

/// `Substring.Raw.trim`: without leading and trailing whitespace (`Char.isWhitespace`).
fn trim(ss: &SubstringRaw) -> (LString, usize, usize) {
    let s = ss.str().clone();
    let (b, e) = (
        ss.start_pos().byte_idx().to_small().unwrap_or(usize::MAX),
        ss.stop_pos().byte_idx().to_small().unwrap_or(usize::MAX),
    );
    let text = s.as_str();
    let sub = text.get(b..e).unwrap_or("");
    let start = b + (sub.len() - sub.trim_start_matches(is_whitespace).len());
    let stop = b + sub.trim_end_matches(is_whitespace).len();
    (s, start, stop.max(start))
}

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// Whether `s[b..e]` contains a newline (`Substring.Raw.contains _ '\n'`).
fn has_newline(s: &LString, b: usize, e: usize) -> bool {
    s.as_str().get(b..e).is_some_and(|t| t.contains('\n'))
}

/// `pushToken info tk ident`.
pub fn push_token(
    m: &mut FormatterM<'_>,
    info: SourceInfo,
    tk: LString,
    ident: bool,
) -> FResult<Obj> {
    // trailing whitespace and comments of the token
    if let SourceInfoView::Original { trailing, .. } = info.view() {
        let (s, start, stop) = trim(trailing);
        if start < stop {
            let (b, e) = (
                trailing
                    .start_pos()
                    .byte_idx()
                    .to_small()
                    .unwrap_or(usize::MAX),
                trailing
                    .stop_pos()
                    .byte_idx()
                    .to_small()
                    .unwrap_or(usize::MAX),
            );
            let pre_nl = has_newline(&s, b, start);
            let post_nl = has_newline(&s, stop, e);
            if post_nl {
                push_whitespace(m, Format::text(LString::new("\n")))?;
            } else if m.with_state(|st| !st.lead_word().as_str().is_empty()) {
                push_line(m)?;
            }
            push_text(m, LString::new(&s.as_str()[start..stop]));
            if pre_nl {
                push_whitespace(m, Format::text(LString::new("\n")))?;
            } else {
                push_line(m)?;
            }
        }
    }
    let (lead_word, lead_word_ident) =
        m.with_state(|st| (st.lead_word().as_str().to_owned(), st.lead_word_ident()));
    let t = tk.as_str().to_owned();
    let no_trailing_ws = t.trim_end_matches(is_ascii_ws).len() == t.len();
    let no_leading_ws = t.trim_start_matches(is_ascii_ws).len() == t.len();
    if !lead_word.is_empty() && no_trailing_ws {
        let table = m.ctx().table().clone();
        let insert_space = crate::pp::pp_hand::needs_token_separator(
            m.inner_mut(),
            &t,
            &lead_word,
            ident,
            lead_word_ident,
            table,
        )?;
        if !insert_space {
            push_text(m, tk.clone());
            let lw = if no_leading_ws {
                format!("{t}{lead_word}")
            } else {
                String::new()
            };
            m.state().update(|st| {
                st.with_lead_word(LString::new(&lw))
                    .with_lead_word_ident(ident)
            });
        } else {
            push_line(m)?;
            push_text(m, tk.clone());
            let lw = if no_leading_ws {
                t.clone()
            } else {
                String::new()
            };
            m.state().update(|st| {
                st.with_lead_word(LString::new(&lw))
                    .with_lead_word_ident(ident)
            });
        }
    } else {
        if lead_word.is_empty() {
            push_text(m, LString::new(t.trim_end_matches(is_ascii_ws)));
        } else if t.ends_with(' ') {
            push_line(m)?;
            push_text(m, LString::new(t.trim_end_matches(is_ascii_ws)));
        } else {
            // preserve special whitespace for tokens like ":=\n"
            push_text(m, tk.clone());
        }
        let lw = if no_leading_ws {
            t.clone()
        } else {
            String::new()
        };
        m.state().update(|st| {
            st.with_lead_word(LString::new(&lw))
                .with_lead_word_ident(ident)
        });
    }
    // leading whitespace and comments of the token
    if let SourceInfoView::Original { leading, .. } = info.view() {
        let (s, start, stop) = trim(leading);
        if start < stop {
            let (b, e) = (
                leading
                    .start_pos()
                    .byte_idx()
                    .to_small()
                    .unwrap_or(usize::MAX),
                leading
                    .stop_pos()
                    .byte_idx()
                    .to_small()
                    .unwrap_or(usize::MAX),
            );
            let pre_nl = has_newline(&s, b, start);
            let post_nl = has_newline(&s, stop, e);
            let opts_indent = Int::of_nat(&crate::data::data::options::format_get_indent(
                m.inner().ctx().to_cold().options(),
            ));
            let neg = opts_indent.neg();
            let text = s.as_str()[start..stop].to_owned();
            indent_with(
                m,
                |m| {
                    if post_nl {
                        push_whitespace(m, Format::text(LString::new("\n")))?;
                    } else {
                        push_line(m)?;
                    }
                    push_whitespace(m, Format::text(LString::new(&text)))?;
                    if pre_nl {
                        push_whitespace(m, Format::text(LString::new("\n")))?;
                    } else {
                        let ctk: String = text.chars().take_while(|c| !is_whitespace(*c)).collect();
                        m.state().update(|st| st.with_lead_word(LString::new(&ctk)));
                    }
                    unit()
                },
                Some(neg),
            )?;
        }
    }
    unit()
}

/// The whitespace `String.trimAscii*` removes.
fn is_ascii_ws(c: char) -> bool {
    c.is_ascii_whitespace()
}

/// `throwError m!"not an {what}: {stx}"`.
fn throw_not_a<T>(m: &mut FormatterM<'_>, what: &str, stx: &Syntax) -> FResult<T> {
    use crate::core::rt::message::{of_str, of_syntax};
    let msg = MessageData::compose(of_str(&format!("not an {what}: ")), of_syntax(stx));
    let msg = MessageData::compose(msg, of_str(""));
    crate::core::rt::monad_env::throw_error(m.inner_mut(), msg)
}

/// `identNoAntiquot.formatter`.
pub fn ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    check_kind(m, IDENT_KIND.get())?;
    let stx = get_cur(m);
    let SyntaxView::Ident { info, val, .. } = stx.view() else {
        return throw_not_a(m, "ident", &stx);
    };
    let (info, id) = (
        info.clone(),
        slean_init::core_data::init::prelude::name_simp_macro_scopes(val.clone()),
    );
    let table = m.ctx().table().clone();
    let is_token = token_table_contains_closure(table.into_obj());
    let s = slean_init::core_data::init::data::to_string::name::name_to_string_with_token(
        id, true, is_token,
    );
    with_maybe_tag_with(m, get_expr_pos(&stx), |m| push_token(m, info, s, true))?;
    go_left(m);
    unit()
}

/// `fun s => (table.find? s).isSome`, the closure compiled Lean builds in its specialization of
/// `Name.toStringWithToken` for this call.
fn token_table_contains_closure(table: Obj) -> Obj {
    paps::ident_is_token(table).into_obj()
}

mod paps {
    lean_obj::import! {
        pub pap fn ident_is_token(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Name_toStringWithToken___at___00Lean_PrettyPrinter_Formatter_identNoAntiquot_formatter_spec__0___lam__0___boxed" / 2;
    }
}

/// `rawIdentNoAntiquot.formatter`, `identEq.formatter _`.
pub fn raw_ident_no_antiquot_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    check_kind(m, IDENT_KIND.get())?;
    let stx = get_cur(m);
    let SyntaxView::Ident { info, val, .. } = stx.view() else {
        return throw_not_a(m, "ident", &stx);
    };
    let (info, s) = (
        info.clone(),
        slean_init::core_data::init::data::to_string::name::name_to_string(val.clone(), true),
    );
    with_maybe_tag_with(m, get_expr_pos(&stx), |m| push_token(m, info, s, true))?;
    go_left(m);
    unit()
}

/// `visitAtom k`.
pub fn visit_atom(m: &mut FormatterM<'_>, k: Name) -> FResult<Obj> {
    let stx = get_cur(m);
    if k != Name::anonymous() {
        check_kind(m, &k)?;
    }
    let atom = match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().next().cloned().unwrap_or_else(Syntax::missing)
        }
        _ => stx.clone(),
    };
    let SyntaxView::Atom { info, val } = atom.view() else {
        return throw_not_a(m, "atom", &stx);
    };
    push_token(m, info.clone(), val.clone(), false)?;
    go_left(m);
    unit()
}

// ---------------------------------------------------------------------------------------------
// Symbols

use lean_types::lean::message::{MessageData, MessageDataApi};

/// `throwBacktrack`.
pub fn throw_backtrack<T>() -> FResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

fn msg_text(s: &str) -> MessageData {
    crate::core::rt::message::of_format(Format::text(LString::new(s)))
}

fn msg_concat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| msg_text(""));
    it.fold(first, MessageData::compose)
}

/// `trace[PrettyPrinter.format.backtrack] "unexpected syntax '{format stx}', expected symbol
/// '{sym}'…"`, then `throwBacktrack`.
fn backtrack_unexpected(
    m: &mut FormatterM<'_>,
    stx: &Syntax,
    expected: &[&LString],
) -> FResult<Obj> {
    let cls = TRACE_FORMAT_BACKTRACK.get().clone();
    crate::core::rt::trace::trace(m.inner_mut(), &cls, || {
        let mut parts = vec![
            msg_text("unexpected syntax '"),
            crate::core::rt::message::of_format(
                slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    stx.clone(),
                    lean_types::Option::none(),
                    false,
                ),
            ),
            msg_text("', expected symbol '"),
        ];
        for (i, s) in expected.iter().enumerate() {
            if i > 0 {
                parts.push(msg_text("' or '"));
            }
            parts.push(msg_text(s.as_str()));
        }
        parts.push(msg_text("'"));
        msg_concat(parts)
    })?;
    throw_backtrack()
}

fn atom_info(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } => Some(info.clone()),
        _ => None,
    }
}

/// `symbolNoAntiquot.formatter sym`: the token, or a backtrack when the syntax is another one.
pub fn symbol_no_antiquot_formatter(m: &mut FormatterM<'_>, sym: LString) -> FResult<Obj> {
    let stx = get_cur(m);
    if slean_init::core_data::init::meta::defs::syntax_is_token(sym.clone(), stx.clone()) {
        // `isToken` holds only of atoms
        let info = atom_info(&stx).expect("isToken holds only of atoms");
        with_maybe_tag_with(m, get_expr_pos(&stx), |m| push_token(m, info, sym, false))?;
        go_left(m);
        unit()
    } else {
        backtrack_unexpected(m, &stx, &[&sym])
    }
}

/// `rawCh.formatter ch trailingWs`.
pub fn raw_ch_formatter(m: &mut FormatterM<'_>, ch: char, trailing_ws: bool) -> FResult<Obj> {
    if !trailing_ws {
        reset_lead_word(m)?;
    }
    let s = String::from(ch);
    symbol_no_antiquot_formatter(m, LString::new(&s))
}

/// `unicodeSymbolNoAntiquot.formatter sym asciiSym preserveForPP`.
pub fn unicode_symbol_no_antiquot_formatter(
    m: &mut FormatterM<'_>,
    sym: LString,
    ascii_sym: LString,
    preserve_for_pp: bool,
) -> FResult<Obj> {
    let stx = get_cur(m);
    let uses_unicode =
        slean_init::core_data::init::meta::defs::syntax_is_token(sym.clone(), stx.clone());
    let uses_ascii =
        slean_init::core_data::init::meta::defs::syntax_is_token(ascii_sym.clone(), stx.clone());
    if uses_unicode || uses_ascii {
        let info = atom_info(&stx).expect("isToken holds only of atoms");
        let opts = m.inner().ctx().to_cold().options().clone();
        let tk = if crate::pp::delab_options::get_pp_unicode(&opts)
            && (!preserve_for_pp || uses_unicode)
        {
            sym
        } else {
            ascii_sym
        };
        with_maybe_tag_with(m, get_expr_pos(&stx), |m| push_token(m, info, tk, false))?;
        go_left(m);
        unit()
    } else {
        backtrack_unexpected(m, &stx, &[&sym, &ascii_sym])
    }
}

/// Port entries of the symbol formatters.
pub mod entries2 {
    use super::*;

    /// `throwBacktrack`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.throwBacktrack", erased = [0], boxed, red_arg(void), red_arg_boxed)]
    pub fn throw_backtrack(_m: &mut FormatterM<'_>) -> FResult<Obj> {
        super::throw_backtrack()
    }
    /// `symbolNoAntiquot.formatter`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.symbolNoAntiquot.formatter",
        boxed,
        types(ret = "()")
    )]
    pub fn symbol_no_antiquot_formatter(m: &mut FormatterM<'_>, sym: LString) -> FResult<Obj> {
        super::symbol_no_antiquot_formatter(m, sym)
    }
    /// `nonReservedSymbolNoAntiquot.formatter`: `symbolNoAntiquot.formatter`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.nonReservedSymbolNoAntiquot.formatter",
        boxed,
        types(ret = "()")
    )]
    pub fn non_reserved_symbol_no_antiquot_formatter(
        m: &mut FormatterM<'_>,
        sym: LString,
    ) -> FResult<Obj> {
        super::symbol_no_antiquot_formatter(m, sym)
    }
    /// `rawCh.formatter`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.rawCh.formatter",
        boxed,
        types(ret = "()")
    )]
    pub fn raw_ch_formatter(m: &mut FormatterM<'_>, ch: char, trailing_ws: bool) -> FResult<Obj> {
        super::raw_ch_formatter(m, ch, trailing_ws)
    }
    /// `unicodeSymbolNoAntiquot.formatter`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.unicodeSymbolNoAntiquot.formatter",
        boxed,
        types(ret = "()")
    )]
    pub fn unicode_symbol_no_antiquot_formatter(
        m: &mut FormatterM<'_>,
        sym: LString,
        ascii_sym: LString,
        preserve_for_pp: bool,
    ) -> FResult<Obj> {
        super::unicode_symbol_no_antiquot_formatter(m, sym, ascii_sym, preserve_for_pp)
    }
}

/// `checkKind k`: a backtrack when the current node is of another kind.
pub fn check_kind(m: &mut FormatterM<'_>, k: &Name) -> FResult<Obj> {
    let stx = get_cur(m);
    let sk = kind(&stx);
    if *k != sk {
        let cls = TRACE_FORMAT_BACKTRACK.get().clone();
        crate::core::rt::trace::trace(m.inner_mut(), &cls, || {
            let n = |n: &Name| {
                crate::core::rt::message::of_format(Format::text(
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        n.clone(),
                        true,
                    ),
                ))
            };
            msg_concat(vec![
                msg_text("unexpected node kind '"),
                n(&sk),
                msg_text("', expected '"),
                n(k),
                msg_text("'"),
            ])
        })?;
        return throw_backtrack();
    }
    unit()
}

/// Port entries of `checkKind`.
pub mod entries3 {
    use super::*;

    /// `checkKind`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.checkKind", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn check_kind(m: &mut FormatterM<'_>, k: Name) -> FResult<Obj> {
        super::check_kind(m, &k)
    }
}

lean_obj::import! {
    /// `mkAntiquot.formatter' name kind anonymous isPseudoKind`, as the closure compiled code
    /// builds.
    pap fn mk_antiquot_formatter_pap(name: Obj, kind: Obj, anonymous: Obj, is_pseudo_kind: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_mkAntiquot_formatter_x27___boxed" / 9;
    /// `formatterForKind k`, as the closure compiled code builds.
    pap fn formatter_for_kind_pap(k: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_formatterForKindUnsafe___boxed" / 6;
    /// `push f *> goLeft` (`categoryFormatterCore`'s formatter of raw syntax), as compiled code
    /// builds it over the formatted syntax.
    pap fn push_go_left_pap(f: Obj) -> Closure = "l_Lean_PrettyPrinter_Formatter_categoryFormatterCore___lam__1___boxed" / 6;
}

/// `categoryFormatterCore cat`: the antiquotation formatter, else the node kind's formatter, with
/// `cat` recorded in the context (`withReader ({ · with cat })`) for `trailingNode.formatter`'s
/// leading term.
pub fn category_formatter_core(m: &mut FormatterM<'_>, cat: &Name) -> FResult<Obj> {
    let ctx = m.ctx().clone().with_cat(cat.clone());
    let mut m2 = m.rebind(&ctx);
    category_formatter_core_body(&mut m2, cat)
}

/// `categoryFormatterCore cat`'s body (under its `withReader`).
fn category_formatter_core_body(m: &mut FormatterM<'_>, cat: &Name) -> FResult<Obj> {
    m.state()
        .update(|st| st.with_must_be_grouped(true).with_is_ungrouped(false));
    let stx = get_cur(m);
    let cls = TRACE_FORMAT.get().clone();
    crate::core::rt::trace::trace(m.inner_mut(), &cls, || {
        let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            stx.clone(),
            lean_types::Option::none(),
            false,
        );
        MessageData::compose(
            msg_text("formatting "),
            crate::data::vocab::message::indent_d(crate::core::rt::message::of_format(f)),
        )
    })?;
    if kind(&stx) == *CHOICE_KIND.get() {
        // only the last choice is formatted
        visit_args_with(m, |m| {
            let k = kind(&get_cur(m));
            crate::pp::for_kind::entries::formatter_for_kind_unsafe(m, k).map(|()| Obj::boxed(0))
        })?;
    } else {
        let s =
            slean_init::core_data::init::data::to_string::name::name_to_string(cat.clone(), true);
        let anti = mk_antiquot_formatter_pap(
            s.into_obj(),
            cat.clone().into_obj(),
            Obj::boxed(1),
            Obj::boxed(1),
        );
        let p = if *cat == *RAW_STX_CAT.get() {
            let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                stx.clone(),
                lean_types::Option::none(),
                false,
            );
            push_go_left_pap(f.into_obj())
        } else {
            formatter_for_kind_pap(kind(&stx).into_obj())
        };
        orelse_formatter(m, anti.into_obj(), p.into_obj())?;
    }
    // `modify fun st => { st with mustBeGrouped := true, isUngrouped := !st.mustBeGrouped }`
    m.state().update(|st| {
        let grouped = st.must_be_grouped();
        st.with_must_be_grouped(true).with_is_ungrouped(!grouped)
    });
    unit()
}

/// Port entries of `categoryFormatterCore`.
pub mod entries4 {
    use super::*;

    /// `categoryFormatterCore`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.categoryFormatterCore",
        boxed,
        types(ret = "()")
    )]
    pub fn category_formatter_core(m: &mut FormatterM<'_>, cat: Name) -> FResult<Obj> {
        super::category_formatter_core(m, &cat)
    }
}

// ---------------------------------------------------------------------------------------------
// Running a formatter (Formatter.lean: format)

use crate::core::rt::monad_env::throw_error as throw_error_core;

fn backtrack_idx() -> usize {
    crate::lean_globals::lean::pretty_printer::basic::BACKTRACK_EXCEPTION_ID
        .get()
        .idx()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `format formatter stx`: runs the formatter (a compiled `Formatter` closure, under `concat`) over
/// `stx`; the result is filled, and cut to its first line under `pp.oneline`.
pub fn format(
    m: &mut lean_types::monad::CoreM<'_>,
    formatter: &Obj,
    stx: Syntax,
) -> FResult<Format> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::pretty_printer::formatter::{
        Context, ContextApi, FormatterState, FormatterStateApi,
    };
    let cls = name_of(&["PrettyPrinter", "format", "input"]);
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
    let options = crate::env::core_m_ops::checked_options(m.ctx());
    let table = crate::parser::safe::entries2::get_token_table(m.env());
    // spec 036 FR4: v4.37's `Formatter.Context` gains `cat` (`Name.anonymous` in `{ table, options }`).
    let ctx = Context::mk(
        options.clone(),
        table,
        lean_types::init::prelude::Name::anonymous(),
    );
    let init = FormatterState::mk(
        crate::data::vocab::syntax::traverser_from_syntax(stx),
        LString::new(""),
        false,
        false,
        true,
        LArray::new(),
    );
    lean_obj::except::catch_internal_id(
        m,
        backtrack_idx(),
        |m| {
            use lean_obj::monad::MonadHandle;
            let (r, st) = lean_obj::monad::Layer::run(&ctx, init, m.reborrow(), |fm| {
                concat(&mut fm.reborrow(), formatter.clone())
            });
            r?;
            let mut f = st
                .stack()
                .iter()
                .next()
                .cloned()
                .unwrap_or_else(|| Format::nil());
            if crate::pp::delab_options::get_bool(&options, &name_of(&["pp", "oneline"]), false) {
                let width = crate::core::rt::options::get_nat(
                    &options,
                    &name_of(&["format", "width"]),
                    120,
                );
                f = crate::pp::formatter::one_line_pretty(f, &width);
            }
            Ok(slean_init::core_data::init::data::format::basic::fill(f))
        },
        |m, _| {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("format: uncaught backtrack exception"),
            );
            throw_error_core(m, msg).map(Format::from_obj)
        },
    )
}

/// Port entries of `format`.
pub mod entries5 {
    use super::*;

    /// `format`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.format", boxed)]
    pub fn format(
        m: &mut lean_types::monad::CoreM<'_>,
        formatter: Obj,
        stx: Syntax,
    ) -> FResult<Format> {
        super::format(m, &formatter, stx)
    }
}

mod format_paps {
    lean_obj::import! {
        /// `categoryFormatter cat`, as a `Formatter` closure.
        pub pap fn category_formatter(cat: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_PrettyPrinter_Formatter_categoryFormatter___boxed" / 6;
    }
}

/// `formatCategory cat stx`.
pub fn format_category(
    m: &mut lean_types::monad::CoreM<'_>,
    cat: Name,
    stx: Syntax,
) -> FResult<Format> {
    let f = format_paps::category_formatter(cat.into_obj());
    format(m, &f.into_obj(), stx)
}

/// Port entries of `formatCategory` and its instances.
pub mod entries6 {
    use super::*;

    /// `formatCategory`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.formatCategory", boxed)]
    pub fn format_category(
        m: &mut lean_types::monad::CoreM<'_>,
        cat: Name,
        stx: Syntax,
    ) -> FResult<Format> {
        super::format_category(m, cat, stx)
    }
    /// `formatTerm`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.formatTerm", boxed)]
    pub fn format_term(m: &mut lean_types::monad::CoreM<'_>, stx: Syntax) -> FResult<Format> {
        super::format_category(m, name_of(&["term"]), stx)
    }
    /// `formatTactic`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.formatTactic", boxed)]
    pub fn format_tactic(m: &mut lean_types::monad::CoreM<'_>, stx: Syntax) -> FResult<Format> {
        super::format_category(m, name_of(&["tactic"]), stx)
    }
    /// `formatCommand`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.formatCommand", boxed)]
    pub fn format_command(m: &mut lean_types::monad::CoreM<'_>, stx: Syntax) -> FResult<Format> {
        super::format_category(m, name_of(&["command"]), stx)
    }
}

// ---------------------------------------------------------------------------------------------
// Formatter.fold, Formatter.registerAlias

/// `fold fn x`: the formats `x` pushed, replaced by `fn` of them.
pub fn fold(m: &mut FormatterM<'_>, f: Obj, x: Obj) -> FResult<Obj> {
    fold_with(
        m,
        |fs| {
            Format::from_obj(Closure::from_obj(f).apply1(LArray::from_vec(fs.to_vec()).into_obj()))
        },
        |m| run(m, &closure(&x)),
    )
}

/// `registerAlias aliasName v`: `Parser.registerAliasCore formatterAliasesRef aliasName v`.
pub fn register_alias(
    alias_name: Name,
    v: lean_types::lean::parser::extension::AliasValue<Obj>,
) -> Result<(), lean_types::init::system::io_error::Error> {
    crate::parser::safe::extension::alias_entries::register_alias_core(
        crate::lean_globals::lean::pretty_printer::formatter::FORMATTER_ALIASES_REF.get(),
        alias_name,
        v,
    )
    .map(|_| ())
}

/// Port entries of `fold` and `registerAlias`.
pub mod entries7 {
    use super::*;

    /// `Formatter.fold`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.fold", boxed, types(ret = "()"))]
    pub fn fold(m: &mut FormatterM<'_>, f: Obj, x: Obj) -> FResult<Obj> {
        super::fold(m, f, x)
    }
    /// `Formatter.registerAlias`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.registerAlias", io, boxed)]
    pub fn register_alias(
        alias_name: Name,
        v: lean_types::lean::parser::extension::AliasValue<Obj>,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::register_alias(alias_name, v)
    }
}

/// `0 - n` of a natural number (`(0:Int) - Std.Format.getIndent opts`).
fn neg_nat(n: &Nat) -> Int {
    let i = Int::of_nat(n);
    match i.parts() {
        Some((_, mag)) => Int::from_parts(true, mag),
        None => Int::from_i64(-i.to_small().unwrap_or(0)),
    }
}

/// `Lean.ppDedent.formatter p` (`src/Lean/Parser/Extra.lean`): `p` indented by minus the
/// options' indentation.
#[lean_obj::lean_export("Lean.ppDedent.formatter", boxed, types(ret = "()"))]
pub fn pp_dedent_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    let n = {
        use crate::core::rt::core_m::CoreOps as _;
        crate::data::data::options::format_get_indent(m.inner().options())
    };
    indent_with(m, |m| run(m, &closure(&p)), Some(neg_nat(&n)))
}

/// `Lean.ppAllowUngrouped.formatter`: `modify ({ · with mustBeGrouped := false })`.
#[lean_obj::lean_export("Lean.ppAllowUngrouped.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn pp_allow_ungrouped_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    m.state().update(|st| st.with_must_be_grouped(false));
    unit()
}

/// `Lean.ppDedentIfGrouped.formatter p`: `p`, its output nested by minus the indentation unless
/// it is ungrouped.
#[lean_obj::lean_export("Lean.ppDedentIfGrouped.formatter", boxed, types(ret = "()"))]
pub fn pp_dedent_if_grouped_formatter(m: &mut FormatterM<'_>, p: Obj) -> FResult<Obj> {
    concat(m, p)?;
    let n = {
        use crate::core::rt::core_m::CoreOps as _;
        crate::data::data::options::format_get_indent(m.inner().options())
    };
    let ungrouped = m.with_state(|st| st.is_ungrouped());
    if !ungrouped {
        let indent = neg_nat(&n);
        m.state().update(|st| {
            // `st.stack.modify (st.stack.size - 1) (·.nest (0 - indent))`
            modify_top(st, |f| Format::nest(indent, f))
        });
    }
    unit()
}

/// `Lean.ppHardLineUnlessUngrouped.formatter`: a line break when ungrouped, else a hard newline
/// (`ppLine.formatter`).
#[lean_obj::lean_export("Lean.ppHardLineUnlessUngrouped.formatter", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn pp_hard_line_unless_ungrouped_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    if m.with_state(|st| st.is_ungrouped()) {
        push_line(m)
    } else {
        // `ppLine.formatter`, through its symbol (generated with the parser modules' formatters)
        crate::grammar::gen_pp::extra::lean_pp_line_formatter(m)?;
        unit()
    }
}

// The `Coe _ (AliasValue α)` instances of the formatters and parenthesizers (built here, spec 002
// FR16): native closures of their ported lambdas (`alias_lam_entries`), never Rust closures
// (attributes and extensions hold them, and snapshots compact those).
lean_obj::import! {
    pap fn coe_formatter_const_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Formatter_instCoeFormatterAliasValue___lam__0" / 1;
    pap fn coe_formatter_unary_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Formatter_instCoeForallFormatterAliasValue___lam__0" / 1;
    pap fn coe_formatter_binary_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Formatter_instCoeForallForallFormatterAliasValue___lam__0" / 1;
    pap fn coe_parenthesizer_const_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instCoeParenthesizerAliasValue___lam__0" / 1;
    pap fn coe_parenthesizer_unary_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instCoeForallParenthesizerAliasValue___lam__0" / 1;
    pap fn coe_parenthesizer_binary_pap() -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Parenthesizer_instCoeForallForallParenthesizerAliasValue___lam__0" / 1;
}

/// `Formatter.instCoeFormatterAliasValue` (`src/Lean/PrettyPrinter/Formatter.lean`): `coe :=
/// AliasValue.const`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.instCoeFormatterAliasValue",
    module = "Lean.PrettyPrinter.Formatter"
)]
pub fn inst_coe_formatter_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_formatter_const_pap())
}
/// `Formatter.instCoeForallFormatterAliasValue`: `coe := AliasValue.unary`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.instCoeForallFormatterAliasValue",
    module = "Lean.PrettyPrinter.Formatter"
)]
pub fn inst_coe_forall_formatter_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_formatter_unary_pap())
}
/// `Formatter.instCoeForallForallFormatterAliasValue`: `coe := AliasValue.binary`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Formatter.instCoeForallForallFormatterAliasValue",
    module = "Lean.PrettyPrinter.Formatter"
)]
pub fn inst_coe_forall_forall_formatter_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_formatter_binary_pap())
}
/// `Parenthesizer.instCoeParenthesizerAliasValue` (`src/Lean/PrettyPrinter/Parenthesizer.lean`):
/// `coe := AliasValue.const`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Parenthesizer.instCoeParenthesizerAliasValue",
    module = "Lean.PrettyPrinter.Parenthesizer"
)]
pub fn inst_coe_parenthesizer_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_parenthesizer_const_pap())
}
/// `Parenthesizer.instCoeForallParenthesizerAliasValue`: `coe := AliasValue.unary`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Parenthesizer.instCoeForallParenthesizerAliasValue",
    module = "Lean.PrettyPrinter.Parenthesizer"
)]
pub fn inst_coe_forall_parenthesizer_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_parenthesizer_unary_pap())
}
/// `Parenthesizer.instCoeForallForallParenthesizerAliasValue`: `coe := AliasValue.binary`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.Parenthesizer.instCoeForallForallParenthesizerAliasValue",
    module = "Lean.PrettyPrinter.Parenthesizer"
)]
pub fn inst_coe_forall_forall_parenthesizer_alias_value() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_parenthesizer_binary_pap())
}

/// The `AliasValue` constructors those instances' lambdas apply (`instCoe…AliasValue._lam_0`).
pub mod alias_lam_entries {
    use lean_obj::Obj;
    use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};

    /// `AliasValue.const p`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instCoeParenthesizerAliasValue._lam_0"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.instCoeFormatterAliasValue._lam_0")]
    pub fn alias_const(p: Obj) -> Obj {
        <AliasValue<Obj> as AliasValueApi<Obj>>::r#const(p).into_obj()
    }
    /// `AliasValue.unary p`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instCoeForallParenthesizerAliasValue._lam_0"
    )]
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.instCoeForallFormatterAliasValue._lam_0")]
    pub fn alias_unary(p: Obj) -> Obj {
        <AliasValue<Obj> as AliasValueApi<Obj>>::unary(p).into_obj()
    }
    /// `AliasValue.binary p`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Parenthesizer.instCoeForallForallParenthesizerAliasValue._lam_0"
    )]
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.instCoeForallForallFormatterAliasValue._lam_0"
    )]
    pub fn alias_binary(p: Obj) -> Obj {
        <AliasValue<Obj> as AliasValueApi<Obj>>::binary(p).into_obj()
    }
}

/// `Lean.Parser.Command.commentBody.formatter` (src/Lean/Parser/Term.lean, wired from
/// slean-grammar): the comment's text printed with the whitespace that separates it from the
/// closing delimiter (its trailing whitespace in the source, else one space), then a line break.
#[lean_obj::lean_export("Lean.Parser.Command.commentBody.formatter", boxed, types(ret = "()"))]
pub fn comment_body_formatter(m: &mut FormatterM<'_>) -> FResult<Obj> {
    let k = ["Lean", "Parser", "Command", "commentBody"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    check_kind(m, &k)?;
    visit_args_with(m, |m| {
        visit_atom(m, Name::str(Name::anonymous(), LString::new("-/")))?;
        let stx = get_cur(m);
        let SyntaxView::Atom { info, val } = stx.view() else {
            use crate::core::rt::trace::TraceM as _;
            let msg = MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "not an atom: ",
                )),
                crate::core::rt::message::of_syntax(&stx),
            );
            let r = m.inner().ctx().r#ref().clone();
            let msg = m.inner_mut().add_message_context(msg)?;
            return Err(Exception::error(r, msg));
        };
        let ws = match info.view() {
            SourceInfoView::Original { trailing, .. } => {
                let (b, e) = (
                    trailing.start_pos().byte_idx().to_small().unwrap_or(0),
                    trailing.stop_pos().byte_idx().to_small().unwrap_or(0),
                );
                trailing.str().as_str().get(b..e).unwrap_or("").to_string()
            }
            _ => " ".to_string(),
        };
        let tk = LString::new(&format!("{}{ws}", val.as_str()));
        push_token(m, info.clone(), tk, false)?;
        go_left(m);
        push_line(m)
    })
}

// ----- `OneLine.pretty` (src/Lean/PrettyPrinter/Formatter.lean) -----

/// `OneLine.continuation`.
const ONE_LINE_CONTINUATION: &str = " [...]";

/// The fields of a `OneLine.State` (`line`, `column`, `tags`).
fn one_line_state(st: &Obj) -> (Format, Nat, lean_types::List<Obj>) {
    let c = st.ctor().expect("OneLine.State");
    (
        Format::from_obj(c.field(0).clone()),
        Nat::from_obj(c.field(1).clone()),
        lean_types::List::<Obj>::from_obj(c.field(2).clone()),
    )
}

fn one_line_mk_state(line: Format, column: Nat, tags: lean_types::List<Obj>) -> Obj {
    Obj::new_ctor(0, [line.into_obj(), column.into_obj(), tags.into_obj()], 0).finish()
}

/// `EStateM.Result.ok a s` / `.error e s`.
fn estate_result(ok: bool, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(if ok { 0 } else { 1 }, [a, s], 0).finish()
}

/// `tags.foldl (init := line) fun acc (t, line') => line'.append (acc.tag t)`.
fn one_line_close_tags(line: Format, tags: &[Obj]) -> Format {
    tags.iter().fold(line, |acc, p| {
        let c = p.ctor().expect("a (Nat × Format) pair");
        let t = Nat::from_obj(c.field(0).clone());
        let line2 = Format::from_obj(c.field(1).clone());
        Format::append(line2, Format::tag(t, acc))
    })
}

/// `instance : Std.Format.MonadPrettyFormat OneLine.M` (`EStateM Unit State`): output up to the
/// first line break, then `throw ()`.
fn one_line_monad_pretty_format() -> lean_types::init::data::format::basic::MonadPrettyFormat<Obj> {
    use lean_types::init::data::format::basic::{MonadPrettyFormat, MonadPrettyFormatApi as _};
    let push_output = Closure::from_fn_with(vec![], 2, move |_, a| {
        let s = LString::from_obj(a[0].clone());
        let (line, column, tags) = one_line_state(&a[1]);
        let text = |s: &str| Format::text(LString::new(s));
        match s.as_str().find('\n') {
            Some(i) => {
                // `trimAsciiEnd`: `Char.isWhitespace` (space, tab, CR, LF)
                let head = s.as_str()[..i].trim_end_matches([' ', '\t', '\r', '\n']);
                let line = Format::append(line, text(&format!("{head}{ONE_LINE_CONTINUATION}")));
                estate_result(false, Obj::boxed(0), one_line_mk_state(line, column, tags))
            }
            None => {
                let n = s.as_str().chars().count() as u64;
                let line = Format::append(line, text(s.as_str()));
                let column = column.add(&Nat::from_u64(n));
                estate_result(true, Obj::boxed(0), one_line_mk_state(line, column, tags))
            }
        }
    });
    let push_newline = Closure::from_fn_with(vec![], 2, move |_, a| {
        let (line, column, tags) = one_line_state(&a[1]);
        let line = Format::append(line, Format::text(LString::new(ONE_LINE_CONTINUATION)));
        estate_result(false, Obj::boxed(0), one_line_mk_state(line, column, tags))
    });
    let curr_column = Closure::from_fn_with(vec![], 1, |_, a| {
        let (_, column, _) = one_line_state(&a[0]);
        estate_result(true, column.into_obj(), a[0].clone())
    });
    let start_tag = Closure::from_fn_with(vec![], 2, |_, a| {
        let (line, column, tags) = one_line_state(&a[1]);
        let pair = Obj::new_ctor(0, [a[0].clone(), line.into_obj()], 0).finish();
        let st = one_line_mk_state(Format::nil(), column, lean_types::List::cons(pair, tags));
        estate_result(true, Obj::boxed(0), st)
    });
    let end_tags = Closure::from_fn_with(vec![], 2, |_, a| {
        let num = Nat::from_obj(a[0].clone())
            .to_u64()
            .map_or(usize::MAX, |n| n as usize);
        let (line, column, tags) = one_line_state(&a[1]);
        let all: Vec<Obj> = tags.iter().cloned().collect();
        let k = num.min(all.len());
        let acc = one_line_close_tags(line, &all[..k]);
        let rest = lean_types::List::from_vec(all[k..].to_vec());
        estate_result(true, Obj::boxed(0), one_line_mk_state(acc, column, rest))
    });
    MonadPrettyFormat::mk(
        push_output.into_obj(),
        push_newline.into_obj(),
        curr_column.into_obj(),
        start_tag.into_obj(),
        end_tags.into_obj(),
    )
}

/// `OneLine.pretty f width`: `Std.Format.prettyM f width` in `OneLine.M` from `{}`, the final
/// line with the open tags closed.
#[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.pretty", boxed)]
pub fn one_line_pretty(f: Format, width: &Nat) -> Format {
    let m: Obj = slean_init::core_data::init::data::format::basic::pretty_m(
        f,
        width.clone(),
        Nat::small(0),
        slean_init::core_data::init::prelude::e_state_m_inst_monad(),
        one_line_monad_pretty_format(),
    );
    let init = one_line_mk_state(Format::nil(), Nat::small(0), lean_types::List::nil());
    let r = Closure::from_obj(m).apply1(init);
    let s = r.ctor().expect("EStateM.Result").field(1).clone();
    let (line, _, tags) = one_line_state(&s);
    let all: Vec<Obj> = tags.iter().cloned().collect();
    one_line_close_tags(line, &all)
}

/// Port entries of `FormatterM.orElse`, its `OrElse` instance and `OneLine.continuation`
/// (Lean source: src/Lean/PrettyPrinter/Formatter.lean; elab-decl: the module whole).
pub mod entries_or_else {
    use super::*;

    /// `FormatterM.orElse p₁ p₂`: `p₂ ()` from `p₁`'s initial state when `p₁` backtracks.
    #[lean_obj::lean_export("Lean.PrettyPrinter.FormatterM.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn formatter_m_or_else(m: &mut FormatterM<'_>, p1: Obj, p2: Obj) -> FResult<Obj> {
        or_else(
            m,
            |m| run(m, &closure(&p1)),
            |m| {
                let p = Closure::cast_ref(&p2).apply1(Obj::boxed(0));
                run(m, &closure(&p))
            },
        )
    }

    lean_obj::import! {
        /// `FormatterM.orElse` (its type argument given).
        pap fn formatter_m_or_else_pap(alpha: Obj) -> Closure =
            "l_Lean_PrettyPrinter_FormatterM_orElse___boxed" / 8;
    }

    static INST_OR_ELSE: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| formatter_m_or_else_pap(Obj::boxed(0)).into_obj());

    /// `instOrElseFormatterM`: `⟨FormatterM.orElse⟩` (one closure for every result type, built
    /// once, spec 002 FR16).
    #[lean_obj::lean_export("Lean.PrettyPrinter.instOrElseFormatterM", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_or_else_formatter_m() -> Obj {
        INST_OR_ELSE.get().clone()
    }

    static CONTINUATION: lean_obj::LeanLazy<LString> =
        lean_obj::LeanLazy::new(|| LString::new(" [...]"));

    /// `OneLine.continuation`: `" [...]"`.
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.OneLine.continuation",
        module = "Lean.PrettyPrinter.Formatter"
    )]
    pub fn one_line_continuation() -> LString {
        CONTINUATION.get().clone()
    }

    /// `SourceInfo.getExprPos? info` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.Formatter.SourceInfo.getExprPos?",
        boxed
    )]
    pub fn source_info_get_expr_pos(
        info: &lean_types::init::prelude::SourceInfo,
    ) -> lean_types::Option<PosRaw> {
        lean_types::Option::from_option(super::source_info_get_expr_pos(info))
    }
}

/// Compiled lambdas of the formatter that the ports keep paps of, as entries.
pub mod lam_entries {
    use super::*;

    /// `identNoAntiquot.formatter`'s `isToken` (in its `Name.toStringWithToken` specialization's
    /// `_lam_0`): `(tokens.find? s).isSome`.
    #[lean_obj::lean_export(
        "Lean.Name.toStringWithToken._at_.Lean.PrettyPrinter.Formatter.identNoAntiquot.formatter.spec_0._lam_0",
        boxed
    )]
    pub fn ident_is_token(tokens: &Obj, s: &Obj) -> u8 {
        let tokens = lean_types::lean::data::trie::Trie::<Obj>::cast_ref(tokens);
        crate::data::data::trie::find_q(tokens, lean_obj::LString::cast_ref(s))
            .get()
            .is_some() as u8
    }

    /// `categoryFormatterCore`'s `push f *> goLeft` (its `_lam_1`).
    #[lean_obj::lean_export(
        "Lean.PrettyPrinter.Formatter.categoryFormatterCore._lam_1",
        via = "Lean.PrettyPrinter.FormatterM",
        boxed
    )]
    pub fn push_go_left(m: &mut FormatterM<'_>, f: Obj) -> FResult<Obj> {
        push(m, Format::from_obj(f))?;
        go_left(m);
        Ok(Obj::boxed(0))
    }
}
