//! Port of Lean v4.37.0's `src/Lean/Elab/InfoTree/Util.lean` (Copyright Wojciech Nawrocki, Apache
//! 2.0): info-tree traversals (visits, folds, deepest nodes), positions of info nodes, hover and
//! goal queries, in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! The pure traversals run Lean's `visitM`/`foldInfo` at `Id` directly: their closure arguments
//! are applied in the order compiled Lean applies them. The `[Monad m]`-generic traversals
//! (`visitM`, `visitM'`, `collectNodesBottomUpM`, `deepestNodesM`, `foldInfoM`,
//! `collectTermInfoM`, `hoverableInfoAtM?`) build their computations through the monad's
//! dictionary, with the binds compiled Lean runs.

use super::basic::{
    Trees, apply_bool, completion_info_lctx, empty_lctx, info_stx, merge_into_outer_q, pa_find_map,
    pa_for_each, panic_at, to_elab_info_q, update_context_q,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatView};
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    CompletionInfo, ContextInfo, Info, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::elab::info_tree::util::{GoalsAtResult, HoverableInfoPrio, InfoWithCtx};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::syntax::Range;
use lean_types::lean::util::pp_ext::FormatWithInfos;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::TreeMapExt;
use std::cmp::Ordering;

use crate::core::rt::names::name as mk_name;

static EVAL_WITH_ANNOTATE_STATE: LeanLazy<Name> =
    LeanLazy::new(|| mk_name(&["Lean", "Elab", "Tactic", "evalWithAnnotateState"]));
static TERM_APP: LeanLazy<Name> = LeanLazy::new(|| mk_name(&["Lean", "Parser", "Term", "app"]));
static BY_TACTIC: LeanLazy<Name> =
    LeanLazy::new(|| mk_name(&["Lean", "Parser", "Term", "byTactic"]));

// ----- Traversals at `Id` -----

/// `InfoTree.visitM.go` at `Id` with the default `preNode` (children always visited): the
/// surrounding context merged on the way down, `post` applied bottom-up to each node with its
/// children's results; a node outside any context panics (Lean's message) and gives `none`.
fn visit<A>(
    post: &mut impl FnMut(&ContextInfo, &Info, &Trees, Vec<Option<A>>) -> A,
    ctx: LOption<ContextInfo>,
    t: &InfoTree,
) -> Option<A> {
    match t.view() {
        InfoTreeView::Context { i, t } => visit(post, merge_into_outer_q(i.clone(), ctx), t),
        InfoTreeView::Node { i, children } => {
            let Some(c) = ctx.get() else {
                panic_at(
                    "Lean.Elab.InfoTree.Util",
                    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go",
                    65,
                    21,
                    "unexpected context-free info tree node",
                    LOption::<Obj>::none(),
                );
                return None;
            };
            let c = c.clone();
            let child_ctx = update_context_q(ctx, i);
            let mut rs = Vec::new();
            pa_for_each(children, |child| {
                rs.push(visit(post, child_ctx.clone(), child))
            });
            Some(post(&c, i, children, rs))
        }
        _ => None,
    }
}

/// `(as.filterMap id).flatten`: the children's lists, concatenated.
fn concat<T: Value>(rs: Vec<Option<List<T>>>) -> Vec<T> {
    rs.into_iter()
        .flatten()
        .flat_map(|l| l.iter().cloned().collect::<Vec<_>>())
        .collect()
}

/// `InfoTree.collectNodesBottomUp p i`: `p ctx info children results` bottom-up, `results` the
/// concatenation of the children's.
#[lean_obj::lean_export("Lean.Elab.InfoTree.collectNodesBottomUp", erased = [0], red_arg(x1, x2))]
pub fn collect_nodes_bottom_up(p: Obj, i: InfoTree) -> List<Obj> {
    let p = Closure::cast_ref(&p);
    let r = visit(
        &mut |ctx, info, cs, rs| {
            let rs = List::from_vec(concat(rs));
            List::<Obj>::from_obj(p.apply4(
                ctx.clone().into_obj(),
                info.clone().into_obj(),
                cs.clone().into_obj(),
                rs.into_obj(),
            ))
        },
        LOption::none(),
        &i,
    );
    r.unwrap_or_else(List::nil)
}

/// `InfoTree.deepestNodes p infoTree`: for each branch, the deepest node where `p` gives a value.
#[lean_obj::lean_export("Lean.Elab.InfoTree.deepestNodes", erased = [0], red_arg(x1, x2))]
pub fn deepest_nodes(p: Obj, info_tree: InfoTree) -> List<Obj> {
    let p = Closure::cast_ref(&p);
    deepest_nodes_with(&info_tree, &mut |ctx, info, cs| {
        LOption::<Obj>::from_obj(p.apply3(
            ctx.clone().into_obj(),
            info.clone().into_obj(),
            cs.clone().into_obj(),
        ))
        .get()
        .cloned()
    })
}

fn deepest_nodes_with(
    t: &InfoTree,
    p: &mut impl FnMut(&ContextInfo, &Info, &Trees) -> Option<Obj>,
) -> List<Obj> {
    let r = visit(
        &mut |ctx, info, cs, rs| {
            let rs = concat(rs);
            if rs.is_empty() {
                List::from_vec(p(ctx, info, cs).into_iter().collect())
            } else {
                List::from_vec(rs)
            }
        },
        LOption::none(),
        t,
    );
    r.unwrap_or_else(List::nil)
}

/// `InfoTree.foldInfo.go` with a Rust function: `f ctx info a` at each node with a context,
/// pre-order, the children folded left to right with the node's updated context.
pub(crate) fn fold_info_with<A>(
    f: &mut impl FnMut(&ContextInfo, &InfoTree, &Info, A) -> A,
    ctx: LOption<ContextInfo>,
    a: A,
    t: &InfoTree,
) -> A {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            fold_info_with(f, merge_into_outer_q(i.clone(), ctx), a, t)
        }
        InfoTreeView::Node { i, children } => {
            let a = match ctx.get() {
                None => a,
                Some(c) => f(c, t, i, a),
            };
            let ctx = update_context_q(ctx, i);
            let mut acc = Some(a);
            pa_for_each(children, |c| {
                let a = acc.take().expect("an accumulator");
                acc = Some(fold_info_with(f, ctx.clone(), a, c));
            });
            acc.expect("an accumulator")
        }
        _ => a,
    }
}

/// `InfoTree.foldInfo f init t`.
#[lean_obj::lean_export("Lean.Elab.InfoTree.foldInfo", erased = [0], red_arg(x1, x2, x3))]
pub fn fold_info(f: Obj, init: Obj, t: InfoTree) -> Obj {
    fold_info_go(f, LOption::none(), init, t)
}

/// `InfoTree.foldInfo.go f ctx? a t` (private in Lean).
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.foldInfo.go", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn fold_info_go(f: Obj, ctx: LOption<ContextInfo>, a: Obj, t: InfoTree) -> Obj {
    let f = Closure::cast_ref(&f);
    fold_info_with(
        &mut |c, _, i, a| f.apply3(c.clone().into_obj(), i.clone().into_obj(), a),
        ctx,
        a,
        &t,
    )
}

/// `InfoTree.foldInfoTree init f t`: as `foldInfo`, `f` given the whole node.
#[lean_obj::lean_export("Lean.Elab.InfoTree.foldInfoTree", erased = [0], red_arg(x1, x2, x3))]
pub fn fold_info_tree(init: Obj, f: Obj, t: InfoTree) -> Obj {
    fold_info_tree_go(f, LOption::none(), init, t)
}

/// `InfoTree.foldInfoTree.go f ctx? a t` (private in Lean).
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.foldInfoTree.go", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn fold_info_tree_go(f: Obj, ctx: LOption<ContextInfo>, a: Obj, t: InfoTree) -> Obj {
    let f = Closure::cast_ref(&f);
    fold_info_with(
        &mut |c, node, _, a| f.apply3(c.clone().into_obj(), node.clone().into_obj(), a),
        ctx,
        a,
        &t,
    )
}

/// `Info.isTerm`.
#[lean_obj::lean_export("Lean.Elab.Info.isTerm", boxed)]
pub fn is_term(i: &Info) -> bool {
    matches!(i.view(), InfoView::OfTermInfo { .. })
}

/// `Info.isCompletion`.
#[lean_obj::lean_export("Lean.Elab.Info.isCompletion", boxed)]
pub fn is_completion(i: &Info) -> bool {
    matches!(i.view(), InfoView::OfCompletionInfo { .. })
}

/// `InfoTree.getCompletionInfos infoTree`: the completion infos with their contexts, in order.
#[lean_obj::lean_export("Lean.Elab.InfoTree.getCompletionInfos")]
pub fn get_completion_infos(info_tree: InfoTree) -> LArray<Prod<ContextInfo, CompletionInfo>> {
    fold_info_with(
        &mut |ctx, _, info, result: LArray<Prod<ContextInfo, CompletionInfo>>| match info.view() {
            InfoView::OfCompletionInfo { i } => result.push(Prod::new(ctx.clone(), i.clone())),
            _ => result,
        },
        LOption::none(),
        LArray::new(),
        &info_tree,
    )
}

// ----- Positions -----

/// `Info.lctx`.
#[lean_obj::lean_export("Lean.Elab.Info.lctx", boxed)]
pub fn lctx(i: &Info) -> LocalContext {
    match i.view() {
        InfoView::OfTermInfo { i } => i.lctx().clone(),
        InfoView::OfFieldInfo { i } => i.lctx().clone(),
        InfoView::OfDelabTermInfo { i } => i.to_term_info().lctx().clone(),
        InfoView::OfMacroExpansionInfo { i } => i.lctx().clone(),
        InfoView::OfCompletionInfo { i } => completion_info_lctx(i),
        _ => empty_lctx(),
    }
}

/// `Info.pos? i := i.stx.getPos? (canonicalOnly := true)`.
#[lean_obj::lean_export("Lean.Elab.Info.pos?", boxed)]
pub fn pos_q(i: &Info) -> LOption<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(&info_stx(i), true)
}

/// `Info.tailPos? i := i.stx.getTailPos? (canonicalOnly := true)`.
#[lean_obj::lean_export("Lean.Elab.Info.tailPos?", boxed)]
pub fn tail_pos_q(i: &Info) -> LOption<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&info_stx(i), true)
}

/// `Info.range? i := i.stx.getRange? (canonicalOnly := true)`.
#[lean_obj::lean_export("Lean.Elab.Info.range?", boxed)]
pub fn range_q(i: &Info) -> LOption<Range> {
    crate::data::vocab::syntax::get_range_q(&info_stx(i), true)
}

/// `Info.contains i pos includeStop`.
#[lean_obj::lean_export("Lean.Elab.Info.contains", boxed)]
pub fn contains(i: &Info, pos: &PosRaw, include_stop: bool) -> bool {
    range_q(i)
        .get()
        .is_some_and(|r| crate::data::vocab::syntax::range_contains(r, pos, include_stop))
}

fn byte_idx(p: &PosRaw) -> &Nat {
    p.byte_idx()
}

/// `p.unoffsetBy q`, `p.byteIdx - q.byteIdx` (truncated) as a position.
fn unoffset_by(p: &PosRaw, q: &PosRaw) -> PosRaw {
    PosRaw::mk(byte_idx(p).sub(byte_idx(q)))
}

/// `Info.size? i`: the byte length of the node's range.
#[lean_obj::lean_export("Lean.Elab.Info.size?", boxed)]
pub fn size_q(i: &Info) -> LOption<PosRaw> {
    let Some(pos) = pos_q(i).get().cloned() else {
        return LOption::none();
    };
    let Some(tail_pos) = tail_pos_q(i).get().cloned() else {
        return LOption::none();
    };
    LOption::some(unoffset_by(&tail_pos, &pos))
}

/// `Info.isSmaller i₁ i₂`: infos without a position are infinitely big.
#[lean_obj::lean_export("Lean.Elab.Info.isSmaller", boxed)]
pub fn is_smaller(i1: &Info, i2: &Info) -> bool {
    match (size_q(i1).get(), size_q(i2).get()) {
        (Some(s1), Some(s2)) => byte_idx(s1) < byte_idx(s2),
        (Some(_), None) => true,
        _ => false,
    }
}

/// `Info.occursInside? i hoverPos`: the offset of `hoverPos` in the node's range.
#[lean_obj::lean_export("Lean.Elab.Info.occursInside?", boxed)]
pub fn occurs_inside_q(i: &Info, hover_pos: &PosRaw) -> LOption<PosRaw> {
    let Some(head_pos) = pos_q(i).get().cloned() else {
        return LOption::none();
    };
    let Some(tail_pos) = tail_pos_q(i).get().cloned() else {
        return LOption::none();
    };
    if byte_idx(&head_pos) <= byte_idx(hover_pos) && byte_idx(hover_pos) < byte_idx(&tail_pos) {
        LOption::some(unoffset_by(hover_pos, &head_pos))
    } else {
        LOption::none()
    }
}

/// `Info.occursInOrOnBoundary i hoverPos`.
#[lean_obj::lean_export("Lean.Elab.Info.occursInOrOnBoundary", boxed)]
pub fn occurs_in_or_on_boundary(i: &Info, hover_pos: &PosRaw) -> bool {
    let Some(head_pos) = pos_q(i).get().cloned() else {
        return false;
    };
    let Some(tail_pos) = tail_pos_q(i).get().cloned() else {
        return false;
    };
    byte_idx(&head_pos) <= byte_idx(hover_pos) && byte_idx(hover_pos) <= byte_idx(&tail_pos)
}

/// `InfoTree.smallestInfo? p t`: of the deepest nodes satisfying `p`, the first one with the
/// smallest range (`Array.getMax?` keeps the first of equal ones).
#[lean_obj::lean_export("Lean.Elab.InfoTree.smallestInfo?")]
pub fn smallest_info_q(p: Obj, t: InfoTree) -> LOption<Prod<ContextInfo, Info>> {
    let p = Closure::cast_ref(&p);
    let ts = deepest_nodes_with(&t, &mut |ctx, i, _| {
        apply_bool(p, i.clone().into_obj()).then(|| Prod::new(ctx.clone(), i.clone()).into_obj())
    });
    let mut best: Option<(Nat, Obj)> = None;
    for ci in ts.iter() {
        let i = Prod::<ContextInfo, Info>::cast_ref(ci).snd();
        let (Some(pos), Some(tail_pos)) = (pos_q(i).get().cloned(), tail_pos_q(i).get().cloned())
        else {
            continue;
        };
        let diff = byte_idx(&tail_pos).sub(byte_idx(&pos));
        best = match best {
            Some((d, b)) if !(diff < d) => Some((d, b)),
            _ => Some((diff, ci.clone())),
        };
    }
    LOption::from_option(best.map(|(_, ci)| Prod::from_obj(ci)))
}

// ----- Hover -----

/// The derived `BEq HoverableInfoPrio`.
pub fn hoverable_info_prio_beq(a: &HoverableInfoPrio, b: &HoverableInfoPrio) -> bool {
    a.is_hover_pos_on_stop() == b.is_hover_pos_on_stop()
        && a.size() == b.size()
        && a.is_variable_info() == b.is_variable_info()
        && a.is_partial_term_info() == b.is_partial_term_info()
}

/// `instance : Ord HoverableInfoPrio`'s `compare`: results on the hover position's stop first,
/// then bigger ranges, variables and partial terms come first (are smaller).
fn compare_prio(i1: &HoverableInfoPrio, i2: &HoverableInfoPrio) -> Ordering {
    let flag = |a: bool, b: bool| match (a, b) {
        (true, false) => Some(Ordering::Less),
        (false, true) => Some(Ordering::Greater),
        _ => None,
    };
    if let Some(o) = flag(i1.is_hover_pos_on_stop(), i2.is_hover_pos_on_stop()) {
        return o;
    }
    if i1.size() > i2.size() {
        return Ordering::Less;
    }
    if i1.size() < i2.size() {
        return Ordering::Greater;
    }
    if let Some(o) = flag(i1.is_variable_info(), i2.is_variable_info()) {
        return o;
    }
    flag(i1.is_partial_term_info(), i2.is_partial_term_info()).unwrap_or(Ordering::Equal)
}

/// `Ordering`'s representation: `lt`, `eq`, `gt`.
fn ordering_repr(o: Ordering) -> u8 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `instOrdHoverableInfoPrio`'s `compare` (its lambda).
pub fn inst_ord_hoverable_info_prio_compare(a: &HoverableInfoPrio, b: &HoverableInfoPrio) -> u8 {
    ordering_repr(compare_prio(a, b))
}

/// `instMaxHoverableInfoPrio`'s `max` (its lambda), `maxOfLe` over `leOfOrd`.
pub fn inst_max_hoverable_info_prio_max(
    a: &HoverableInfoPrio,
    b: &HoverableInfoPrio,
) -> HoverableInfoPrio {
    if compare_prio(a, b) == Ordering::Greater {
        a.clone()
    } else {
        b.clone()
    }
}

type Hover = (HoverableInfoPrio, InfoWithCtx);

/// `InfoTree.hoverableInfoAtM? (m := Id) t hoverPos includeStop filter`: the innermost eligible
/// node whose range contains `hoverPos`, the best of the children's results by priority; none for
/// a synthetic `sorry`.
fn hoverable_info_at(
    t: &InfoTree,
    hover_pos: &PosRaw,
    include_stop: bool,
    filter: &impl Fn(&Info, Vec<Hover>) -> Vec<Hover>,
) -> Option<InfoWithCtx> {
    let results = visit(
        &mut |ctx, info, children, results: Vec<Option<Option<Hover>>>| {
            let results: Vec<Hover> = results.into_iter().flatten().flatten().collect();
            let results = filter(info, results);
            hover_node(ctx, info, children, results, hover_pos, include_stop)
        },
        LOption::none(),
        t,
    );
    let best = results.flatten().map(|(_, i)| i)?;
    if let InfoView::OfTermInfo { i: ti } = best.info().view()
        && crate::data::util::sorry::is_synthetic_sorry(ti.expr())
    {
        return None;
    }
    Some(best)
}

/// `hoverableInfoAtM?`'s `postNode` after the filter: the best of the (filtered) children's
/// results by priority, else this node when it is eligible and its range contains `hoverPos`.
fn hover_node(
    ctx: &ContextInfo,
    info: &Info,
    children: &Trees,
    results: Vec<Hover>,
    hover_pos: &PosRaw,
    include_stop: bool,
) -> Option<Hover> {
    let max_prio = results.iter().map(|r| &r.0).fold(None, |acc, x| match acc {
        Some(a) if compare_prio(a, x) == Ordering::Greater => Some(a),
        _ => Some(x),
    });
    if let Some(m) = max_prio
        && let Some(best) = results.iter().find(|r| hoverable_info_prio_beq(&r.0, m))
    {
        return Some(best.clone());
    }
    let stx = info_stx(info);
    let elab = to_elab_info_q(info.clone());
    let is_aux = slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        slean_init::lean_globals::init::prelude::NULL_KIND.get(),
    ) || elab
        .get()
        .is_some_and(|e| e.elaborator() == EVAL_WITH_ANNOTATE_STATE.get());
    if is_aux {
        return None;
    }
    let is_eligible = matches!(
        info.view(),
        InfoView::OfFieldInfo { .. }
            | InfoView::OfOptionInfo { .. }
            | InfoView::OfErrorNameInfo { .. }
    ) || elab.get().is_some();
    let r = crate::data::vocab::syntax::get_range_q(&stx, true);
    let r = r.get()?;
    if !crate::data::vocab::syntax::range_contains(r, hover_pos, include_stop) || !is_eligible {
        return None;
    }
    let is_variable_info = match info.view() {
        InfoView::OfTermInfo { i } => matches!(i.expr().view(), ExprView::Fvar { .. }),
        _ => false,
    };
    let is_partial_term_info = matches!(info.view(), InfoView::OfPartialTermInfo { .. });
    let priority = HoverableInfoPrio::mk(
        byte_idx(r.stop()) == byte_idx(hover_pos),
        byte_idx(r.stop()).sub(byte_idx(r.start())),
        is_variable_info,
        is_partial_term_info,
    );
    Some((
        priority,
        InfoWithCtx::mk(ctx.clone(), info.clone(), children.clone()),
    ))
}

/// `InfoTree.termGoalAt? t hoverPos`: the hoverable info at `hoverPos` (stop included), where in
/// `f a b` the identifier `f` gives the goal of the whole application.
#[lean_obj::lean_export("Lean.Elab.InfoTree.termGoalAt?")]
pub fn term_goal_at_q(t: InfoTree, hover_pos: PosRaw) -> LOption<InfoWithCtx> {
    let filter = |info: &Info, results: Vec<Hover>| {
        let stx = info_stx(info);
        if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), TERM_APP.get())
            && slean_init::core_data::init::prelude::syntax_is_ident(
                &slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0)),
            )
        {
            results
                .into_iter()
                .filter(|r| {
                    !slean_init::core_data::init::meta::defs::syntax_struct_eq(
                        &info_stx(r.1.info()),
                        &slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0)),
                    )
                })
                .collect()
        } else {
            results
        }
    };
    LOption::from_option(hoverable_info_at(&t, &hover_pos, true, &filter))
}

// ----- Goals -----

/// `InfoTree.goalsAt?.isByBlock stx` (private in Lean): a `by` token, or a node of two arguments
/// whose first is one.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.goalsAt?.isByBlock",
    boxed
)]
pub fn is_by_block(stx: Syntax) -> bool {
    slean_init::core_data::init::meta::defs::syntax_is_token(LString::new("by"), stx.clone())
        || (slean_init::core_data::init::prelude::syntax_get_num_args(&stx) == Nat::small(2)
            && slean_init::core_data::init::meta::defs::syntax_is_token(
                LString::new("by"),
                slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(0)),
            ))
}

/// `InfoTree.goalsAt?.hasNestedTactic hoverPos pos tailPos t` (private in Lean): a tactic node
/// below `t` (through macro expansions, not into `by` blocks) ending after `hoverPos`, other than
/// the tactic at `pos`/`tailPos` itself.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.goalsAt?.hasNestedTactic",
    boxed
)]
pub fn has_nested_tactic(
    hover_pos: &PosRaw,
    pos: &PosRaw,
    tail_pos: &PosRaw,
    t: &InfoTree,
) -> bool {
    let InfoTreeView::Node { i, children: cs } = t.view() else {
        return false;
    };
    let any = || {
        pa_find_map(cs, &mut |c| {
            has_nested_tactic(hover_pos, pos, tail_pos, c).then_some(())
        })
        .is_some()
    };
    match i.view() {
        InfoView::OfTacticInfo { .. } => {
            if slean_init::core_data::init::prelude::syntax_is_of_kind(info_stx(i), BY_TACTIC.get())
            {
                return false;
            }
            if let (Some(pos2), Some(tail_pos2)) =
                (pos_q(i).get().cloned(), tail_pos_q(i).get().cloned())
                && byte_idx(&tail_pos2) > byte_idx(hover_pos)
                && (byte_idx(&pos2) != byte_idx(pos) || byte_idx(&tail_pos2) != byte_idx(tail_pos))
            {
                return true;
            }
            any()
        }
        InfoView::OfMacroExpansionInfo { .. } => any(),
        _ => false,
    }
}

/// `InfoTree.goalsAt? text t hoverPos`: the tactic infos whose range (with trailing whitespace)
/// contains `hoverPos`, innermost first unless the position is after a tactic that the nested
/// results are indented relative to, keeping those of the highest priority.
#[lean_obj::lean_export("Lean.Elab.InfoTree.goalsAt?")]
pub fn goals_at_q(text: FileMap, t: InfoTree, hover_pos: PosRaw) -> List<GoalsAtResult> {
    let hover_col = crate::data::data::position::to_position(text.clone(), &hover_pos)
        .column()
        .clone();
    let hover = byte_idx(&hover_pos).clone();
    let one = Nat::small(1);
    let gs = visit(
        &mut |ctx, i, cs, rs| {
            let gs: Vec<GoalsAtResult> = concat(rs);
            let collected = || List::from_vec(gs.clone());
            let InfoView::OfTacticInfo { i: ti } = i.view() else {
                return collected();
            };
            let (Some(pos), Some(tail_pos)) =
                (pos_q(i).get().cloned(), tail_pos_q(i).get().cloned())
            else {
                return collected();
            };
            let col = crate::data::data::position::to_position(text.clone(), &pos)
                .column()
                .clone();
            let gs: Vec<GoalsAtResult> = gs
                .into_iter()
                .map(|g| {
                    if g.hanging_by() {
                        g.with_hanging_by(false).with_indented(hover_col <= col)
                    } else {
                        g
                    }
                })
                .collect();
            let (pos_i, tail_i) = (byte_idx(&pos), byte_idx(&tail_pos));
            if !(pos_i <= &hover) {
                return List::from_vec(gs);
            }
            let stx = info_stx(i);
            let trail_size =
                slean_init::core_data::init::meta::defs::syntax_get_trailing_size(&stx);
            let tail_trail = tail_i.add(&trail_size);
            let at_eof = tail_trail == Nat::from_u64(text.source().as_bytes().len() as u64);
            let max_trail = if one <= trail_size {
                trail_size.clone()
            } else {
                one.clone()
            };
            if !(hover < tail_i.add(&max_trail) || at_eof) {
                return List::from_vec(gs);
            }
            if !(gs.is_empty() || (tail_i <= &hover && gs.iter().all(|g| g.indented()))) {
                return List::from_vec(gs);
            }
            let use_after = pos_i.add(&one) <= hover
                && pa_find_map(cs, &mut |c| {
                    has_nested_tactic(&hover_pos, &pos, &tail_pos, c).then_some(())
                })
                .is_none();
            let indented = hover_col < col;
            let hanging_by = is_by_block(stx);
            let priority = Nat::small(if hover == tail_trail { 0 } else { 1 });
            let r = GoalsAtResult::mk(
                ctx.clone(),
                ti.clone(),
                use_after,
                indented,
                hanging_by,
                priority,
            );
            List::from_vec(vec![r])
        },
        LOption::none(),
        &t,
    );
    // `collectNodesBottomUp`'s `getD []`; the node lists hold `GoalsAtResult`s.
    let gs: Vec<GoalsAtResult> = gs.map(|l| l.iter().cloned().collect()).unwrap_or_default();
    let max_prio = gs
        .iter()
        .map(|g| g.priority())
        .fold(None, |acc: Option<&Nat>, p| match acc {
            Some(a) if !(a <= p) => Some(a),
            _ => Some(p),
        });
    let kept = gs
        .iter()
        .filter(|g| max_prio.is_some_and(|m| g.priority() == m))
        .cloned()
        .collect();
    List::from_vec(kept)
}

// ----- MetaM -----

/// `Info.type? i`: the type of a term, field or delaborated term.
#[lean_obj::lean_export("Lean.Elab.Info.type?", boxed)]
pub fn type_q(m: &mut MetaM<'_>, i: Info) -> Result<LOption<Expr>, Exception> {
    let e = match i.view() {
        InfoView::OfTermInfo { i } => i.expr().clone(),
        InfoView::OfFieldInfo { i } => i.val().clone(),
        InfoView::OfDelabTermInfo { i } => i.to_term_info().expr().clone(),
        _ => return Ok(LOption::none()),
    };
    drop(i);
    Ok(LOption::some(
        crate::meta::infer_type::exports::infer_type_imp(m, e)?,
    ))
}

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(m: &MetaM<'_>, r: Result<T, IoError>) -> Result<T, Exception> {
    r.map_err(|e| {
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ));
        Exception::error(m.inner().ctx().r#ref().clone(), msg)
    })
}

/// `findMarkdownDocString? n` (built-in docstrings included) at `MetaM`.
fn find_doc(m: &mut MetaM<'_>, n: Name) -> Result<LOption<LString>, Exception> {
    find_markdown_doc_string_q(m, n, true)
}

/// `findMarkdownDocString? n includeBuiltin` at `MetaM`: `findDocString?` with the environment, the
/// current namespace and the open declarations, default options, its IO lifted.
pub fn find_markdown_doc_string_q(
    m: &mut MetaM<'_>,
    n: Name,
    include_builtin: bool,
) -> Result<LOption<LString>, Exception> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let env = m.env();
    let cold = m.inner().ctx().to_cold().clone();
    let ns = cold.curr_namespace().clone();
    let open_decls = cold.open_decls().clone();
    let r = crate::doc::doc_string::find_doc_string_q(
        env,
        n,
        include_builtin,
        crate::data::data::options::consts::options_empty(),
        ns,
        open_decls,
    );
    lift_io(m, r)
}

/// `getErrorExplanation? name` at `MetaM`: the environment's explanation table at `name`.
pub fn get_error_explanation(
    m: &MetaM<'_>,
    name: &Name,
) -> LOption<lean_types::lean::error_explanation::ErrorExplanation> {
    use crate::meta::basic::MetaOps as _;
    crate::env::error_explanation::get_error_explanation_raw_q(m.env(), name)
}

/// `findModuleOf? declName` at `MetaM`: the declaration must exist (`getConstInfo`); the module
/// importing it, none for the current module's.
pub fn find_module_of(m: &mut MetaM<'_>, decl: Name) -> Result<LOption<Name>, Exception> {
    use crate::meta::basic::MetaOps as _;
    let env = m.env();
    if crate::env::environment::find_const_val_info(&env, &decl, false).is_none() {
        crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl.clone())?;
    }
    let env = m.env();
    Ok(
        match crate::env::environment::get_module_idx_for_q(&env, &decl).get() {
            None => LOption::none(),
            Some(idx) => {
                let names = crate::env::environment::all_imported_module_names(&env);
                LOption::some(match idx.to_small().and_then(|i| names.get(i)) {
                    Some(n) => n.clone(),
                    None => panic_at(
                        "Init.GetElem",
                        "outOfBounds",
                        18,
                        2,
                        "index out of bounds",
                        Name::anonymous(),
                    ),
                })
            }
        },
    )
}

/// `Info.docString? i`: the docstring of the constant, field, option, error name, documentation
/// syntax or elaborator the node is about.
#[lean_obj::lean_export("Lean.Elab.Info.docString?", boxed)]
pub fn doc_string_q(m: &mut MetaM<'_>, i: Info) -> Result<LOption<LString>, Exception> {
    match i.view() {
        InfoView::OfTermInfo { i: ti } => {
            if let Some(n) = crate::data::vocab::expr::const_name_q(ti.expr()).get() {
                return find_doc(m, n.clone());
            }
        }
        InfoView::OfDelabTermInfo { i: ti } => {
            let pp_ctx = crate::meta::basic_misc::exports::get_pp_context(m)?;
            let doc = lift_io(
                m,
                crate::elab::info_tree::main::delab_term_info_doc_string_q(pp_ctx, ti.clone()),
            )?;
            if doc.get().is_some() {
                return Ok(doc);
            }
            if let Some(n) = crate::data::vocab::expr::const_name_q(ti.to_term_info().expr()).get()
            {
                return find_doc(m, n.clone());
            }
        }
        InfoView::OfFieldInfo { i: fi } => return find_doc(m, fi.proj_name().clone()),
        InfoView::OfOptionInfo { i: oi } => {
            let doc = find_doc(m, oi.decl_name().clone())?;
            if doc.get().is_some() {
                return Ok(doc);
            }
            let env = crate::core::rt::core_m::CoreOps::env(m.inner());
            let decls = lift_io(m, crate::data::data::options::option_decls(Some(&env)))?;
            let decl =
                crate::data::data::name_map::basic::name_map_find_q(&decls, oi.option_name());
            return Ok(LOption::from_option(decl.get().map(|d| {
                crate::data::data::options::full_descr(::lean_obj::Value::from_obj(
                    ::lean_obj::Value::into_obj(d.clone()),
                ))
            })));
        }
        InfoView::OfErrorNameInfo { i: eni } => {
            let e = get_error_explanation(m, eni.error_name());
            return Ok(LOption::from_option(
                e.get()
                    .map(crate::env::error_explanation::summary_with_severity),
            ));
        }
        InfoView::OfDocInfo { i: di } => {
            return find_doc(
                m,
                slean_init::core_data::init::prelude::syntax_get_kind(
                    di.to_elab_info().stx().clone(),
                ),
            );
        }
        InfoView::OfDocElabInfo { i: dei } => return find_doc(m, dei.name().clone()),
        _ => {}
    }
    if let Some(ei) = to_elab_info_q(i).get() {
        let doc = find_doc(
            m,
            slean_init::core_data::init::prelude::syntax_get_kind(ei.stx().clone()),
        )?;
        if doc.get().is_some() {
            return Ok(doc);
        }
        return find_doc(m, ei.elaborator().clone());
    }
    Ok(LOption::none())
}

/// `Format.text s`.
fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

/// `a ++ b` on formats.
fn append(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

/// `f!"```lean\n{f}\n```"`.
fn lean_block(f: Format) -> Format {
    append(append(text("```lean\n"), f), text("\n```"))
}

/// `Info.fmtHover?.fmtModule? decl` (private in Lean): `*import M*` for the module declaring `decl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.Info.fmtHover?.fmtModule?",
    boxed
)]
pub fn fmt_module_q(m: &mut MetaM<'_>, decl: Name) -> Result<LOption<Format>, Exception> {
    let module = find_module_of(m, decl)?;
    Ok(LOption::from_option(module.get().map(|module| {
        let name = slean_init::core_data::init::data::to_string::name::name_to_string(
            module.clone(),
            true,
        );
        append(append(text("*import "), Format::text(name)), text("*"))
    })))
}

/// `Info.fmtHover?.isAtomicFormat f` (private in Lean): a text under groups, nests and tags.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.Info.fmtHover?.isAtomicFormat",
    boxed
)]
pub fn is_atomic_format(f: &Format) -> bool {
    match f.view() {
        FormatView::Text { .. } => true,
        FormatView::Group { a0, .. } => is_atomic_format(a0),
        FormatView::Nest { f, .. } => is_atomic_format(f),
        FormatView::Tag { a1, .. } => is_atomic_format(a1),
        _ => false,
    }
}

/// `Info.fmtHover?.fmtTermAndModule? i` (private in Lean): a term's signature or `e : type` (the
/// term shown when displayable, a user-named variable or atomic), with the module of a constant;
/// a field's `name : type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.Info.fmtHover?.fmtTermAndModule?",
    boxed
)]
pub fn fmt_term_and_module_q(
    m: &mut MetaM<'_>,
    i: Info,
) -> Result<Prod<LOption<FormatWithInfos>, LOption<Format>>, Exception> {
    let none = || Prod::new(LOption::none(), LOption::none());
    match i.view() {
        InfoView::OfTermInfo { i: ti } => {
            let is_displayable_term = ti.is_displayable_term();
            let e = {
                use crate::meta::basic::MetaOps as _;
                m.instantiate_mvars(ti.expr().clone())
            };
            if matches!(e.view(), ExprView::Sort { .. }) {
                return Ok(none());
            }
            let tp = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
            let tp = {
                use crate::meta::basic::MetaOps as _;
                m.instantiate_mvars(tp)
            };
            let tp_fmt = crate::meta::basic_misc::exports::pp_expr(m, tp)?;
            if let ExprView::Const { decl_name, .. } = e.view() {
                let e_fmt =
                    crate::pp::pretty_printer::entries3::pp_signature(m, decl_name.clone())?;
                let module = fmt_module_q(m, decl_name.clone())?;
                let fmt = lean_block(e_fmt.fmt_().clone());
                let f = FormatWithInfos::mk(fmt, e_fmt.infos().clone());
                return Ok(Prod::new(LOption::some(f), module));
            }
            let e_fmt = crate::meta::basic_misc::exports::pp_expr(m, e.clone())?;
            let show_term = is_displayable_term
                || if let ExprView::Fvar { .. } = e.view() {
                    let lctx = m.ctx().lctx().clone();
                    match crate::data::vocab::local_context::find_fvar_q(lctx, &e).get() {
                        Some(decl) => !slean_init::core_data::init::prelude::name_has_macro_scopes(
                            &crate::data::vocab::local_context::user_name(decl),
                        ),
                        None => false,
                    }
                } else {
                    is_atomic_format(&e_fmt)
                };
            let fmt = if show_term {
                append(append(e_fmt, text(" : ")), tp_fmt)
            } else {
                tp_fmt
            };
            let f = FormatWithInfos::mk(lean_block(fmt), TreeMap::empty());
            Ok(Prod::new(LOption::some(f), LOption::none()))
        }
        InfoView::OfFieldInfo { i: fi } => {
            let tp = crate::meta::infer_type::exports::infer_type_imp(m, fi.val().clone())?;
            let tp_fmt = crate::meta::basic_misc::exports::pp_expr(m, tp)?;
            let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                fi.field_name().clone(),
                true,
            );
            // One `f!` with two holes: the appends nest to the left.
            let fmt = append(
                append(
                    append(append(text("```lean\n"), Format::text(name)), text(" : ")),
                    tp_fmt,
                ),
                text("\n```"),
            );
            let f = FormatWithInfos::mk(fmt, TreeMap::empty());
            Ok(Prod::new(LOption::some(f), LOption::none()))
        }
        _ => Ok(none()),
    }
}

/// `Std.Format.joinSep fmts sep`: `nil`, the one format, or `((f₀ ++ sep) ++ f₁) ++ …`.
fn join_sep(fmts: Vec<Format>, sep: Format) -> Format {
    let mut it = fmts.into_iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    it.fold(first, |acc, f| append(append(acc, sep.clone()), f))
}

/// The `MetaM` body of `Info.fmtHover?`: the term's format (its infos kept; any exception but an
/// interrupt or a runtime one skips it), the docstring and the module, joined by rules.
fn fmt_hover_body(m: &mut MetaM<'_>, i: Info) -> Result<LOption<FormatWithInfos>, Exception> {
    let mut fmts = Vec::new();
    let mut infos = TreeMap::<Nat, Info>::empty();
    let mod_fmt = match fmt_term_and_module_q(m, i.clone()) {
        Ok(r) => {
            let (term_fmt, mod_fmt) = r.view();
            if let Some(f) = term_fmt.get() {
                fmts.push(f.fmt_().clone());
                infos = f.infos().clone();
            }
            mod_fmt.clone()
        }
        Err(e) => {
            if crate::env::exception::is_interrupt(&e) || crate::env::core_m::is_runtime(e.clone())
            {
                return Err(e);
            }
            LOption::none()
        }
    };
    if let Some(doc) = doc_string_q(m, i)?.get() {
        fmts.push(Format::text(doc.clone()));
    }
    if let Some(f) = mod_fmt.get() {
        fmts.push(f.clone());
    }
    if fmts.is_empty() {
        return Ok(LOption::none());
    }
    Ok(LOption::some(FormatWithInfos::mk(
        join_sep(fmts, text("\n***\n")),
        infos,
    )))
}

/// `Info.fmtHover? ci i`: the hover popup of a node, run in `ci`'s context at the node's local
/// context.
#[lean_obj::lean_export("Lean.Elab.Info.fmtHover?", io, boxed)]
pub fn fmt_hover_q(ci: ContextInfo, i: Info) -> Result<LOption<FormatWithInfos>, IoError> {
    let node_lctx = lctx(&i);
    let x = Closure::from_monadic_fn_with::<MetaFamily>(vec![i.into_obj()], 0, |m, caps, _| {
        fmt_hover_body(m, Info::from_obj(caps[0].clone()))
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ci,
        node_lctx,
        x.into_obj(),
    ))
}

/// The `compare` of `instOrdHoverableInfoPrio` as Lean applies it (its `_lam_0`, the
/// arguments untyped).
#[lean_obj::lean_export("Lean.Elab.instOrdHoverableInfoPrio._lam_0", boxed)]
pub fn inst_ord_hoverable_info_prio_lam_0(i1: &Obj, i2: &Obj) -> u8 {
    inst_ord_hoverable_info_prio_compare(
        HoverableInfoPrio::cast_ref(i1),
        HoverableInfoPrio::cast_ref(i2),
    )
}

mod ord_paps {
    lean_obj::import! {
        pub pap fn compare() -> lean_obj::closure::Closure = "l_Lean_Elab_instOrdHoverableInfoPrio___lam__0___boxed" / 2;
    }
}

/// `instOrdHoverableInfoPrio : Ord HoverableInfoPrio` (a one-method class: the instance is its
/// `compare`).
#[lean_obj::lean_export(
    "Lean.Elab.instOrdHoverableInfoPrio",
    module = "Lean.Elab.InfoTree.Util"
)]
pub fn inst_ord_hoverable_info_prio() -> Obj {
    ord_paps::compare().into_obj()
}

/// `instLEHoverableInfoPrio := leOfOrd`: a `Prop`-valued class, erased.
#[lean_obj::lean_export(
    "Lean.Elab.instLEHoverableInfoPrio",
    module = "Lean.Elab.InfoTree.Util"
)]
pub fn inst_le_hoverable_info_prio() -> Obj {
    Obj::boxed(0)
}

/// The `max` of `instMaxHoverableInfoPrio := maxOfLe` (its `_lam_0`): `y` unless `x` compares
/// greater.
#[lean_obj::lean_export("Lean.Elab.instMaxHoverableInfoPrio._lam_0", boxed)]
pub fn inst_max_hoverable_info_prio_lam_0(x: &Obj, y: &Obj) -> Obj {
    let gt = 2u8;
    if inst_ord_hoverable_info_prio_compare(
        HoverableInfoPrio::cast_ref(x),
        HoverableInfoPrio::cast_ref(y),
    ) == gt
    {
        x.clone()
    } else {
        y.clone()
    }
}

mod max_paps {
    lean_obj::import! {
        pub pap fn max() -> lean_obj::closure::Closure = "l_Lean_Elab_instMaxHoverableInfoPrio___lam__0___boxed" / 2;
    }
}

/// `instMaxHoverableInfoPrio : Max HoverableInfoPrio`.
#[lean_obj::lean_export(
    "Lean.Elab.instMaxHoverableInfoPrio",
    module = "Lean.Elab.InfoTree.Util"
)]
pub fn inst_max_hoverable_info_prio() -> Obj {
    max_paps::max().into_obj()
}

// ----- The `[Monad m]`-generic traversals: the binds compiled Lean runs -----

lean_obj::import! {
    // `List.mapM.loop f as acc` (Init's compiled generic definition).
    fn list_map_m_loop(inst: lean_types::init::prelude::Monad<Obj>, f: Obj, xs: Obj, acc: Obj) -> Obj = "l_List_mapM_loop___redArg"(inst, f, xs, acc);
}

/// A `Monad m` dictionary's `bind` and `pure`.
struct Dict {
    inst: lean_types::init::prelude::Monad<Obj>,
    to_bind: Obj,
    to_pure: Obj,
}

impl Dict {
    fn new(inst: &lean_types::init::prelude::Monad<Obj>) -> Dict {
        Dict {
            inst: inst.clone(),
            to_bind: inst.to_bind().bind().clone(),
            to_pure: inst.to_applicative().to_pure().pure().clone(),
        }
    }
}

/// `pure a` through the dictionary's `pure` field.
fn m_pure(to_pure: &Obj, a: Obj) -> Obj {
    Closure::from_obj(to_pure.clone()).apply(vec![Obj::boxed(0), a])
}

/// `x >>= k` through the dictionary's `bind` field.
fn m_bind(to_bind: &Obj, x: Obj, k: Obj) -> Obj {
    Closure::from_obj(to_bind.clone()).apply(vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

fn apply_n(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::from_obj(f.clone()).apply(args)
}

/// `fun a => pure (some a)` (`visitM.go`'s last step).
fn pure_some(to_pure: Obj) -> Obj {
    Closure::from_fn_with(vec![to_pure], 1, |c, mut args| {
        let a = args.pop().expect("one argument");
        m_pure(&c[0], LOption::some(a).into_obj())
    })
    .into_obj()
}

/// `InfoTree.visitM.go preNode postNode ctx? t` at any monad.
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn visit_m_go(
    inst: lean_types::init::prelude::Monad<Obj>,
    pre: Obj,
    post: Obj,
    mut ctx: LOption<ContextInfo>,
    mut t: InfoTree,
) -> Obj {
    loop {
        let (i, children) = match t.view() {
            InfoTreeView::Context { i, t: t2 } => {
                ctx = merge_into_outer_q(i.clone(), ctx);
                t = t2.clone();
                continue;
            }
            InfoTreeView::Node { i, children } => (i.clone(), children.clone()),
            _ => return m_pure(inst.to_applicative().to_pure().pure(), Obj::boxed(0)),
        };
        let d = Dict::new(&inst);
        let Some(c) = ctx.get().cloned() else {
            let default = m_pure(&d.to_pure, Obj::boxed(0));
            return panic_at(
                "Lean.Elab.InfoTree.Util",
                "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go",
                65,
                21,
                "unexpected context-free info tree node",
                default,
            );
        };
        let some = pure_some(d.to_pure.clone());
        // `fun as => postNode ctx i cs as >>= pure ∘ some`.
        let after = Closure::from_fn_with(
            vec![
                post.clone(),
                c.clone().into_obj(),
                i.clone().into_obj(),
                children.clone().into_obj(),
                d.to_bind.clone(),
                some.clone(),
            ],
            1,
            |c, mut args| {
                let r = apply_n(
                    &c[0],
                    vec![
                        c[1].clone(),
                        c[2].clone(),
                        c[3].clone(),
                        args.pop().expect("one argument"),
                    ],
                );
                m_bind(&c[4], r, c[5].clone())
            },
        );
        let k = Closure::from_fn_with(
            vec![
                post.clone(),
                c.clone().into_obj(),
                i.clone().into_obj(),
                children.clone().into_obj(),
                d.to_bind.clone(),
                some,
                ctx.clone().into_obj(),
                d.inst.clone().into_obj(),
                pre.clone(),
                after.into_obj(),
            ],
            1,
            |c, mut args| {
                let visit_children = args.pop().expect("one argument").unbox() != Some(0);
                if !visit_children {
                    let r = apply_n(
                        &c[0],
                        vec![c[1].clone(), c[2].clone(), c[3].clone(), Obj::boxed(0)],
                    );
                    return m_bind(&c[4], r, c[5].clone());
                }
                let info = Info::cast_ref(&c[2]);
                let child_ctx =
                    update_context_q(LOption::<ContextInfo>::cast_ref(&c[6]).clone(), info);
                let go = Closure::from_fn_with(
                    vec![
                        c[7].clone(),
                        c[8].clone(),
                        c[0].clone(),
                        child_ctx.into_obj(),
                    ],
                    1,
                    |g, mut args| {
                        visit_m_go(
                            lean_types::init::prelude::Monad::from_obj(g[0].clone()),
                            g[1].clone(),
                            g[2].clone(),
                            LOption::<ContextInfo>::from_obj(g[3].clone()),
                            InfoTree::from_obj(args.pop().expect("one argument")),
                        )
                    },
                );
                let cs = crate::data::data::persistent_array::to_list(Trees::cast_ref(&c[3]));
                let as_ = list_map_m_loop(
                    lean_types::init::prelude::Monad::from_obj(c[7].clone()),
                    go.into_obj(),
                    cs.into_obj(),
                    Obj::boxed(0),
                );
                m_bind(&c[4], as_, c[9].clone())
            },
        );
        let r = apply_n(&pre, vec![c.into_obj(), i.into_obj(), children.into_obj()]);
        return m_bind(&d.to_bind, r, k.into_obj());
    }
}

/// `InfoTree.visitM preNode postNode ctx? t` at any monad.
#[lean_obj::lean_export("Lean.Elab.InfoTree.visitM", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn visit_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    pre: Obj,
    post: Obj,
    ctx: LOption<ContextInfo>,
    t: InfoTree,
) -> Obj {
    visit_m_go(inst, pre, post, ctx, t)
}

/// `InfoTree.visitM' preNode postNode ctx? t`: `visitM` with `postNode` ignoring the children's
/// results, its result discarded (`Functor.mapConst ()`).
#[lean_obj::lean_export("Lean.Elab.InfoTree.visitM'", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn visit_m_prime(
    inst: lean_types::init::prelude::Monad<Obj>,
    pre: Obj,
    post: Obj,
    ctx: LOption<ContextInfo>,
    t: InfoTree,
) -> Obj {
    let map_const = inst.to_applicative().to_functor().map_const().clone();
    let post = Closure::from_fn_with(vec![post], 4, |c, args| {
        apply_n(
            &c[0],
            vec![args[0].clone(), args[1].clone(), args[2].clone()],
        )
    });
    let r = visit_m_go(inst, pre, post.into_obj(), ctx, t);
    apply_n(
        &map_const,
        vec![Obj::boxed(0), Obj::boxed(0), Obj::boxed(0), r],
    )
}

/// `fun _ _ _ => pure true` (the default `preNode`).
fn pre_true(to_pure: Obj) -> Obj {
    Closure::from_fn_with(vec![to_pure], 3, |c, _| m_pure(&c[0], Obj::boxed(1))).into_obj()
}

/// `InfoTree.collectNodesBottomUpM p t` at any monad: `(·.getD []) <$> visitM` with `postNode`
/// passing `p` the concatenation of the children's lists.
#[lean_obj::lean_export("Lean.Elab.InfoTree.collectNodesBottomUpM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn collect_nodes_bottom_up_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    p: Obj,
    t: InfoTree,
) -> Obj {
    let map = inst.to_applicative().to_functor().map().clone();
    let to_pure = inst.to_applicative().to_pure().pure().clone();
    let post = Closure::from_fn_with(vec![p], 4, |c, mut args| {
        let rs = List::<Obj>::from_obj(args.pop().expect("four arguments"));
        let rs: Vec<Option<List<Obj>>> = rs
            .iter()
            .map(|r| LOption::<List<Obj>>::cast_ref(r).get().cloned())
            .collect();
        let flat = List::from_vec(concat(rs));
        apply_n(
            &c[0],
            vec![
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
                flat.into_obj(),
            ],
        )
    });
    let r = visit_m_go(inst, pre_true(to_pure), post.into_obj(), LOption::none(), t);
    let get_d = Closure::from_fn(1, |mut args| {
        match LOption::<Obj>::from_obj(args.pop().expect("one argument")).get() {
            Some(v) => v.clone(),
            None => Obj::boxed(0),
        }
    });
    apply_n(
        &map,
        vec![Obj::boxed(0), Obj::boxed(0), get_d.into_obj(), r],
    )
}

/// `InfoTree.deepestNodesM p t` at any monad: `p` at the nodes none of whose descendants gave a
/// result.
#[lean_obj::lean_export("Lean.Elab.InfoTree.deepestNodesM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn deepest_nodes_m(inst: lean_types::init::prelude::Monad<Obj>, p: Obj, t: InfoTree) -> Obj {
    let d = Dict::new(&inst);
    // `fun r? => pure (r?.toList)`.
    let to_list = Closure::from_fn_with(vec![d.to_pure.clone()], 1, |c, mut args| {
        let r = LOption::<Obj>::from_obj(args.pop().expect("one argument"));
        let l = match r.get() {
            None => List::<Obj>::nil(),
            Some(v) => List::cons(v.clone(), List::nil()),
        };
        m_pure(&c[0], l.into_obj())
    });
    let node = Closure::from_fn_with(
        vec![d.to_pure.clone(), p, d.to_bind.clone(), to_list.into_obj()],
        4,
        |c, args| {
            let rs = List::<Obj>::cast_ref(&args[3]);
            if rs.iter().next().is_some() {
                return m_pure(&c[0], args[3].clone());
            }
            let r = apply_n(
                &c[1],
                vec![args[0].clone(), args[1].clone(), args[2].clone()],
            );
            m_bind(&c[2], r, c[3].clone())
        },
    );
    collect_nodes_bottom_up_m(inst, node.into_obj(), t)
}

/// `InfoTree.foldInfoM.go f ctx? a t` at any monad.
#[lean_obj::lean_export("_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.foldInfoM.go", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn fold_info_m_go(
    inst: lean_types::init::prelude::Monad<Obj>,
    f: Obj,
    mut ctx: LOption<ContextInfo>,
    a: Obj,
    mut t: InfoTree,
) -> Obj {
    loop {
        let (i, children) = match t.view() {
            InfoTreeView::Context { i, t: t2 } => {
                ctx = merge_into_outer_q(i.clone(), ctx);
                t = t2.clone();
                continue;
            }
            InfoTreeView::Node { i, children } => (i.clone(), children.clone()),
            _ => return m_pure(inst.to_applicative().to_pure().pure(), a),
        };
        let d = Dict::new(&inst);
        // `fun a => children.foldlM (go f (i.updateContext? ctx?)) a`.
        let rest = Closure::from_fn_with(
            vec![
                ctx.clone().into_obj(),
                i.clone().into_obj(),
                inst.clone().into_obj(),
                f.clone(),
                children.into_obj(),
            ],
            1,
            |c, mut args| {
                let a = args.pop().expect("one argument");
                let child_ctx = update_context_q(
                    LOption::<ContextInfo>::cast_ref(&c[0]).clone(),
                    Info::cast_ref(&c[1]),
                );
                let go = Closure::from_fn_with(
                    vec![c[2].clone(), c[3].clone(), child_ctx.into_obj()],
                    2,
                    |g, args| {
                        fold_info_m_go(
                            lean_types::init::prelude::Monad::from_obj(g[0].clone()),
                            g[1].clone(),
                            LOption::<ContextInfo>::from_obj(g[2].clone()),
                            args[0].clone(),
                            InfoTree::from_obj(args[1].clone()),
                        )
                    },
                );
                crate::data::data::persistent_array::foldl_m(
                    lean_types::init::prelude::Monad::from_obj(c[2].clone()),
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(Trees::from_obj(
                        c[4].clone(),
                    ))),
                    go.into_obj(),
                    a,
                    &Nat::small(0),
                )
            },
        );
        let k = Closure::from_fn_with(vec![rest.into_obj()], 1, |c, mut args| {
            apply_n(&c[0], vec![args.pop().expect("one argument")])
        });
        let first = match ctx.get() {
            None => m_pure(&d.to_pure, a),
            Some(c) => apply_n(&f, vec![c.clone().into_obj(), i.into_obj(), a]),
        };
        return m_bind(&d.to_bind, first, k.into_obj());
    }
}

/// `InfoTree.foldInfoM f init t` at any monad.
#[lean_obj::lean_export("Lean.Elab.InfoTree.foldInfoM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn fold_info_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    f: Obj,
    init: Obj,
    t: InfoTree,
) -> Obj {
    fold_info_m_go(inst, f, LOption::none(), init, t)
}

/// `InfoTree.collectTermInfoM t f` at any monad: the term infos for which `f` gives a value.
#[lean_obj::lean_export("Lean.Elab.InfoTree.collectTermInfoM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn collect_term_info_m(
    inst: lean_types::init::prelude::Monad<Obj>,
    t: InfoTree,
    f: Obj,
) -> Obj {
    let d = Dict::new(&inst);
    let step = Closure::from_fn_with(
        vec![d.to_pure.clone(), f, d.to_bind.clone()],
        3,
        |c, args| {
            let (ctx, info, result) = (args[0].clone(), Info::cast_ref(&args[1]), args[2].clone());
            let InfoView::OfTermInfo { i } = info.view() else {
                return m_pure(&c[0], result);
            };
            let k = Closure::from_fn_with(vec![c[0].clone(), result], 1, |k, mut args| {
                let r = LOption::<Obj>::from_obj(args.pop().expect("one argument"));
                let out = match r.get() {
                    None => k[1].clone(),
                    Some(a) => {
                        List::cons(a.clone(), List::<Obj>::from_obj(k[1].clone())).into_obj()
                    }
                };
                m_pure(&k[0], out)
            });
            let r = apply_n(&c[1], vec![ctx, i.clone().into_obj()]);
            m_bind(&c[2], r, k.into_obj())
        },
    );
    fold_info_m(inst, step.into_obj(), Obj::boxed(0), t)
}

/// `InfoTree.hoverableInfoAtM? t hoverPos includeStop filter` at any monad.
#[lean_obj::lean_export("Lean.Elab.InfoTree.hoverableInfoAtM?", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn hoverable_info_at_m_q(
    inst: lean_types::init::prelude::Monad<Obj>,
    t: InfoTree,
    hover_pos: PosRaw,
    include_stop: bool,
    filter: Obj,
) -> Obj {
    let d = Dict::new(&inst);
    let post = Closure::from_fn_with(
        vec![
            d.to_pure.clone(),
            hover_pos.into_obj(),
            Obj::boxed(include_stop as usize),
            filter,
            d.to_bind.clone(),
        ],
        4,
        |c, args| {
            let (ctx, info, children) = (args[0].clone(), args[1].clone(), args[2].clone());
            // `results.filterMap (·.join)`.
            let rs: Vec<Obj> = List::<Obj>::cast_ref(&args[3])
                .iter()
                .filter_map(|r| {
                    LOption::<LOption<Obj>>::cast_ref(r)
                        .get()
                        .and_then(|r| r.get().cloned())
                })
                .collect();
            let k = Closure::from_fn_with(
                vec![
                    c[0].clone(),
                    info.clone(),
                    ctx.clone(),
                    children.clone(),
                    c[1].clone(),
                    c[2].clone(),
                ],
                1,
                |k, mut args| {
                    let results: Vec<Hover> =
                        List::<Obj>::from_obj(args.pop().expect("one argument"))
                            .iter()
                            .map(|r| {
                                let p = Prod::<HoverableInfoPrio, InfoWithCtx>::cast_ref(r);
                                (p.fst().clone(), p.snd().clone())
                            })
                            .collect();
                    let r = hover_node(
                        ContextInfo::cast_ref(&k[2]),
                        Info::cast_ref(&k[1]),
                        Trees::cast_ref(&k[3]),
                        results,
                        PosRaw::cast_ref(&k[4]),
                        k[5].unbox() != Some(0),
                    );
                    let r = match r {
                        None => LOption::<Prod<HoverableInfoPrio, InfoWithCtx>>::none(),
                        Some((p, i)) => LOption::some(Prod::new(p, i)),
                    };
                    m_pure(&k[0], r.into_obj())
                },
            );
            let filtered = apply_n(
                &c[3],
                vec![ctx, info, children, List::from_vec(rs).into_obj()],
            );
            m_bind(&c[4], filtered, k.into_obj())
        },
    );
    let last = Closure::from_fn_with(vec![d.to_pure.clone()], 1, |c, mut args| {
        let r = LOption::<LOption<Prod<HoverableInfoPrio, InfoWithCtx>>>::from_obj(
            args.pop().expect("one argument"),
        );
        let best = r.get().and_then(|r| r.get()).map(|p| p.snd().clone());
        let out = match best {
            Some(b) => match b.info().view() {
                InfoView::OfTermInfo { i: ti }
                    if crate::data::util::sorry::is_synthetic_sorry(ti.expr()) =>
                {
                    LOption::<InfoWithCtx>::none()
                }
                _ => LOption::some(b),
            },
            None => LOption::none(),
        };
        m_pure(&c[0], out.into_obj())
    });
    let r = visit_m_go(
        inst,
        pre_true(d.to_pure.clone()),
        post.into_obj(),
        LOption::none(),
        t,
    );
    m_bind(&d.to_bind, r, last.into_obj())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "util/derived.rs"]
pub mod derived;
