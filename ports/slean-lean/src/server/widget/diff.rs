//! Port of `Lean.Widget.Diff` (`src/Lean/Widget/Diff.lean`): diffs between expressions, used to
//! decorate the goals before and after a tactic. The `showTacticDiff` option registration stays
//! compiled; `ExprDiff`'s append is [`expr_diff_append`], also behind the `Append` instance here.
//!
//! An `ExprDiff` is two `PosMap ExprDiffTag`s (`Std.TreeMap Nat ExprDiffTag compare`), its tags
//! enumerations boxed in the maps.

use crate::meta::basic::MetaOps;
use crate::meta::synth_instance::throw_error;
use crate::server::support;
use crate::server::widget::interactive_code::subexpr_info_with_diff_tag;
use crate::server::widget::interactive_goal::sanitize_names;
use lean_obj::except::try_catch;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::elab::info_tree::types::TacticInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::MessageData;
use lean_types::lean::sub_expr::SubExpr;
use lean_types::lean::widget::diff::{ExprDiff, ExprDiffTag};
use lean_types::lean::widget::interactive_code::{DiffTag, SubexprInfo};
use lean_types::lean::widget::interactive_goal::{
    InteractiveGoal, InteractiveGoals, InteractiveHypothesisBundle,
};
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};
use slean_rt::containers::tree_map::raw as tree_raw;

type PosMap = Obj;

fn nat_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    Nat::cast_ref(a).cmp(Nat::cast_ref(b))
}

fn pos_map_insert(m: PosMap, p: Nat, d: ExprDiffTag) -> PosMap {
    tree_raw::insert(&nat_cmp, m, p.into_obj(), Boxed::new(d).into_obj())
}

fn pos_map_singleton(p: Nat, d: ExprDiffTag) -> PosMap {
    pos_map_insert(tree_raw::empty(), p, d)
}

/// `Std.TreeMap.mergeWith (fun _ _ b => b) a b`: `b`'s entries inserted into `a`, in order.
fn pos_map_merge_right(a: PosMap, b: &PosMap) -> PosMap {
    tree_raw::foldl(b, a, |acc, k, v| {
        tree_raw::insert(&nat_cmp, acc, k.clone(), v.clone())
    })
}

/// `Lean.Widget.ExprDiffTag.toDiffTag useAfter tag`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiffTag.toDiffTag", boxed, repr(x1 = u8), ret_repr = u8)]
pub fn expr_diff_tag_to_diff_tag(use_after: bool, tag: ExprDiffTag) -> DiffTag {
    match (use_after, tag) {
        (true, ExprDiffTag::Change) => DiffTag::WasChanged,
        (false, ExprDiffTag::Change) => DiffTag::WillChange,
        (true, ExprDiffTag::Delete) => DiffTag::WasDeleted,
        (false, ExprDiffTag::Delete) => DiffTag::WillDelete,
        (true, ExprDiffTag::Insert) => DiffTag::WasInserted,
        (false, ExprDiffTag::Insert) => DiffTag::WillInsert,
    }
}

/// `Lean.Widget.ExprDiffTag.toString tag`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiffTag.toString", boxed, repr(x0 = u8))]
pub fn expr_diff_tag_to_string(tag: ExprDiffTag) -> LString {
    static CHANGE: LeanLazy<LString> = LeanLazy::new(|| LString::new("change"));
    static DELETE: LeanLazy<LString> = LeanLazy::new(|| LString::new("delete"));
    static INSERT: LeanLazy<LString> = LeanLazy::new(|| LString::new("insert"));
    match tag {
        ExprDiffTag::Change => CHANGE.get().clone(),
        ExprDiffTag::Delete => DELETE.get().clone(),
        ExprDiffTag::Insert => INSERT.get().clone(),
    }
}

fn empty_diff() -> ExprDiff {
    ExprDiff::mk(tree_raw::empty(), tree_raw::empty())
}

fn diff_of(before: PosMap, after: PosMap) -> ExprDiff {
    ExprDiff::mk(before, after)
}

/// `a ++ b` (`instAppendExprDiff`): both maps merged, `b`'s tags winning.
pub fn expr_diff_append(a: ExprDiff, b: &ExprDiff) -> ExprDiff {
    let before = pos_map_merge_right(a.changes_before().clone(), b.changes_before());
    let after = pos_map_merge_right(a.changes_after().clone(), b.changes_after());
    diff_of(before, after)
}

/// `Lean.Widget.ExprDiff.insertBeforeChange p d δ`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff.insertBeforeChange", boxed, repr(x1 = u8))]
pub fn expr_diff_insert_before_change(p: Nat, d: ExprDiffTag, delta: ExprDiff) -> ExprDiff {
    let before = pos_map_insert(delta.changes_before().clone(), p, d);
    diff_of(before, delta.changes_after().clone())
}

/// `Lean.Widget.ExprDiff.insertAfterChange p d δ`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff.insertAfterChange", boxed, repr(x1 = u8))]
pub fn expr_diff_insert_after_change(p: Nat, d: ExprDiffTag, delta: ExprDiff) -> ExprDiff {
    let after = pos_map_insert(delta.changes_after().clone(), p, d);
    diff_of(delta.changes_before().clone(), after)
}

/// `Lean.Widget.ExprDiff.withChangePos before after d`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff.withChangePos", boxed, repr(x2 = u8))]
pub fn expr_diff_with_change_pos(before: Nat, after: Nat, d: ExprDiffTag) -> ExprDiff {
    let changes_after = pos_map_singleton(after, d);
    let changes_before = pos_map_singleton(before, d);
    diff_of(changes_before, changes_after)
}

/// `Lean.Widget.ExprDiff.withChange before after d`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff.withChange", boxed, repr(x2 = u8))]
pub fn expr_diff_with_change(before: SubExpr, after: SubExpr, d: ExprDiffTag) -> ExprDiff {
    with_change(&before, &after, d)
}

fn with_change(before: &SubExpr, after: &SubExpr, d: ExprDiffTag) -> ExprDiff {
    expr_diff_with_change_pos(before.pos().clone(), after.pos().clone(), d)
}

/// `Lean.Widget.ExprDiff.isEmpty d`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff.isEmpty", boxed)]
pub fn expr_diff_is_empty(d: &ExprDiff) -> bool {
    tree_raw::size(d.changes_after()) == 0 && tree_raw::size(d.changes_before()) == 0
}

fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `e.withApp Prod.mk`: the head and the arguments.
fn with_app(e: &Expr) -> (Expr, LArray<Expr>) {
    (
        crate::data::vocab::expr::get_app_fn(e),
        crate::data::vocab::expr::get_app_args(e.clone()),
    )
}

/// `Lean.Widget.exprDiffCore before after` (MetaM): the diff of two subexpressions, comparing
/// function arguments recursively and binders by name, info and type.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.exprDiffCore", boxed)]
pub fn expr_diff_core(
    m: &mut MetaM<'_>,
    before: SubExpr,
    after: SubExpr,
) -> Result<ExprDiff, Exception> {
    if eqv(before.expr(), after.expr()) {
        return Ok(empty_diff());
    }
    match (before.expr().view(), after.expr().view()) {
        (ExprView::Mdata { expr: e0, .. }, _) => {
            let before = before.clone().with_expr(e0.clone());
            expr_diff_core(m, before, after)
        }
        (_, ExprView::Mdata { expr: e1, .. }) => {
            let after = after.clone().with_expr(e1.clone());
            expr_diff_core(m, before, after)
        }
        (ExprView::App { .. }, ExprView::App { .. }) => {
            let (fn0, args0) = with_app(after.expr());
            let (fn1, args1) = with_app(before.expr());
            if !eqv(&fn0, &fn1) || args0.len() != args1.len() {
                return Ok(with_change(&before, &after, ExprDiffTag::Change));
            }
            let n = Nat::small(args0.len());
            let mut acc = empty_diff();
            let mut diffs = Vec::with_capacity(args0.len());
            // `Array.zip args₀ args₁`, destructured as `(beforeArg, afterArg)`.
            for (i, (before_arg, after_arg)) in args0.iter().zip(args1.iter()).enumerate() {
                let i = Nat::small(i);
                let b = SubExpr::mk(
                    before_arg.clone(),
                    crate::data::vocab::sub_expr::push_nary_arg(&n, &i, before.pos()),
                );
                let a = SubExpr::mk(
                    after_arg.clone(),
                    crate::data::vocab::sub_expr::push_nary_arg(&n, &i, after.pos()),
                );
                diffs.push(expr_diff_core(m, b, a)?);
            }
            for d in &diffs {
                acc = expr_diff_append(acc, d);
            }
            Ok(acc)
        }
        (ExprView::ForallE { .. }, _) => expr_diff_core_pi_diff(m, before, after),
        (
            ExprView::Lam {
                binder_name: n0,
                binder_type: d0,
                body: b0,
                binder_info: i0,
            },
            ExprView::Lam {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                binder_info: i1,
            },
        ) => {
            if n0 != n1 || i0 != i1 {
                return Ok(with_change(&before, &after, ExprDiffTag::Change));
            }
            let dd = expr_diff_core(
                m,
                SubExpr::mk(
                    d0.clone(),
                    crate::data::vocab::sub_expr::push_binding_domain(before.pos()),
                ),
                SubExpr::mk(
                    d1.clone(),
                    crate::data::vocab::sub_expr::push_binding_domain(after.pos()),
                ),
            )?;
            if expr_diff_is_empty(&dd) {
                expr_diff_core(
                    m,
                    SubExpr::mk(
                        b0.clone(),
                        crate::data::vocab::sub_expr::push_binding_body(before.pos()),
                    ),
                    SubExpr::mk(
                        b1.clone(),
                        crate::data::vocab::sub_expr::push_binding_body(after.pos()),
                    ),
                )
            } else {
                let w = expr_diff_with_change_pos(
                    crate::data::vocab::sub_expr::push_binding_body(before.pos()),
                    crate::data::vocab::sub_expr::push_binding_body(after.pos()),
                    ExprDiffTag::Change,
                );
                Ok(expr_diff_append(dd, &w))
            }
        }
        (
            ExprView::Proj {
                type_name: n0,
                idx: i0,
                r#struct: e0,
            },
            ExprView::Proj {
                type_name: n1,
                idx: i1,
                r#struct: e1,
            },
        ) => {
            if n0 != n1 || i0 != i1 {
                Ok(with_change(&before, &after, ExprDiffTag::Change))
            } else {
                expr_diff_core(
                    m,
                    SubExpr::mk(
                        e0.clone(),
                        crate::data::vocab::sub_expr::push_proj(before.pos()),
                    ),
                    SubExpr::mk(
                        e1.clone(),
                        crate::data::vocab::sub_expr::push_proj(after.pos()),
                    ),
                )
            }
        }
        _ => Ok(with_change(&before, &after, ExprDiffTag::Change)),
    }
}

/// `Lean.Widget.exprDiffCore.piDiff before after` (MetaM): binders identified by name, info and
/// type; an `intros` (the binders of `after` a suffix of `before`'s) diffs the body against
/// `after` and marks the dropped binders deleted.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.exprDiffCore.piDiff", boxed)]
pub fn expr_diff_core_pi_diff(
    m: &mut MetaM<'_>,
    before: SubExpr,
    after: SubExpr,
) -> Result<ExprDiff, Exception> {
    let ExprView::ForallE {
        binder_name: n0,
        binder_type: d0,
        body: b0,
        binder_info: i0,
    } = before.expr().view()
    else {
        return Ok(empty_diff());
    };
    if let ExprView::ForallE {
        binder_name: n1,
        binder_type: d1,
        body: b1,
        binder_info: i1,
    } = after.expr().view()
        && n0 == n1
        && i0 == i1
    {
        // Assume that these are the same binders.
        let dd = expr_diff_core(
            m,
            SubExpr::mk(
                d0.clone(),
                crate::data::vocab::sub_expr::push_binding_domain(before.pos()),
            ),
            SubExpr::mk(
                d1.clone(),
                crate::data::vocab::sub_expr::push_binding_domain(after.pos()),
            ),
        )?;
        if expr_diff_is_empty(&dd) {
            // The types have changed, so we can no longer meaningfully compare the targets.
            let (b0, b1) = (b0.clone(), b1.clone());
            let (bp, ap) = (
                crate::data::vocab::sub_expr::push_binding_body(before.pos()),
                crate::data::vocab::sub_expr::push_binding_body(after.pos()),
            );
            return m.with_local_decl(n0.clone(), i0, d0.clone(), |m, x| {
                expr_diff_core(
                    m,
                    SubExpr::mk(slean_leanobj::instantiate::instantiate1(&b0, &x), bp),
                    SubExpr::mk(slean_leanobj::instantiate::instantiate1(&b1, &x), ap),
                )
            });
        } else {
            let w = expr_diff_with_change_pos(
                crate::data::vocab::sub_expr::push_binding_body(before.pos()),
                crate::data::vocab::sub_expr::push_binding_body(after.pos()),
                ExprDiffTag::Change,
            );
            return Ok(expr_diff_append(dd, &w));
        }
    }
    // In this case, the after expression does not match the before expression; a special case
    // is intros.
    let names_after = crate::data::vocab::expr::get_forall_binder_names(after.expr());
    let names_before = crate::data::vocab::expr::get_forall_binder_names(before.expr());
    let beq = slean_init::lean_globals::init::prelude::INST_B_EQ
        .get()
        .clone();
    if let Some(s) = slean_init::core_data::init::data::list::basic::list_is_suffix_of_q(
        lean_obj::retype(beq),
        lean_obj::retype(names_after),
        lean_obj::retype(names_before),
    )
    .get()
    .map(|s| lean_types::List::<Name>::from_obj(s.clone().into_obj()))
    {
        let s: Vec<Name> = s.iter().cloned().collect();
        if s.is_empty() {
            static MSG: LeanLazy<MessageData> = LeanLazy::new(|| support::msg("should not happen"));
            return throw_error(m, MSG.get().clone());
        }
        let body0 =
            crate::data::vocab::expr::get_forall_body_max_depth(Nat::small(s.len()), before.expr());
        // This can fail when we use `before`'s mvar context, in which case we skip the diff.
        let saved = m.save_state()?;
        let after2 = after.clone();
        let before_pos = before.pos().clone();
        let s2 = s.clone();
        let mut delta = try_catch(
            m,
            move |m| {
                let mut fvars = Vec::with_capacity(s2.len());
                for n in &s2 {
                    fvars.push(crate::meta::basic_misc::exports::get_fvar_from_user_name(
                        m,
                        n.clone(),
                    )?);
                }
                let body =
                    slean_leanobj::instantiate::instantiate_rev(&body0, &LArray::from_vec(fvars));
                expr_diff_core(
                    m,
                    SubExpr::mk(
                        body,
                        crate::data::vocab::sub_expr::push_nth_binding_body(
                            Nat::small(s2.len()),
                            before_pos,
                        ),
                    ),
                    after2,
                )
            },
            |m, _| {
                m.restore(&saved)?;
                Ok(empty_diff())
            },
        )?;
        for i in 0..s.len() {
            let p = crate::data::vocab::sub_expr::push_nth_binding_domain(
                Nat::small(i),
                before.pos().clone(),
            );
            delta = expr_diff_insert_before_change(p, ExprDiffTag::Delete, delta);
        }
        return Ok(delta);
    }
    Ok(with_change(&before, &after, ExprDiffTag::Change))
}

/// `Lean.Widget.exprDiff e₀ e₁ useAfter` (MetaM): `useAfter = false` swaps the roles.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.exprDiff", boxed)]
pub fn expr_diff(
    m: &mut MetaM<'_>,
    e0: Expr,
    e1: Expr,
    use_after: bool,
) -> Result<ExprDiff, Exception> {
    let s0 = SubExpr::mk(e0, Nat::small(1));
    let s1 = SubExpr::mk(e1, Nat::small(1));
    if use_after {
        expr_diff_core(m, s0, s1)
    } else {
        expr_diff_core(m, s1, s0)
    }
}

/// `Lean.Widget.addDiffTags useAfter diff info₁` (MetaM): `info₁`'s tags at changed positions
/// get the matching diff tag (`CodeWithInfos.mergePosMap`).
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.addDiffTags", boxed)]
pub fn add_diff_tags(
    _m: &mut MetaM<'_>,
    use_after: bool,
    diff: ExprDiff,
    info1: TaggedText<SubexprInfo>,
) -> Result<TaggedText<SubexprInfo>, Exception> {
    let cs = if use_after {
        diff.changes_after().clone()
    } else {
        diff.changes_before().clone()
    };
    if tree_raw::size(&cs) == 0 {
        return Ok(info1);
    }
    Ok(merge_tags(use_after, &cs, &info1))
}

/// `tt.mapM` with the merger `fun info d => pure (info.withDiffTag (d.toDiffTag useAfter))`.
fn merge_tags(use_after: bool, cs: &Obj, tt: &TaggedText<SubexprInfo>) -> TaggedText<SubexprInfo> {
    match tt.view() {
        TaggedTextView::Text { a0: s } => TaggedText::text(s.clone()),
        TaggedTextView::Append { a0: as_ } => {
            TaggedText::append(as_.iter().map(|a| merge_tags(use_after, cs, a)).collect())
        }
        TaggedTextView::Tag { a0: info, a1: a } => {
            let info = match tree_raw::get_entry(&nat_cmp, cs, info.subexpr_pos().as_obj()) {
                Some((_, d)) => {
                    let d = Boxed::<ExprDiffTag>::cast_ref(d).get();
                    subexpr_info_with_diff_tag(
                        expr_diff_tag_to_diff_tag(use_after, d),
                        info.clone(),
                    )
                }
                None => info.clone(),
            };
            TaggedText::tag(info, merge_tags(use_after, cs, a))
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.diffHypothesesBundle useAfter ctx₀ h₁` (MetaM): a hypothesis whose name is in
/// `ctx₀` with another fvar has its type diffed; one not in `ctx₀` is inserted (or removed).
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.diffHypothesesBundle", boxed)]
pub fn diff_hypotheses_bundle(
    m: &mut MetaM<'_>,
    use_after: bool,
    ctx0: &LocalContext,
    h1: InteractiveHypothesisBundle,
) -> Result<InteractiveHypothesisBundle, Exception> {
    for (pp_name, fvid) in h1.names().iter().zip(h1.fvar_ids().iter()) {
        if !crate::data::vocab::local_context::contains(ctx0, fvid) {
            let n = slean_init::core_data::init::prelude::name_mk_simple(pp_name.clone());
            if let Some(decl0) =
                crate::data::vocab::local_context::find_from_user_name_q(ctx0, &n).get()
            {
                // On `ctx₀` there is an fvar with the same name as this one.
                let t0 = m.instantiate_mvars(crate::server::support::decl_type(decl0));
                return diff_hypotheses_bundle_with_type_diff(m, use_after, t0, h1.clone());
            } else if use_after {
                return Ok(h1
                    .clone()
                    .with_is_inserted_q(LOption::some(Boxed::new(true))));
            } else {
                return Ok(h1
                    .clone()
                    .with_is_removed_q(LOption::some(Boxed::new(true))));
            }
        }
    }
    // All fvars are present on the original, so we assume no change.
    Ok(h1)
}

/// `Lean.Widget.diffHypothesesBundle.withTypeDiff useAfter t₀ h₁` (MetaM).
#[lean_obj::lean_export(
    "_private.Lean.Widget.Diff.0.Lean.Widget.diffHypothesesBundle.withTypeDiff",
    boxed
)]
pub fn diff_hypotheses_bundle_with_type_diff(
    m: &mut MetaM<'_>,
    use_after: bool,
    t0: Expr,
    h1: InteractiveHypothesisBundle,
) -> Result<InteractiveHypothesisBundle, Exception> {
    let Some(x1) = h1.fvar_ids().get(0).cloned() else {
        static MSG: LeanLazy<MessageData> =
            LeanLazy::new(|| support::msg("internal error: empty fvar list!"));
        return throw_error(m, MSG.get().clone());
    };
    let ty = m.infer_type(Expr::fvar(x1))?;
    let t1 = m.instantiate_mvars(ty);
    let td = expr_diff(m, t0, t1, use_after)?;
    let c1 = add_diff_tags(m, use_after, td, h1.r#type().clone())?;
    Ok(h1.with_type(c1))
}

/// `Lean.Widget.diffHypotheses useAfter lctx₀ hs₁` (MetaM).
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.diffHypotheses", boxed)]
pub fn diff_hypotheses(
    m: &mut MetaM<'_>,
    use_after: bool,
    lctx0: &LocalContext,
    hs1: LArray<InteractiveHypothesisBundle>,
) -> Result<LArray<InteractiveHypothesisBundle>, Exception> {
    let mut out = Vec::with_capacity(hs1.len());
    for h in hs1.iter() {
        out.push(diff_hypotheses_bundle(m, use_after, lctx0, h.clone())?);
    }
    Ok(LArray::from_vec(out))
}

/// `m!"…{g}…"` for an mvar: `MessageData.ofGoal`.
fn of_goal(g: &MVarId) -> MessageData {
    MessageData::of_goal(g.clone())
}

/// `Lean.Widget.diffInteractiveGoal useAfter g₀ i₁` (MetaM): `i₁` decorated by comparison with
/// the goal `g₀`.
#[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.diffInteractiveGoal", boxed)]
pub fn diff_interactive_goal(
    m: &mut MetaM<'_>,
    use_after: bool,
    g0: MVarId,
    i1: InteractiveGoal,
) -> Result<InteractiveGoal, Exception> {
    let Some(md0) = crate::data::vocab::metavar_context::find_decl_q(&m.mctx(), &g0)
        .get()
        .cloned()
    else {
        let msg = MessageData::compose(
            MessageData::compose(support::msg("Failed to find decl for "), of_goal(&g0)),
            support::msg("."),
        );
        return throw_error(m, msg);
    };
    let lctx0 = sanitize_names(md0.lctx().clone(), m.options().clone());
    let hs1 = diff_hypotheses(
        m,
        use_after,
        &lctx0,
        i1.to_interactive_goal_core().hyps().clone(),
    )?;
    let core = i1.to_interactive_goal_core().clone().with_hyps(hs1);
    let i1 = i1.with_to_interactive_goal_core(core);
    let g1 = i1.mvar_id().clone();
    let ty = m.infer_type(Expr::mvar(g0))?;
    let t0 = m.instantiate_mvars(ty);
    let Some(md1) = crate::data::vocab::metavar_context::find_decl_q(&m.mctx(), &g1)
        .get()
        .cloned()
    else {
        let msg = MessageData::compose(support::msg("Unknown goal "), of_goal(&g1));
        return throw_error(m, msg);
    };
    let t1 = m.instantiate_mvars(md1.r#type().clone());
    let td = expr_diff(m, t0, t1, use_after)?;
    let c1 = add_diff_tags(
        m,
        use_after,
        td,
        i1.to_interactive_goal_core().r#type().clone(),
    )?;
    let core = i1.to_interactive_goal_core().clone().with_type(c1);
    Ok(i1
        .with_to_interactive_goal_core(core)
        .with_is_inserted_q(LOption::some(Boxed::new(false))))
}

/// `showTacticDiff` (registered here, default `true`).
fn show_tactic_diff_name() -> &'static Name {
    static N: LeanLazy<Name> = LeanLazy::new(|| support::name(&["showTacticDiff"]));
    N.get()
}

/// `Lean.Widget.diffInteractiveGoals useAfter info igs₁` (MetaM): the goals of `igs₁` decorated
/// with how they differ from the goals on the other side of the tactic `info`.
#[lean_obj::lean_export("Lean.Widget.diffInteractiveGoals", boxed)]
pub fn diff_interactive_goals(
    m: &mut MetaM<'_>,
    use_after: bool,
    info: TacticInfo,
    igs1: InteractiveGoals,
) -> Result<InteractiveGoals, Exception> {
    if !support::get_bool(m.options(), show_tactic_diff_name(), true) {
        return Ok(igs1);
    }
    let goals0: Vec<MVarId> = if use_after {
        info.goals_before().iter().cloned().collect()
    } else {
        info.goals_after().iter().cloned().collect()
    };
    // `parentMap : MVarIdMap MVarIdSet` (local, never escapes): a later insertion of the same
    // goal replaces the earlier one.
    let mut parent_map: Vec<(MVarId, Vec<MVarId>)> = Vec::new();
    for g in info.goals_before().iter() {
        let ms = crate::meta::collect_mvars::exports::get_mvars(m, Expr::mvar(g.clone()))?;
        let ms: Vec<MVarId> = ms.iter().cloned().collect();
        match parent_map.iter_mut().find(|(k, _)| k.name() == g.name()) {
            Some(e) => e.1 = ms,
            None => parent_map.push((g.clone(), ms)),
        }
    }
    let is_parent = |before: &MVarId, after: &MVarId| -> bool {
        match parent_map.iter().find(|(k, _)| k.name() == before.name()) {
            Some((_, xs)) => xs.iter().any(|x| x.name() == after.name()),
            None => false,
        }
    };
    let mut goals = Vec::with_capacity(igs1.goals().len());
    for ig1 in igs1.goals().iter() {
        let g1 = ig1.mvar_id().clone();
        let ig1 = ig1.clone();
        let r =
            crate::server::widget::interactive_goal::with_goal_ctx(m, &g1, |m, _lctx1, _md1| {
                // If the goal is present on the previous version then continue.
                if goals0.iter().any(|g0| g0.name() == g1.name()) {
                    return Ok(ig1.with_is_inserted_q(LOption::none()));
                }
                let found = goals0.iter().find(|g0| {
                    if use_after {
                        is_parent(g0, &g1)
                    } else {
                        is_parent(&g1, g0)
                    }
                });
                let Some(g0) = found.cloned() else {
                    return Ok(if use_after {
                        ig1.with_is_inserted_q(LOption::some(Boxed::new(true)))
                    } else {
                        ig1.with_is_removed_q(LOption::some(Boxed::new(true)))
                    });
                };
                diff_interactive_goal(m, use_after, g0, ig1)
            })?;
        goals.push(r);
    }
    Ok(InteractiveGoals::mk(LArray::from_vec(goals)))
}

#[allow(dead_code)]
fn _unused(_: List<Obj>, _: NameView<'_>) {}

/// `instToStringExprDiffTag`: `⟨ExprDiffTag.toString⟩`.
#[lean_obj::lean_export(
    "_private.Lean.Widget.Diff.0.Lean.Widget.instToStringExprDiffTag",
    module = "Lean.Widget.Diff"
)]
pub fn inst_to_string_expr_diff_tag() -> Obj {
    support::closure_fn(1, |mut a| {
        expr_diff_tag_to_string(Boxed::<ExprDiffTag>::from_obj(a.pop().expect("the tag")).get())
            .into_obj()
    })
    .into_obj()
}

/// `instEmptyCollectionExprDiff`: `⟨{}⟩`, both maps empty.
#[lean_obj::lean_export(
    "_private.Lean.Widget.Diff.0.Lean.Widget.instEmptyCollectionExprDiff",
    module = "Lean.Widget.Diff"
)]
pub fn inst_empty_collection_expr_diff() -> Obj {
    empty_diff().into_obj()
}

/// `instAppendExprDiff`: `append a b`, both maps merged with `Std.TreeMap.mergeWith (fun _ _ b => b)`.
#[lean_obj::lean_export(
    "_private.Lean.Widget.Diff.0.Lean.Widget.instAppendExprDiff",
    module = "Lean.Widget.Diff"
)]
pub fn inst_append_expr_diff() -> Obj {
    support::closure_fn(2, |mut a| {
        let b = ExprDiff::from_obj(a.pop().expect("the second diff"));
        let x = ExprDiff::from_obj(a.pop().expect("the first diff"));
        expr_diff_append(x, &b).into_obj()
    })
    .into_obj()
}

/// `instToStringExprDiff`: `before: [(p:tag), …]\nafter: […]`, the positions in order.
#[lean_obj::lean_export(
    "_private.Lean.Widget.Diff.0.Lean.Widget.instToStringExprDiff",
    module = "Lean.Widget.Diff"
)]
pub fn inst_to_string_expr_diff() -> Obj {
    fn f(p: &PosMap) -> String {
        let mut entries = Vec::new();
        tree_raw::foldl(p, (), |(), k, v| {
            let k = crate::data::vocab::sub_expr::to_string(Nat::cast_ref(k));
            let v = expr_diff_tag_to_string(Boxed::<ExprDiffTag>::from_obj(v.clone()).get());
            entries.push(format!("({}:{})", k.as_str(), v.as_str()));
        });
        format!("[{}]", entries.join(", "))
    }
    support::closure_fn(1, |mut a| {
        use lean_types::lean::widget::diff::ExprDiffApi as _;
        let x = ExprDiff::from_obj(a.pop().expect("the diff"));
        let s = format!(
            "before: {}\nafter: {}",
            f(x.changes_before()),
            f(x.changes_after())
        );
        LString::new(&s).into_obj()
    })
    .into_obj()
}
