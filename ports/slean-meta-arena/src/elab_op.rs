//! `Lean.Elab.Term.Op` (Lean/Elab/Extra.lean, Lean v4.36.0) over the arena: the elaborators of
//! `binop%`, `unop%` and `binrel%` (spec 027 FR28). An operator tree's leaves are elaborated with
//! no expected type ([`to_tree`]), their maximal type found ([`analyze`]), the leaves of unknown
//! type unified with it ([`apply_coe`]), and the operators applied ([`to_expr_core`]). Where Lean
//! would insert a coercion (`hasCoe`, `mkCoe`), the native elaborator declines.

use slean_kernel::R;
use slean_term::{ExprId, ExprView, NameId, NameView, Terms as _, TermsMut as _};

use crate::elab::{
    ElabInfoRecord, ElabState, ElabTerm, OpKind, Unified, app_head, cleanup_annotations,
    elab_const_head_elab, elab_term_go, ensure_has_type, synthesize_pending_insts, unify,
};
use crate::elab_app::{App, Arg, elab_app_args};
use crate::{ArenaCtx, Checker, InstSynth, MVarKind, decline, infer, inst};

/// `Tree`: an operator tree, its operators resolved and its leaves elaborated.
enum Tree {
    /// `.term ref infoTrees val`: a leaf, with the info recorded since the leaf before it (the
    /// operators' completions on the way to it among it).
    Term {
        val: ExprId,
        infos: Vec<ElabInfoRecord>,
    },
    /// `.binop ref .regular f lhs rhs`, `ref` the syntax at the info slot `slot`.
    BinOp {
        slot: u32,
        f: ExprId,
        lhs: Box<Tree>,
        rhs: Box<Tree>,
    },
    /// `.unop ref f arg`.
    UnOp {
        slot: u32,
        f: ExprId,
        arg: Box<Tree>,
    },
    /// `.macroExpansion macroName stx stx' nested`, `stx` at the info slot `slot`.
    MacroExpansion { slot: u32, nested: Box<Tree> },
}

/// `AnalyzeResult`.
#[derive(Default)]
struct AnalyzeResult {
    /// `max?`.
    max: Option<ExprId>,
    /// `hasUncomparable`: two leaves' types have no coercion in either direction.
    has_uncomparable: bool,
    /// `hasUnknown`: a leaf's type is unknown ([`is_unknown`]).
    has_unknown: bool,
}

/// `elabOp` on `stx` (`binop%`, `unop%`).
pub(crate) fn elab_op<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    stx: &ElabTerm,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let start = es.info_count();
    let tree = to_tree(chk, es, start, stx)?;
    to_expr(chk, es, start, tree, expected_ty)
}

/// `elabBinRelCore` (`noProp := false`) on `binrel% f lhs rhs`, the syntax at the info slot
/// `slot`: the tree of both sides, typed without the expected type.
pub(crate) fn elab_bin_rel<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: &ElabTerm,
    args: &[ElabTerm],
    slot: u32,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let [lhs, rhs] = args else {
        return decline("binrel: not two operands");
    };
    let start = es.info_count();
    let f = resolve_id(chk, es, f)?;
    // `withSynthesizeLight`.
    let outer_scope = es.enter_synth_scope();
    let from = es.scope_from();
    let lhs = Box::new(to_tree(chk, es, start, lhs)?);
    let rhs = Box::new(to_tree(chk, es, start, rhs)?);
    let tree = Tree::BinOp { slot, f, lhs, rhs };
    let r = analyze(chk, es, &tree, None)?;
    let e = match (r.max, tree) {
        (Some(max), tree) if !r.has_uncomparable => {
            let tree = apply_coe(chk, es, start, tree, max, None, true)?;
            to_expr_core(chk, es, tree)?
        }
        (_, Tree::BinOp { lhs, rhs, .. }) => {
            // The default elaboration strategy.
            let lhs = to_expr_core(chk, es, *lhs)?;
            let rhs = to_expr_core(chk, es, *rhs)?;
            let lhs_ty = infer::infer_type(chk, lhs)?;
            ensure_has_type(chk, rhs, Some(lhs_ty))?;
            elab_op_args(chk, es, slot, f, &[lhs, rhs], expected_ty)?
        }
        _ => unreachable!("the relation's own tree"),
    };
    synthesize_pending_insts(chk, es, from, false)?;
    es.leave_synth_scope(outer_scope);
    Ok(e)
}

/// `toTree`: the tree of `s`, whose info records start at `start`.
fn to_tree<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    start: usize,
    s: &ElabTerm,
) -> R<Tree> {
    let tree = to_tree_go(chk, es, start, s)?;
    // `synthesizeSyntheticMVars (postpone := .yes)`.
    synthesize_pending_insts(chk, es, es.scope_from(), false)?;
    Ok(tree)
}

/// `toTree.go`. (The lowering expanded the operands' macros and unwrapped their parentheses.)
fn to_tree_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    start: usize,
    s: &ElabTerm,
) -> R<Tree> {
    Ok(match s {
        // `processBinOp`, `processUnOp`.
        ElabTerm::Op {
            kind: OpKind::BinOp | OpKind::UnOp,
            f,
            args,
            info_idx,
        } => {
            let (slot, f) = (*info_idx, resolve_id(chk, es, f)?);
            match &args[..] {
                [arg] => Tree::UnOp {
                    slot,
                    f,
                    arg: Box::new(to_tree_go(chk, es, start, arg)?),
                },
                [lhs, rhs] => Tree::BinOp {
                    slot,
                    f,
                    lhs: Box::new(to_tree_go(chk, es, start, lhs)?),
                    rhs: Box::new(to_tree_go(chk, es, start, rhs)?),
                },
                _ => return decline("op: not one or two operands"),
            }
        }
        ElabTerm::OpMacro { inner, info_idx } => Tree::MacroExpansion {
            slot: *info_idx,
            nested: Box::new(to_tree_go(chk, es, start, inner)?),
        },
        // `processLeaf`.
        leaf => Tree::Term {
            val: elab_term_go(chk, es, leaf, None)?,
            infos: es.take_infos_from(start),
        },
    })
}

/// `resolveId? f`: the operator, with its `CompletionInfo.id` and no `TermInfo`
/// ([`ElabState::record_op_head`]).
fn resolve_id<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    f: &ElabTerm,
) -> R<ExprId> {
    let (e, slot) = match f {
        ElabTerm::FVar { id, info_idx } => (*id, *info_idx),
        ElabTerm::Const {
            name,
            levels,
            info_idx,
        } => (
            elab_const_head_elab(chk, *name, levels.as_deref())?,
            *info_idx,
        ),
        _ => return decline("op: an operator that is neither a constant nor a variable"),
    };
    es.record_op_head(slot, e);
    Ok(e)
}

/// `hasCoe fromType toType`: whether `coerceSimple?` coerces a variable of type `from` to `to`.
/// Lean then coerces the leaves it has to, and records the coercion's modules: declined.
fn has_coe<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &ElabState,
    from: ExprId,
    to: ExprId,
) -> R<bool> {
    let coe_t = es.names().coe_t;
    if chk.find_or_load_const(coe_t).is_none() {
        return Ok(false);
    }
    let u = infer::get_level(chk, from)?;
    let v = infer::get_level(chk, to)?;
    let us = chk.st.intern_levels(&[u, v]);
    let coe_t = chk.st.mk_const(coe_t, us);
    let open = chk.ctx.mctx().open_locals.len();
    let x = C::static_name(chk, "x");
    let found = crate::synth::with_local_decl(chk, x, from, |chk, x| {
        let code = crate::assign::lctx_code(chk, x).expect("a local declaration's variable");
        chk.ctx.mctx_mut().open_locals.push(code);
        let ty = chk.st.mk_apps(coe_t, &[from, x, to]);
        has_instance(chk, ty)
    });
    chk.ctx.mctx_mut().open_locals.truncate(open);
    if found? {
        return decline("op: a coercion between two leaves' types");
    }
    Ok(false)
}

/// `trySynthInstance ty` finds an instance (`.some _`), which is not kept.
fn has_instance<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<bool> {
    if chk.st.expr(ty).has_level_mvar() {
        // `synthInstance?` may assign it.
        return decline("op: a class at an unknown universe");
    }
    let created = chk.ctx.mctx().created_mark();
    let cp = chk.ctx.mctx().checkpoint();
    let lctx = chk.ctx.mctx().current_lctx();
    let m = chk
        .ctx
        .mctx_mut()
        .mk_fresh_expr_mvar_in(&mut chk.st, ty, MVarKind::Synthetic, lctx, 0);
    let r = C::synth_inst_value(chk, m);
    chk.ctx.mctx_mut().rollback(cp);
    chk.ctx.mctx_mut().forget_created(created);
    Ok(matches!(r?, InstSynth::Found(_)))
}

/// `isUnknown`: whether the type `t` is headed by a metavariable.
fn is_unknown<C: ArenaCtx>(chk: &Checker<'_, C>, mut t: ExprId) -> bool {
    loop {
        match chk.st.expr_view(t) {
            ExprView::MVar(_) => return true,
            ExprView::App(f, _) => t = f,
            ExprView::Let(_, _, _, b, _) => t = b,
            ExprView::MData(_, e) => t = e,
            _ => return false,
        }
    }
}

/// `(← instantiateMVars t).cleanupAnnotations`.
fn clean_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, es: &ElabState, t: ExprId) -> ExprId {
    let t = inst(chk, t);
    cleanup_annotations(chk, &es.names(), t)
}

/// `isDefEqGuarded a b`: `false` where `isDefEq` throws that it is stuck on a metavariable.
fn is_def_eq_guarded<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let cp = chk.ctx.mctx().checkpoint();
    match unify(chk, a, b) {
        Unified::Equal => return Ok(true),
        Unified::NotEqual => {}
        Unified::NoAnswer(e) if crate::is_stuck(&e) => {}
        Unified::NoAnswer(e) => return Err(e),
    }
    chk.ctx.mctx_mut().rollback(cp);
    Ok(false)
}

/// `analyze`: the maximal type of the leaves of `t` and of the expected type.
fn analyze<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &ElabState,
    t: &Tree,
    expected_ty: Option<ExprId>,
) -> R<AnalyzeResult> {
    let mut r = AnalyzeResult::default();
    if let Some(et) = expected_ty {
        let et = clean_type(chk, es, et);
        r.max = (!is_unknown(chk, et)).then_some(et);
    }
    analyze_go(chk, es, t, &mut r)?;
    Ok(r)
}

/// `analyze.go`.
fn analyze_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &ElabState,
    t: &Tree,
    r: &mut AnalyzeResult,
) -> R<()> {
    if r.has_uncomparable {
        return Ok(());
    }
    match t {
        Tree::MacroExpansion { nested, .. } => analyze_go(chk, es, nested, r),
        Tree::BinOp { lhs, rhs, .. } => {
            analyze_go(chk, es, lhs, r)?;
            analyze_go(chk, es, rhs, r)
        }
        Tree::UnOp { arg, .. } => analyze_go(chk, es, arg, r),
        Tree::Term { val, .. } => {
            let ty = infer::infer_type(chk, *val)?;
            let ty = clean_type(chk, es, ty);
            if is_unknown(chk, ty) {
                r.has_unknown = true;
                return Ok(());
            }
            let Some(max) = r.max else {
                r.max = Some(ty);
                return Ok(());
            };
            // Under `withNewMCtxDepth`, with `isDefEqStuckEx := true`.
            let same = max == ty
                || crate::with_new_mctx_depth(chk, |chk| {
                    let mut cfg = chk.ctx.config();
                    cfg.is_def_eq_stuck_ex = true;
                    C::with_config(chk, cfg, |chk| is_def_eq_guarded(chk, max, ty))
                })?;
            if !same && !has_coe(chk, es, ty, max)? {
                if has_coe(chk, es, max, ty)? {
                    r.max = Some(ty);
                } else {
                    r.has_uncomparable = true;
                }
            }
            Ok(())
        }
    }
}

/// `elabAppArgs f #[] args expectedType? (resultIsOutParamSupport := false)` on the elaborated
/// operands `args`, for the notation at the info slot `slot` (`mkBinOp`, `mkUnOp`: with no expected
/// type).
fn elab_op_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    slot: u32,
    f: ExprId,
    args: &[ExprId],
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let args: Vec<Arg<'_>> = args.iter().map(|&a| Arg::Expr(a)).collect();
    let app = App {
        args: &args,
        result_is_out_param_support: false,
        ..App::atom(f, slot)
    };
    elab_app_args(chk, es, app, expected_ty)
}

/// `toExprCore`: each operator applied inside its own node, each leaf's info put back at its place.
fn to_expr_core<C: ArenaCtx>(chk: &mut Checker<'_, C>, es: &mut ElabState, t: Tree) -> R<ExprId> {
    let slot = match &t {
        Tree::Term { .. } => None,
        Tree::BinOp { slot, .. } | Tree::UnOp { slot, .. } | Tree::MacroExpansion { slot, .. } => {
            es.enter_info(*slot, None)
        }
    };
    let r = match t {
        Tree::Term { val, infos } => {
            es.put_infos(infos);
            return Ok(val);
        }
        Tree::BinOp { slot, f, lhs, rhs } => to_expr_core(chk, es, *lhs).and_then(|lhs| {
            let rhs = to_expr_core(chk, es, *rhs)?;
            elab_op_args(chk, es, slot, f, &[lhs, rhs], None)
        }),
        Tree::UnOp { slot, f, arg } => {
            to_expr_core(chk, es, *arg).and_then(|arg| elab_op_args(chk, es, slot, f, &[arg], None))
        }
        Tree::MacroExpansion { nested, .. } => to_expr_core(chk, es, *nested),
    };
    es.leave_info(slot, &r);
    r
}

/// The class of the operator `f` (`fName.getPrefix`), when `f` is a constant.
fn op_class<C: ArenaCtx>(chk: &Checker<'_, C>, f: ExprId) -> Option<NameId> {
    let ExprView::Const(f, _) = chk.st.expr_view(f) else {
        return None;
    };
    Some(match chk.st.name_view(f) {
        NameView::Str(p, _) | NameView::Num(p, _) => p,
        NameView::Anonymous => NameId::ANONYMOUS,
    })
}

/// `hasHeterogeneousDefaultInstances f maxType lhs`: whether the operator's class has, besides its
/// homogeneous one, a default instance whose other argument is of `max`'s type constructor.
fn has_heterogeneous_default_instances<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    max: ExprId,
    lhs: bool,
) -> R<bool> {
    let Some(class) = op_class(chk, f) else {
        return Ok(false);
    };
    let head = app_head(chk, max);
    let ExprView::Const(type_name, _) = chk.st.expr_view(head) else {
        return Ok(false);
    };
    let insts = C::default_instances(chk, class);
    if insts.len() <= 1 {
        return Ok(false);
    }
    for i in insts {
        let Some(ci) = chk.find_or_load_const(i) else {
            return decline("op: a default instance not found");
        };
        let mut ty = ci.cval().ty;
        while let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) {
            ty = b;
        }
        if let ExprView::App(f1, _) = chk.st.expr_view(ty)
            && let ExprView::App(f2, rhs_ty) = chk.st.expr_view(f1)
            && let ExprView::App(_, lhs_ty) = chk.st.expr_view(f2)
        {
            let head = app_head(chk, if lhs { rhs_ty } else { lhs_ty });
            if matches!(chk.st.expr_view(head), ExprView::Const(n, _) if n == type_name) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `hasHomogeneousInstance f maxType`: whether the operator's class has an instance at `max` in all
/// three positions.
fn has_homogeneous_instance<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    max: ExprId,
) -> R<bool> {
    let Some(class) = op_class(chk, f) else {
        return Ok(false);
    };
    // Lean answers `false` where `mkAppM` throws, which declines here.
    let ty = crate::simp::mk_const_app_m(chk, class, &[max; 3])?;
    has_instance(chk, ty)
}

/// `applyCoe.go`: `t` with its leaves of unknown type unified with `max`; under an operator whose
/// class has no instance at `max`, its operands elaborated on their own ([`to_expr`]) and the
/// application made a leaf. A leaf Lean coerces is declined. `f`: the operator `t` is an operand
/// of, and whether it is the left one; `is_pred`: `t` is the relation (`binrel%`).
fn apply_coe<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    start: usize,
    t: Tree,
    max: ExprId,
    f: Option<(ExprId, bool)>,
    is_pred: bool,
) -> R<Tree> {
    Ok(match t {
        Tree::BinOp {
            slot,
            f: op,
            lhs,
            rhs,
        } => {
            if is_pred || has_homogeneous_instance(chk, op, max)? {
                let lhs = apply_coe(chk, es, start, *lhs, max, Some((op, true)), false)?;
                let rhs = apply_coe(chk, es, start, *rhs, max, Some((op, false)), false)?;
                Tree::BinOp {
                    slot,
                    f: op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                }
            } else {
                let lhs = to_expr(chk, es, start, *lhs, None)?;
                let rhs = to_expr(chk, es, start, *rhs, None)?;
                Tree::Term {
                    val: elab_op_args(chk, es, slot, op, &[lhs, rhs], None)?,
                    infos: es.take_infos_from(start),
                }
            }
        }
        Tree::UnOp { slot, f, arg } => Tree::UnOp {
            slot,
            f,
            arg: Box::new(apply_coe(chk, es, start, *arg, max, None, false)?),
        },
        Tree::Term { val, .. } => {
            let ty = infer::infer_type(chk, val)?;
            let ty = clean_type(chk, es, ty);
            let heterogeneous = match f {
                Some((f, lhs)) if is_unknown(chk, ty) => {
                    has_heterogeneous_default_instances(chk, f, max, lhs)?
                }
                _ => false,
            };
            if !heterogeneous && !is_def_eq_guarded(chk, max, ty)? {
                return decline("op: a leaf Lean coerces");
            }
            t
        }
        Tree::MacroExpansion { slot, nested } => Tree::MacroExpansion {
            slot,
            nested: Box::new(apply_coe(chk, es, start, *nested, max, f, is_pred)?),
        },
    })
}

/// `toExpr`.
fn to_expr<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    start: usize,
    tree: Tree,
    expected_ty: Option<ExprId>,
) -> R<ExprId> {
    let r = analyze(chk, es, &tree, expected_ty)?;
    let e = match r.max {
        Some(max) if !r.has_uncomparable => {
            let tree = apply_coe(chk, es, start, tree, max, None, false)?;
            let e = to_expr_core(chk, es, tree)?;
            if !r.has_unknown {
                // The maximal type recorded (`discard <| isDefEqGuarded`).
                let ty = infer::infer_type(chk, e)?;
                is_def_eq_guarded(chk, ty, max)?;
            }
            e
        }
        _ => to_expr_core(chk, es, tree)?,
    };
    ensure_has_type(chk, e, expected_ty)?;
    Ok(e)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::tests::{TestCtx, with_test_checker};
    use slean_term::{BinderInfo, LevelsId};

    fn leaf(chk: &mut Checker<'_, TestCtx>, ty: ExprId) -> Tree {
        let val = chk.mk_local_decl(NameId::ANONYMOUS, ty, BinderInfo::Default);
        Tree::Term {
            val,
            infos: Vec::new(),
        }
    }

    fn op(lhs: Tree, rhs: Tree) -> Tree {
        Tree::BinOp {
            slot: crate::elab::NO_INFO,
            f: ExprId(0),
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// spec 027 FR28: `analyze` compares the leaves' types as Lean's does, under `withNewMCtxDepth`
    /// with `isDefEqStuckEx := true`: types that differ only by universe metavariables
    /// (`Sort ?u` and `Sort ?v`, as `Cardinal.{?u}` and `Cardinal.{?v}`) are not the same type, and
    /// comparing them assigns nothing. The first type known is the maximal one; a leaf of unknown
    /// type is only noted; two types without a coercion are uncomparable.
    #[test]
    fn analyze_compares_types_without_assigning() {
        with_test_checker(|chk| {
            let es = ElabState::new(&mut chk.st, false);
            let u = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let v = chk.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut chk.st);
            let su = chk.st.mk_sort(u);
            let sv = chk.st.mk_sort(v);
            let t = op(leaf(chk, su), leaf(chk, sv));
            let r = analyze(chk, &es, &t, None).expect("analyzed");
            assert_eq!(r.max, Some(su));
            assert!(r.has_uncomparable && !r.has_unknown);
            assert_eq!(inst(chk, sv), sv, "no universe metavariable assigned");
            let t = op(leaf(chk, su), leaf(chk, su));
            assert!(
                !analyze(chk, &es, &t, None)
                    .expect("analyzed")
                    .has_uncomparable
            );

            let t_nm = chk.st.mk_name_from_dotted("T");
            let u_nm = chk.st.mk_name_from_dotted("U");
            let t_ty = chk.st.mk_const(t_nm, LevelsId::EMPTY);
            let u_ty = chk.st.mk_const(u_nm, LevelsId::EMPTY);
            let lctx = chk.ctx.mctx().current_lctx();
            let sort = infer::infer_type(chk, t_ty).expect("T's type");
            let alpha = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                &mut chk.st,
                sort,
                MVarKind::Natural,
                lctx,
                0,
            );
            let t = op(leaf(chk, alpha), op(leaf(chk, t_ty), leaf(chk, t_ty)));
            let r = analyze(chk, &es, &t, None).expect("analyzed");
            assert_eq!(r.max, Some(t_ty));
            assert!(r.has_unknown && !r.has_uncomparable);
            assert_eq!(inst(chk, alpha), alpha, "the unknown type left to applyCoe");
            // The expected type is the first candidate.
            let r = analyze(chk, &es, &t, Some(u_ty)).expect("analyzed");
            assert_eq!(r.max, Some(u_ty));
            assert!(r.has_uncomparable);
        });
    }
}
