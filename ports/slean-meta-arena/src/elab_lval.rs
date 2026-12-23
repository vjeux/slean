//! Dot notation in the native elaborator (`e.f`, `e.i`, `x.f`, `e |>.f`), ported from Lean
//! v4.36.0's `src/Lean/Elab/App.lean` (`elabAppLValsAux`, `resolveLValLoop`, `consumeImplicits`,
//! `resolveLValAux`, `mkBaseProjections`, `addLValArg`, `typeMatchesBaseName`; Copyright (c) 2019
//! Microsoft Corporation, Apache 2.0).
//!
//! What resolves natively: a field of a structure or of one of its parents (`projFn`), a method in
//! the namespace of the type's head constant or in `Function`'s (`const`), and a structure's field
//! index. The host's [`ArenaCtx::lval_target`] does the environment lookups. Everything else
//! declines, so the full elaborator runs: a type headed by a metavariable (Lean postpones), field
//! indices of non-structures (`Expr.proj`), methods found only in a parent structure's namespace,
//! recursors and `elab_as_elim` methods, private or deprecated targets, and every error (its
//! message comes from the full elaborator).

use crate::elab::{
    ElabErrInfo, ElabNames, ElabState, ElabTerm, app_head, cleanup_annotations, elab_const_head,
    is_param_annotation, mk_inst_mvar,
};
use crate::elab_app::{App, Arg, NamedArg, elab_app_args};
use crate::{ArenaCtx, Checker, MVarKind, Transparency, decline, infer, inst};
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

/// One access of a dot-notation chain (`LVal`).
#[derive(Clone, Debug)]
pub enum LValSel {
    /// `.f` (`LVal.fieldName`): the field's simple name.
    Field {
        /// `Name.mkSimple fieldName`.
        name: NameId,
        /// Explicit universe levels (`e.f.{u}`), on the chain's last access only.
        levels: Option<Vec<LevelId>>,
        /// Syntax slot of the `identProj` node around the field (`addProjTermInfo`).
        info_idx: u32,
        /// Syntax slot of the field itself (`lval.getRef`, the error context of the
        /// metavariables `consumeImplicits` makes).
        ref_idx: u32,
    },
    /// `.i` (`LVal.fieldIdx`), counted from 1.
    Idx {
        /// The index as written.
        idx: u32,
        /// Explicit universe levels, on the chain's last access only.
        levels: Option<Vec<LevelId>>,
        /// Syntax slot of the `identProj` node around the index.
        info_idx: u32,
        /// Syntax slot of the index itself (`lval.getRef`).
        ref_idx: u32,
    },
}

/// The access [`ArenaCtx::lval_target`] resolves.
#[derive(Clone, Copy, Debug)]
pub enum LValKey {
    /// `.f`: the field's simple name.
    Field(NameId),
    /// `.i`, counted from 1.
    Idx(u32),
}

/// What an access names (`LValResolution`).
#[derive(Clone, Debug)]
pub enum LValTarget {
    /// `projFn`: field `f` of the structure `base` (the type's head or one of its parents).
    ProjFn {
        /// The parent projections from the type's structure to `base`
        /// (`getPathToBaseStructure?`; empty when `base` is the type's structure).
        path: Vec<NameId>,
        /// `(getFieldInfo? base f).projFn`.
        proj_fn: NameId,
        /// `base`'s number of parameters (the `self` argument's `numImplicitParams`).
        num_params: u32,
    },
    /// `const`: the declaration `S.f` found in the namespace of `S`, the type's head constant
    /// (`findMethod?`), or `Function.f` on a function type.
    Method {
        /// The declaration.
        name: NameId,
        /// The type `addLValArg` looks for among the declaration's parameters: `S`, or `Function`.
        base: NameId,
    },
}

/// The answer of [`ArenaCtx::lval_target`].
#[derive(Clone, Debug)]
pub enum LValLookup {
    /// The access resolves.
    Found(LValTarget),
    /// `resolveLValAux` throws: the caller unfolds the type and retries (`resolveLValLoop`).
    NotFound,
    /// It throws an error with a hint, whose code action stays in the info tree, whatever the
    /// retry gives (`MessageData.hint`'s `pushInfoLeaf`).
    NotFoundHint,
    /// Valid Lean outside the native subset.
    Decline,
}

/// `elabAppLValsAux` once the head `f` is elaborated: the accesses `lvals` applied one by one, the
/// last one to `args` (the `TermInfo` of the head is the caller's). `ref_slot` is the term's
/// syntax, the reference of its applications' error contexts.
pub(crate) fn elab_lvals<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut f: ExprId,
    lvals: &[LValSel],
    args: &[ElabTerm],
    expected_ty: Option<ExprId>,
    ref_slot: u32,
) -> R<ExprId> {
    // `hasArgs` is the final application's, for every access of the chain.
    let has_args = !args.is_empty();
    for (i, lval) in lvals.iter().enumerate() {
        let last = i + 1 == lvals.len();
        let (levels, info_idx) = match lval {
            LValSel::Field {
                levels, info_idx, ..
            }
            | LValSel::Idx {
                levels, info_idx, ..
            } => (levels.as_deref(), *info_idx),
        };
        if let LValSel::Field { ref_idx, .. } = lval {
            // `addDotCompletionInfo`.
            es.record_dot_completion(*ref_idx, f, expected_ty);
        }
        let (e, target) = resolve_lval(chk, es, f, lval, has_args, ref_slot)?;
        let rest = if last { args } else { &[] };
        let mut args: Vec<Arg<'_>> = rest.iter().map(Arg::Stx).collect();
        let mut named_args = Vec::new();
        let head = match target {
            LValTarget::ProjFn {
                path,
                proj_fn,
                num_params,
            } => {
                let e = mk_base_projections(chk, &path, e)?;
                let pf = elab_const_head(chk, proj_fn, levels)?;
                es.record(info_idx, pf, None);
                named_args.push(NamedArg {
                    name: C::static_name(chk, "self"),
                    val: Arg::Expr(e),
                    num_implicit_params: num_params,
                });
                pf
            }
            LValTarget::Method { name, base } => {
                let c = elab_const_head(chk, name, levels)?;
                es.record(info_idx, c, None);
                match add_lval_arg(chk, &es.names(), base, c, rest.len())? {
                    LValArg::Positional(i) => args.insert(i, Arg::Expr(e)),
                    LValArg::Named(name) => named_args.push(NamedArg {
                        name,
                        val: Arg::Expr(e),
                        num_implicit_params: 0,
                    }),
                }
                c
            }
        };
        let app = App {
            named_args,
            args: &args,
            ..App::atom(head, ref_slot)
        };
        f = elab_app_args(chk, es, app, expected_ty.filter(|_| last))?;
        if last {
            return Ok(f);
        }
    }
    decline("dot notation: no access")
}

/// `resolveLVal` / `resolveLValLoop`: the access on `e`'s type, after its implicit arguments, the
/// type's head definition unfolded while the access does not resolve. `cur_ref` is the reference
/// Lean's elaboration has there (the application's syntax, `elabAppFn`'s).
fn resolve_lval<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    e: ExprId,
    lval: &LValSel,
    has_args: bool,
    cur_ref: u32,
) -> R<(ExprId, LValTarget)> {
    let (key, ref_idx) = match lval {
        LValSel::Field { name, ref_idx, .. } => (LValKey::Field(*name), *ref_idx),
        LValSel::Idx { idx, ref_idx, .. } => (LValKey::Idx(*idx), *ref_idx),
    };
    let mut e = e;
    let mut ty = infer::infer_type(chk, e)?;
    loop {
        let (e1, t1) = consume_implicits(chk, es, e, ty, has_args, ref_idx, cur_ref)?;
        // `tryPostponeIfMVar` / `isMVarApp`: the full elaborator postpones or applies default
        // instances.
        let t1 = inst(chk, t1);
        let s = match chk.st.expr_view(app_head(chk, t1)) {
            ExprView::Const(s, _) => Some(s),
            ExprView::Pi(..) => None,
            ExprView::MVar(_) => return decline("dot notation: the type is not known"),
            _ => return decline("dot notation: the type is not a constant application"),
        };
        match C::lval_target(chk, s, key) {
            LValLookup::Found(target) => return Ok((e1, target)),
            LValLookup::Decline => return decline("dot notation: outside the native subset"),
            LValLookup::NotFoundHint if es.record_info => {
                return decline("dot notation: a hint in the info tree");
            }
            LValLookup::NotFound | LValLookup::NotFoundHint => {
                match crate::defeq::unfold_definition(chk, t1)? {
                    Some(t2) => {
                        e = e1;
                        ty = t2;
                    }
                    None => return decline("dot notation: the access does not resolve"),
                }
            }
        }
    }
}

/// `consumeImplicits`: `whnfCore` of the type, then an argument for each leading implicit
/// (strict-implicit too when the application has arguments) or instance-implicit parameter, with
/// the error context Lean registers for it at the access (`ref_idx`, `lval.getRef`); an instance
/// left pending is registered at the current reference (`cur_ref`: `mkInstMVar`'s
/// `registerSyntheticMVarWithCurrentRef`).
fn consume_implicits<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    es: &mut ElabState,
    mut e: ExprId,
    mut ty: ExprId,
    has_args: bool,
    ref_idx: u32,
    cur_ref: u32,
) -> R<(ExprId, ExprId)> {
    loop {
        ty = chk.whnf_core(ty, false, false)?;
        let ExprView::Pi(_, d, b, bi) = chk.st.expr_view(ty) else {
            return Ok((e, ty));
        };
        let lctx = chk.ctx.mctx().current_lctx();
        let m = match bi {
            BinderInfo::Implicit | BinderInfo::StrictImplicit
                if bi == BinderInfo::Implicit || has_args =>
            {
                let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                    &mut chk.st,
                    d,
                    MVarKind::Natural,
                    lctx,
                    0,
                );
                // `registerMVarErrorHoleInfo`.
                es.push_err(ElabErrInfo::Hole {
                    mvar: m,
                    slot: ref_idx,
                });
                m
            }
            BinderInfo::InstImplicit => {
                let m = mk_inst_mvar(chk, es, d, cur_ref, None)?;
                // `registerMVarErrorImplicitArgInfo`, with the application it makes.
                let app = chk.st.mk_app(e, m);
                es.push_err(ElabErrInfo::ImplicitArg {
                    mvar: m,
                    slot: ref_idx,
                    app,
                });
                m
            }
            _ if is_param_annotation(chk, d, es.names().opt_param) => {
                let ExprView::App(_, default) = chk.st.expr_view(d) else {
                    unreachable!("`optParam α default`");
                };
                default
            }
            _ => return Ok((e, ty)),
        };
        e = chk.st.mk_app(e, m);
        ty = chk.instantiate_body(b, m);
    }
}

/// `mkBaseProjections`: `e` projected along `path` to a parent structure, each projection applied
/// to the parameters of `whnf` of the value's type.
fn mk_base_projections<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    path: &[NameId],
    mut e: ExprId,
) -> R<ExprId> {
    for &proj_fn in path {
        let ty = infer::infer_type(chk, e)?;
        let ty = chk.whnf(ty)?;
        let mut params = Vec::new();
        let mut h = ty;
        while let ExprView::App(f, a) = chk.st.expr_view(h) {
            params.push(a);
            h = f;
        }
        let ExprView::Const(_, us) = chk.st.expr_view(h) else {
            return decline("dot notation: a parent projection of a value of unknown type");
        };
        params.reverse();
        let pf = chk.st.mk_const(proj_fn, us);
        let pf = chk.st.mk_apps(pf, &params);
        e = chk.st.mk_app(pf, e);
    }
    Ok(e)
}

/// Where `addLValArg` puts the value.
enum LValArg {
    /// `args.insertIdx i (Arg.expr e)`.
    Positional(usize),
    /// `namedArgs.push { name, val := Arg.expr e }`.
    Named(NameId),
}

/// `addLValArg` with positional arguments only: the value is the first parameter of the
/// declaration `f` whose type is an application of `base` (`typeMatchesBaseName`), positionally
/// when it is explicit and the `num_args` arguments reach it, else by its name. Lean runs it under
/// `withoutModifyingState`: its metavariables are discarded, the names they took are not (the name
/// generator is never restored).
fn add_lval_arg<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    base: NameId,
    f: ExprId,
    num_args: usize,
) -> R<LValArg> {
    let cp = chk.ctx.mctx().checkpoint();
    let created = chk.ctx.mctx().created_mark();
    let r = add_lval_arg_go(chk, names, base, f, num_args);
    chk.ctx.mctx_mut().rollback(cp);
    chk.ctx.mctx_mut().forget_created(created);
    r
}

fn add_lval_arg_go<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    base: NameId,
    f: ExprId,
    num_args: usize,
) -> R<LValArg> {
    let mut f_type = infer::infer_type(chk, f)?;
    let mut arg_idx = 0usize;
    // `unusableNamedArgs`: the parameters passed, whose names a later one may not reuse.
    let mut unusable = Vec::new();
    loop {
        // `forallMetaTelescope fType`: every leading binder's metavariable first, then the scan.
        let lctx = chk.ctx.mctx().current_lctx();
        let mut binders = Vec::new();
        let mut t = f_type;
        while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(t) {
            let x = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
                &mut chk.st,
                d,
                MVarKind::Natural,
                lctx.clone(),
                0,
            );
            binders.push((n, d, bi));
            t = chk.instantiate_body(b, x);
        }
        for (n, d, bi) in binders {
            if type_matches_base_name(chk, names, d, base)? {
                if arg_idx <= num_args && bi == BinderInfo::Default {
                    return Ok(LValArg::Positional(arg_idx));
                }
                if unusable.contains(&n) {
                    return decline("dot notation: a parameter that cannot be named");
                }
                return Ok(LValArg::Named(n));
            }
            if bi == BinderInfo::Default {
                arg_idx += 1;
            }
            unusable.push(n);
        }
        let t = chk.whnf(t)?;
        if !matches!(chk.st.expr_view(t), ExprView::Pi(..)) {
            // `coerceToFunction?`, or no usable parameter (an error).
            return decline("dot notation: no parameter takes the value");
        }
        f_type = t;
    }
}

/// `typeMatchesBaseName` at reducible-and-instances transparency.
fn type_matches_base_name<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    names: &ElabNames,
    ty: ExprId,
    base: NameId,
) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    C::with_config(chk, cfg, |chk| {
        if base == C::static_name(chk, "Function") {
            let t = chk.whnf(ty)?;
            return Ok(matches!(chk.st.expr_view(t), ExprView::Pi(..)));
        }
        let mut ty = ty;
        loop {
            let clean = cleanup_annotations(chk, names, ty);
            if is_app_of(chk, clean, base) {
                return Ok(true);
            }
            let t = chk.whnf_core(ty, false, false)?;
            if is_app_of(chk, t, base) {
                return Ok(true);
            }
            match crate::defeq::unfold_definition(chk, t)? {
                Some(t2) => ty = t2,
                None => return Ok(false),
            }
        }
    })
}

fn is_app_of<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, n: NameId) -> bool {
    matches!(chk.st.expr_view(app_head(chk, e)), ExprView::Const(c, _) if c == n)
}
