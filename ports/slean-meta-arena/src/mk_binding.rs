//! `MkBinding` on the arena's terms (Lean v4.36.0's `src/Lean/MetavarContext.lean`): free variables
//! made the binders of a term, and of what its unassigned metavariables may come to stand for.

use crate::R;
use crate::assign::{head_beta, lctx_code, local_decl_depends_on, of_lctx_code};
use crate::{ArenaCtx, Checker, DelayedAssign, MVarKind, beta_rev, decline, ensure_mvar};
use slean_kernel::error::LocalDecl;
use slean_kernel::walk::Memo;
use slean_term::{BinderInfo, ExprId, ExprView, NameId, Natural, Terms as _, TermsMut as _};

/// One of the variables bound, as its declaration has it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Var {
    pub name: NameId,
    pub ty: ExprId,
    pub bi: BinderInfo,
    /// A `let`'s or `have`'s value, and whether it is a `have`'s (`nondep`).
    pub value: Option<(ExprId, bool)>,
}

impl Var {
    /// The declaration of `x` in the local context.
    pub(crate) fn of<C: ArenaCtx>(chk: &mut Checker<'_, C>, x: ExprId) -> R<Var> {
        Ok(crate::infer::fvar_decl(chk, x)?.into())
    }
}

impl From<LocalDecl> for Var {
    /// (A `have`'s declaration shows no value.)
    fn from(d: LocalDecl) -> Var {
        Var {
            name: d.name,
            ty: d.ty,
            bi: d.bi,
            value: d.value.map(|v| (v, false)),
        }
    }
}

/// `mkBinding`'s flags (`usedOnly` is false in all).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Binding {
    /// `fun`s, not `∀`s.
    pub lambda: bool,
    /// A `let` nothing under it uses is dropped (`usedLetOnly`).
    pub used_let_only: bool,
    /// `fun x => f x` is `f` (`etaReduce`).
    pub eta_reduce: bool,
    /// A `have` becomes a `fun` or a `∀` (`generalizeNondepLet`).
    pub generalize_nondep_let: bool,
}

/// `mkForallFVars xs e`
pub fn mk_forall_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    let how = Binding {
        lambda: false,
        used_let_only: true,
        eta_reduce: false,
        generalize_nondep_let: true,
    };
    mk_declared(chk, xs, e, how)
}

/// `mkLambdaFVars xs e (etaReduce := eta_reduce)`
pub fn mk_lambda_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
    eta_reduce: bool,
) -> R<ExprId> {
    let how = Binding {
        lambda: true,
        used_let_only: true,
        eta_reduce,
        generalize_nondep_let: true,
    };
    mk_declared(chk, xs, e, how)
}

/// `mapLetDecl n ty v k (nondep := have)`: what `k` makes of the variable, under the `let` or `have` again; without it where nothing uses
/// the variable (`usedLetOnly`). `None`: `k` makes nothing.
pub fn map_let_decl<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    (n, ty, v, have): (NameId, ExprId, ExprId, bool),
    k: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<Option<ExprId>>,
) -> R<Option<ExprId>> {
    crate::synth::with_let_decl(chk, (n, ty, v, have), |chk, x| {
        let Some(e) = k(chk, x)? else {
            return Ok(None);
        };
        // (its declaration shows no value where it's a `have`'s)
        let var = Var {
            name: n,
            ty,
            bi: BinderInfo::Default,
            value: Some((v, have)),
        };
        let how = Binding {
            lambda: true,
            used_let_only: true,
            eta_reduce: false,
            generalize_nondep_let: false,
        };
        mk_binding(chk, &[x], &[var], e, how).map(Some)
    })
}

/// `LocalContext.mkLambda xs e`, the `xs` variables without a value: their types as they stand, where
/// [`mk_lambda_fvars`] beta-reduces the head of each.
pub(crate) fn lctx_mk_lambda<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
) -> R<ExprId> {
    let mut r = chk.abstract_fvars(e, xs);
    for (i, &x) in xs.iter().enumerate().rev() {
        let x = Var::of(chk, x)?;
        let ty = chk.abstract_fvars(x.ty, &xs[..i]);
        r = chk.st.mk_lam(x.name, ty, r, x.bi);
    }
    Ok(r)
}

/// [`mk_binding`] of `xs` as the local context declares them.
fn mk_declared<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    e: ExprId,
    how: Binding,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(e);
    }
    let vars = xs.iter().map(|&x| Var::of(chk, x));
    let vars = vars.collect::<R<smallvec::SmallVec<[Var; 4]>>>()?;
    mk_binding(chk, xs, &vars, e, how)
}

/// `mkBinding isLambda lctx xs e`, `vars` the declarations of `xs`.
pub(crate) fn mk_binding<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    vars: &[Var],
    e: ExprId,
    how: Binding,
) -> R<ExprId> {
    chk.ctx.called(crate::beats::BINDING);
    let e = elim_mvar_deps(chk, xs, e)?;
    let mut r = chk.abstract_fvars(e, xs);
    for (i, x) in vars.iter().enumerate().rev() {
        // `abstractRange xs i t`
        let part = |chk: &mut Checker<'_, C>, t: ExprId| -> R<ExprId> {
            let t = elim_mvar_deps(chk, xs, t)?;
            Ok(chk.abstract_fvars(t, &xs[..i]))
        };
        r = match x.value {
            Some((value, nondep)) if !(nondep && how.generalize_nondep_let) => {
                if how.used_let_only && !chk.has_loose_bvar(r, 0) {
                    chk.lower_loose_bvars(r, 1, 1)
                } else {
                    let ty = part(chk, x.ty)?;
                    let value = part(chk, value)?;
                    chk.st.mk_let(x.name, ty, value, r, nondep)
                }
            }
            _ => {
                let ty = head_beta(chk, x.ty);
                let ty = part(chk, ty)?;
                let bi = if x.value.is_some() {
                    BinderInfo::Default
                } else {
                    x.bi
                };
                if how.lambda {
                    mk_lambda(chk, x.name, bi, ty, r, how.eta_reduce)
                } else {
                    chk.st.mk_pi(x.name, ty, r, bi)
                }
            }
        };
    }
    Ok(r)
}

/// `mkLambda' x bi t b etaReduce`
fn mk_lambda<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    x: NameId,
    bi: BinderInfo,
    t: ExprId,
    b: ExprId,
    eta_reduce: bool,
) -> ExprId {
    if eta_reduce
        && let ExprView::App(f, a) = chk.st.expr_view(b)
        && matches!(chk.st.expr_view(a), ExprView::BVar(0))
        && !chk.has_loose_bvar(f, 0)
    {
        return chk.lower_loose_bvars(f, 1, 1);
    }
    chk.st.mk_lam(x, t, b, bi)
}

/// `elimMVarDeps xs e`: the assigned metavariables' values in their places, and each unassigned one
/// `?m` with some of `xs` in its local context replaced by a new one without them, applied to them
/// (`?m := ?n xs`). Universes stay as they are, assigned or not.
fn elim_mvar_deps<C: ArenaCtx>(chk: &mut Checker<'_, C>, xs: &[ExprId], e: ExprId) -> R<ExprId> {
    if !chk.st.expr(e).has_expr_mvar() {
        return Ok(e);
    }
    chk.ctx.called(crate::beats::ELIM_MVARS);
    let mut elim = Elim {
        xs: xs.iter().filter_map(|&x| lctx_code(chk, x)).collect(),
        memo: Memo::default(),
        undeclared: 0,
        beats: 0,
    };
    let r = elim.elim(chk, e);
    chk.ctx.called(elim.beats);
    r
}

/// A run of `MkBinding.elim`.
struct Elim {
    /// `xs`, by their codes in a local context ([`lctx_code`]).
    xs: smallvec::SmallVec<[u32; 8]>,
    /// The cache, by the terms' keys ([`crate::structural_key_of`]).
    memo: Memo<ExprId>,
    /// How often it met a metavariable that nobody declares, which Lean's reports as a panic (spec 027 FR55).
    undeclared: u32,
    /// What Lean's takes (spec 001 FR5), but for `betaRev`.
    beats: crate::beats::Call,
}

impl Elim {
    fn visit<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
        if !chk.st.expr(e).has_expr_mvar() {
            return Ok(e);
        }
        let key = crate::structural_key_of(chk, e);
        if let Some(r) = self.memo.get(key) {
            self.beats += crate::beats::MET_AGAIN;
            return Ok(r);
        }
        let undeclared = self.undeclared;
        let r = self.elim(chk, e)?;
        // The first parts of a walk are worked out again where they occur again. Not one with metadata: another term with this key gets
        // `r`, not what would be made of itself. Nor one with a panic, which Lean's reports once, as it keeps each part.
        match chk.st.expr(e).has_mdata() || self.undeclared != undeclared {
            true => self.memo.record(key, r),
            false => self.memo.insert(key, r),
        }
        Ok(r)
    }

    fn visit_all<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, args: &mut [ExprId]) -> R<bool> {
        let mut changed = false;
        for a in args {
            let a2 = self.visit(chk, *a)?;
            changed |= a2 != *a;
            *a = a2;
        }
        Ok(changed)
    }

    /// `e` itself when nothing under it changed.
    fn elim<C: ArenaCtx>(&mut self, chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
        let e_view = chk.st.expr_view(e);
        self.beats += crate::beats::elim(e_view, chk.st.app_num_args(e));
        Ok(match e_view {
            ExprView::App(..) | ExprView::MVar(_) => {
                let mut args = Vec::new();
                let f = chk.st.app_spine(e, &mut args);
                self.app(chk, e, f, args)?
            }
            ExprView::Lam(n, t, b, bi) => {
                let (t2, b2) = (self.visit(chk, t)?, self.visit(chk, b)?);
                if (t2, b2) == (t, b) {
                    e
                } else {
                    chk.st.mk_lam(n, t2, b2, bi)
                }
            }
            ExprView::Pi(n, t, b, bi) => {
                let (t2, b2) = (self.visit(chk, t)?, self.visit(chk, b)?);
                if (t2, b2) == (t, b) {
                    e
                } else {
                    chk.st.mk_pi(n, t2, b2, bi)
                }
            }
            ExprView::Let(n, t, v, b, nd) => {
                let (t2, v2) = (self.visit(chk, t)?, self.visit(chk, v)?);
                let b2 = self.visit(chk, b)?;
                if (t2, v2, b2) == (t, v, b) {
                    e
                } else {
                    chk.st.mk_let(n, t2, v2, b2, nd)
                }
            }
            ExprView::MData(m, x) => {
                let x2 = self.visit(chk, x)?;
                if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
            }
            ExprView::Proj(sn, i, x) => {
                let x2 = self.visit(chk, x)?;
                if x2 == x {
                    e
                } else {
                    chk.st.mk_proj(sn, i, x2)
                }
            }
            _ => e,
        })
    }

    /// `elimApp xs f args`, `e` being `f args`: an assigned head is followed, its value applied with
    /// `betaRev` when it is a `fun`. (The arguments are visited first, those that go with it too.)
    fn app<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        f: ExprId,
        mut args: Vec<ExprId>,
    ) -> R<ExprId> {
        let mut head = f;
        while matches!(chk.st.expr_view(head), ExprView::MVar(_)) {
            ensure_mvar(chk, head);
            let Some(v) = chk.ctx.mctx().value(head) else {
                let (head2, changed) = self.mvar(chk, head, &mut args)?;
                if !changed && head2 == f {
                    return Ok(e);
                }
                let r = chk.st.mk_apps(head2, &args);
                if head2 != head {
                    // The same term again is this one, no other new metavariable.
                    self.memo.record(crate::structural_key_of(chk, e), r);
                }
                return Ok(r);
            };
            if matches!(chk.st.expr_view(v), ExprView::Lam(..)) {
                self.visit_all(chk, &mut args)?;
                let b = beta_rev(chk, v, &args, false);
                return self.elim(chk, b);
            }
            head = v;
        }
        let head2 = self.visit(chk, head)?;
        let changed = self.visit_all(chk, &mut args)?;
        Ok(if changed || head2 != f {
            chk.st.mk_apps(head2, &args)
        } else {
            e
        })
    }

    /// `elimMVar xs m args` for the unassigned `m`, whose declaration is looked up before the arguments are visited: what stands for it, and
    /// whether an argument changed.
    fn mvar<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        m: ExprId,
        args: &mut [ExprId],
    ) -> R<(ExprId, bool)> {
        let Some(d) = chk.ctx.mctx().decl(m) else {
            // (The default's local context has no variable.)
            C::undeclared_mvar(chk, m);
            self.undeclared += 1;
            return Ok((m, self.visit_all(chk, args)?));
        };
        if !self.xs.iter().any(|k| d.lctx.contains(k)) {
            return Ok((m, self.visit_all(chk, args)?));
        }
        let d = d.clone();
        let changed = self.visit_all(chk, args)?;
        let opaque = d.kind == MVarKind::SyntheticOpaque;
        let kind = if chk.ctx.mctx().read_only(&d) {
            MVarKind::SyntheticOpaque
        } else {
            d.kind
        };
        // `collectForwardDeps`: the variables of `xs` in its context and those that may depend on them.
        let mut codes: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
        for &k in d.lctx.iter() {
            if self.xs.contains(&k)
                || !codes.is_empty() && {
                    let x = of_lctx_code(chk, k);
                    local_decl_depends_on(chk, &d.lctx, x, &codes)
                }
            {
                codes.push(k);
            }
        }
        let xs: Vec<ExprId> = codes.iter().map(|&k| of_lctx_code(chk, k)).collect();
        let mut vars: Vec<Var> = Vec::with_capacity(xs.len());
        for &x in &xs {
            let Some(x) = C::local_decl_in(chk, &d.lctx, x) else {
                return decline("elimMVar: an unknown variable of a metavariable's context");
            };
            vars.push(x.into());
        }
        let after = d.lctx.iter().skip_while(|k| **k != codes[0]).count();
        self.beats += crate::beats::elim_mvar(xs.len(), after - xs.len());
        let lctx = d.lctx.without(&codes);
        let mut under = Elim {
            xs: codes,
            memo: Memo::default(),
            undeclared: 0,
            beats: 0,
        };
        let ty = under.aux_mvar_type(chk, &xs, &vars, kind, d.ty)?;
        self.beats += under.beats;
        self.undeclared += under.undeclared;
        // `mkMVarApp`: a `let` variable is an argument of a synthetic opaque one only.
        let applied = xs.iter().zip(&vars);
        let applied =
            applied.filter(|(_, x)| kind == MVarKind::SyntheticOpaque || x.value.is_none());
        let applied: Vec<ExprId> = applied.map(|(&x, _)| x).collect();
        let n = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
            &mut chk.st,
            ty,
            kind,
            lctx,
            d.num_scope_args + Natural::from(applied.len()),
        );
        let r = chk.st.mk_apps(n, &applied);
        if opaque {
            // `?n xs := ?m`, or the pending one of `?m`'s own delayed assignment.
            let (pending, nested) = match chk.ctx.mctx().delayed(m) {
                Some(da) => (da.pending, da.fvars.clone()),
                None => (m, Vec::new()),
            };
            let mut fvars = xs;
            fvars.extend(nested);
            let da = DelayedAssign { fvars, pending };
            chk.ctx.mctx_mut().add_delayed(n, da);
        } else {
            chk.ctx.mctx_mut().assign(m, r);
        }
        Ok((r, changed))
    }

    /// `mkAuxMVarType lctx xs kind e (usedLetOnly := true)`: the type of a metavariable of kind `kind`
    /// that stands for one of type `e` with the variables `xs` taken from its context.
    fn aux_mvar_type<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        xs: &[ExprId],
        vars: &[Var],
        kind: MVarKind,
        e: ExprId,
    ) -> R<ExprId> {
        let mut part = |chk: &mut Checker<'_, C>, i: usize, t: ExprId| -> R<ExprId> {
            let t = if chk.st.expr(t).has_expr_mvar() {
                self.elim(chk, t)?
            } else {
                t
            };
            Ok(chk.abstract_fvars(t, &xs[..i]))
        };
        let opaque = kind == MVarKind::SyntheticOpaque;
        let mut r = part(chk, xs.len(), e)?;
        for (i, x) in vars.iter().enumerate().rev() {
            r = match x.value {
                Some((value, false)) => {
                    let used = chk.has_loose_bvar(r, 0);
                    if !used && !opaque {
                        chk.lower_loose_bvars(r, 1, 1)
                    } else {
                        let ty = head_beta(chk, x.ty);
                        let ty = part(chk, i, ty)?;
                        if used {
                            let value = part(chk, i, value)?;
                            r = chk.st.mk_let(x.name, ty, value, r, false);
                            if opaque {
                                r = slean_kernel::lift_loose_bvars(&mut chk.st, r, 0, 1);
                            }
                        }
                        if opaque {
                            chk.st.mk_pi(x.name, ty, r, BinderInfo::Default)
                        } else {
                            r
                        }
                    }
                }
                _ => {
                    let ty = head_beta(chk, x.ty);
                    let ty = part(chk, i, ty)?;
                    let bi = if x.value.is_some() {
                        BinderInfo::Default
                    } else {
                        x.bi
                    };
                    chk.st.mk_pi(x.name, ty, r, bi)
                }
            };
        }
        Ok(r)
    }
}
