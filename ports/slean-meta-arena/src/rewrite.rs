//! Meta's `rw` core on the checker (spec 027 FR21, Stage 4b): `kabstract` and the steps of
//! `MVarId.rewrite` between the rule's elaboration and the goal's replacement, on the question's
//! decoded terms, so that a rewrite crosses into the arena once instead of once per unification
//! its `kabstract` asks. Lean v4.36.0's `src/Lean/Meta/KAbstract.lean` and
//! `src/Lean/Meta/Tactic/Rewrite.lean` (Copyright (c) 2019-2022 Microsoft Corporation, Apache
//! 2.0), step for step, so that the names taken from the generator, the assignments and the
//! terms are Meta's. A step outside the subset declines: the caller rewrites the Lean way, from
//! the start.

use crate::elab::{ElabErrInfo, ElabInfoRecord, ElabState, ElabTerm};
use crate::synth::SynthHost;
use crate::{ArenaCtx, Checker, MVarKind, Transparency, decline};
use rustc_hash::FxHashSet;
use slean_kernel::R;
use slean_term::{BinderInfo, ExprId, ExprView, NameId, Terms as _, TermsMut as _};

/// `Occurrences`: which instances of the pattern `kabstract` abstracts, counted from 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Occs {
    /// `.all`
    All,
    /// `.pos idxs`
    Pos(Vec<u64>),
    /// `.neg idxs`
    Neg(Vec<u64>),
}

impl Occs {
    /// `occs.contains i`
    fn contains(&self, i: u64) -> bool {
        match self {
            Occs::All => true,
            Occs::Pos(v) => v.contains(&i),
            Occs::Neg(v) => !v.contains(&i),
        }
    }
}

/// `Expr.toHeadIndex` (without its `HeadIndex` object): the head under applications, `let`
/// bodies and metadata.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Head {
    Const(NameId),
    /// A free variable, a metavariable or a literal: the term itself.
    Atom(ExprId),
    Proj(NameId, u32),
    Sort,
    Lam,
    Pi,
}

/// `(e.toHeadIndex, e.headNumArgs)` of a closed term. A `let` body's variable at the head is its
/// value for the head index (`toHeadIndexSlow` instantiates the body), read in the context of the
/// `let`s around it; `headNumArgs` stops there (its `go` does not instantiate). `None` at a loose
/// bound variable.
fn head_of<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> Option<(Head, u32)> {
    let mut n = 0;
    let mut counting = true;
    // The values of the `let`s whose bodies the walk entered, the outermost first.
    let mut lets: Vec<ExprId> = Vec::new();
    loop {
        let h = match chk.st.expr_view(e) {
            ExprView::App(f, _) => {
                n += counting as u32;
                e = f;
                continue;
            }
            ExprView::Let(_, _, v, b, _) => {
                lets.push(v);
                e = b;
                continue;
            }
            ExprView::MData(_, x) => {
                e = x;
                continue;
            }
            ExprView::BVar(i) => {
                let k = lets.len().checked_sub(1 + i as usize)?;
                e = lets[k];
                lets.truncate(k);
                counting = false;
                continue;
            }
            ExprView::Const(c, _) => Head::Const(c),
            ExprView::FVar(_)
            | ExprView::MVar(_)
            | ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_) => Head::Atom(e),
            ExprView::Proj(s, i, _) => Head::Proj(s, i),
            ExprView::Sort(_) => Head::Sort,
            ExprView::Lam(..) => Head::Lam,
            ExprView::Pi(..) => Head::Pi,
        };
        return Some((h, n));
    }
}

struct Abstracter<'o> {
    p: ExprId,
    head: (Head, u32),
    occs: &'o Occs,
    /// The next instance's index (from 1).
    next: u64,
    /// How many subterms passed the head test (each then runs `isDefEq`).
    candidates: u64,
    /// Subterms whose visit met no candidate: their visit changes nothing and returns them, at any
    /// binder depth.
    clean: FxHashSet<ExprId>,
}

impl Abstracter<'_> {
    fn visit<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        offset: u32,
    ) -> R<ExprId> {
        if self.clean.contains(&e) {
            return Ok(e);
        }
        let before = self.candidates;
        let r = self.visit_node(chk, e, offset)?;
        if self.candidates == before {
            self.clean.insert(e);
        }
        Ok(r)
    }

    fn visit_node<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        offset: u32,
    ) -> R<ExprId> {
        if chk.st.expr(e).loose_bvar_range() > 0 {
            return self.visit_children(chk, e, offset);
        }
        match head_of(chk, e) {
            Some(h) if h == self.head => {}
            Some(_) => return self.visit_children(chk, e, offset),
            None => return decline("kabstract: a loose bound variable at a head"),
        }
        self.candidates += 1;
        // Meta saves the context so that an instance outside `occs` leaves nothing assigned.
        let cp = chk.ctx.mctx().checkpoint();
        if crate::defeq::is_def_eq(chk, e, self.p)? {
            let i = self.next;
            self.next += 1;
            if self.occs.contains(i) {
                return Ok(chk.st.mk_bvar(offset));
            }
            chk.ctx.mctx_mut().rollback(cp);
        }
        self.visit_children(chk, e, offset)
    }

    fn visit_children<C: ArenaCtx>(
        &mut self,
        chk: &mut Checker<'_, C>,
        e: ExprId,
        offset: u32,
    ) -> R<ExprId> {
        Ok(match chk.st.expr_view(e) {
            ExprView::App(f, a) => {
                let f2 = self.visit(chk, f, offset)?;
                let a2 = self.visit(chk, a, offset)?;
                chk.st.mk_app(f2, a2)
            }
            ExprView::MData(d, x) => {
                let x2 = self.visit(chk, x, offset)?;
                chk.st.mk_mdata(d, x2)
            }
            ExprView::Proj(s, i, x) => {
                let x2 = self.visit(chk, x, offset)?;
                chk.st.mk_proj(s, i, x2)
            }
            ExprView::Let(n, t, v, b, nd) => {
                let t2 = self.visit(chk, t, offset)?;
                let v2 = self.visit(chk, v, offset)?;
                let b2 = self.visit(chk, b, offset + 1)?;
                chk.st.mk_let(n, t2, v2, b2, nd)
            }
            ExprView::Lam(n, d, b, bi) => {
                let d2 = self.visit(chk, d, offset)?;
                let b2 = self.visit(chk, b, offset + 1)?;
                chk.st.mk_lam(n, d2, b2, bi)
            }
            ExprView::Pi(n, d, b, bi) => {
                let d2 = self.visit(chk, d, offset)?;
                let b2 = self.visit(chk, b, offset + 1)?;
                chk.st.mk_pi(n, d2, b2, bi)
            }
            _ => e,
        })
    }
}

/// `kabstract e p occs`: the instances of `p` in `e` (up to `isDefEq` under the current
/// configuration) numbered `occs` replaced by the bound variable of a binder around `e`.
pub fn kabstract<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    p: ExprId,
    occs: &Occs,
) -> R<ExprId> {
    let e = crate::inst(chk, e);
    if matches!(chk.st.expr_view(p), ExprView::FVar(_)) && *occs == Occs::All {
        return Ok(chk.abstract_fvars(e, &[p]));
    }
    let Some(head) = head_of(chk, p) else {
        return decline("kabstract: a pattern headed by a loose bound variable");
    };
    let mut a = Abstracter {
        p,
        head,
        occs,
        next: 1,
        candidates: 0,
        clean: FxHashSet::default(),
    };
    a.visit(chk, e, 0)
}

/// `withLocalDecl n bi d k`: `k` on the new free variable (`mkFreshFVarId`, a name of the
/// generator where the engine follows Meta's caches), a local instance while `k` runs when its
/// type is a class (`withNewLocalInstances`).
fn with_local_decl<C: SynthHost, T>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    d: ExprId,
    bi: BinderInfo,
    k: impl FnOnce(&mut Checker<'_, C>, ExprId) -> R<T>,
) -> R<T> {
    if chk.ctx.follows_lean_caches() {
        chk.ctx.mctx_mut().skip_name();
    }
    let x = chk.mk_local_decl(n, d, bi);
    let before = C::local_instances(chk).len();
    let r = crate::synth::with_new_local_instances(chk, &[x], 0).and_then(|_| k(chk, x));
    C::local_instances(chk).truncate(before);
    r
}

/// What [`rewrite`] answers: the metavariables the rule's telescope made (with their binders'
/// infos and names), whose unassigned ones are new goals, and the rewrite or why Meta fails it.
pub struct Rewritten {
    /// The telescope's metavariables, in order.
    pub mvars: Vec<ExprId>,
    /// Their binders' infos.
    pub binder_infos: Vec<BinderInfo>,
    /// Their binders' names (each metavariable's user name).
    pub binder_names: Vec<NameId>,
    /// The rewrite's result.
    pub outcome: Outcome,
}

/// A rewrite's result: Lean's `RewriteResult`, or why Meta throws (the caller throws Meta's
/// error from the question's state).
pub enum Outcome {
    /// Lean's `RewriteResult` fields: `eNew`, the expression rewritten, and `eqProof : e = eNew`.
    Done {
        /// `eNew`
        e_new: ExprId,
        /// `eqProof`
        eq_proof: ExprId,
        /// `rhs.hasBinderNameHint`: the caller resolves the hints in `e_new`
        /// (`resolveBinderNameHint`).
        binder_name_hint: bool,
    },
    /// `matchEq?` found no equality in the rule's type `ty`: Meta throws "Invalid rewrite
    /// argument: Expected an equality or iff proof" for the rule `heq` (applied to the
    /// telescope's metavariables).
    NotEq {
        /// The rule.
        heq: ExprId,
        /// Its type.
        ty: ExprId,
    },
    /// The pattern `lhs` is headed by a metavariable: Meta throws "Invalid rewrite argument: The
    /// pattern to be substituted is a metavariable" for it in the equality `ty`.
    PatternMVar {
        /// The pattern.
        lhs: ExprId,
        /// The equality (oriented as the rewrite reads it).
        ty: ExprId,
    },
    /// `check motive` fails: Meta throws "motive is not type correct" with `check`'s error.
    MotiveNotTypeCorrect {
        /// The motive.
        motive: ExprId,
    },
    /// The motive is dependent: Meta throws "Motive is dependent" for the target `e`, whose type
    /// depends on the pattern `lhs`.
    MotiveDependent {
        /// The motive.
        motive: ExprId,
        /// The expression rewritten, its metavariables instantiated.
        e: ExprId,
        /// The pattern.
        lhs: ExprId,
    },
    /// `kabstract` found no instance of the pattern (at the occurrences asked): Meta throws
    /// "Did not find an occurrence of the pattern" for `pattern` in `target` (instantiated).
    NoInstance {
        /// The pattern: the equation's side the rewrite looks for.
        pattern: ExprId,
        /// The expression rewritten, its metavariables instantiated.
        target: ExprId,
    },
}

/// The rewrite's configuration (`Rewrite.Config`).
pub struct RewriteConfig {
    /// `transparency`, under which `kabstract` unifies.
    pub transparency: Transparency,
    /// `offsetCnstrs`, likewise.
    pub offset_cnstrs: bool,
    /// `occs`
    pub occs: Occs,
}

fn app_args<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    e: ExprId,
    c: NameId,
    n: usize,
) -> Option<crate::SpineArgs> {
    let (f, arity) = crate::app_head_arity(&chk.st, e);
    if arity != n {
        return None;
    }
    match chk.st.expr_view(f) {
        ExprView::Const(h, _) if h == c => Some(crate::app_spine_small(&chk.st, e).1),
        _ => None,
    }
}

/// `mkEq a b`: `@Eq (← inferType a) a b` at `a`'s type's universe.
fn mk_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<ExprId> {
    let ty = crate::infer::infer_type(chk, a)?;
    let u = crate::infer::get_level(chk, ty)?;
    let eq = C::static_name(chk, "Eq");
    let ls = chk.st.intern_levels(&[u]);
    let c = chk.st.mk_const(eq, ls);
    Ok(chk.st.mk_apps(c, &[ty, a, b]))
}

/// `mkEqSymm h`.
fn mk_eq_symm<C: ArenaCtx>(chk: &mut Checker<'_, C>, h: ExprId) -> R<ExprId> {
    let refl = C::static_name(chk, "Eq.refl");
    let f = chk.st.app_head(h);
    if matches!(chk.st.expr_view(f), ExprView::Const(c, _) if c == refl) {
        return Ok(h);
    }
    // `infer h`: `whnfD (← inferType h)`.
    let ty = crate::infer::infer_type(chk, h)?;
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    let ty = C::with_config(chk, cfg, |chk| chk.whnf(ty))?;
    let eq = C::static_name(chk, "Eq");
    let Some(args) = app_args(chk, ty, eq, 3) else {
        return decline("mkEqSymm: equality proof expected");
    };
    let u = crate::infer::get_level(chk, args[0])?;
    let symm = C::static_name(chk, "Eq.symm");
    let ls = chk.st.intern_levels(&[u]);
    let c = chk.st.mk_const(symm, ls);
    Ok(chk.st.mk_apps(c, &[args[0], args[1], args[2], h]))
}

/// Whether `binderNameHint` occurs in `e` (`hasBinderNameHint`).
fn has_binder_name_hint<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let hint = C::static_name(chk, "binderNameHint");
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::Const(c, _) if c == hint => return true,
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => todo.extend([d, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => todo.push(y),
            _ => {}
        }
    }
    false
}

/// `mvarId.rewrite e heq symm config` from its `inferType heq` to its `RewriteResult`, the goal's
/// own steps (its context, `checkNotAssigned`, the instance arguments' resolution, the binder name
/// hints' resolution, the new goals' tags, the rule's other metavariables) left to the caller.
/// A rewrite Meta fails is answered too ([`Outcome`]), for the caller to throw Meta's error.
pub fn rewrite<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    heq: ExprId,
    e: ExprId,
    symm: bool,
    cfg: &RewriteConfig,
) -> R<Rewritten> {
    let ty = crate::infer::infer_type(chk, heq)?;
    let ty = crate::inst(chk, ty);
    // `forallMetaTelescopeReducing heqType`: a metavariable per binder (synthetic for an instance
    // binder), at the goal's local context, named by the binder.
    let lctx = chk.ctx.mctx().base_lctx.clone();
    let (mut mvars, mut bis, mut names) = (Vec::new(), Vec::new(), Vec::new());
    let mut j = 0;
    let mut t = ty;
    let ty = loop {
        match chk.st.expr_view(t) {
            ExprView::Pi(n, d, b, bi) => {
                let d = chk.instantiate_rev(d, &mvars[j..]);
                let kind = if bi == BinderInfo::InstImplicit {
                    MVarKind::Synthetic
                } else {
                    MVarKind::Natural
                };
                let st = &mut chk.st;
                let m = chk
                    .ctx
                    .mctx_mut()
                    .mk_fresh_expr_mvar_in(st, d, kind, lctx.clone(), 0);
                mvars.push(m);
                bis.push(bi);
                names.push(n);
                t = b;
            }
            _ => {
                let t2 = chk.instantiate_rev(t, &mvars[j..]);
                let w = chk.whnf(t2)?;
                if matches!(chk.st.expr_view(w), ExprView::Pi(..)) {
                    j = mvars.len();
                    t = w;
                    continue;
                }
                break t2;
            }
        }
    };
    let heq = chk.st.mk_apps(heq, &mvars);
    // An `↔` rule rewrites by `propext`.
    let iff = C::static_name(chk, "Iff");
    let (heq, ty) = match app_args(chk, ty, iff, 2) {
        Some(ab) => {
            let eq_ty = mk_eq(chk, ab[0], ab[1])?;
            let propext = C::static_name(chk, "propext");
            let none = chk.st.intern_levels(&[]);
            let c = chk.st.mk_const(propext, none);
            (chk.st.mk_apps(c, &[ab[0], ab[1], heq]), eq_ty)
        }
        None => (heq, ty),
    };
    // `matchEq? heqType`: the type, or its `whnf`.
    let eq = C::static_name(chk, "Eq");
    let sides = match app_args(chk, ty, eq, 3) {
        Some(s) => s,
        None => {
            let w = chk.whnf(ty)?;
            match app_args(chk, w, eq, 3) {
                Some(s) => s,
                None => {
                    return Ok(Rewritten {
                        mvars,
                        binder_infos: bis,
                        binder_names: names,
                        outcome: Outcome::NotEq { heq, ty },
                    });
                }
            }
        }
    };
    let (alpha, lhs, rhs) = (sides[0], sides[1], sides[2]);
    let (heq, heq_ty, lhs, rhs) = if symm {
        let h = mk_eq_symm(chk, heq)?;
        let t = mk_eq(chk, rhs, lhs)?;
        (h, t, rhs, lhs)
    } else {
        (heq, ty, lhs, rhs)
    };
    if matches!(chk.st.expr_view(chk.st.app_head(lhs)), ExprView::MVar(_)) {
        return Ok(Rewritten {
            mvars,
            binder_infos: bis,
            binder_names: names,
            outcome: Outcome::PatternMVar { lhs, ty: heq_ty },
        });
    }
    let e = crate::inst(chk, e);
    let mut rw_cfg = chk.ctx.config();
    rw_cfg.transparency = cfg.transparency;
    rw_cfg.offset_cnstrs = cfg.offset_cnstrs;
    let e_abst = C::with_config(chk, rw_cfg, |chk| kabstract(chk, e, lhs, &cfg.occs))?;
    if chk.st.expr(e_abst).loose_bvar_range() == 0 {
        return Ok(Rewritten {
            mvars,
            binder_infos: bis,
            binder_names: names,
            outcome: Outcome::NoInstance {
                pattern: lhs,
                target: e,
            },
        });
    }
    let e_new = slean_kernel::expr::instantiate1(&mut chk.st, e_abst, rhs);
    let e_new = crate::inst(chk, e_new);
    let binder_name_hint = has_binder_name_hint(chk, rhs);
    let e_type = crate::infer::infer_type(chk, e)?;
    let a_name = C::static_name(chk, "_a");
    let motive = chk.st.mk_lam(a_name, alpha, e_abst, BinderInfo::Default);
    let failed = |outcome| Rewritten {
        mvars: mvars.clone(),
        binder_infos: bis.clone(),
        binder_names: names.clone(),
        outcome,
    };
    if !crate::check::is_type_correct(chk, motive)? {
        return Ok(failed(Outcome::MotiveNotTypeCorrect { motive }));
    }
    // The motive must not be dependent: `withLocalDecl `_a .default α fun a => isDefEq (←
    // inferType (eAbst.instantiate1 a)) eType`.
    let non_dep = with_local_decl(chk, a_name, alpha, BinderInfo::Default, |chk, x| {
        let body = chk.instantiate_body(e_abst, x);
        let body_ty = crate::infer::infer_type(chk, body)?;
        crate::defeq::is_def_eq(chk, body_ty, e_type)
    })?;
    if !non_dep {
        return Ok(failed(Outcome::MotiveDependent { motive, e, lhs }));
    }
    let u1 = crate::infer::get_level(chk, alpha)?;
    let u2 = crate::infer::get_level(chk, e_type)?;
    let congr_arg = C::static_name(chk, "congrArg");
    let ls = chk.st.intern_levels(&[u1, u2]);
    let c = chk.st.mk_const(congr_arg, ls);
    let eq_proof = chk.st.mk_apps(c, &[alpha, e_type, lhs, rhs, motive, heq]);
    // `postprocessAppMVars` (the instance arguments `synthAppInstances` resolves) is the caller's.
    Ok(Rewritten {
        mvars,
        binder_infos: bis,
        binder_names: names,
        outcome: Outcome::Done {
            e_new,
            eq_proof,
            binder_name_hint,
        },
    })
}

/// What [`rewrite_rule`] answers: the rule elaborated (`heq`, instantiated), the instance
/// arguments its elaboration left pending (stuck searches, in the order they were made), its
/// `TermInfo` records and its metavariables' error contexts, and the rewrite.
pub struct RuleRewrite {
    /// The rule's proof.
    pub heq: ExprId,
    /// The instance metavariables still pending.
    pub pending: Vec<ExprId>,
    /// The elaboration's `TermInfo` records.
    pub infos: Vec<ElabInfoRecord>,
    /// The metavariables' error contexts ([`ElabState::take_errs`]).
    pub errs: Vec<ElabErrInfo>,
    /// The `_` holes taken as instance arguments ([`ElabState::skipped_hole_scopes`]).
    pub skipped_hole_scopes: u32,
    /// The rewrite.
    pub rewritten: Rewritten,
}

/// `elabRewrite mvarId e stx symm config` (`Lean/Elab/Tactic/Rewrite.lean`) with the rule `stx`
/// lowered for the native elaborator (`rule`): `elabTerm stx none (mayPostpone := true)` — the
/// elaboration, `elabApp`'s `synthesizeAppInstMVars` (each instance argument tried once,
/// `synthesizeInstMVarCore`), its `universeConstraintsCheckpoint` for an application
/// (`app_checkpoint`), `Tactic.elabTerm`'s `synthesizeSyntheticMVars (postpone := .yes)` (the
/// pending ones tried again while one gets assigned) — then the goal's occurs check and
/// [`rewrite`]. A search that fails, and anything outside the elaborator's subset, declines.
#[allow(clippy::too_many_arguments)]
pub fn rewrite_rule<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    rule: &ElabTerm,
    record_info: bool,
    app_checkpoint: bool,
    goal: ExprId,
    e: ExprId,
    symm: bool,
    cfg: &RewriteConfig,
) -> R<RuleRewrite> {
    let mut es = ElabState::for_checker(chk, record_info);
    let heq = crate::elab::elab_term_with_state(chk, &mut es, rule, None)?;
    // The native elaborator synthesizes an application's instance arguments as it ends
    // (`synthesizeAppInstMVars`' search): the ones it left unassigned are tried once more here.
    let mut pending = Vec::new();
    for m in es.take_inst_mvars() {
        crate::ensure_mvar(chk, m);
        if chk.ctx.mctx().value(m).is_none() && !crate::synth::synthesize_inst_mvar_core(chk, m)? {
            pending.push(m);
        }
    }
    if app_checkpoint && !crate::level::process_postponed(chk, true)? {
        return decline("elabRewrite: stuck universe constraints");
    }
    loop {
        let mut progress = false;
        let mut rest = Vec::with_capacity(pending.len());
        for m in std::mem::take(&mut pending) {
            if crate::synth::synthesize_inst_mvar_core(chk, m)? {
                progress = true;
            } else {
                rest.push(m);
            }
        }
        pending = rest;
        if !progress || pending.is_empty() {
            break;
        }
    }
    let heq = crate::inst(chk, heq);
    if occurs_mvar(chk, goal, heq) {
        return decline("elabRewrite: the goal occurs in the rule");
    }
    let rewritten = rewrite(chk, heq, e, symm, cfg)?;
    let infos = es.take_infos(chk);
    let errs = es.take_errs(chk)?;
    Ok(RuleRewrite {
        heq,
        pending,
        infos,
        errs,
        skipped_hole_scopes: es.skipped_hole_scopes(),
        rewritten,
    })
}

/// `occursCheck mvarId e`'s question: whether the metavariable `m` occurs in `e` (instantiated).
fn occurs_mvar<C: ArenaCtx>(chk: &Checker<'_, C>, m: ExprId, e: ExprId) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(x) = todo.pop() {
        if x == m {
            return true;
        }
        if !chk.st.expr(x).has_expr_mvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => todo.extend([d, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, y) | ExprView::Proj(_, _, y) => todo.push(y),
            _ => {}
        }
    }
    false
}
