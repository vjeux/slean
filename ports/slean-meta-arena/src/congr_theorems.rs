//! `Lean/Meta/CongrTheorems.lean` (Lean v4.36.0, Copyright (c) 2021 Microsoft Corporation, Apache 2.0): the congruence theorem
//! of a function, for `simp` and `congr` (`mkCongrSimpCore?`) and a heterogeneous one (`mkHCongrWithArity`), and what each
//! argument is in it (`getCongrSimpKinds`). Once, on the engine's terms: `simp` calls them here, and what Lean's code calls by
//! these names asks the engine (spec 027 FR68).

use crate::app_builder::{
    eq_q, mk_app_m, mk_eq, mk_eq_nd_rec, mk_eq_of_heq, mk_eq_rec, mk_eq_refl, mk_heq, mk_heq_refl,
};
use crate::assign::depends_on;
use crate::error::{Throw, panics, throw};
use crate::funinfo::{FullParamInfo, FunInfo};
use crate::infer::infer_type;
use crate::mk_binding::{mk_forall_fvars, mk_lambda_fvars};
use crate::synth::{Telescope, open_binders, open_telescope, open_variable, scoped, trace_context};
use crate::terms::{app_args, is_app_of_arity};
use crate::trace::{self, Class, Piece};
use crate::{ArenaCtx, Checker, R};
use slean_base::name;
use slean_kernel::walk;
use slean_term::decl::ConstantInfo;
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, NameId, NameNumber, NameView, NatValue, Natural,
    Terms as _, TermsMut as _,
};

/// `CongrArgKind`: what an argument is in a congruence theorem.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum CongrArgKind {
    /// One variable, the same on both sides.
    Fixed,
    /// None: the theorem is about this argument. (No code of Lean's makes one.)
    FixedNoParam,
    /// Two variables and an equation of them.
    Eq,
    /// A proof or an instance: one variable, and on the right-hand side it cast.
    Cast,
    /// Two variables and a heterogeneous equation of them.
    HEq,
    /// A `Decidable` instance: two variables.
    SubsingletonInst,
}

/// `CongrTheorem`: its type, its proof, and its arguments' kinds.
#[derive(Debug)]
pub struct CongrTheorem {
    /// `type`
    pub ty: ExprId,
    /// `proof`
    pub proof: ExprId,
    /// `argKinds`
    pub kinds: Vec<CongrArgKind>,
}

/// `forallBoundedTelescope _ n (cleanupAnnotations := true)`
fn bounded(n: usize) -> Telescope {
    Telescope {
        reducing: true,
        max: n,
        cleanup: true,
        whnf_type: false,
    }
}

/// `forallBoundedTelescope ty n (cleanupAnnotations := true)`, open until the scope around ends.
fn telescope<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    n: usize,
) -> R<(Vec<ExprId>, ExprId)> {
    if n == 0 {
        return Ok((Vec::new(), ty));
    }
    let t = chk.whnf(ty)?;
    match chk.st.expr_view(t) {
        ExprView::Pi(..) => open_telescope(chk, t, bounded(n)),
        _ => Ok((Vec::new(), ty)),
    }
}

/// `withNext ty`: the first variable, and what comes after it.
fn next<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<(ExprId, ExprId)> {
    let (xs, ty) = telescope(chk, ty, 1)?;
    // (Every type here is a `∀` that these functions made.)
    Ok((*xs.first().expect("a ∀ has a variable"), ty))
}

/// `withLocalDecl n bi ty`'s variable, open until the scope around ends.
fn variable<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    bi: BinderInfo,
    ty: ExprId,
) -> R<ExprId> {
    let x = crate::fresh_local(chk, n, ty, bi, None);
    open_variable(chk, x)?;
    Ok(x)
}

/// `e.bindingBody!`, of a `∀` that these functions made.
fn body<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> ExprId {
    match chk.st.expr_view(e) {
        ExprView::Pi(_, _, b, _) => b,
        _ => unreachable!("a ∀"),
    }
}

/// The declaration of a telescope's variable, to change.
fn local<'c, C: ArenaCtx>(
    chk: &'c mut Checker<'_, C>,
    x: ExprId,
) -> &'c mut slean_kernel::error::LocalDecl {
    match chk.st.expr_view(x) {
        ExprView::FVar(FVarId(i)) => &mut chk.lctx[i as usize],
        _ => unreachable!("a telescope's variable"),
    }
}

/// `e.replaceFVars xs vs`
fn replace_fvars<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    xs: &[ExprId],
    vs: &[ExprId],
) -> ExprId {
    let a = chk.abstract_fvars(e, xs);
    chk.instantiate_rev(a, vs)
}

// -------------------------------------------------------------------------------------------------
// `mkHCongrWithArity`

/// `mkHCongrWithArity f arity`: `∀ x₁ y₁ (e₁ : x₁ = y₁) …, f x₁ … ≍ f y₁ …`, an equation heterogeneous where the types
/// differ. `arity`: a literal, of any size.
pub fn mk_hcongr_with_arity<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    arity: ExprId,
) -> R<CongrTheorem> {
    // (More than any type has is as many as it has, which isn't enough.)
    let n = match chk.st.expr_view(arity) {
        ExprView::Nat(NatValue::Small(n)) => usize::try_from(n).unwrap_or(usize::MAX),
        _ => usize::MAX,
    };
    let ty = infer_type(chk, f)?;
    scoped(chk, |chk| {
        let (xs, _) = telescope(chk, ty, n)?;
        let (ys, _) = telescope(chk, ty, n)?;
        if xs.len() != n {
            return throw(chk, Throw::HCongrArity(f, arity, xs.len()));
        }
        // `addPrimeToFVarUserNames ys`, `setBinderInfosD ys`, `setBinderInfosD xs`
        for &y in &ys {
            let name = local(chk, y).name;
            let name = append_after(chk, name, "'");
            let y = local(chk, y);
            (y.name, y.bi) = (name, BinderInfo::Default);
        }
        for &x in &xs {
            local(chk, x).bi = BinderInfo::Default;
        }
        // `withNewEqs xs ys`
        let mut kinds = Vec::with_capacity(n);
        let mut hs = Vec::with_capacity(3 * n);
        for (i, (&x, &y)) in xs.iter().zip(&ys).enumerate() {
            let [x_ty, y_ty] = [infer_type(chk, x)?, infer_type(chk, y)?];
            let [x_ty, y_ty] = [x_ty, y_ty].map(|t| chk.cleanup_annotations(t));
            let (kind, eq) = match crate::defeq::eqv(chk, x_ty, y_ty) {
                true => (CongrArgKind::Eq, mk_eq(chk, x, y)?),
                false => (CongrArgKind::HEq, mk_heq(chk, x, y)?),
            };
            let name = chk
                .st
                .mk_name_str(NameId::ANONYMOUS, &format!("e_{}", i + 1));
            let e = variable(chk, name, BinderInfo::Default, eq)?;
            kinds.push(kind);
            hs.extend([x, y, e]);
        }
        let [lhs, rhs] = [&xs, &ys].map(|xs| chk.st.mk_apps(f, xs));
        let eq = mk_heq(chk, lhs, rhs)?;
        let ty = mk_forall_fvars(chk, &hs, eq)?;
        let proof = hcongr_proof(chk, ty)?;
        Ok(CongrTheorem { ty, proof, kinds })
    })
}

/// `mkHCongrWithArity.mkProof ty`
fn hcongr_proof<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<ExprId> {
    if let Some((_, lhs, _)) = eq_q(chk, ty) {
        return mk_eq_refl(chk, lhs);
    }
    if let Some(eq) = app_args(chk, ty, name!("HEq"), 4) {
        return mk_heq_refl(chk, eq[1]);
    }
    scoped(chk, |chk| {
        let (a, ty) = next(chk, ty)?;
        let (b, motive) = next(chk, ty)?;
        let ty = body(chk, ty);
        let ty = chk.instantiate_rev(ty, &[a]);
        let ExprView::Pi(n, d, motive, _) = chk.st.expr_view(motive) else {
            unreachable!("the equation of two variables")
        };
        let eq = variable(chk, n, BinderInfo::Default, d)?;
        let ty = body(chk, ty);
        let minor = hcongr_proof(chk, ty)?;
        let eq_ty = infer_type(chk, eq)?;
        let eq_ty = chk.whnf(eq_ty)?;
        let major = match is_app_of_arity(chk, eq_ty, name!("HEq"), 4) {
            true => mk_eq_of_heq(chk, eq, true)?,
            false => eq,
        };
        let motive = mk_lambda_fvars(chk, &[b], motive, false)?;
        let r = mk_eq_nd_rec(chk, motive, minor, major)?;
        mk_lambda_fvars(chk, &[a, b, eq], r, false)
    })
}

// -------------------------------------------------------------------------------------------------
// The arguments' kinds

/// `fixKindsForDependencies info kinds`: an argument that another one depends on, whose own can't be cast, is fixed.
fn fix_kinds_for_dependencies(info: &FunInfo, kinds: &mut [CongrArgKind]) {
    for i in 0..info.params.len() {
        for j in i + 1..info.params.len() {
            if info.params[j].back_deps.contains(&(i as u32))
                && matches!(kinds[j], CongrArgKind::Eq | CongrArgKind::Fixed)
            {
                kinds[i] = CongrArgKind::Fixed;
                break;
            }
        }
    }
}

/// `shouldUseSubsingletonInst info kinds i`, of the parameter `i`
fn should_use_subsingleton_inst<C: ArenaCtx>(p: &FullParamInfo, kinds: &[CongrArgKind]) -> bool {
    p.is_dec_inst
        && (p.back_deps.iter())
            .any(|&j| get::<C, _>(kinds, j as usize, CongrArgKind::Fixed) == CongrArgKind::Eq)
}

/// `getClassSubobjectMask? f`: for a class's constructor, which of its arguments are the class's parents.
fn class_subobject_mask<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId) -> R<Option<Vec<bool>>> {
    let ExprView::Const(c, _) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    let Some(info) = chk.find_or_load_const(c) else {
        return throw(chk, Throw::UnknownConstant(c));
    };
    let ConstantInfo::Ctor(ctor) = &*info else {
        return Ok(None);
    };
    let (params, class, ty) = (ctor.num_params as usize, ctor.induct, ctor.cval.ty);
    if !C::is_class(chk, class) {
        return Ok(None);
    }
    scoped(chk, |chk| {
        let (xs, _) = telescope(chk, ty, usize::MAX)?;
        let parent = |(i, &x): (usize, &ExprId)| {
            let field = local(chk, x).name;
            i >= params && C::is_subobject_field(chk, class, field)
        };
        Ok(Some(xs.iter().enumerate().map(parent).collect()))
    })
}

/// `getCongrSimpKinds f info`
pub fn congr_simp_kinds<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    info: &FunInfo,
) -> R<Vec<CongrArgKind>> {
    let parents = class_subobject_mask(chk, f)?.unwrap_or_default();
    let mut kinds = Vec::with_capacity(info.params.len());
    for (i, p) in info.params.iter().enumerate() {
        kinds.push(if info.result_deps.contains(&(i as u32)) {
            CongrArgKind::Fixed
        } else if p.info.is_prop {
            CongrArgKind::Cast
        } else if !p.info.is_instance || parents.get(i) == Some(&true) {
            CongrArgKind::Eq
        } else if should_use_subsingleton_inst::<C>(p, &kinds) {
            CongrArgKind::SubsingletonInst
        } else {
            CongrArgKind::Fixed
        });
    }
    fix_kinds_for_dependencies(info, &mut kinds);
    Ok(kinds)
}

/// `getCongrSimpKindsForArgZero info`: to rewrite the first argument alone.
pub fn congr_simp_kinds_for_arg_zero<C: ArenaCtx>(info: &FunInfo) -> Vec<CongrArgKind> {
    let mut kinds = Vec::with_capacity(info.params.len());
    for (i, p) in info.params.iter().enumerate() {
        kinds.push(if info.result_deps.contains(&(i as u32)) {
            CongrArgKind::Fixed
        } else if i == 0 {
            CongrArgKind::Eq
        } else if p.info.is_prop {
            CongrArgKind::Cast
        } else if p.info.is_instance && should_use_subsingleton_inst::<C>(p, &kinds) {
            CongrArgKind::SubsingletonInst
        } else {
            CongrArgKind::Fixed
        });
    }
    fix_kinds_for_dependencies(info, &mut kinds);
    kinds
}

// -------------------------------------------------------------------------------------------------
// `mkCongrSimpCore?`

/// `mkCongrSimpCore?`'s `unreachable!`s, for a kind that no congruence theorem of `simp`'s has.
const NO_KIND_OF_SIMPS: &str = "PANIC at _private.Lean.Meta.CongrTheorems.0.Lean.Meta.mkCongrSimpCore?.mk?.go Lean.Meta.CongrTheorems:328:38: unreachable code has been reached";
const NO_KIND_IN_PROOF: &str = "PANIC at _private.Lean.Meta.CongrTheorems.0.Lean.Meta.mkCongrSimpCore?.mkProof.go Lean.Meta.CongrTheorems:360:34: unreachable code has been reached";

/// `EqInfo`: what makes an argument's two sides one, for the types that name it.
#[derive(Clone, Copy)]
enum EqInfo {
    /// `hyp`: an equation.
    Hyp(ExprId),
    /// `decSubsingleton`: two `Decidable` instances, which `Subsingleton.elim` equates.
    DecSubsingleton(ExprId, ExprId),
}

/// `mkCongrSimpCore? f info kinds inst_implicit_rhs`: where it gives none and an argument is cast, again with those fixed.
pub fn mk_congr_simp_core<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    info: &FunInfo,
    kinds: &[CongrArgKind],
    inst_implicit_rhs: bool,
) -> R<Option<CongrTheorem>> {
    let cast_like =
        |k: &CongrArgKind| matches!(k, CongrArgKind::Cast | CongrArgKind::SubsingletonInst);
    if let Some(t) = congr_simp_with(chk, f, info, kinds, inst_implicit_rhs)? {
        return Ok(Some(t));
    }
    if !kinds.iter().any(cast_like) {
        return Ok(None);
    }
    let fixed = |k: &CongrArgKind| match cast_like(k) {
        true => CongrArgKind::Fixed,
        false => *k,
    };
    let kinds: Vec<_> = kinds.iter().map(fixed).collect();
    congr_simp_with(chk, f, info, &kinds, inst_implicit_rhs)
}

/// `mkCongrSimpCore?.mk? f info kinds`
fn congr_simp_with<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    f: ExprId,
    info: &FunInfo,
    kinds: &[CongrArgKind],
    inst_implicit_rhs: bool,
) -> R<Option<CongrTheorem>> {
    let r = scoped(chk, |chk| {
        let ty = infer_type(chk, f)?;
        let (lhss, _) = telescope(chk, ty, kinds.len())?;
        if lhss.len() != kinds.len() {
            return Ok(None);
        }
        let mut rhss: Vec<ExprId> = Vec::with_capacity(kinds.len());
        let mut eqs: Vec<Option<EqInfo>> = Vec::with_capacity(kinds.len());
        let mut hyps: Vec<ExprId> = Vec::new();
        for (i, (&lhs, &kind)) in lhss.iter().zip(kinds).enumerate() {
            hyps.push(lhs);
            let (rhs, eq) = match kind {
                CongrArgKind::HEq | CongrArgKind::FixedNoParam => {
                    return panics(chk, NO_KIND_OF_SIMPS);
                }
                CongrArgKind::Fixed => (lhs, None),
                CongrArgKind::Eq => {
                    let d = *local(chk, lhs);
                    let rhs = variable(chk, d.name, d.bi, d.ty)?;
                    let eq = mk_eq(chk, lhs, rhs)?;
                    let name = append_before(chk, d.name, "e_");
                    let eq = variable(chk, name, BinderInfo::Default, eq)?;
                    hyps.extend([rhs, eq]);
                    (rhs, Some(EqInfo::Hyp(eq)))
                }
                CongrArgKind::Cast => {
                    let ty = infer_type(chk, lhs)?;
                    let ty = replace_fvars(chk, ty, &lhss[..i], &rhss);
                    let deps = info.params.get(i).map(|p| &p.back_deps[..]);
                    let deps = deps.unwrap_or_else(|| {
                        C::report_panic(OUT_OF_BOUNDS);
                        &[]
                    });
                    (cast(chk, lhs, ty, deps, &eqs)?, None)
                }
                CongrArgKind::SubsingletonInst => {
                    // `withImplicitBinderInfos #[lhs]`
                    local(chk, lhs).bi = BinderInfo::Implicit;
                    let ty = infer_type(chk, lhs)?;
                    let ty = replace_fvars(chk, ty, &lhss[..i], &rhss);
                    let bi = match inst_implicit_rhs {
                        true => BinderInfo::InstImplicit,
                        false => BinderInfo::Implicit,
                    };
                    let name = local(chk, lhs).name;
                    let rhs = variable(chk, name, bi, ty)?;
                    hyps.push(rhs);
                    (rhs, Some(EqInfo::DecSubsingleton(lhs, rhs)))
                }
            };
            rhss.push(rhs);
            eqs.push(eq);
        }
        let [lhs, rhs] = [&lhss, &rhss].map(|xs| chk.st.mk_apps(f, xs));
        let eq = mk_eq(chk, lhs, rhs)?;
        let ty = mk_forall_fvars(chk, &hyps, eq)?;
        let proof = congr_simp_proof(chk, ty, kinds)?;
        let kinds = kinds.to_vec();
        Ok(Some(CongrTheorem { ty, proof, kinds }))
    });
    match r {
        // `try … catch _ => return none`
        Err(e) if crate::caught(chk, &e) => Ok(None),
        r => r,
    }
}

/// `mkCongrSimpCore?.mkProof.go ty` with the kinds of the arguments that are left: a variable's two sides are made one by
/// `Eq.rec` along its equation, two instances by `Eq.ndrec` along `Subsingleton.elim`, and `Eq.refl` is at the end.
fn congr_simp_proof<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    kinds: &[CongrArgKind],
) -> R<ExprId> {
    let Some((kind, kinds)) = kinds.split_first() else {
        let (_, lhs, _) = eq_q(chk, ty).expect("the equation the theorem ends in");
        return mk_eq_refl(chk, lhs);
    };
    scoped(chk, |chk| {
        let (lhs, ty) = next(chk, ty)?;
        match kind {
            CongrArgKind::HEq | CongrArgKind::FixedNoParam => panics(chk, NO_KIND_IN_PROOF),
            CongrArgKind::Fixed | CongrArgKind::Cast => {
                let p = congr_simp_proof(chk, ty, kinds)?;
                mk_lambda_fvars(chk, &[lhs], p, false)
            }
            CongrArgKind::Eq => {
                let refl = mk_eq_refl(chk, lhs)?;
                let one = body(chk, body(chk, ty));
                let one = chk.instantiate_rev(one, &[lhs, refl]);
                let (rhs, ty) = next(chk, ty)?;
                let (eq, ty) = next(chk, ty)?;
                let motive = mk_lambda_fvars(chk, &[rhs, eq], ty, false)?;
                let one = congr_simp_proof(chk, one, kinds)?;
                let p = mk_eq_rec(chk, motive, one, eq)?;
                mk_lambda_fvars(chk, &[lhs, rhs, eq], p, false)
            }
            CongrArgKind::SubsingletonInst => {
                let one = body(chk, ty);
                let one = chk.instantiate_rev(one, &[lhs]);
                let (rhs, ty) = next(chk, ty)?;
                let motive = mk_lambda_fvars(chk, &[rhs], ty, false)?;
                let one = congr_simp_proof(chk, one, kinds)?;
                let eq = mk_app_m(chk, name!("Subsingleton.elim"), &[lhs, rhs])?;
                let p = mk_eq_nd_rec(chk, motive, one, eq)?;
                mk_lambda_fvars(chk, &[lhs, rhs], p, false)
            }
        }
    })
}

/// `mkCast x ty deps eqs`: the variable `x`, whose type names left-hand sides, as a term of the type `ty`, which names the
/// right-hand ones. Lean runs `subst` with each equation of `deps` on a goal `ty`; the goal is closed by `x`.
fn cast<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    x: ExprId,
    ty: ExprId,
    deps: &[u32],
    eqs: &[Option<EqInfo>],
) -> R<ExprId> {
    let eqs = deps
        .iter()
        .filter_map(|&j| get::<C, _>(eqs, j as usize, None));
    let eqs: Vec<EqInfo> = eqs.collect();
    if eqs.is_empty() {
        return Ok(x);
    }
    goals(chk, 1);
    // The goal's own local context: these functions' variables, which alone can depend on one of them.
    let open = chk.ctx.mctx().open_locals().to_vec();
    let vars = open
        .into_iter()
        .map(|c| crate::assign::of_lctx_code(chk, c));
    let goal = Goal {
        ty,
        vars: vars.collect(),
        renamed: Default::default(),
    };
    scoped(chk, |chk| goal.close(chk, x, &eqs))
}

/// A goal of `mkCast`'s, and what the variables of the first one are in it (`FVarSubst`).
struct Goal {
    ty: ExprId,
    vars: Vec<ExprId>,
    renamed: crate::FxHashMap<ExprId, ExprId>,
}

impl Goal {
    /// `getFVarId s x`
    fn now(&self, x: ExprId) -> ExprId {
        self.renamed.get(&x).copied().unwrap_or(x)
    }

    /// `FVarSubst.insert s x v`
    fn rename(&mut self, x: ExprId, v: ExprId) {
        for w in self.renamed.values_mut() {
            if *w == x {
                *w = v;
            }
        }
        self.renamed.insert(x, v);
    }

    /// The goal's term, which the variable `x` ends once the equations `eqs` have made its type the goal's.
    fn close<C: ArenaCtx>(self, chk: &mut Checker<'_, C>, x: ExprId, eqs: &[EqInfo]) -> R<ExprId> {
        let Some((&eq, eqs)) = eqs.split_first() else {
            return Ok(self.now(x));
        };
        // `mvarId.withContext`: the variables that were reverted are gone, and their instances.
        let context = context_with(chk, &self.vars);
        C::with_lctx(chk, &context, |chk| self.step(chk, x, eq, eqs))
    }

    /// [`Goal::close`], by the equation `eq` first.
    fn step<C: ArenaCtx>(
        mut self,
        chk: &mut Checker<'_, C>,
        x: ExprId,
        eq: EqInfo,
        eqs: &[EqInfo],
    ) -> R<ExprId> {
        if C::asked(chk).any() {
            trace_context(chk, &self.vars);
        }
        match eq {
            EqInfo::Hyp(eq) => {
                let eq = self.now(eq);
                self.subst(chk, x, eq, eqs)
            }
            EqInfo::DecSubsingleton(l, r) => {
                // `assert h : l = r := Subsingleton.elim l r`, then `intro1`, whose name is a new one
                let (l, r) = (self.now(l), self.now(r));
                let eq = mk_eq(chk, l, r)?;
                let proof = mk_app_m(chk, name!("Subsingleton.elim"), &[l, r])?;
                let h = crate::terms::name(chk, name!("h"));
                let h = C::fresh_binder_name(chk, h)?;
                goals(chk, 1);
                let h = variable(chk, h, BinderInfo::Default, eq)?;
                self.vars.push(h);
                self.ty = crate::assign::head_beta(chk, self.ty);
                let goal = Introduced::new(chk, &self.vars, &[h], self.ty)?;
                let t = self.subst(chk, x, h, eqs)?;
                let t = goal.closed(chk, t);
                Ok(replace_fvars(chk, t, &[h], &[proof]))
            }
        }
    }

    /// `substCore _ eq (symm := true)` for `eq : a = b`, then [`Goal::close`]: the variable `b`, `eq` and what depends on them
    /// are reverted (`preserveOrder`: these two first, then the others as they stand in the local context), `b` becomes `a` by
    /// `Eq.ndrec`, or by `Eq.rec` where the goal depends on `eq` too, and the others are introduced again.
    fn subst<C: ArenaCtx>(
        mut self,
        chk: &mut Checker<'_, C>,
        x: ExprId,
        eq: ExprId,
        eqs: &[EqInfo],
    ) -> R<ExprId> {
        let eq_ty = local(chk, eq).ty;
        let (_, a, b) = eq_q(chk, eq_ty).expect("an equation that these functions made");
        // (`throwTacticEx`: an equation before this one took `b`'s place. `mkCongrSimpCore?` catches it.)
        let Some(at) = self.vars.iter().position(|&v| v == b) else {
            return throw(chk, Throw::Text("invalid equality proof"));
        };
        trace::line(chk, Class::Subst, || {
            let (what, id) = (Piece::Text("substituting "), Piece::Text(" (id: "));
            let by = Piece::Text(") with ");
            [what, Piece::Term(b), id, Piece::Id(b), by, Piece::Term(a)]
        });
        let code = |chk: &Checker<'_, C>, x| crate::assign::lctx_code(chk, x).expect("a variable");
        let mut on = vec![code(chk, b), code(chk, eq)];
        if depends_on(chk, &[a], &on[..1]) {
            return throw(chk, Throw::Text("the variable occurs in the term"));
        }
        let mut reverted = vec![b, eq];
        for &v in &self.vars[at + 1..] {
            let ty = local(chk, v).ty;
            if v != eq && depends_on(chk, &[ty], &on) {
                reverted.push(v);
                on.push(code(chk, v));
            }
        }
        self.vars.retain(|v| !reverted.contains(v));
        let others = &reverted[2..];
        // The metavariables that stand for the casts of arguments before this one have these variables in their local
        // contexts, where none of the terms below would look for them. The `∀` over all makes them arguments (`elimMVarDeps`).
        let whole = mk_forall_fvars(chk, &reverted, self.ty)?;
        goals(chk, 1);
        self.trace(chk, "after revert ", None, &[], whole);
        // `introNP 2`, by the same two variables, where Lean makes two others. It reduces the goal it leaves, and the types of
        // its variables, by `headBeta`, and asks whether they are instances (`withNewLocalInstances`).
        chk.ctx.mctx_mut().replay_names(2);
        for x in [b, eq] {
            let ty = local(chk, x).ty;
            crate::synth::is_class(chk, ty)?;
        }
        let mut ty = whole;
        for _ in 0..2 {
            let ExprView::Pi(_, _, body, _) = chk.st.expr_view(ty) else {
                unreachable!("the ∀ of a reverted variable")
            };
            ty = body;
        }
        let ty = chk.instantiate_rev(ty, &[b, eq]);
        let ty = crate::assign::head_beta(chk, ty);
        self.trace(chk, "after intro2 ", None, &[b, eq], ty);
        trace::line(chk, Class::Subst, || {
            let variables = Piece::Ids(reverted.clone());
            [Piece::Text("reverted variables "), variables]
        });
        let with_eq = [&self.vars[..], &[b, eq]].concat();
        let goal = Introduced::new(chk, &with_eq, &[b, eq], ty)?;
        // `newType`, where `b` is `a` and `eq` is `Eq.refl a`, the goal of that type, and the value that it gives this one: with
        // `b` for the new goal, whose own value comes last.
        let on_eq = walk::has_fvar(&chk.st, ty, eq);
        let mut one = replace_fvars(chk, ty, &[b], &[a]);
        let value = if on_eq {
            let refl = mk_eq_refl(chk, a)?;
            one = replace_fvars(chk, one, &[eq], &[refl]);
            let motive = mk_lambda_fvars(chk, &[b, eq], ty, false)?;
            goals(chk, 1);
            mk_eq_rec(chk, motive, b, eq)?
        } else {
            let motive = mk_lambda_fvars(chk, &[b], ty, false)?;
            goals(chk, 1);
            mk_eq_nd_rec(chk, motive, b, eq)?
        };
        // `clear` of `eq` and of `b`.
        goals(chk, 2);
        let mut again = Vec::with_capacity(others.len());
        for &y in others {
            let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(one) else {
                unreachable!("the ∀ of a reverted variable")
            };
            let d = crate::assign::head_beta(chk, d);
            let z = crate::fresh_local(chk, n, d, bi, None);
            one = chk.instantiate_rev(b, &[z]);
            self.rename(y, z);
            again.push(z);
        }
        open_binders(chk, &again)?;
        let one = crate::assign::head_beta(chk, one);
        self.trace(chk, "after intro rest ", Some(others.len()), &again, one);
        self.vars.extend(&again);
        self.rename(b, a);
        self.ty = one;
        let rest = Introduced::new(chk, &self.vars, &again, one)?;
        let t = self.close(chk, x, eqs)?;
        let t = rest.closed(chk, t);
        let (rec, mut args) = chk.spine(value);
        const MINOR: usize = 3;
        args[MINOR] = mk_lambda_fvars(chk, &again, t, false)?;
        let t = chk.st.mk_apps(rec, &args);
        let t = goal.closed(chk, t);
        Ok(chk.st.mk_apps(t, others))
    }

    /// Traces the goal `ty` in this one's local context with the variables `more`.
    fn trace<C: ArenaCtx>(
        &self,
        chk: &mut Checker<'_, C>,
        when: &'static str,
        n: Option<usize>,
        more: &[ExprId],
        ty: ExprId,
    ) {
        if !C::traces(chk, Class::Subst) {
            return;
        }
        let vars = [&self.vars, more].concat();
        let goal = Piece::Goal(crate::synth::traced_vars(chk, &vars), ty);
        match n {
            Some(n) => trace::line(chk, Class::Subst, || {
                [
                    Piece::Text(when),
                    Piece::Number(n.into()),
                    Piece::Text(" "),
                    goal,
                ]
            }),
            None => trace::line(chk, Class::Subst, || [Piece::Text(when), goal]),
        }
    }
}

/// The question's local context with the open variables `vars` and no other, and with those of their local instances.
fn context_with<C: ArenaCtx>(chk: &mut Checker<'_, C>, vars: &[ExprId]) -> crate::Lctx {
    let base = chk.base_lctx();
    let code = |&x: &ExprId| crate::assign::lctx_code(chk, x).expect("a variable");
    let codes: Vec<u32> = vars.iter().map(code).collect();
    let insts = chk.ctx.mctx().open_insts().iter();
    let insts: Vec<_> = insts.filter(|(_, k)| codes.contains(k)).copied().collect();
    base.extended(&codes, &insts)
}

/// The names and the numbers of `n` goals that Lean makes here and nobody sees, each the value of the one before it: taken, so
/// that those after them are Lean's.
fn goals<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: u32) {
    chk.ctx.mctx_mut().pass_mvars(n);
}

/// The goal that `introNP` leaves of another one, whose value is `(fun xs => ?m) xs`: `?m`, and what `mkLambdaFVars` made of that
/// application, while `?m` had no value, a metavariable whose assignment waits for `?m`'s. `None` where no value of the goal can
/// have metavariables; nobody sees the two then.
struct Introduced(Option<(ExprId, ExprId)>);

impl Introduced {
    /// The goal `ty` in the question's local context with the variables `vars`, the last of which, `xs`, are the new ones.
    fn new<C: ArenaCtx>(
        chk: &mut Checker<'_, C>,
        vars: &[ExprId],
        xs: &[ExprId],
        ty: ExprId,
    ) -> R<Introduced> {
        if xs.is_empty() {
            // `introNP 0` makes nothing.
            return Ok(Introduced(None));
        }
        // The value is made of the goal's type and its variables, with their types.
        let mut parts = vars.iter().map(|&x| local(chk, x).ty).collect::<Vec<_>>();
        parts.push(ty);
        if !parts.iter().any(|&e| chk.st.expr(e).has_expr_mvar()) {
            goals(chk, 2);
            return Ok(Introduced(None));
        }
        let lctx = context_with(chk, vars);
        let kind = crate::MVarKind::SyntheticOpaque;
        let m =
            (chk.ctx.mctx_mut()).mk_fresh_expr_mvar_in(&mut chk.st, ty, kind, lctx, Natural::ZERO);
        let f = mk_lambda_fvars(chk, xs, m, false)?;
        let applied = chk.st.mk_apps(f, xs);
        let applied = crate::assign::head_beta(chk, applied);
        Ok(Introduced(Some((m, applied))))
    }

    /// The value of the goal before this one, whose value is `e`, as `instantiateMVars` leaves it: `e` itself, unless there are
    /// metavariables in it. Until those have their values the other metavariable stands for it.
    fn closed<C: ArenaCtx>(self, chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
        let e = crate::inst(chk, e);
        match self.0 {
            Some((m, applied)) if chk.st.expr(e).has_expr_mvar() => {
                chk.ctx.mctx_mut().assign(m, e);
                applied
            }
            _ => e,
        }
    }
}

/// What compiled Lean says of `xs[i]!` past the end.
const OUT_OF_BOUNDS: &str = "Error: index out of bounds";

/// `xs[i]!`, `default` past the end.
fn get<C: ArenaCtx, T: Copy>(xs: &[T], i: usize, default: T) -> T {
    match xs.get(i) {
        Some(&x) => x,
        None => {
            C::report_panic(OUT_OF_BOUNDS);
            default
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Names

/// `n.modifyBase f`, `f` a change of a name's last part: under macro scopes (`a._@.M._hyg.3`), the base's.
fn modify_base<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    f: impl FnOnce(&mut Checker<'_, C>, NameId) -> NameId,
) -> NameId {
    enum Part {
        Str(String),
        Num(NameNumber),
    }
    // The components from `_@` (the last one, `eraseMacroScopes`) to the end.
    let mut scopes = Vec::new();
    let mut base = n;
    if has_macro_scopes(chk, n) {
        loop {
            match chk.st.name_view(base) {
                NameView::Num(p, k) => {
                    scopes.push(Part::Num(k));
                    base = p;
                }
                NameView::Str(p, s) => {
                    let s = chk.st.str(s).to_string();
                    let marker = s == "_@";
                    scopes.push(Part::Str(s));
                    base = p;
                    if marker {
                        break;
                    }
                }
                NameView::Anonymous => break,
            }
        }
    }
    let base = f(chk, base);
    scopes.iter().rev().fold(base, |n, part| match part {
        Part::Str(s) => chk.st.mk_name_str(n, s),
        Part::Num(k) => chk.st.intern_name(NameView::Num(n, *k)),
    })
}

/// `Name.hasMacroScopes` (Init/Prelude.lean): the last string component is `_hyg`.
fn has_macro_scopes<C: ArenaCtx>(chk: &Checker<'_, C>, n: NameId) -> bool {
    let mut n = n;
    loop {
        match chk.st.name_view(n) {
            NameView::Num(p, _) => n = p,
            NameView::Str(_, s) => return chk.st.str(s) == "_hyg",
            NameView::Anonymous => return false,
        }
    }
}

/// `n.appendBefore pre` (Init/Meta/Defs.lean)
fn append_before<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: NameId, pre: &str) -> NameId {
    modify_base(chk, n, |chk, n| match chk.st.name_view(n) {
        NameView::Str(p, s) => {
            let s = format!("{pre}{}", chk.st.str(s));
            chk.st.mk_name_str(p, &s)
        }
        NameView::Num(p, k) => {
            let p = chk.st.mk_name_str(p, pre);
            chk.st.intern_name(NameView::Num(p, k))
        }
        NameView::Anonymous => chk.st.mk_name_str(NameId::ANONYMOUS, pre),
    })
}

/// `n.appendAfter suffix` (Init/Meta/Defs.lean)
fn append_after<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: NameId, suffix: &str) -> NameId {
    modify_base(chk, n, |chk, n| match chk.st.name_view(n) {
        NameView::Str(p, s) => {
            let s = format!("{}{suffix}", chk.st.str(s));
            chk.st.mk_name_str(p, &s)
        }
        _ => chk.st.mk_name_str(n, suffix),
    })
}
