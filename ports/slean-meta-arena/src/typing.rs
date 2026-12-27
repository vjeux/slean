//! What `src/Lean/Meta/InferType.lean` (Lean v4.36.0; Copyright (c) 2019 Microsoft Corporation, Apache 2.0) works out by
//! `Meta`'s other questions alone, over both forms of a term (spec 027 FR66): the types of an application, a `∀`, a `fun`, a
//! `let` and a projection, `getLevel`, `isProp`, `isProof`, `isType` and `typeFormerTypeLevel`. `isProp`, `isProof` and `isType`
//! decide most terms by the type that the head is declared with, without an inference, and so without the names that one takes.

use crate::beats;
use crate::defeq::LB;
use crate::form::{MetaForm, Telescope};
use crate::{Throw, Transparency};
use slean_term::form::instantiate::instantiate_beta_rev;
use slean_term::form::{Form, LevelView, View, ViewOf};
use smallvec::SmallVec;

/// The type of `e`, an application, a `∀`, a `fun`, a `let` or a projection: what `inferTypeImp.infer` works out where `Meta`'s
/// cache hasn't got it, under `withInferTypeConfig`.
pub fn infer<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<F::Expr, F::Error> {
    match m.view(e) {
        View::App(..) => {
            let (f, args) = m.spine(e);
            infer_app_type(m, f, &args)
        }
        View::Pi(..) => infer_forall_type(m, e),
        View::Lam(..) | View::Let(..) => infer_lambda_type(m, e),
        View::Proj(c, i, x) => infer_proj_type(m, e, (c, i, x)),
        _ => unreachable!("a term with a declared type"),
    }
}

/// `inferForallType e`: its universe is folded with `mkLevelIMax'` and normalized.
fn infer_forall_type<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<F::Expr, F::Error> {
    m.called(beats::INFER_BINDERS);
    m.telescope(Telescope::Pi, e, |m, xs, body| {
        let mut u = get_level(m, body)?;
        for x in xs.iter().rev() {
            let v = get_level(m, x.ty)?;
            u = m.mk_level_imax(v, u);
        }
        let u = m.normalize_level(u);
        Ok(m.mk(View::Sort(u)))
    })
}

/// `inferLambdaType e`: a `let` or a `have` that the body's type uses stays one.
fn infer_lambda_type<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<F::Expr, F::Error> {
    m.called(beats::INFER_BINDERS);
    m.telescope(Telescope::LambdaLet, e, |m, xs, body| {
        let ty = m.infer_type(body)?;
        m.mk_forall(xs, ty)
    })
}

/// `inferProjType c i x`, of the projection `e`.
fn infer_proj_type<F: MetaForm>(
    m: &mut F,
    e: F::Expr,
    (c, i, x): (F::Name, F::Index, F::Expr),
) -> Result<F::Expr, F::Error> {
    m.called(beats::INFER_PROJ);
    let of = m.infer_type(x)?;
    let of = m.whnf(of)?;
    let failed = |m: &mut F| Err(m.throw(Throw::InvalidProjection(e, of)));
    let (h, args) = m.spine(of);
    let View::Const(k, us) = m.view(h) else {
        return failed(m);
    };
    let Some(s) = m.structure(k)? else {
        return failed(m);
    };
    if k != c || s.params.checked_add(s.indices) != Some(args.len()) {
        return failed(m);
    }
    let ctor = m.mk(View::Const(s.ctor, us));
    let mut ty = infer_app_type(m, ctor, &args[..s.params])?;
    // The projections that the loose bound variables of `ty` stand for. (Lean puts each into the rest of the type at once. Here a
    // field's type gets them where it's reduced or returned; a `∀` is its own `whnf`.)
    let mut fields = Vec::new();
    let mut n = 0;
    loop {
        if !matches!(m.view(ty), View::Pi(..)) {
            ty = m.instantiate_rev(ty, &fields);
            ty = m.whnf(ty)?;
            fields.clear();
        }
        let View::Pi(_, d, b, _) = m.view(ty) else {
            return failed(m);
        };
        // (No type has as many fields as an index that isn't small.)
        if m.small_index(i) == Some(n) {
            let d = m.instantiate_rev(d, &fields);
            return Ok(m.consume_type_annotations(d));
        }
        let field = m.mk_index(n);
        fields.push(m.mk(View::Proj(c, field, x)));
        (ty, n) = (b, n + 1);
    }
}

/// `inferAppType f args`, under `withInferTypeConfig`.
fn infer_app_type<F: MetaForm>(
    m: &mut F,
    f: F::Expr,
    args: &[F::Expr],
) -> Result<F::Expr, F::Error> {
    m.called(beats::INFER_APP);
    let ty = m.infer_type(f)?;
    applied(m, f, ty, args)
}

/// The type of `f` applied to `args`, `ty` the type of `f`.
pub(crate) fn applied<F: MetaForm>(
    m: &mut F,
    f: F::Expr,
    ty: F::Expr,
    args: &[F::Expr],
) -> Result<F::Expr, F::Error> {
    let (mut ty, mut j) = (ty, 0);
    for i in 0..args.len() {
        if let View::Pi(_, _, b, _) = m.view(ty) {
            ty = b;
            continue;
        }
        let x = instantiate_beta_rev(m, ty, &args[j..i]);
        let w = m.whnf(x)?;
        let View::Pi(_, _, b, _) = m.view(w) else {
            let app = m.mk_apps(f, &args[..=i]);
            return Err(m.throw(Throw::FunctionExpected(app)));
        };
        (ty, j) = (b, i);
    }
    Ok(instantiate_beta_rev(m, ty, &args[j..]))
}

/// `whnfD e`: `whnf` at default transparency.
pub(crate) fn default_whnf<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<F::Expr, F::Error> {
    m.with_transparency(Transparency::Default, |m| m.whnf(e))
}

/// `getLevel ty`
pub fn get_level<F: MetaForm>(m: &mut F, ty: F::Expr) -> Result<F::Level, F::Error> {
    let sort = m.infer_type(ty)?;
    let sort = default_whnf(m, sort)?;
    let u = match m.view(sort) {
        View::Sort(u) => Some(u),
        View::MVar(_) => m.assign_new_sort(sort)?,
        _ => None,
    };
    u.ok_or_else(|| m.throw(Throw::TypeExpected(ty)))
}

/// Which of `isProp`, `isProof` and `isType` is asked.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    Prop,
    Proof,
    Type,
}

/// `isPropQuick e`
pub fn is_prop_quick<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<LB, F::Error> {
    quick(m, Is::Prop, e)
}

/// `isProofQuick e`
pub fn is_proof_quick<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<LB, F::Error> {
    quick(m, Is::Proof, e)
}

/// `isProp e`: `isPropQuick`, then the sort that the type of `e` is.
pub fn is_prop<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<bool, F::Error> {
    m.called(beats::IS_PROP);
    Ok(match quick(m, Is::Prop, e)? {
        LB::Undef => match reduced_type(m, e)? {
            View::Sort(u) => {
                let u = m.instantiate_level(u);
                is_always_zero(m, u)
            }
            _ => false,
        },
        known => known == LB::True,
    })
}

/// `isProof e`: `isProofQuick`, then whether the type of `e` is a proposition.
pub fn is_proof<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<bool, F::Error> {
    m.called(beats::IS_PROP);
    match quick(m, Is::Proof, e)? {
        LB::Undef => {
            let ty = m.infer_type(e)?;
            is_prop(m, ty)
        }
        known => Ok(known == LB::True),
    }
}

/// `isType e`: `isTypeQuick`, then whether the type of `e` reduces to a sort.
pub fn is_type<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<bool, F::Error> {
    Ok(match quick(m, Is::Type, e)? {
        LB::Undef => matches!(reduced_type(m, e)?, View::Sort(_)),
        known => known == LB::True,
    })
}

/// `whnfD (← inferType e)`
fn reduced_type<F: MetaForm>(m: &mut F, e: F::Expr) -> Result<ViewOf<F>, F::Error> {
    let ty = m.infer_type(e)?;
    let ty = default_whnf(m, ty)?;
    Ok(m.view(ty))
}

/// `isPropQuick e`, `isProofQuick e`, `isTypeQuick e`
fn quick<F: MetaForm>(m: &mut F, is: Is, e: F::Expr) -> Result<LB, F::Error> {
    Ok(match (m.view(e), is) {
        (View::BVar(_) | View::Proj(..), _) => LB::Undef,
        (View::Sort(_) | View::Pi(..), Is::Type) => LB::True,
        (View::Pi(_, _, b, _), Is::Prop) | (View::Lam(_, _, b, _), Is::Proof) => quick(m, is, b)?,
        (View::Let(_, _, _, b, _) | View::MData(_, b), _) => quick(m, is, b)?,
        (View::Const(..) | View::FVar(_) | View::MVar(_), _) => declared(m, is, e, 0)?,
        (View::App(f, _), _) => quick_app(m, is, f, 1)?,
        (View::Nat(_) | View::Str(_) | View::Sort(_) | View::Pi(..) | View::Lam(..), _) => {
            LB::False
        }
    })
}

/// `isPropQuickApp f n`, `isProofQuickApp f n`, `isTypeQuickApp f n`: `f` applied to `n` arguments.
fn quick_app<F: MetaForm>(m: &mut F, is: Is, f: F::Expr, n: usize) -> Result<LB, F::Error> {
    match m.view(f) {
        View::Const(..) | View::FVar(_) | View::MVar(_) => declared(m, is, f, n),
        View::App(g, _) => quick_app(m, is, g, n + 1),
        View::MData(_, x) | View::Let(_, _, _, x, _) => quick_app(m, is, x, n),
        View::Lam(..) if n == 0 => quick(m, is, f),
        View::Lam(_, _, b, _) => quick_app(m, is, b, n - 1),
        _ => Ok(LB::Undef),
    }
}

/// What the type that `f` is declared with, a constant or a variable, says of `f` applied to `n` arguments.
fn declared<F: MetaForm>(m: &mut F, is: Is, f: F::Expr, n: usize) -> Result<LB, F::Error> {
    let ty = m.declared_type(f)?;
    if matches!(m.view(f), View::Const(..)) {
        m.called(beats::LEVELS_LATER);
    }
    match is {
        Is::Proof => is_arrow_proposition(m, ty, n),
        _ => Ok(is_arrow(m, is, ty, n)),
    }
}

/// `isArrowProp ty n`, `isArrowType ty n`: whether `ty` is `A₁ → … → Aₙ → Prop`, or `… → Sort _`.
fn is_arrow<F: MetaForm>(m: &mut F, is: Is, ty: F::Expr, n: usize) -> LB {
    match m.view(ty) {
        View::Sort(_) if n == 0 && is == Is::Type => LB::True,
        View::Sort(u) if n == 0 => {
            let u = m.instantiate_level(u);
            LB::of(is_always_zero(m, u))
        }
        View::Pi(..) if n == 0 => LB::False,
        View::Pi(_, _, b, _) => is_arrow(m, is, b, n - 1),
        View::Let(_, _, _, x, _) | View::MData(_, x) => is_arrow(m, is, x, n),
        _ => LB::Undef,
    }
}

/// `isArrowProposition ty n`: whether `ty` is `A₁ → … → Aₙ → B` with a proposition `B`. Where `B` is one of the arrow's
/// variables, that one's type says it: the `γ` of `HAdd.hAdd : {α β γ} → [HAdd α β γ] → α → β → γ`.
fn is_arrow_proposition<F: MetaForm>(m: &mut F, ty: F::Expr, n: usize) -> Result<LB, F::Error> {
    let (mut ty, mut n) = (ty, n);
    let mut binders = SmallVec::<[F::Expr; 16]>::new();
    loop {
        ty = match m.view(ty) {
            View::Pi(_, t, b, _) if n > 0 => {
                binders.push(t);
                n -= 1;
                b
            }
            View::Let(_, t, _, b, _) => {
                binders.push(t);
                b
            }
            View::MData(_, x) => x,
            _ if n > 0 => return Ok(LB::Undef),
            _ => break,
        };
    }
    let Some((i, args)) = crate::rules::arrow_result_var(m, ty) else {
        return quick(m, Is::Prop, ty);
    };
    let of = m
        .small_index(i)
        .and_then(|i| binders.iter().rev().nth(i as usize));
    Ok(of.map_or(LB::Undef, |&t| crate::rules::check_prop(m, t, args)))
}

/// `typeFormerTypeLevelQuick ty`
pub fn type_former_type_level_quick<F: Form>(f: &F, mut ty: F::Expr) -> Option<F::Level> {
    loop {
        match f.view(ty) {
            View::Pi(_, _, b, _) => ty = b,
            View::Sort(u) => return Some(u),
            _ => return None,
        }
    }
}

/// `typeFormerTypeLevel.go ty #[]`, what `typeFormerTypeLevel` does where the quick one doesn't say: `u`, where `ty` is
/// `A₁ → … → Aₙ → Sort u` once its end is reduced (`whnfD`). Each binder is a variable, and none a local instance. `Meta`'s
/// caches are to be as before when it's done (`savingCache`): who calls it sees to that.
pub fn type_former_type_level<F: MetaForm>(
    m: &mut F,
    ty: F::Expr,
) -> Result<Option<F::Level>, F::Error> {
    let insts = m.local_instances();
    m.with_instances(Some(&insts), |m| {
        let (mut ty, mut xs) = (ty, Vec::new());
        loop {
            ty = match m.view(ty) {
                View::Sort(u) => return Ok(Some(u)),
                View::Pi(n, d, b, info) => {
                    let d = m.instantiate_rev(d, &xs);
                    let x = m.declare(n, d, None, info);
                    xs.push(m.mk(View::FVar(x)));
                    b
                }
                _ => {
                    let end = m.instantiate_rev(ty, &xs);
                    let end = default_whnf(m, end)?;
                    if !matches!(m.view(end), View::Sort(_) | View::Pi(..)) {
                        return Ok(None);
                    }
                    xs.clear();
                    end
                }
            };
        }
    })
}

/// `isAlwaysZero u`
pub(crate) fn is_always_zero<F: MetaForm>(m: &F, u: F::Level) -> bool {
    match m.level_view(u) {
        LevelView::Zero => true,
        LevelView::Max(a, b) => is_always_zero(m, a) && is_always_zero(m, b),
        LevelView::IMax(_, b) => is_always_zero(m, b),
        _ => false,
    }
}
