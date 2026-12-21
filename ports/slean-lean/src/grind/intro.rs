//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Intro.lean`, part one: `isAlreadyNorm?`,
//! `preprocessHypothesis`, `mkBaseName`, `mkCleanName` and `intro1`. `introNext`, the
//! hypothesis assertion and the `intro`/`assert` actions stay Lean's (and call these).
//!
//! Safe code over the `GoalM` handle, lean-types views and lean-containers; entries from export!.

use crate::grind::handles::{Res, config, meta, throw_error};
use crate::m;
use crate::name;
use lean_obj::{Nat, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::tactic::grind::types::{
    CleanState, CleanStateApi, GoalApi, GoalStateApi,
};
use lean_types::lean::meta::tactic::simp::types::{
    Result as SimpResult, ResultApi as SimpResultApi,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use slean_rt::containers::phash_map::PersistentHashMapExt;
use slean_rt::containers::phash_set::PersistentHashSetExt;

name! {
    ALREADY_NORM = "Lean.Grind.alreadyNorm",
    H = "h",
    X = "x",
    A = "a",
}

/// `isAlreadyNorm? e` (private): `c` for `Lean.Grind.alreadyNorm c`.
fn is_already_norm_q(e: &Expr) -> Option<Expr> {
    crate::meta::expr_match::safe::app_args(e, ALREADY_NORM.get(), 1).map(|a| a[0].clone())
}

/// `preprocessHypothesis e`.
#[lean_obj::lean_export("Lean.Meta.Grind.preprocessHypothesis", boxed)]
pub fn preprocess_hypothesis(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    // v4.37: only a condition whose equations' right-hand sides are patterns stays unsimplified
    // (`isMatchCondHyp`, #15697).
    let match_cond = is_match_cond_hyp(meta(g), &e)?;
    if match_cond {
        crate::grind::simp::preprocess_impl(g, crate::grind::util::mark_as_pre_match_cond(e))
    } else if let Some(c) = is_already_norm_q(&e) {
        let s = crate::grind::handles::sym(g);
        let c = crate::sym::canon::sym_canon(s, c)?;
        let c = crate::sym::sym_m::share_common(s, c)?;
        Ok(SimpResult::mk(c, lean_types::Option::none(), true))
    } else {
        crate::grind::simp::preprocess_impl(g, e)
    }
}

name! {
    INT8_P = "Int8",
    INT16_P = "Int16",
    INT32_P = "Int32",
    INT64_P = "Int64",
    OF_NAT_P = "OfNat.ofNat",
    NEG_P = "Neg.neg",
    HADD_P = "HAdd.hAdd",
    EQ_P = "Eq",
    HEQ_P = "HEq",
}

/// `isSIntPatternLitValue.isSIntType type` (v4.37).
fn is_sint_type(ty: &Expr) -> bool {
    let ty = crate::data::vocab::expr::consume_mdata(ty);
    matches!(ty.view(), ExprView::Const { decl_name, .. }
            if decl_name == INT8_P.get() || decl_name == INT16_P.get()
                || decl_name == INT32_P.get() || decl_name == INT64_P.get())
}

/// `isSIntPatternLitValue e` (private, v4.37): a signed fixed-width numeral `n` or `-n`.
fn is_sint_pattern_lit_value(e: &Expr) -> bool {
    use crate::data::vocab::expr::{consume_mdata, is_raw_nat_lit};
    use crate::meta::expr_match::safe::{app_of, spine};
    let (h, args) = spine(e);
    if let Some([ty, n, _]) = app_of(&h, &args, OF_NAT_P.get(), 3) {
        return is_sint_type(ty) && is_raw_nat_lit(&consume_mdata(n));
    }
    if let Some([ty, _, a]) = app_of(&h, &args, NEG_P.get(), 3) {
        let (ah, aargs) = spine(a);
        if let Some([inner, n, _]) = app_of(&ah, &aargs, OF_NAT_P.get(), 3) {
            return consume_mdata(ty) == consume_mdata(inner)
                && is_sint_type(ty)
                && is_raw_nat_lit(&consume_mdata(n));
        }
        return false;
    }
    false
}

/// `isPatternLitValue e` (private, v4.37).
fn is_pattern_lit_value(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<bool> {
    if e.loose_bvar_range() > 0
        || crate::data::vocab::expr2::is_true(e)
        || crate::data::vocab::expr2::is_false(e)
    {
        return Ok(false);
    }
    Ok(crate::grind::types_misc::is_interpreted(m, e)? || is_sint_pattern_lit_value(e))
}

/// `isPattern e` (private, v4.37): a pattern variable (loose bound variable), a literal, an
/// offset `p + k`, or a constructor application whose fields are patterns.
fn is_pattern(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<bool> {
    use crate::meta::expr_match::safe::{app_of, spine};
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let head = crate::data::vocab::expr::get_app_fn(e);
    if matches!(head.view(), ExprView::Bvar { .. }) {
        return Ok(true);
    }
    if is_pattern_lit_value(m, e)? {
        return Ok(true);
    }
    let e2 = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    let (h, args) = spine(&e2);
    if let Some([_, _, _, _, p, k]) = app_of(&h, &args, HADD_P.get(), 6) {
        if is_sint_pattern_lit_value(k) {
            return Ok(false);
        }
        let (p, k) = (p.clone(), k.clone());
        return Ok(is_pattern_lit_value(m, &k)? && is_pattern(m, &p)?);
    }
    let ExprView::Const { decl_name, .. } = head.view() else {
        return Ok(false);
    };
    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut());
    let Some(ci) = crate::env::environment::find(&env, decl_name, false) else {
        return Ok(false);
    };
    let ConstantInfoView::CtorInfo { val: ctor } = ci.view() else {
        return Ok(false);
    };
    let np = ctor.num_params().to_u64().unwrap_or(0) as usize;
    let nf = ctor.num_fields().to_u64().unwrap_or(0) as usize;
    let mut all = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        all.push(arg.clone());
        f = r#fn;
    }
    all.reverse();
    if all.len() != np + nf {
        return Ok(false);
    }
    for a in all.iter().skip(np) {
        if !is_pattern(m, a)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `isMatchCondHyp e` (private, v4.37): `isMatchCondCandidate e` with patterns on the right-hand
/// sides of its equations.
fn is_match_cond_hyp(m: &mut lean_types::monad::MetaM<'_>, e: &Expr) -> Res<bool> {
    use crate::meta::expr_match::safe::{app_of, spine};
    if !crate::grind::cases_match::is_match_cond_candidate(e) {
        return Ok(false);
    }
    let mut e = e.clone();
    loop {
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = e.view()
        else {
            return Ok(true);
        };
        let (d, b) = (d.clone(), b.clone());
        let d = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &d);
        let (h, args) = spine(&d);
        let rhs = if let Some([_, _, rhs]) = app_of(&h, &args, EQ_P.get(), 3) {
            Some(rhs.clone())
        } else {
            app_of(&h, &args, HEQ_P.get(), 4).map(|a| a[3].clone())
        };
        if let Some(rhs) = rhs
            && !is_pattern(m, &rhs)?
        {
            return Ok(false);
        }
        e = b;
    }
}

/// `String.Slice.isNat s`: digits with single `_` separators between them.
fn is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

fn is_prop(g: &mut GoalM<'_>, ty: &Expr) -> Res<bool> {
    crate::grind::meta_calls::is_prop(meta(g), ty.clone())
}

/// `mkBaseName name type` (private): `name` without an `_<n>` suffix, or `h`/`x`.
fn mk_base_name(m: &mut lean_types::monad::MetaM<'_>, name: &Name, ty: &Expr) -> Res<Name> {
    if let NameView::Str { str, .. } = name.view() {
        let s = str.as_str();
        match s.find('_') {
            None => return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(s))),
            Some(pos) => {
                let suffix = &s[pos + 1..];
                if !is_nat(suffix) {
                    return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(s)));
                }
                let prefix = &s[..pos];
                if !prefix.is_empty() {
                    return Ok(Name::str(Name::anonymous(), lean_obj::LString::new(prefix)));
                }
            }
        }
    }
    let p = crate::grind::meta_calls::is_prop(m, ty.clone())?;
    Ok(if p { H.get().clone() } else { X.get().clone() })
}

fn clean_used(g: &GoalM<'_>) -> PersistentHashSet<Name> {
    PersistentHashSet::<Name>::from_obj(g.with_state(|s| s.to_goal_state().clean().used().clone()))
}

fn update_clean(g: &mut GoalM<'_>, f: impl FnOnce(CleanState) -> CleanState) {
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::CLEAN,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.clean(),
            f,
        )
    });
}

/// `mkCleanName name type` (private).
fn mk_clean_name(g: &mut GoalM<'_>, name: Name, ty: &Expr) -> Res<Name> {
    if config(g).clean() {
        let mut name = name;
        if slean_init::core_data::init::prelude::name_has_macro_scopes(&name) {
            name = slean_init::core_data::init::prelude::name_erase_macro_scopes(&name);
            if (&name == X.get() || &name == A.get()) && is_prop(g, ty)? {
                name = H.get().clone();
            }
        }
        if clean_used(g).contains(&name) {
            let base = mk_base_name(meta(g), &name, ty)?;
            let next = g.with_state(|s| s.to_goal_state().clean().next().clone());
            let next = PersistentHashMap::<Name, Nat>::cast_ref(&next).clone();
            let mut i = next.find(&base).cloned().unwrap_or_else(|| Nat::small(1));
            loop {
                name = slean_init::core_data::init::meta::defs::name_append_index_after(
                    base.clone(),
                    i.clone(),
                );
                i = i.add(&Nat::small(1));
                if !clean_used(g).contains(&name) {
                    break;
                }
            }
            let (b, i) = (base, i);
            update_clean(g, move |c| {
                let next = PersistentHashMap::<Name, Nat>::from_obj(c.next().clone());
                let c = c.with_next(lean_obj::Obj::boxed(0));
                c.with_next(next.insert(b, i).into_obj())
            });
        }
        let n = name.clone();
        update_clean(g, move |c| {
            let used = PersistentHashSet::<Name>::from_obj(c.used().clone());
            let c = c.with_used(lean_obj::Obj::boxed(0));
            c.with_used(used.insert(n).into_obj())
        });
        Ok(name)
    } else if let Some(original) = crate::grind::mark_accessible::get_original_name_q(&name).get() {
        Ok(original.clone())
    } else if slean_init::core_data::init::prelude::name_has_macro_scopes(&name) {
        let name2 = slean_init::core_data::init::prelude::name_erase_macro_scopes(&name);
        if (&name2 == X.get() || &name2 == A.get()) && is_prop(g, ty)? {
            return crate::env::core_m_ops::mk_fresh_user_name(
                crate::grind::handles::core(g),
                H.get().clone(),
            );
        }
        Ok(name)
    } else {
        crate::env::core_m_ops::mk_fresh_user_name(crate::grind::handles::core(g), name)
    }
}

/// `intro1` (private): introduces the target's binder under a clean name.
fn intro1(g: &mut GoalM<'_>) -> Res<FVarId> {
    let mvar_id = g.with_state(|s| s.mvar_id().clone());
    let target = crate::meta::tactic_util::exports::get_type(meta(g), mvar_id.clone())?;
    let (name, ty) = match target.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            ..
        } => (binder_name.clone(), binder_type.clone()),
        ExprView::LetE {
            decl_name, r#type, ..
        } => (decl_name.clone(), r#type.clone()),
        _ => return throw_error(g, m!("`grind` internal error, binder expected")),
    };
    let name = mk_clean_name(g, name, &ty)?;
    let mvar_id = g.with_state(|s| s.mvar_id().clone());
    let r = crate::meta::meta_tactic::intro::exports::intro(meta(g), mvar_id, name)?;
    let (fvar_id, mvar_id) = (r.fst().clone(), r.snd().clone());
    g.state().update(move |s| s.with_mvar_id(mvar_id));

    crate::grind::hoist::register_fvar_anchor(g, fvar_id.clone())?;

    Ok(fvar_id)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `mkBaseName`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.mkBaseName",
    boxed
)]
pub fn entry_mk_base_name(m: &mut lean_types::monad::MetaM<'_>, name: Name, ty: Expr) -> Res<Name> {
    mk_base_name(m, &name, &ty)
}

/// `mkCleanName`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.mkCleanName",
    boxed
)]
pub fn entry_mk_clean_name(g: &mut GoalM<'_>, name: Name, ty: Expr) -> Res<Name> {
    mk_clean_name(g, name, &ty)
}

/// `intro1`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.intro1",
    boxed
)]
pub fn entry_intro1(g: &mut GoalM<'_>) -> Res<FVarId> {
    intro1(g)
}

/// `isAlreadyNorm?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.isAlreadyNorm?",
    boxed
)]
pub fn entry_is_already_norm_q(e: &Expr) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(is_already_norm_q(e))
}

// ---------------------------------------------------------------------------------------------
// `introNext`: the next binder of the goal's target introduced (a non-proposition as a local, a
// proposition preprocessed, a `let` zeta-expanded or introduced).
// ---------------------------------------------------------------------------------------------

name! {
    INTRO_WITH_EQ = "Lean.Grind.intro_with_eq",
    INTRO_WITH_EQ_PRIME = "Lean.Grind.intro_with_eq'",
    EQ_MPR_PROP = "Eq.mpr_prop",
}

use lean_types::lean::meta::tactic::grind::intro::{IntroResult, IntroResultApi};

enum Next {
    Done(IntroResult),
    Again(lean_types::lean::meta::tactic::grind::types::Goal),
}

fn get_goal(g: &GoalM<'_>) -> lean_types::lean::meta::tactic::grind::types::Goal {
    g.with_state(|s| s.clone())
}

fn set_mvar_id(
    g: &mut GoalM<'_>,
    id: lean_types::lean::expr::MVarId,
) -> lean_types::lean::meta::tactic::grind::types::Goal {
    get_goal(g).with_mvar_id(id)
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `mvarIdNew.withContext do let h ← mkLambdaFVars #[fvar] mvarNew; mvarId.assign (mk h)`.
fn close_with_lambda(
    g: &mut GoalM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
    mvar_new: &Expr,
    fvar: &Expr,
    mk: impl FnOnce(Expr) -> Expr,
) -> Res<lean_types::lean::expr::MVarId> {
    use crate::meta::basic::MetaOps;
    let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
        unreachable!("mkFreshExprMVarAt returns a metavariable")
    };
    let new_id = new_id.clone();
    let (mid, mn, fv) = (mvar_id.clone(), mvar_new.clone(), fvar.clone());
    meta(g).with_mvar_context(&new_id, move |mm| {
        let xs = lean_obj::LArray::from_vec(vec![fv]);
        let h = crate::meta::binding::exports::mk_lambda_fvars(
            mm,
            &xs,
            mn,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        crate::meta::imports::mvar_id_assign(mm, mid, mk(h))
    })?;
    Ok(new_id)
}

/// One step of `introNext goal generation`, inside `GoalM.run goal`.
fn intro_next_step(
    g: &mut GoalM<'_>,
    goal: &lean_types::lean::meta::tactic::grind::types::Goal,
    generation: &Nat,
) -> Res<Next> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::tactic::grind::intro::IntroResult as IR;
    let gid = get_goal(g).mvar_id().clone();
    let target = crate::meta::tactic_util::exports::get_type(meta(g), gid)?;
    match target.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (name, p, q_base, bi) = (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                binder_info.clone(),
            );
            let is_arrow = q_base.loose_bvar_range() == 0;
            if !is_prop(g, &p)? {
                let fvar_id = intro1(g)?;
                return Ok(Next::Done(IR::new_local(fvar_id, get_goal(g))));
            }
            if let Some(atoms) =
                crate::grind::relevance::check_irrelevant_q(g, p.clone(), generation.clone())?
                    .get()
                    .cloned()
            {
                let fvar_id = intro1(g)?;
                crate::grind::relevance::skip_fact(
                    g,
                    Expr::fvar(fvar_id),
                    p,
                    atoms,
                    generation.clone(),
                )?;
                return Ok(Next::Done(IR::new_dep_hyp(get_goal(g))));
            }
            let mvar_id = get_goal(g).mvar_id().clone();
            let tag = crate::meta::tactic_util::exports::get_tag(meta(g), mvar_id.clone())?;
            let fvar_id = meta(g).mk_fresh_fvar_id();

            crate::grind::hoist::register_fvar_anchor(g, fvar_id.clone())?;

            let fvar = Expr::fvar(fvar_id.clone());
            let r = preprocess_hypothesis(g, p.clone())?;
            let clean = mk_clean_name(g, name.clone(), r.expr())?;
            let lctx = meta(g).ctx().lctx().clone();
            let lctx = crate::data::vocab::local_context::mk_local_decl(
                lctx,
                fvar_id.clone(),
                clean,
                r.expr().clone(),
                lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
            );
            let mut insts: Vec<lean_types::lean::metavar_context::LocalInstance> =
                meta(g).ctx().local_instances().iter().cloned().collect();
            if let Some(class_name) =
                crate::meta::basic_misc::exports::is_class_q(meta(g), r.expr().clone())?.get()
            {
                use lean_types::lean::metavar_context::LocalInstanceApi;
                insts.push(lean_types::lean::metavar_context::LocalInstance::mk(
                    class_name.clone(),
                    fvar.clone(),
                ));
            }
            let insts = lean_obj::LArray::from_vec(insts);
            let fresh = |g: &mut GoalM<'_>, ty: Expr| {
                crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
                    meta(g),
                    lctx.clone(),
                    insts.clone(),
                    ty,
                    lean_types::lean::metavar_context::MetavarKind::from_repr(2),
                    tag.clone(),
                    Nat::small(0),
                )
            };
            let new_id = match r.proof_q().get().cloned() {
                Some(he) => {
                    if is_arrow {
                        let q = q_base.clone();
                        let u = crate::grind::meta_calls::get_level(meta(g), q.clone())?;
                        let mvar_new = fresh(g, q.clone())?;
                        let (p2, re) = (p.clone(), r.expr().clone());
                        close_with_lambda(g, &mvar_id, &mvar_new, &fvar, move |h| {
                            let c = Expr::r#const(
                                INTRO_WITH_EQ.get().clone(),
                                lean_types::List::from_vec(vec![u]),
                            );
                            apps(c, [p2, re, q, he, h])
                        })?
                    } else {
                        let q = Expr::lam(name.clone(), p.clone(), q_base.clone(), bi);
                        let mpr = apps(
                            Expr::r#const(EQ_MPR_PROP.get().clone(), lean_types::List::nil()),
                            [p.clone(), r.expr().clone(), he.clone(), fvar.clone()],
                        );
                        let q2 = slean_leanobj::instantiate::instantiate1(&q_base, &mpr);
                        let u = crate::grind::meta_calls::get_level(meta(g), q2.clone())?;
                        let mvar_new = fresh(g, q2)?;
                        let (p2, re) = (p.clone(), r.expr().clone());
                        close_with_lambda(g, &mvar_id, &mvar_new, &fvar, move |h| {
                            let c = Expr::r#const(
                                INTRO_WITH_EQ_PRIME.get().clone(),
                                lean_types::List::from_vec(vec![u]),
                            );
                            apps(c, [p2, re, q, he, h])
                        })?
                    }
                }
                None => {
                    let q = if is_arrow {
                        q_base.clone()
                    } else {
                        slean_leanobj::instantiate::instantiate1(&q_base, &fvar)
                    };
                    let mvar_new = fresh(g, q)?;
                    close_with_lambda(g, &mvar_id, &mvar_new, &fvar, |h| h)?
                }
            };
            Ok(Next::Done(IR::new_hyp(fvar_id, set_mvar_id(g, new_id))))
        }
        ExprView::LetE { .. } => {
            if config(g).zeta_delta() {
                let target_new =
                    crate::meta::whnf::exports::expand_let(&target, lean_obj::LArray::new(), true);
                let mvar_id = get_goal(g).mvar_id().clone();
                let mid = mvar_id.clone();
                let new = meta(g).with_mvar_context(&mvar_id, move |mm| {
                    let tag = crate::meta::tactic_util::exports::get_tag(mm, mid.clone())?;
                    let mvar_new =
                        crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                            mm, target_new, tag,
                        )?;
                    crate::meta::imports::mvar_id_assign(mm, mid, mvar_new.clone())?;
                    Ok(mvar_new)
                })?;
                let ExprView::Mvar { mvar_id: new_id } = new.view() else {
                    unreachable!("mkFreshExprSyntheticOpaqueMVar returns a metavariable")
                };
                let new_id = new_id.clone();
                return Ok(Next::Again(set_mvar_id(g, new_id)));
            }
            let fvar_id = intro1(g)?;
            let mvar_id = get_goal(g).mvar_id().clone();
            let ctx = meta(g).with_mvar_context(&mvar_id, |mm| Ok(mm.ctx().clone()))?;
            crate::grind::handles::with_meta_ctx(g, &ctx, |g| {
                let decl =
                    crate::meta::meta_basic::exports::fvar_id_get_decl(meta(g), fvar_id.clone())?;
                let ty = crate::data::vocab::local_context::ty(&decl);
                if is_prop(g, &ty)? {
                    let n = mk_clean_name(g, H.get().clone(), &ty)?;
                    let mid = get_goal(g).mvar_id().clone();
                    let new_id = crate::meta::meta_tactic::assert::exports::assert(
                        meta(g),
                        mid,
                        n,
                        ty,
                        Expr::fvar(fvar_id.clone()),
                    )?;
                    Ok(Next::Done(IR::new_dep_hyp(set_mvar_id(g, new_id))))
                } else {
                    let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(
                        meta(g),
                        fvar_id.clone(),
                    )?;
                    let v = crate::data::vocab::local_context::value(&decl, false);
                    let r = preprocess_hypothesis(g, v)?;
                    let x = crate::sym::sym_m::share_common(
                        crate::grind::handles::sym(g),
                        Expr::fvar(fvar_id.clone()),
                    )?;
                    let h = crate::simp::types::exports::result_get_proof(meta(g), r.clone())?;
                    crate::grind::core::add_new_eq(g, x, r.expr().clone(), h, generation.clone())?;
                    Ok(Next::Done(IR::new_local(fvar_id.clone(), get_goal(g))))
                }
            })
        }
        _ => Ok(Next::Done(IR::done(goal.clone()))),
    }
}

/// `introNext goal generation` (private).
pub fn intro_next(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    generation: &Nat,
) -> Res<IntroResult> {
    let mut goal = goal;
    loop {
        let g0 = goal.clone();
        let (step, _) =
            crate::grind::action::goal_m_run(m, goal, |g| intro_next_step(g, &g0, generation))?;
        match step {
            Next::Done(r) => return Ok(r),
            Next::Again(goal2) => goal = goal2,
        }
    }
}

/// `introNext`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.introNext",
    boxed
)]
pub fn entry_intro_next(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    generation: Nat,
) -> Res<IntroResult> {
    intro_next(m, goal, &generation)
}

// ---------------------------------------------------------------------------------------------
// `Action.intro`: the next binder introduced, eager cases applied to the new hypothesis, the
// hypothesis asserted.
// ---------------------------------------------------------------------------------------------

type GrindMH<'a> = lean_types::monad::GrindM<'a>;
type GoalT = lean_types::lean::meta::tactic::grind::types::Goal;

fn grind_meta<'b, 'a>(m: &'b mut GrindMH<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

fn head_const(e: &Expr) -> Option<Name> {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    match f.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    }
}

/// `isEagerCasesCandidate type` (private).
fn is_eager_cases_candidate(m: &mut GrindMH<'_>, ty: &Expr) -> Res<bool> {
    match head_const(ty) {
        Some(n) => crate::grind::grind_m::is_eager_split(m, &n),
        None => Ok(false),
    }
}

/// `isCheapInductive type` (private): an inductive with at most one constructor.
fn is_cheap_inductive(m: &mut GrindMH<'_>, ty: &Expr) -> Res<bool> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    let Some(n) = head_const(ty) else {
        return Ok(false);
    };
    let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
    let info = crate::core::rt::monad_env::get_const_info(core, n.clone())?;
    Ok(match info.view() {
        ConstantInfoView::InductInfo { val } => val.ctors().iter().count() <= 1,
        _ => false,
    })
}

/// `goal.mvarId.withContext x` from `GrindM`.
fn with_goal_context<R>(
    m: &mut GrindMH<'_>,
    goal: &GoalT,
    x: impl FnOnce(&mut GrindMH<'_>) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    x(&mut m2)
}

/// `exfalsoIfNotProp goal` (private).
fn exfalso_if_not_prop(m: &mut GrindMH<'_>, goal: GoalT) -> Res<GoalT> {
    with_goal_context(m, &goal.clone(), |m| {
        let mm = grind_meta(m);
        let ty = crate::meta::tactic_util::exports::get_type(mm, goal.mvar_id().clone())?;
        if crate::grind::meta_calls::is_prop(mm, ty)? {
            Ok(goal)
        } else {
            let id = crate::meta::meta_tactic::apply::exports::exfalso(mm, goal.mvar_id().clone())?;
            Ok(goal.with_mvar_id(id))
        }
    })
}

/// `simpTarget goal` (private): the target normalized.
fn simp_target(m: &mut GrindMH<'_>, goal: GoalT) -> Res<GoalT> {
    with_goal_context(m, &goal.clone(), |m| {
        let target =
            crate::meta::tactic_util::exports::get_type(grind_meta(m), goal.mvar_id().clone())?;
        let r = crate::grind::simp::simp_core(m, target.clone())?;
        if slean_leanobj::expr_eq::expr_eqv(r.expr(), &target) {
            return Ok(goal);
        }
        let mm = grind_meta(m);
        let id = match r.proof_q().get() {
            Some(h) => crate::meta::meta_tactic::replace::exports::replace_target_eq(
                mm,
                goal.mvar_id().clone(),
                r.expr().clone(),
                h.clone(),
            )?,
            None => crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                mm,
                goal.mvar_id().clone(),
                r.expr().clone(),
            )?,
        };
        Ok(goal.with_mvar_id(id))
    })
}

fn call_k(
    m: &mut GrindMH<'_>,
    k: &lean_obj::Obj,
    goal: GoalT,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    use lean_obj::closure::Closure;
    let r = Closure::cast_ref(k)
        .call(m, vec![goal.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    Ok(lean_types::lean::meta::tactic::grind::types::ActionResult::from_obj(r))
}

/// `Action.applyCases? goal fvarId generation kp` (private): eager cases on the new local.
fn apply_cases_q(
    m: &mut GrindMH<'_>,
    goal: GoalT,
    fvar_id: &FVarId,
    generation: &Nat,
    kp: &lean_obj::Obj,
) -> Res<Option<lean_types::lean::meta::tactic::grind::types::ActionResult>> {
    use lean_types::lean::meta::tactic::grind::types::{
        ActionResult, ActionResultView, EMatchStateApi,
    };
    with_goal_context(m, &goal.clone(), |m| {
        let fty =
            crate::meta::meta_basic::exports::fvar_id_get_type(grind_meta(m), fvar_id.clone())?;
        let ty = crate::grind::meta_calls::whnf(grind_meta(m), fty)?;
        if !is_eager_cases_candidate(m, &ty)? {
            return Ok(None);
        }
        if crate::grind::grind_m::cheap_cases_only(m)? && !is_cheap_inductive(m, &ty)? {
            return Ok(None);
        }
        let Some(decl_name) = head_const(&ty) else {
            return Ok(None);
        };
        crate::grind::types_ematch::save_cases(m, decl_name.clone())?;
        let goal = if !crate::grind::cases::is_builtin_eager_cases(&decl_name)
            && crate::grind::meta_calls::is_prop(grind_meta(m), ty.clone())?
        {
            let ((), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
                crate::grind::core::add_hypothesis(g, fvar_id.clone(), generation.clone())?;
                let t =
                    crate::meta::meta_basic::exports::fvar_id_get_type(meta(g), fvar_id.clone())?;
                crate::grind::split_info::mark_case_split_as_resolved(g, t)
            })?;
            goal
        } else {
            goal
        };
        if goal.to_goal_state().inconsistent() {
            return Ok(Some(call_k(m, kp, goal)?));
        }
        let ids = crate::grind::cases::cases(
            grind_meta(m),
            goal.mvar_id().clone(),
            Expr::fvar(fvar_id.clone()),
        )?;
        // v4.37: each subgoal's introduced variables take anchors derived from the case's.
        let anchor = crate::grind::anchor::get_anchor(m, Expr::fvar(fvar_id.clone()))?;
        let subgoals: Vec<GoalT> = ids
            .iter()
            .enumerate()
            .map(|(i, id)| {
                let gs = goal.to_goal_state().clone();
                let em = gs.ematch().clone().with_num(Nat::small(0));
                let sub = goal
                    .clone()
                    .with_mvar_id(id.clone())
                    .with_to_goal_state(gs.with_ematch(em));

                crate::grind::hoist::goal_set_intro_base(
                    sub,
                    crate::grind::anchor::mix_hash(anchor, i as u64),
                )
            })
            .collect();
        let mut seq_new = Vec::new();
        let mut stuck_new = Vec::new();
        for sub in subgoals {
            let r = call_k(m, kp, sub)?;
            match r.view() {
                ActionResultView::Stuck { gs } => stuck_new.extend(gs.iter().cloned()),
                ActionResultView::Closed { seq } => seq_new.extend(seq.iter().cloned()),
            }
        }
        if stuck_new.is_empty() {
            Ok(Some(ActionResult::closed(lean_types::List::from_vec(
                seq_new,
            ))))
        } else {
            Ok(Some(ActionResult::stuck(lean_types::List::from_vec(
                stuck_new,
            ))))
        }
    })
}

/// `Action.intro generation goal kna kp`.
pub fn action_intro(
    m: &mut GrindMH<'_>,
    generation: &Nat,
    goal: GoalT,
    kna: &lean_obj::Obj,
    kp: &lean_obj::Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    use lean_types::lean::meta::tactic::grind::intro::IntroResultView as V;
    use lean_types::lean::meta::tactic::grind::types::ActionResult;
    if goal.to_goal_state().inconsistent() {
        return Ok(ActionResult::closed(lean_types::List::nil()));
    }
    let target =
        crate::meta::tactic_util::exports::get_type(grind_meta(m), goal.mvar_id().clone())?;
    if crate::data::vocab::expr2::is_false(target) {
        return call_k(m, kna, goal);
    }
    let r = intro_next(m, goal, generation)?;
    match r.view() {
        V::Done { goal } => {
            let goal = exfalso_if_not_prop(m, goal.clone())?;
            // An irrelevant target is not normalized, and its negation is skipped by `introNext`.
            let target =
                crate::meta::tactic_util::exports::get_type(grind_meta(m), goal.mvar_id().clone())?;
            let (irrelevant, goal) = crate::grind::action::goal_m_run(m, goal, |g| {
                crate::grind::relevance::check_irrelevant_q(g, target, Nat::small(0))
            })?;
            let goal = if irrelevant.get().is_none() {
                simp_target(m, goal)?
            } else {
                goal
            };
            let target =
                crate::meta::tactic_util::exports::get_type(grind_meta(m), goal.mvar_id().clone())?;
            if matches!(
                target.view(),
                ExprView::ForallE { .. } | ExprView::LetE { .. }
            ) {
                call_k(m, kp, goal)
            } else if let Some(id) =
                crate::grind::util::mvar_id_by_contra_q(grind_meta(m), goal.mvar_id().clone())?
                    .get()
            {
                let id = id.clone();
                call_k(m, kp, goal.with_mvar_id(id))
            } else {
                call_k(m, kp, goal)
            }
        }
        V::NewDepHyp { goal } => call_k(m, kp, goal.clone()),
        V::NewLocal { fvar_id, goal } => {
            let (fvar_id, goal) = (fvar_id.clone(), goal.clone());
            match apply_cases_q(m, goal.clone(), &fvar_id, generation, kp)? {
                Some(r) => Ok(r),
                None => call_k(m, kp, goal),
            }
        }
        V::NewHyp { fvar_id, goal } => {
            let (fvar_id, goal) = (fvar_id.clone(), goal.clone());
            if let Some(id) = crate::grind::injection::injection_q(
                grind_meta(m),
                goal.mvar_id().clone(),
                fvar_id.clone(),
            )?
            .get()
            {
                let id = id.clone();
                return call_k(m, kp, goal.with_mvar_id(id));
            }
            if let Some(r) = apply_cases_q(m, goal.clone(), &fvar_id, generation, kp)? {
                return Ok(r);
            }
            let ((), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
                crate::grind::core::add_hypothesis(g, fvar_id.clone(), generation.clone())
            })?;
            call_k(m, kp, goal)
        }
        _ => unreachable!(),
    }
}

/// `Action.intro`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.intro", monad = GrindM, boxed)]
pub fn entry_action_intro(
    m: &mut GrindMH<'_>,
    generation: Nat,
    goal: GoalT,
    kna: lean_obj::Obj,
    kp: lean_obj::Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    action_intro(m, &generation, goal, &kna, &kp)
}

// ---------------------------------------------------------------------------------------------
// `Action.assertNext`: the next queued fact asserted (`assertAt`), under the fact's split and
// E-matching diagnostics sources.
// ---------------------------------------------------------------------------------------------

name! {
    EQ_MP_ASSERT = "Eq.mp",
}

/// `assertAt proof prop generation goal kna kp` (private): an eager-cases fact asserted as a
/// hypothesis and introduced, any other preprocessed and added.
fn assert_at(
    m: &mut GrindMH<'_>,
    proof: Expr,
    prop: Expr,
    generation: &Nat,
    goal: GoalT,
    kna: &lean_obj::Obj,
    kp: &lean_obj::Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    if is_eager_cases_candidate(m, &prop)? {
        let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
        let n = crate::env::core_m_ops::mk_fresh_user_name(core, H.get().clone())?;
        let id = crate::meta::meta_tactic::assert::exports::assert(
            grind_meta(m),
            goal.mvar_id().clone(),
            n,
            prop.clone(),
            proof,
        )?;
        // v4.37: the introduced variables take anchors derived from the proposition's.
        let new_goal = {
            let a = with_goal_context(m, &goal.clone(), |m| {
                crate::grind::anchor::get_anchor(m, prop.clone())
            })?;
            crate::grind::hoist::goal_set_intro_base(goal.with_mvar_id(id), a)
        };
        return crate::grind::action::intros(m, generation, new_goal, kna, kp);
    }
    with_goal_context(m, &goal.clone(), |m| {
        let ((), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
            crate::grind::relevance::register_relevant_fact(g, prop.clone(), generation.clone())?;
            let r = crate::grind::simp::preprocess_impl(g, prop.clone())?;
            let h = crate::simp::types::exports::result_get_proof(meta(g), r.clone())?;
            let c = Expr::r#const(
                EQ_MP_ASSERT.get().clone(),
                lean_types::List::from_vec(vec![lean_types::lean::level::Level::zero()]),
            );
            let proof2 = apps(c, [prop.clone(), r.expr().clone(), h, proof.clone()]);
            crate::grind::core::add(g, r.expr().clone(), proof2, generation.clone())
        })?;
        call_k(m, kp, goal)
    })
}

/// `std.Queue.dequeue? q`.
fn dequeue<T: Clone + lean_obj::Value>(
    q: &lean_types::init::data::queue::Queue<T>,
) -> Option<(T, lean_types::init::data::queue::Queue<T>)> {
    use lean_types::init::data::queue::{Queue, QueueApi};
    let d: Vec<T> = q.d_list().iter().cloned().collect();
    if let Some((first, rest)) = d.split_first() {
        let rest = lean_types::List::from_vec(rest.to_vec());
        return Some((first.clone(), q.clone().with_d_list(rest)));
    }
    let mut e: Vec<T> = q.e_list().iter().cloned().collect();
    e.reverse();
    let (first, rest) = e.split_first()?;
    Some((
        first.clone(),
        Queue::mk(
            lean_types::List::nil(),
            lean_types::List::from_vec(rest.to_vec()),
        ),
    ))
}

/// `Action.assertNext goal kna kp`.
pub fn assert_next(
    m: &mut GrindMH<'_>,
    goal: GoalT,
    kna: &lean_obj::Obj,
    kp: &lean_obj::Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    use lean_types::lean::meta::tactic::grind::types::{ActionResult, ContextApi, NewRawFactApi};
    if goal.to_goal_state().inconsistent() {
        return Ok(ActionResult::closed(lean_types::List::nil()));
    }
    let Some((fact, rest)) = dequeue(goal.to_goal_state().new_raw_facts()) else {
        return call_k(m, kna, goal);
    };
    // The state taken out of the goal first, so the update is in place when the goal is exclusive.
    let gs = goal.to_goal_state().clone();
    let goal = goal.with_to_goal_state(lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)));
    let goal = goal.with_to_goal_state(gs.with_new_raw_facts(rest));
    let ctx = m.inner().ctx().clone();
    let ctx = ctx
        .with_split_source(fact.split_source().clone())
        .with_ematch_diag_source(fact.ematch_diag_source().clone());
    let mut m2 = m.map_inner(|gctx| gctx.rebind(&ctx));
    assert_at(
        &mut m2,
        fact.proof().clone(),
        fact.prop().clone(),
        fact.generation(),
        goal,
        kna,
        kp,
    )
}

/// `Action.assertNext`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.assertNext", monad = GrindM, boxed)]
pub fn entry_assert_next(
    m: &mut GrindMH<'_>,
    goal: GoalT,
    kna: lean_obj::Obj,
    kp: lean_obj::Obj,
) -> Res<lean_types::lean::meta::tactic::grind::types::ActionResult> {
    assert_next(m, goal, &kna, &kp)
}

/// `Goal.lastDecl? goal`: the last declaration of the goal's local context.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.lastDecl?", boxed)]
pub fn goal_last_decl_q(
    m: &mut lean_types::monad::MetaM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<lean_types::Option<lean_types::lean::local_context::LocalDecl>> {
    let goal = &goal;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let d = m.get_mvar_decl(goal.mvar_id())?;
    Ok(crate::data::vocab::local_context::last_decl(d.lctx()))
}

/// `hugeNumber` (private, `Intro.lean`): `1000000`, the loop bound of `intros`/`assertAll`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.Action.hugeNumber",
    module = "Lean.Meta.Tactic.Grind.Intro"
)]
pub fn huge_number() -> lean_obj::Nat {
    lean_obj::Nat::small(1000000)
}

/// `applyInjection? goal fvarId` (private, `Intro.lean`): `injection?` on the goal's metavariable.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Intro.0.Lean.Meta.Grind.applyInjection?",
    boxed
)]
pub fn entry_apply_injection_q(
    m: &mut lean_types::monad::MetaM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    fvar_id: lean_types::lean::expr::FVarId,
) -> crate::grind::handles::Res<
    lean_types::Option<lean_types::lean::meta::tactic::grind::types::Goal>,
> {
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let mvar_id = goal.mvar_id().clone();
    Ok(
        match crate::grind::injection::injection_q(m, mvar_id, fvar_id)?.get() {
            Some(mvar_id) => lean_types::Option::some(goal.with_mvar_id(mvar_id.clone())),
            None => lean_types::Option::none(),
        },
    )
}
