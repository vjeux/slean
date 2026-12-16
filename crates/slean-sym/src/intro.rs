//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Intro.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `intro` for symbolic simulation (`introCore`, `intros`, `introN`),
//! with the new free variables in the hash-consing table and the hypotheses' types maximally
//! shared.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls and slean-meta;
//! its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::alpha_share_builder::mk_fvar_s;
use crate::instantiate_s::instantiate_rev_s;
use crate::is_class::is_class;
use crate::sym_m::fvar_id_bang;
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::meta::sym::intro::IntrosResult;
use lean_types::lean::metavar_context::{DelayedMetavarAssignment, LocalInstance, MetavarDecl};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

/// `hugeNat` (private): the bound `intros` uses for "all binders".
pub const HUGE_NAT: usize = 1000000;

/// `MetavarKind.syntheticOpaque`.
const SYNTHETIC_OPAQUE: u8 = 2;

/// `mkFreshBinderNameForTacticCore lctx binderName hygienic` (`Lean/Meta/Tactic/Intro.lean`).
fn mk_fresh_binder_name_for_tactic_core(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    binder_name: &Name,
    hygienic: bool,
) -> Res<Name> {
    if hygienic {
        slean_env::core_m_ops::mk_fresh_user_name(m.inner_mut(), binder_name.clone())
    } else {
        Ok(slean_data::vocab::local_context::odb_entries::get_unused_name(lctx, binder_name))
    }
}

/// `introCore.mkValueLoop 0 type body`: `body` under the first `max` binders of `type` (the
/// goal's own binders, as lambdas and lets).
fn mk_value_loop(max: usize, ty: &Expr, body: Expr) -> Expr {
    enum B {
        Lam(Name, BinderInfo, Expr),
        Let(Name, Expr, Expr, bool),
    }
    let mut binders = Vec::new();
    let mut ty = ty.clone();
    let mut i = 0;
    while i < max {
        let next = match ty.view() {
            ExprView::Mdata { expr, .. } => Some((None, expr.clone())),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => Some((
                Some(B::Lam(
                    binder_name.clone(),
                    binder_info,
                    binder_type.clone(),
                )),
                body.clone(),
            )),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => Some((
                Some(B::Let(
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    nondep,
                )),
                body.clone(),
            )),
            _ => None,
        };
        let Some((b, rest)) = next else { break };
        if let Some(b) = b {
            binders.push(b);
            i += 1;
        }
        ty = rest;
    }
    let mut e = body;
    for b in binders.into_iter().rev() {
        e = match b {
            B::Lam(n, bi, d) => Expr::lam(n, d, e, bi),
            B::Let(n, t, v, c) => Expr::let_e(n, t, v, e, c),
        };
    }
    e
}

/// `introCore.mkValueAndAssign fvars mvarId'`: `mvarId` assigned the lambdas over a delayed
/// assignment to the new goal `mvarId'`.
fn mk_value_and_assign(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    mvar_decl: &MetavarDecl,
    max: usize,
    fvars: &[Expr],
    new_mvar_id: MVarId,
) -> Res<()> {
    let aux = slean_meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        mvar_decl.lctx().clone(),
        mvar_decl.local_instances().clone(),
        mvar_decl.r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(SYNTHETIC_OPAQUE),
        Name::anonymous(),
        Nat::small(0),
    )?;
    // `mkAppBVars auxMVar fvars.size`: `auxMVar #(n-1) ... #0`.
    let mut val = aux.clone();
    for k in (0..fvars.len()).rev() {
        val = Expr::app(val, Expr::bvar(Nat::small(k)));
    }
    let val = mk_value_loop(max, mvar_decl.r#type(), val);
    let ExprView::Mvar { mvar_id: aux_id } = aux.view() else {
        unreachable!("mkFreshExprMVarAt returns a metavariable")
    };
    let aux_id = aux_id.clone();
    let assignment = DelayedMetavarAssignment::mk(LArray::from_vec(fvars.to_vec()), new_mvar_id);
    // In place: `dAssignment` (field 9) taken out of the metavariable context, not cloned.
    m.modify_mctx(|mctx| {
        slean_core::rt::fields::modify_field(
            mctx,
            9,
            |c| lean_obj::Value::as_obj(c.d_assignment()),
            |d| {
                let d = <lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    lean_types::lean::expr::MVarId,
                    DelayedMetavarAssignment,
                > as lean_obj::Value>::from_obj(d);
                lean_obj::Value::into_obj(d.insert(aux_id, assignment))
            },
        )
    });
    let id = mvar_id.clone();
    m.modify_mctx(|mctx| slean_data::vocab::metavar_context::assign_exp(mctx, id, val));
    Ok(())
}

/// `introCore.updateLocalInsts localInsts fvar type`.
fn update_local_insts(
    env: &LeanEnvironment,
    mut local_insts: Vec<LocalInstance>,
    fvar: &Expr,
    ty: &Expr,
) -> Vec<LocalInstance> {
    if let Some(class_name) = is_class(env.clone(), ty).get() {
        local_insts.push(LocalInstance::mk(class_name.clone(), fvar.clone()));
    }
    local_insts
}

/// `introCore mvarId max names hygienic` (private): introduces at most `max` leading binders,
/// named from `names` and then after their binder names.
#[allow(unreachable_code)]
pub fn intro_core(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    max: usize,
    names: &LArray<Name>,
    hygienic: bool,
) -> Res<(Vec<FVarId>, MVarId)> {
    // spec 036 FR4: v4.37 changed introCore (Lean/Meta/Sym/Intro.lean); it is held there and
    // intros, introN and Grind's Goal.introN reach the compiled original.
    slean_version::if_ge_4_37! {
        use lean_types::ProdApi;
        let r = intro_core_v437(
            s,
            mvar_id,
            lean_obj::Nat::from_u64(max as u64),
            names.clone(),
            hygienic,
        )?;
        return Ok((r.fst().iter().cloned().collect(), r.snd().clone()));
    }
    if max == 0 {
        return Ok((Vec::new(), mvar_id));
    }
    let env = s.inner().inner().env();
    let mvar_decl =
        slean_meta::meta_basic::exports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    let mut lctx = mvar_decl.lctx().clone();
    let mut local_insts: Vec<LocalInstance> = mvar_decl.local_instances().iter().cloned().collect();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut ty = mvar_decl.r#type().clone();
    let mut i = 0;
    // `visit i lctx localInsts fvars type`.
    while i < max {
        match ty.view() {
            ExprView::Mdata { expr, .. } => {
                ty = expr.clone();
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let (binder_name, binder_type, body) =
                    (binder_name.clone(), binder_type.clone(), body.clone());
                let t = instantiate_rev_s(s, &binder_type, &LArray::from_vec(fvars.clone()))?;
                let fvar_id = s.inner_mut().mk_fresh_fvar_id();
                let user_name = mk_name(s, names, &lctx, &binder_name, i, hygienic)?;
                // v4.35 gives every declaration the default kind (spec 036 FR4).
                let kind = slean_version::if_else_ge_4_36!({
                    slean_data::vocab::local_context::kind_of_binder_name(&user_name)
                } else {
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0)
                });
                lctx = slean_data::vocab::local_context::mk_local_decl(
                    lctx,
                    fvar_id.clone(),
                    user_name,
                    t.clone(),
                    lean_types::lean::expr::BinderInfo::from_repr(binder_info as u8),
                    kind,
                );
                let fvar = mk_fvar_s(s, fvar_id)?;
                fvars.push(fvar.clone());
                local_insts = update_local_insts(&env, local_insts, &fvar, &t);
                ty = body;
                i += 1;
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            } => {
                let (decl_name, r#type, value, body) = (
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    body.clone(),
                );
                let subst = LArray::from_vec(fvars.clone());
                let t = instantiate_rev_s(s, &r#type, &subst)?;
                let v = instantiate_rev_s(s, &value, &subst)?;
                let fvar_id = s.inner_mut().mk_fresh_fvar_id();
                let user_name = mk_name(s, names, &lctx, &decl_name, i, hygienic)?;
                // v4.35 gives every declaration the default kind (spec 036 FR4).
                let kind = slean_version::if_else_ge_4_36!({
                    slean_data::vocab::local_context::kind_of_binder_name(&user_name)
                } else {
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0)
                });
                lctx = slean_data::vocab::local_context::mk_let_decl(
                    lctx,
                    fvar_id.clone(),
                    user_name,
                    t.clone(),
                    v,
                    false,
                    kind,
                );
                let fvar = mk_fvar_s(s, fvar_id)?;
                fvars.push(fvar.clone());
                local_insts = update_local_insts(&env, local_insts, &fvar, &t);
                ty = body;
                i += 1;
            }
            _ => break,
        }
    }
    // `finalize lctx localInsts fvars type`.
    if fvars.is_empty() {
        return Ok((Vec::new(), mvar_id));
    }
    let ty = instantiate_rev_s(s, &ty, &LArray::from_vec(fvars.clone()))?;
    let new_mvar = slean_meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        s.inner_mut(),
        lctx,
        LArray::from_vec(local_insts),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(SYNTHETIC_OPAQUE),
        mvar_decl.user_name().clone(),
        Nat::small(0),
    )?;
    let ExprView::Mvar { mvar_id: new_id } = new_mvar.view() else {
        unreachable!("mkFreshExprMVarAt returns a metavariable")
    };
    let new_id = new_id.clone();
    mk_value_and_assign(
        s.inner_mut(),
        &mvar_id,
        &mvar_decl,
        max,
        &fvars,
        new_id.clone(),
    )?;
    Ok((fvars.iter().map(fvar_id_bang).collect(), new_id))
}

/// `introCore.mkName lctx binderName i`.
fn mk_name(
    s: &mut SymM<'_>,
    names: &LArray<Name>,
    lctx: &LocalContext,
    binder_name: &Name,
    i: usize,
    hygienic: bool,
) -> Res<Name> {
    if let Some(n) = names.get(i) {
        return Ok(n.clone());
    }
    mk_fresh_binder_name_for_tactic_core(s.inner_mut(), lctx, binder_name, hygienic)
}

/// `intros mvarId names hygienic`: the leading binders introduced (as many as `names`, or all
/// when it is empty); `failed` when none is.
pub fn intros(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    names: &LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    let (decls, goal) = if names.is_empty() {
        intro_core(s, mvar_id, HUGE_NAT, &LArray::new(), hygienic)?
    } else {
        intro_core(s, mvar_id, names.len(), names, hygienic)?
    };
    if decls.is_empty() {
        return Ok(IntrosResult::failed());
    }
    Ok(IntrosResult::goal(LArray::from_vec(decls), goal))
}

/// `introN mvarId num hygienic`: exactly `num` binders introduced, else `failed`.
pub fn intro_n(s: &mut SymM<'_>, mvar_id: MVarId, num: usize, hygienic: bool) -> Res<IntrosResult> {
    let (decls, goal) = intro_core(s, mvar_id, num, &LArray::new(), hygienic)?;
    if decls.len() != num {
        return Ok(IntrosResult::failed());
    }
    Ok(IntrosResult::goal(LArray::from_vec(decls), goal))
}

// ----- C entries (the compiled signatures' argument forms)

/// `introCore mvarId max names hygienic`.
pub fn entry_intro_core(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    max: Nat,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<lean_types::Prod<LArray<FVarId>, MVarId>> {
    use lean_types::ProdApi;
    let (decls, goal) = intro_core(
        s,
        mvar_id,
        crate::loose_bvars_s::small(&max),
        &names,
        hygienic,
    )?;
    Ok(lean_types::Prod::new(LArray::from_vec(decls), goal))
}

/// `introN mvarId num hygienic`.
pub fn entry_intro_n(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    num: Nat,
    hygienic: bool,
) -> Res<IntrosResult> {
    intro_n(s, mvar_id, crate::loose_bvars_s::small(&num), hygienic)
}

/// `intros mvarId names hygienic`.
pub fn entry_intros(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    intros(s, mvar_id, &names, hygienic)
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `introCore mvarId max names hygienic`: v4.37's compiled original.
        fn intro_core_v437(m: &mut SymM<'_>, mvar_id0: MVarId, max1: lean_obj::Nat, names2: LArray<Name>, hygienic3: bool) -> core::result::Result<lean_types::Prod<LArray<FVarId>, MVarId>, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Sym_Intro_0__Lean_Meta_Sym_introCore"(mvar_id0, max1, names2, hygienic3, m..6);
    }
}
