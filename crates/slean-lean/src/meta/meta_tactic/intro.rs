//! `Lean.Meta.Tactic.Intro` (`Lean/Meta/Tactic/Intro.lean`): introducing binders of a goal as
//! hypotheses (`intro`, `introN`, `intros`, `intro1P`, ...).

use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, get_type_prime, mk_fresh_expr_synthetic_opaque_mvar,
    throw_error, throw_tactic_ex,
};
use lean_obj::{LString, LeanStatic};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::prelude::*;

static NAME_INTRO_N: LeanStatic<Name> = LeanStatic::new();
static NAME_A: LeanStatic<Name> = LeanStatic::new();
static NAME_UNDERSCORE: LeanStatic<Name> = LeanStatic::new();
static NAME_TACTIC_HYGIENIC: LeanStatic<Name> = LeanStatic::new();
static MSG_NO_BINDERS: LeanStatic<MessageData> = LeanStatic::new();

fn simple_name(s: &str) -> Name {
    crate::meta::meta_tactic::names::simple(s)
}

/// The module's closed terms, built once at initialization (the `tactic.hygienic` option itself
/// is registered by the module's initializer).
pub fn init() {
    NAME_INTRO_N.set(simple_name("introN"));
    NAME_A.set(simple_name("a"));
    NAME_UNDERSCORE.set(simple_name("_"));
    NAME_TACTIC_HYGIENIC.set(Name::str(simple_name("tactic"), LString::new("hygienic")));
    MSG_NO_BINDERS.set(m!(
        "There are no additional binders or `let` bindings in the goal to introduce"
    ));
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("introduced binders are free variables"),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a fresh metavariable"),
    }
}

fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

fn is_explicit(bi: BinderInfo) -> bool {
    bi == BinderInfo::Default
}

/// `tactic.hygienic.get (← getOptions)` (default `true`).
fn hygienic(m: &MetaM<'_>) -> bool {
    calls::options_get_bool(m.options(), NAME_TACTIC_HYGIENIC.get(), true)
}

/// `introNImp mvarId n mkName s`: introduces `n` binders, `mkName` naming each from the local
/// context so far, the binder name and whether it is explicit, threading `s`.
fn intro_n_imp<S>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    n: usize,
    mk_name: &mut impl FnMut(&mut MetaM<'_>, &LocalContext, Name, bool, S) -> MetaResult<(Name, S)>,
    s: S,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_INTRO_N.get())?;
        let ty = get_type(m, mvar_id)?;
        let lctx = m.lctx().clone();
        let (fvars, g) = intro_loop(m, mvar_id, mk_name, n, lctx, Vec::new(), 0, s, ty)?;
        Ok((fvars.iter().map(fvar_id_of).collect(), g))
    })
}

/// `introNImp.loop i lctx fvars j s type`: `fvars[j:]` are the binders introduced since `type`
/// was last instantiated (their loose bound variables in `type` are still to substitute).
#[allow(clippy::too_many_arguments)]
fn intro_loop<S>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    mk_name: &mut impl FnMut(&mut MetaM<'_>, &LocalContext, Name, bool, S) -> MetaResult<(Name, S)>,
    mut i: usize,
    mut lctx: LocalContext,
    mut fvars: Vec<Expr>,
    j: usize,
    mut s: S,
    mut ty: Expr,
) -> MetaResult<(Vec<Expr>, MVarId)> {
    loop {
        if i == 0 {
            let ty = calls::instantiate_rev_range(&ty, j, fvars.len(), &fvars);
            return m.with_lctx(lctx, |m| {
                m.with_new_local_instances(&fvars.clone(), j, |m| {
                    let tag = get_tag(m, mvar_id)?;
                    let ty = calls::head_beta(ty);
                    let g = mk_fresh_expr_synthetic_opaque_mvar(m, ty, tag)?;
                    let val = calls::mk_lambda_fvars(m, &fvars, g.clone())?;
                    calls::assign(m, mvar_id, val);
                    Ok((fvars.clone(), mvar_id_of(&g)))
                })
            });
        }
        match ty.view() {
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            } => {
                let t =
                    calls::head_beta(calls::instantiate_rev_range(r#type, j, fvars.len(), &fvars));
                let v = calls::instantiate_rev_range(value, j, fvars.len(), &fvars);
                let fvar_id = m.mk_fresh_fvar_id();
                let (n, s2) = mk_name(m, &lctx, decl_name.clone(), true, s)?;
                // Dependent and nondependent `let`s both become dependent `ldecl`s.
                lctx = calls::lctx_mk_let_decl(lctx, fvar_id.clone(), n, t, v);
                fvars.push(Expr::fvar(fvar_id));
                let body = body.clone();
                (s, ty, i) = (s2, body, i - 1);
            }
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let t = calls::head_beta(calls::instantiate_rev_range(
                    binder_type,
                    j,
                    fvars.len(),
                    &fvars,
                ));
                let fvar_id = m.mk_fresh_fvar_id();
                let (n, s2) = mk_name(m, &lctx, binder_name.clone(), is_explicit(binder_info), s)?;
                lctx = calls::lctx_mk_local_decl(lctx, fvar_id.clone(), n, t, binder_info);
                fvars.push(Expr::fvar(fvar_id));
                let body = body.clone();
                (s, ty, i) = (s2, body, i - 1);
            }
            _ => {
                let t = calls::instantiate_rev_range(&ty, j, fvars.len(), &fvars);
                // The rest of the loop runs in this context, as Lean's recursive `loop` does, so
                // the local instances of `fvars[j:]` stay in scope for the new goal.
                return m.with_lctx(lctx.clone(), |m| {
                    let scope = fvars.clone();
                    m.with_new_local_instances(&scope, j, |m| {
                        // `whnf` alone would expand a `let` behind a metavariable or an
                        // annotation, so instantiate and clean up first.
                        let t = calls::cleanup_annotations(m.instantiate_mvars(t));
                        let t =
                            if matches!(t.view(), ExprView::ForallE { .. } | ExprView::LetE { .. })
                            {
                                t
                            } else {
                                let t = m.whnf(t)?;
                                if !matches!(t.view(), ExprView::ForallE { .. }) {
                                    return throw_tactic_ex(
                                        m,
                                        NAME_INTRO_N.get(),
                                        mvar_id,
                                        Some(MSG_NO_BINDERS.get()),
                                    );
                                }
                                t
                            };
                        let j = fvars.len();
                        intro_loop(m, mvar_id, mk_name, i, lctx, fvars, j, s, t)
                    })
                });
            }
        }
    }
}

/// `mkFreshBinderNameForTacticCore lctx binderName hygienic`.
pub fn mk_fresh_binder_name_for_tactic_core(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    binder_name: Name,
    hygienic: bool,
) -> MetaResult<Name> {
    if hygienic {
        calls::mk_fresh_user_name(m, binder_name)
    } else {
        Ok(calls::lctx_get_unused_name(lctx, &binder_name))
    }
}

/// `mkFreshBinderNameForTactic binderName`.
pub fn mk_fresh_binder_name_for_tactic(m: &mut MetaM<'_>, binder_name: Name) -> MetaResult<Name> {
    let hygienic = hygienic(m);
    let lctx = m.lctx().clone();
    mk_fresh_binder_name_for_tactic_core(m, &lctx, binder_name, hygienic)
}

/// `mkAuxNameImp preserveBinderNames hygienic useNamesForExplicitOnly lctx binderName isExplicit
/// givenNames`.
fn mk_aux_name(
    m: &mut MetaM<'_>,
    preserve_binder_names: bool,
    hygienic: bool,
    use_names_for_explicit_only: bool,
    lctx: &LocalContext,
    binder_name: Name,
    is_explicit: bool,
    names: List<Name>,
) -> MetaResult<(Name, List<Name>)> {
    let without_given_name = |m: &mut MetaM<'_>, rest: List<Name>| {
        // A nicer binder name than `[anonymous]`, hygienic.
        let binder_name = if is_anonymous(&binder_name) {
            calls::mk_fresh_user_name(m, NAME_A.get().clone())?
        } else {
            binder_name.clone()
        };
        if preserve_binder_names {
            return Ok((binder_name, rest));
        }
        let n = mk_fresh_binder_name_for_tactic_core(m, lctx, binder_name, hygienic)?;
        Ok((n, rest))
    };
    match names.view() {
        ListView::Nil => without_given_name(m, names.clone()),
        ListView::Cons { head, tail } => {
            if use_names_for_explicit_only && !is_explicit {
                without_given_name(m, names.clone())
            } else if !calls::name_beq(head, NAME_UNDERSCORE.get()) {
                Ok((head.clone(), tail.clone()))
            } else {
                without_given_name(m, tail.clone())
            }
        }
    }
}

/// `introNCore mvarId n givenNames useNamesForExplicitOnly preserveBinderNames`.
pub fn intro_n_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    n: usize,
    given_names: List<Name>,
    use_names_for_explicit_only: bool,
    preserve_binder_names: bool,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    let hygienic = hygienic(m);
    if n == 0 {
        return Ok((Vec::new(), mvar_id.clone()));
    }
    intro_n_imp(
        m,
        mvar_id,
        n,
        &mut |m, lctx, binder_name, is_explicit, names| {
            mk_aux_name(
                m,
                preserve_binder_names,
                hygienic,
                use_names_for_explicit_only,
                lctx,
                binder_name,
                is_explicit,
                names,
            )
        },
        given_names,
    )
}

/// `mvarId.introN n givenNames useNamesForExplicitOnly`.
pub fn intro_n(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    n: usize,
    given_names: List<Name>,
    use_names_for_explicit_only: bool,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    intro_n_core(
        m,
        mvar_id,
        n,
        given_names,
        use_names_for_explicit_only,
        false,
    )
}

/// `mvarId.introNP n`: the binder names preserved.
pub fn intro_np(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    n: usize,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    intro_n_core(m, mvar_id, n, List::nil(), false, true)
}

/// `mvarId.intro name`.
pub fn intro(m: &mut MetaM<'_>, mvar_id: &MVarId, name: Name) -> MetaResult<(FVarId, MVarId)> {
    let (ids, g) = intro_n(m, mvar_id, 1, List::cons(name, List::nil()), false)?;
    Ok((ids.into_iter().next().expect("one binder introduced"), g))
}

/// `intro1Core mvarId preserveBinderNames`.
pub fn intro1_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    preserve_binder_names: bool,
) -> MetaResult<(FVarId, MVarId)> {
    let (ids, g) = intro_n_core(m, mvar_id, 1, List::nil(), false, preserve_binder_names)?;
    Ok((ids.into_iter().next().expect("one binder introduced"), g))
}

/// `mvarId.intro1`.
pub fn intro1(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<(FVarId, MVarId)> {
    intro1_core(m, mvar_id, false)
}

/// `mvarId.intro1P`.
pub fn intro1p(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<(FVarId, MVarId)> {
    intro1_core(m, mvar_id, true)
}

/// `mvarId.intro1_`: `... ⊢ β → α` to `... ⊢ α` without a new hypothesis.
pub fn intro1_underscore(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let target = get_type_prime(m, mvar_id)?;
        let fail = |m: &mut MetaM<'_>| {
            throw_error(
                m,
                m!(
                    "intro1_: expected arrow type\n",
                    MessageData::of_goal(mvar_id.clone())
                ),
            )
        };
        match target.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                if body.loose_bvar_range() > 0 {
                    return fail(m);
                }
                let tag = get_tag(m, mvar_id)?;
                let g = mk_fresh_expr_synthetic_opaque_mvar(m, body.clone(), tag)?;
                let val = Expr::lam(
                    binder_name.clone(),
                    binder_type.clone(),
                    g.clone(),
                    binder_info,
                );
                calls::assign(m, mvar_id, val);
                Ok(mvar_id_of(&g))
            }
            _ => fail(m),
        }
    })
}

/// `getIntrosSize e`: the binders `intros` introduces without unfolding definitions.
pub fn get_intros_size(e: &Expr) -> usize {
    let mut n = 0;
    let mut e = e;
    loop {
        match e.view() {
            ExprView::ForallE { body, .. } | ExprView::LetE { body, .. } => {
                n += 1;
                e = body;
            }
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return n,
        }
    }
}

/// `mvarId.intros`.
pub fn intros(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<(Vec<FVarId>, MVarId)> {
    let ty = get_type(m, mvar_id)?;
    let ty = m.instantiate_mvars(ty);
    let n = get_intros_size(&ty);
    if n == 0 {
        return Ok((Vec::new(), mvar_id.clone()));
    }
    intro_n(m, mvar_id, n, List::nil(), false)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_obj::Nat;
    use lean_types::Prod;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    fn pair(r: (Vec<FVarId>, MVarId)) -> Prod<LArray<FVarId>, MVarId> {
        Prod::new(LArray::from_vec(r.0), r.1)
    }

    #[lean_obj::lean_export("Lean.Meta.introNCore", boxed)]
    pub fn intro_n_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        n: Nat,
        given_names: List<Name>,
        use_names_for_explicit_only: bool,
        preserve_binder_names: bool,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        let n = calls::nat_to_usize(&n);
        Ok(pair(super::intro_n_core(
            m,
            &mvar_id,
            n,
            given_names,
            use_names_for_explicit_only,
            preserve_binder_names,
        )?))
    }

    #[lean_obj::lean_export("Lean.MVarId.introN", boxed)]
    pub fn intro_n(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        n: Nat,
        given_names: List<Name>,
        use_names_for_explicit_only: bool,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        let n = calls::nat_to_usize(&n);
        Ok(pair(super::intro_n_core(
            m,
            &mvar_id,
            n,
            given_names,
            use_names_for_explicit_only,
            false,
        )?))
    }

    #[lean_obj::lean_export("Lean.MVarId.introNP", boxed)]
    pub fn intro_np(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        n: Nat,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        let n = calls::nat_to_usize(&n);
        Ok(pair(super::intro_np(m, &mvar_id, n)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.intro", boxed)]
    pub fn intro(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        name: Name,
    ) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::intro(m, &mvar_id, name)?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.Meta.intro1Core", boxed)]
    pub fn intro1_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        preserve_binder_names: bool,
    ) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::intro1_core(m, &mvar_id, preserve_binder_names)?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.intro1", boxed)]
    pub fn intro1(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::intro1(m, &mvar_id)?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.intro1P", boxed)]
    pub fn intro1p(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::intro1p(m, &mvar_id)?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.MVarId.intro1_", boxed)]
    pub fn intro1_underscore(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::intro1_underscore(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.getIntrosSize", boxed)]
    pub fn get_intros_size(e: &Expr) -> Nat {
        Nat::small(super::get_intros_size(e))
    }

    #[lean_obj::lean_export("Lean.MVarId.intros", boxed)]
    pub fn intros(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        Ok(pair(super::intros(m, &mvar_id)?))
    }

    #[lean_obj::lean_export("Lean.Meta.mkFreshBinderNameForTacticCore", boxed, red_arg(x0 borrowed, x1, x2, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_fresh_binder_name_for_tactic_core(
        m: &mut MetaM<'_>,
        lctx: &LocalContext,
        binder_name: Name,
        hygienic: bool,
    ) -> MetaResult<Name> {
        super::mk_fresh_binder_name_for_tactic_core(m, lctx, binder_name, hygienic)
    }

    #[lean_obj::lean_export("Lean.Meta.mkFreshBinderNameForTactic", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn mk_fresh_binder_name_for_tactic(
        m: &mut MetaM<'_>,
        binder_name: Name,
    ) -> MetaResult<Name> {
        super::mk_fresh_binder_name_for_tactic(m, binder_name)
    }
}
