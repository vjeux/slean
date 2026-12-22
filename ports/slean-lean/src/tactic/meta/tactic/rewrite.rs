//! `Lean.Meta.Tactic.Rewrite` (`Lean/Meta/Tactic/Rewrite.lean`): `MVarId.rewrite`, the core of
//! `rw`, which abstracts the occurrences of an equation's left-hand side and builds the `congrArg`
//! proof of the rewritten expression. The native engine answers it in one question
//! (`slean_meta_arena::rewrite`, spec 027 FR21); the goal's own steps and Meta's errors are here.

use crate::core::rt::message::{indent_d, indent_expr};
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::apply::{append_parent_tag, postprocess_app_mvars};
use crate::tactic::meta::tactic::util::{check_not_assigned, throw_error, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::meta::defs::{Config as RewriteConfig, ConfigApi as RewriteConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::rewrite::{RewriteResult, RewriteResultApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_REWRITE: LeanStatic<Name> = LeanStatic::new();
static NAME_CONGR_ARG: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_MPR: LeanStatic<Name> = LeanStatic::new();
static NAME_DECIDABLE: LeanStatic<Name> = LeanStatic::new();
static OPT_SKIP_ASSIGNED_INSTANCES: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REWRITE.set(names::simple("rewrite"));
    NAME_CONGR_ARG.set(names::simple("congrArg"));
    NAME_EQ_MPR.set(dotted(&["Eq", "mpr"]));
    NAME_DECIDABLE.set(names::simple("Decidable"));
    OPT_SKIP_ASSIGNED_INSTANCES.set(dotted(&["tactic", "skipAssignedInstances"]));
}

/// The `MetaM` context with the rewrite configuration's `transparency` and `offsetCnstrs`
/// (`withConfig (fun oldConfig => { config, oldConfig with })`).
fn rewrite_ctx(m: &MetaM<'_>, config: &RewriteConfig) -> lean_types::lean::meta::basic::Context {
    use lean_types::lean::meta::basic::{ConfigApi, ConfigWithKeyApi, ContextApi};
    let ctx = m.ctx();
    let cfg = ctx
        .keyed_config()
        .config()
        .clone()
        .with_transparency(config.transparency())
        .with_offset_cnstrs(config.offset_cnstrs());
    ctx.clone()
        .with_keyed_config(crate::meta::basic_state::exports::config_to_config_with_key(cfg))
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `mvarId.rewrite e heq symm config`: `e` rewritten by the equation (or `↔`) `heq`, right to
/// left when `symm`; the goal itself is not assigned. The native engine answers it in one question
/// (spec 027 FR21); a question it declines is `rewrite`'s failure, naming why.
pub fn rewrite(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: Expr,
    heq: Expr,
    symm: bool,
    config: &RewriteConfig,
) -> MetaResult<RewriteResult> {
<<<<<<< branch
||||||| base
    // spec 036 FR4: v4.37's `MVarId.rewrite` checks its motive with `checkMotive?` first; it is held
    // there, so Rust callers reach its compiled original.

    #[allow(unreachable_code)]
=======
    // spec 036 FR4: v4.37's `MVarId.rewrite` checks its motive with `checkMotive?` first; it is held
    // there, so Rust callers reach its compiled original.
>>>>>>> main
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REWRITE.get())?;
<<<<<<< branch
        let heq_in = heq.clone();
        let heq_type = m.infer_type(heq.clone())?;
        let heq_type = m.instantiate_mvars(heq_type);
        let (new_mvars, binder_infos, heq_type) =
            calls::forall_meta_telescope_reducing(m, heq_type, None)?;
        let heq = mk_app_n(heq, new_mvars.clone());
        let (heq, heq_type) = match iff_q(&heq_type) {
            Some((lhs, rhs)) => {
                let ty = calls::mk_eq(m, lhs.clone(), rhs.clone())?;
                let c = Expr::r#const(NAME_PROPEXT.get().clone(), List::nil());
                (mk_app_n(c, vec![lhs, rhs, heq]), ty)
            }
            None => (heq, heq_type),
        };
        let Some((alpha, lhs, rhs)) = calls::match_eq(m, heq_type.clone())? else {
            let value_descr = if calls::is_prop(m, heq_type.clone())? {
                "a proof of"
            } else {
                "a value of type"
            };
            let msg = m!(
                "Invalid rewrite argument: Expected an equality or iff proof or definition name, but",
                crate::data::vocab::message_inline::inline_expr(heq.clone(), Nat::small(30)),
                "is ",
                value_descr,
                indent_expr(&heq_type)
            );
            return throw_error(m, msg);
        };
        let (heq, heq_type, lhs, rhs) = if symm {
            let heq = calls::mk_eq_symm(m, heq)?;
            let heq_type = calls::mk_eq(m, rhs.clone(), lhs.clone())?;
            (heq, heq_type, rhs, lhs)
        } else {
            (heq, heq_type, lhs, rhs)
        };
        if matches!(crate::tactic::expr_util::app_fn_args(&lhs).0.view(), ExprView::Mvar { .. }) {
            let msg = m!(
                "Invalid rewrite argument: The pattern to be substituted is a metavariable (`",
                lhs.clone(),
                "`) in this equality",
                indent_expr(&heq_type)
            );
            return throw_error(m, msg);
        }
        let e = m.instantiate_mvars(e);
        let ctx = rewrite_ctx(m, config);
        let e_abst = m.with_ctx(&ctx, |m| {
            crate::meta::kabstract::exports::kabstract(m, e.clone(), lhs.clone(), config.occs().clone())
        })?;
        if e_abst.loose_bvar_range() == 0 {
            // v4.33-v4.35 expose the difference under the ambient configuration (spec 036).
            let p = {
                let ctx = rewrite_ctx(m, config);
                m.with_ctx(&ctx, |m| crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, e.clone(), lhs.clone()))
            }?;
            let (tgt, pat) = (p.fst().clone(), p.snd().clone());
            let msg = m!(
                "Did not find an occurrence of the pattern",
                indent_expr(&pat),
                "\nin the target expression",
                indent_expr(&tgt)
            );
            return throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg));
||||||| base
        let heq_in = heq.clone();
        let skip =
            calls::options_get_bool(&calls::options(m), OPT_SKIP_ASSIGNED_INSTANCES.get(), true);
        // spec 027 FR21: the native engine rewrites in one question when it can.
        if let Some(r) = crate::meta::whnf_shadow::rewrite(m, &heq, &e, symm, config)?
            && let Some(res) = finish_native(m, mvar_id, config, heq_in.clone(), r)?
        {
            return Ok(res);
        }
        let heq_type = m.infer_type(heq.clone())?;
        let heq_type = m.instantiate_mvars(heq_type);
        let (new_mvars, binder_infos, heq_type) =
            calls::forall_meta_telescope_reducing(m, heq_type, None)?;
        let heq = mk_app_n(heq, new_mvars.clone());
        let (heq, heq_type) = match iff_q(&heq_type) {
            Some((lhs, rhs)) => {
                let ty = calls::mk_eq(m, lhs.clone(), rhs.clone())?;
                let c = Expr::r#const(NAME_PROPEXT.get().clone(), List::nil());
                (mk_app_n(c, vec![lhs, rhs, heq]), ty)
            }
            None => (heq, heq_type),
        };
        let Some((alpha, lhs, rhs)) = calls::match_eq(m, heq_type.clone())? else {
            return throw_not_eq(m, &heq, &heq_type);
        };
        let (heq, heq_type, lhs, rhs) = if symm {
            let heq = calls::mk_eq_symm(m, heq)?;
            let heq_type = calls::mk_eq(m, rhs.clone(), lhs.clone())?;
            (heq, heq_type, rhs, lhs)
        } else {
            (heq, heq_type, lhs, rhs)
        };
        if matches!(
            crate::tactic::expr_util::app_fn_args(&lhs).0.view(),
            ExprView::Mvar { .. }
        ) {
            return throw_pattern_mvar(m, &lhs, &heq_type);
        }
        let e = m.instantiate_mvars(e);
        let ctx = rewrite_ctx(m, config);
        let e_abst = m.with_ctx(&ctx, |m| {
            crate::meta::kabstract::exports::kabstract(
                m,
                e.clone(),
                lhs.clone(),
                config.occs().clone(),
            )
        })?;
        if e_abst.loose_bvar_range() == 0 {
            return throw_no_instance(m, mvar_id, config, &e, &lhs);
=======
        match crate::meta::arena::rewrite(m, &heq, &e, symm, config)? {
            Ok(r) => finish_native(m, mvar_id, config, heq, r),
            Err(why) => throw_declined(m, mvar_id, why),
>>>>>>> main
        }
<<<<<<< branch
        // The rewrite proof.
        let e_new = calls::instantiate1(&e_abst, &rhs);
        let e_new = m.instantiate_mvars(e_new);
        let e_new = if crate::meta::binder_name_hint::exports::has_binder_name_hint(&rhs) {
            crate::meta::binder_name_hint::exports::resolve_binder_name_hint(m.inner_mut(), e_new)?
        } else {
            e_new
        };
        let e_type = m.infer_type(e.clone())?;
        let motive = Expr::lam(
            NAME_A.get().clone(),
            alpha.clone(),
            e_abst.clone(),
            BinderInfo::Default,
        );
        lean_obj::except::try_catch(
            m,
            |m| {
                // `check` handles binders whose type or value contains `_a`, and gives the error
                // message when the motive is not type correct.
                if check_motive_q(m, &alpha, &e_abst)? {
                    return Ok(());
                }
                crate::meta::check::exports::check(m, motive.clone(), TransparencyMode::All).map(drop)
            },
            |m, ex| {
                let msg = m!(
                    "motive is not type correct:",
                    indent_d(crate::core::rt::message::of_expr(&motive)),
                    "\nError: ",
                    calls::exception_to_message_data(&ex),
                    "\n\nExplanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that '",
                    calls::of_const_name(NAME_CONGR_ARG.get()),
                    "' implies that 'm a = m b', which can be used with lemmas such as '",
                    calls::of_const_name(NAME_EQ_MPR.get()),
                    "' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.\n\nPossible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and '",
                    calls::of_const_name(NAME_DECIDABLE.get()),
                    "' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well)."
                );
                throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
            },
        )?;
        let non_dep = m.with_local_decl(
            NAME_A.get().clone(),
            BinderInfo::Default,
            alpha.clone(),
            |m, a| {
                let ty = m.infer_type(calls::instantiate1(&e_abst, &a))?;
                m.is_def_eq(ty, e_type.clone())
            },
        )?;
        if !non_dep {
            let note = crate::data::vocab::message::message_note(m!(
                "The rewrite tactic cannot substitute terms on which the type of the target expression depends. The type of the expression",
                indent_expr(&e),
                "\ndepends on the value",
                indent_expr(&lhs)
            ));
            let msg = calls::message_append(
                m!("Motive is dependent:", indent_d(crate::core::rt::message::of_expr(&motive))),
                note,
            );
            return throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg));
        }
        let u1 = calls::get_level(m, alpha.clone())?;
        let u2 = calls::get_level(m, e_type.clone())?;
        let c = Expr::r#const(
            NAME_CONGR_ARG.get().clone(),
            List::cons(u1, List::cons(u2, List::nil())),
        );
        let eq_prf = mk_app_n(c, vec![alpha, e_type, lhs, rhs, motive, heq]);
        let opts = calls::options(m);
        let skip = calls::options_get_bool(&opts, OPT_SKIP_ASSIGNED_INSTANCES.get(), true);
        postprocess_app_mvars(
            m,
            NAME_REWRITE.get(),
            mvar_id,
            &new_mvars,
            &binder_infos,
            !skip,
            false,
        )?;
        let mut new_mvar_ids = Vec::new();
        for x in &new_mvars {
            let g = mvar_id_of(x);
            if m.get_expr_mvar_assignment(&g).is_none() {
                new_mvar_ids.push(g);
            }
        }
        append_parent_tag(m, mvar_id, &new_mvars, &binder_infos)?;
        let other = calls::get_mvars_no_delayed(m, heq_in)?;
        let other: Vec<MVarId> = other.into_iter().filter(|g| !new_mvar_ids.contains(g)).collect();
        new_mvar_ids.extend(other);
        Ok(RewriteResult::mk(e_new, eq_prf, List::from_vec(new_mvar_ids)))
||||||| base
        // The rewrite proof.
        let e_new = calls::instantiate1(&e_abst, &rhs);
        let e_new = m.instantiate_mvars(e_new);
        let e_new = if crate::meta::binder_name_hint::exports::has_binder_name_hint(&rhs) {
            crate::meta::binder_name_hint::exports::resolve_binder_name_hint(m.inner_mut(), e_new)?
        } else {
            e_new
        };
        let e_type = m.infer_type(e.clone())?;
        let motive = Expr::lam(
            NAME_A.get().clone(),
            alpha.clone(),
            e_abst.clone(),
            BinderInfo::Default,
        );
        if let Some(msg) = motive_check_error(m, &motive)? {
            return throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg));
        }
        let non_dep = m.with_local_decl(
            NAME_A.get().clone(),
            BinderInfo::Default,
            alpha.clone(),
            |m, a| {
                let ty = m.infer_type(calls::instantiate1(&e_abst, &a))?;
                m.is_def_eq(ty, e_type.clone())
            },
        )?;
        if !non_dep {
            return throw_motive_dependent(m, mvar_id, &motive, &e, &lhs);
        }
        let u1 = calls::get_level(m, alpha.clone())?;
        let u2 = calls::get_level(m, e_type.clone())?;
        let c = Expr::r#const(
            NAME_CONGR_ARG.get().clone(),
            List::cons(u1, List::cons(u2, List::nil())),
        );
        let eq_prf = mk_app_n(c, vec![alpha, e_type, lhs, rhs, motive, heq]);
        postprocess_app_mvars(
            m,
            NAME_REWRITE.get(),
            mvar_id,
            &new_mvars,
            &binder_infos,
            !skip,
            false,
        )?;
        rewrite_result(m, mvar_id, &new_mvars, &binder_infos, heq_in, e_new, eq_prf)
=======
>>>>>>> main
    })
}

<<<<<<< branch
/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.rewrite", boxed)]
    pub fn rewrite(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        heq: Expr,
        symm: bool,
        config: RewriteConfig,
    ) -> MetaResult<RewriteResult> {
        crate::tactic::init_ports();
        super::rewrite(m, &mvar_id, e, heq, symm, &config)
    }
}

// ------------------------------------------------------------------ `checkMotive?`

type MotiveCache = slean_leanobj::fx::FxHashMap<crate::meta::transform::ExprStructEq, Expr>;

/// `checkMotive? α eAbst` (private): whether `fun _a : α => eAbst` is type correct, assuming the
/// subterms of `eAbst` without loose bound variables are (as when `eAbst` is `kabstract`'s
/// result): only the subterms containing `_a` are checked, where `check` traverses the whole term.
/// `false` when the check fails or is inconclusive (a binder whose type or value contains `_a`),
/// the metavariable context then restored.
fn check_motive_q(m: &mut MetaM<'_>, alpha: &Expr, e_abst: &Expr) -> MetaResult<bool> {
    let saved = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| {
            m.with_transparency(TransparencyMode::All, |m| {
                m.with_local_decl(
                    NAME_A.get().clone(),
                    BinderInfo::Default,
                    alpha.clone(),
                    |m, a| {
                        // `a` is not instantiated eagerly: `hasLooseBVars` then tells the parts
                        // that do not depend on the binder.
                        let mut cache = MotiveCache::default();
                        check_motive_visit(m, &a, e_abst, &mut cache).map(drop)
                    },
                )
            })?;
            Ok(true)
        },
        |m, _| {
            m.restore(&saved)?;
            Ok(false)
        },
    )
}

/// `checkMotive?.visit a e`: `e` checked, `e.instantiate1 a` returned (the binders are
/// instantiated with free variables along the way, so `_a` is `e`'s only loose bound variable).
fn check_motive_visit(
    m: &mut MetaM<'_>,
    a: &Expr,
    e: &Expr,
    cache: &mut MotiveCache,
) -> MetaResult<Expr> {
    if e.loose_bvar_range() == 0 {
        return Ok(e.clone());
    }
    let key = crate::meta::transform::ExprStructEq(e.clone());
    if let Some(r) = cache.get(&key) {
        return Ok(r.clone());
    }
    let r = match e.view() {
        ExprView::Bvar { .. } => a.clone(),
        ExprView::App { .. } => {
            let (f, args) = crate::tactic::expr_util::app_fn_args(e);
            let f2 = check_motive_visit(m, a, &f, cache)?;
            let mut args2: Vec<Expr> = Vec::with_capacity(args.len());
            // The arguments only need checking after the first change; `f_type` is then the
            // type of `f2 args2[..j]`, with loose bound variables for `args2[j..]`.
            let mut f_type: Option<Expr> = if f.loose_bvar_range() > 0 {
                Some(m.infer_type(f2.clone())?)
            } else {
                None
            };
            let mut j = 0;
            for arg in &args {
                let arg2 = check_motive_visit(m, a, arg, cache)?;
                let i = args2.len();
                if f_type.is_none() && arg.loose_bvar_range() > 0 {
                    f_type = Some(m.infer_type(mk_app_n(f2.clone(), args2.clone()))?);
                    j = i;
                }
                if let Some(mut ft) = f_type.take() {
                    let sub = lean_obj::LArray::from_vec(args2.clone());
                    if !matches!(ft.view(), ExprView::ForallE { .. }) {
                        ft = m.whnf(crate::meta::basic::instantiate_rev_range(&ft, j, i, &sub))?;
                        j = i;
                    }
                    let (d, b) = match ft.view() {
                        ExprView::ForallE {
                            binder_type, body, ..
                        } => (binder_type.clone(), body.clone()),
                        _ => return throw_error(m, m!("function expected")),
                    };
                    let d = crate::meta::basic::instantiate_rev_range(&d, j, i, &sub);
                    let arg_ty = m.infer_type(arg2.clone())?;
                    if !m.is_def_eq(d, arg_ty)? {
                        return throw_error(m, m!("application type mismatch"));
                    }
                    f_type = Some(b);
                }
                args2.push(arg2);
            }
            mk_app_n(f2, args2)
        }
        ExprView::Mdata { data_0, expr } => {
            let (d, b) = (data_0.clone(), expr.clone());
            Expr::mdata(d, check_motive_visit(m, a, &b, cache)?)
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (s, i, b) = (type_name.clone(), idx.clone(), r#struct.clone());
            let b2 = check_motive_visit(m, a, &b, cache)?;
            crate::meta::check::check_proj(m, &s, &i, &b2)?;
            Expr::proj(s, i, b2)
        }
        ExprView::Lam { .. } | ExprView::ForallE { .. } | ExprView::LetE { .. } => {
            check_motive_binders(m, a, &mut Vec::new(), false, e, cache)?;
            calls::instantiate1(e, a)
        }
        _ => return throw_error(m, m!("unexpected loose bound variable")),
    };
    cache.insert(key, r.clone());
    Ok(r)
}

/// `checkMotive?.visitBinders a xs isType e`: the maximal sequence of binders `e` checked, its
/// loose bound variables `xs` and `_a`; binder types and values instantiated one at a time, the
/// body once.
fn check_motive_binders(
    m: &mut MetaM<'_>,
    a: &Expr,
    xs: &mut Vec<Expr>,
    is_type: bool,
    e: &Expr,
    cache: &mut MotiveCache,
) -> MetaResult<()> {
    let inst = |t: &Expr, xs: &[Expr]| {
        slean_leanobj::instantiate::instantiate_rev(t, &lean_obj::LArray::from_vec(xs.to_vec()))
    };
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = inst(binder_type, xs);
            if d.loose_bvar_range() > 0 {
                return throw_error(m, m!("unsupported binder"));
            }
            let is_type = is_type || matches!(e.view(), ExprView::ForallE { .. });
            let (n, bi, b) = (binder_name.clone(), binder_info.clone(), body.clone());
            m.with_local_decl(n, bi, d, |m, x| {
                xs.push(x);
                let r = check_motive_binders(m, a, xs, is_type, &b, cache);
                xs.pop();
                r
            })
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let t = inst(r#type, xs);
            let v = inst(value, xs);
            if t.loose_bvar_range() > 0 || v.loose_bvar_range() > 0 {
                return throw_error(m, m!("unsupported binder"));
            }
            let (n, b, nondep) = (decl_name.clone(), body.clone(), nondep.clone());
            m.with_let_decl(n, t, v, nondep, 0, |m, x| {
                xs.push(x);
                let r = check_motive_binders(m, a, xs, is_type, &b, cache);
                xs.pop();
                r
            })
        }
        _ => {
            let b = check_motive_visit(m, a, &inst(e, xs), cache)?;
            if is_type {
                let t = m.infer_type(b)?;
                let t = m.whnf(t)?;
                if !matches!(t.view(), ExprView::Sort { .. }) {
                    return throw_error(m, m!("type expected"));
                }
            }
            Ok(())
        }
    }
}

fn throw_declined<T>(m: &mut MetaM<'_>, mvar_id: &MVarId, why: String) -> MetaResult<T> {
    let msg = m!("the native rewrite declined: ", why);
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

/// `MVarId.rewrite`'s end after a native rewrite ([`crate::meta::whnf_shadow::Rewritten`]) by
||||||| base
/// `MVarId.rewrite`'s end after a native rewrite ([`crate::meta::whnf_shadow::Rewritten`]) by
=======
/// A rewrite the native engine declines (none is known: spec 027 FR21, DIFFERENCES.md):
/// `rewrite`'s failure, naming why.
fn throw_declined<T>(m: &mut MetaM<'_>, mvar_id: &MVarId, why: String) -> MetaResult<T> {
    let msg = m!("the native rewrite declined: ", why);
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

/// `MVarId.rewrite`'s end after a native rewrite ([`crate::meta::arena::Rewritten`]) by
>>>>>>> main
/// the rule `heq` in the goal `mvar_id`'s context: Meta's error for a rewrite it fails, else the
/// binder name hints resolved, the instance arguments resolved (`postprocessAppMVars`) and the
/// new goals.
pub(crate) fn finish_native(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    config: &RewriteConfig,
    heq: Expr,
<<<<<<< branch
    r: crate::meta::whnf_shadow::Rewritten,
) -> MetaResult<RewriteResult> {
    use crate::meta::whnf_shadow::RewriteOutcome as O;
||||||| base
    r: crate::meta::whnf_shadow::Rewritten,
) -> MetaResult<Option<RewriteResult>> {
    use crate::meta::whnf_shadow::RewriteOutcome as O;
=======
    r: crate::meta::arena::Rewritten,
) -> MetaResult<RewriteResult> {
    use crate::meta::arena::RewriteOutcome as O;
>>>>>>> main
    let (e_new, eq_prf, hint) = match r.result {
        O::Done(e_new, eq_prf, hint) => (e_new, eq_prf, hint),
        O::NoInstance(lhs, e) => return throw_no_instance(m, mvar_id, config, &e, &lhs),
        O::NotEq(heq, ty) => return throw_not_eq(m, &heq, &ty),
        O::PatternMVar(lhs, ty) => return throw_pattern_mvar(m, &lhs, &ty),
        O::MotiveNotTypeCorrect(motive) => {
            return match motive_check_error(m, &motive)? {
                Some(msg) => throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg)),
                None => throw_declined(
                    m,
                    mvar_id,
                    "Meta's `check` accepts the motive the engine found not type correct".into(),
                ),
            };
        }
        O::MotiveDependent(motive, e, lhs) => {
            return throw_motive_dependent(m, mvar_id, &motive, &e, &lhs);
        }
    };
    let e_new = if hint {
        crate::meta::binder_name_hint::exports::resolve_binder_name_hint(m.inner_mut(), e_new)?
    } else {
        e_new
    };
    let skip = calls::options_get_bool(&calls::options(m), OPT_SKIP_ASSIGNED_INSTANCES.get(), true);
    postprocess_app_mvars(
        m,
        NAME_REWRITE.get(),
        mvar_id,
        &r.mvars,
        &r.binder_infos,
        !skip,
        false,
    )?;
    rewrite_result(m, mvar_id, &r.mvars, &r.binder_infos, heq, e_new, eq_prf)
}

/// `MVarId.rewrite`'s error for a rule `heq` whose type `heq_type` is not an equality.
fn throw_not_eq<T>(m: &mut MetaM<'_>, heq: &Expr, heq_type: &Expr) -> MetaResult<T> {
    let value_descr = if calls::is_prop(m, heq_type.clone())? {
        "a proof of"
    } else {
        "a value of type"
    };
    let msg = m!(
        "Invalid rewrite argument: Expected an equality or iff proof or definition name, but",
        crate::data::vocab::message_inline::inline_expr(heq.clone()),
        "is ",
        value_descr,
        indent_expr(heq_type)
    );
    throw_error(m, msg)
}

/// `MVarId.rewrite`'s error for a pattern `lhs` headed by a metavariable, in the equality
/// `heq_type`.
fn throw_pattern_mvar<T>(m: &mut MetaM<'_>, lhs: &Expr, heq_type: &Expr) -> MetaResult<T> {
    let msg = m!(
        "Invalid rewrite argument: The pattern to be substituted is a metavariable (`",
        lhs.clone(),
        "`) in this equality",
        indent_expr(heq_type)
    );
    throw_error(m, msg)
}

/// `MVarId.rewrite`'s `try check motive catch ex => ..`: the message of its error when Meta's
/// `check` rejects `motive`.
fn motive_check_error(
    m: &mut MetaM<'_>,
    motive: &Expr,
) -> MetaResult<Option<lean_types::lean::message::MessageData>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            crate::meta::check::exports::check(m, motive.clone(), TransparencyMode::All)
                .map(|_| None)
        },
        |_, ex| {
            Ok(Some(m!(
                "motive is not type correct:",
                indent_d(crate::core::rt::message::of_expr(motive)),
                "\nError: ",
                calls::exception_to_message_data(&ex),
                "\n\nExplanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that '",
                calls::of_const_name(NAME_CONGR_ARG.get()),
                "' implies that 'm a = m b', which can be used with lemmas such as '",
                calls::of_const_name(NAME_EQ_MPR.get()),
                "' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.\n\nPossible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and '",
                calls::of_const_name(NAME_DECIDABLE.get()),
                "' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well)."
            )))
        },
    )
}

/// `MVarId.rewrite`'s error for a dependent `motive`: the type of the target `e` depends on the
/// pattern `lhs`.
fn throw_motive_dependent<T>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    motive: &Expr,
    e: &Expr,
    lhs: &Expr,
) -> MetaResult<T> {
    let note = crate::data::vocab::message::message_note(m!(
        "The rewrite tactic cannot substitute terms on which the type of the target expression depends. The type of the expression",
        indent_expr(e),
        "\ndepends on the value",
        indent_expr(lhs)
    ));
    let msg = calls::message_append(
        m!(
            "Motive is dependent:",
            indent_d(crate::core::rt::message::of_expr(motive))
        ),
        note,
    );
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

fn throw_no_instance<T>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    config: &RewriteConfig,
    e: &Expr,
    lhs: &Expr,
) -> MetaResult<T> {
    // v4.33-v4.35 expose the difference under the ambient configuration (spec 036).
    let p = {
        let ctx = rewrite_ctx(m, config);
        m.with_ctx(&ctx, |m| {
            crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, e.clone(), lhs.clone())
        })
    }?;
    let (tgt, pat) = (p.fst().clone(), p.snd().clone());
    let msg = m!(
        "Did not find an occurrence of the pattern",
        indent_expr(&pat),
        "\nin the target expression",
        indent_expr(&tgt)
    );
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

/// `MVarId.rewrite`'s result: the rule's metavariables left unassigned (tagged after the goal),
/// then the other metavariables of the rule's proof `heq`.
fn rewrite_result(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    new_mvars: &[Expr],
    binder_infos: &[BinderInfo],
    heq: Expr,
    e_new: Expr,
    eq_prf: Expr,
) -> MetaResult<RewriteResult> {
    let mut new_mvar_ids = Vec::new();
    for x in new_mvars {
        let g = mvar_id_of(x);
        if m.get_expr_mvar_assignment(&g).is_none() {
            new_mvar_ids.push(g);
        }
    }
    append_parent_tag(m, mvar_id, new_mvars, binder_infos)?;
    let other = calls::get_mvars_no_delayed(m, heq)?;
    let other: Vec<MVarId> = other
        .into_iter()
        .filter(|g| !new_mvar_ids.contains(g))
        .collect();
    new_mvar_ids.extend(other);
    Ok(RewriteResult::mk(
        e_new,
        eq_prf,
        List::from_vec(new_mvar_ids),
    ))
}
