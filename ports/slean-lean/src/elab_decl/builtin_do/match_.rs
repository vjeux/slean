//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinDo/Match.lean` (Copyright (c) 2025 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): `match` elements. `expandToTermMatch`,
//! `expandNonAtomicDiscrs?` and `elabDoMatch` build syntax by quotation; `mkDepMatchMotive`
//! goes through the monad-generic `transform` with its default closures; it stays compiled.

use crate::elab_decl::dm::{self, DoElabM, R, name_of, text};
use crate::elab_decl::do_::basic::{
    arg, elab_do_seq, get_id, is_def_eq_guarded, mk_fresh_expr_mvar, mk_monad_app, throw_error,
    throw_unsupported_syntax, with_duplicable_cont_r, with_refined_result_type_r,
};
use crate::elab_decl::do_::infer_control_info::{control_info_alternative, infer_control_info_seq};
use crate::elab_decl::do_::pattern_var::{get_patterns_vars_ex, is_kind};
use crate::elab_decl::quote::Q;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{ContextApi, DoElemCont, DoElemContApi, MonadInfoApi};
use lean_types::lean::elab::r#match::{Discr, DiscrApi};
use lean_types::lean::elab::match_alt_view::{MatchAltView, MatchAltViewApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::basic::{AltLHS, AltLHSApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod};

static K_MATCH_DISCR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchDiscr"]));
static K_MATCH_ALT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlt"]));
static K_NAMED_PATTERN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "namedPattern"]));
static K_HOLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "hole"]));
static ELAB_DO_MATCH: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "do", "match"]));

fn raw<T: Value>(s: &T) -> Syntax {
    Syntax::cast_ref(s.as_obj()).clone()
}

fn matches_null(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

fn larray<T: Value>(v: Vec<T>) -> LArray<T> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

/// `toMessageData` of an array (`MessageData.ofList` of the elements' messages).
fn of_array<T: Value>(xs: &LArray<T>, f: impl Fn(&T) -> MessageData) -> MessageData {
    crate::data::vocab::message::message_of_list(List::from_vec(xs.iter().map(f).collect()))
}

/// `trace[Elab.do.match] msg` in `TermElabM`, the message built only when the class is enabled.
fn term_trace(m: &mut TermM<'_>, msg: impl FnOnce(&mut TermM<'_>) -> R<MessageData>) -> R<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_DO_MATCH.get()) {
        let d = msg(m)?;
        crate::core::rt::trace::add_trace(m, ELAB_DO_MATCH.get(), d)?;
    }
    Ok(())
}

/// `(matchDiscr| $[$h? :]? $term)`: `h?` and `term`.
fn match_discr(discr: &Syntax) -> Option<(Option<Syntax>, Syntax)> {
    if !is_kind(discr, &K_MATCH_DISCR) {
        return None;
    }
    let opt = arg(discr, 0);
    let h_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        None
    } else if matches_null(&opt, 2) {
        Some(arg(&opt, 0))
    } else {
        return None;
    };
    Some((h_q, arg(discr, 1)))
}

/// `elabDoSeqWithRefinedType type doSeq dec` (private): `doSeq` with the block's result type
/// refined to the `γ` of `type = m γ`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabDoSeqWithRefinedType",
    boxed
)]
pub fn elab_do_seq_with_refined_type(
    m: &mut DoElabM<'_>,
    ty: Expr,
    do_seq: TSyntax,
    dec: DoElemCont,
) -> R<Expr> {
    let new_do_block_result_type = dm::with_new_mctx_depth(m, false, |m| {
        let u = dm::ctx(m).monad_info().u().clone();
        let sort = crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u));
        let gamma = mk_fresh_expr_mvar(m, LOption::some(sort), 0, Name::anonymous())?;
        let m_gamma = mk_monad_app(m, gamma.clone())?;
        if !is_def_eq_guarded(m, ty.clone(), m_gamma)? {
            let m_gamma = mk_monad_app(m, gamma.clone())?;
            return throw_error(
                m,
                dm::msg(vec![
                    text(
                        "Could not determine dependently-refined result type of `do` block.\n\n        Expected type ",
                    ),
                    dm::of_expr(&ty),
                    text(" was not def eq to "),
                    dm::of_expr(&m_gamma),
                ]),
            );
        }
        crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), gamma)
    })?;
    {
        let t = new_do_block_result_type.clone();
        dm::trace(m, ELAB_DO_MATCH.get(), || {
            dm::msg(vec![text("newDoBlockResultType: "), dm::of_expr(&t)])
        })?;
    }
    // The `doBlockResultType` *is* the continuation's return type, since it is duplicable.
    let dec = dec.with_result_type(new_do_block_result_type.clone());
    with_refined_result_type_r(m, new_do_block_result_type, |m| {
        elab_do_seq(m, do_seq, dec, true)
    })
}

/// `tryPostponeIfDiscrTypeIsMVar discrs` (private).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.tryPostponeIfDiscrTypeIsMVar",
    boxed
)]
pub fn try_postpone_if_discr_type_is_m_var(m: &mut TermM<'_>, discrs: &Obj) -> R<()> {
    for discr in LArray::<Syntax>::cast_ref(discrs).iter() {
        let Some((_, term)) = match_discr(discr) else {
            return throw_unsupported_syntax();
        };
        let d = crate::elab::term::term_elab_m::elab_term(m, term, LOption::none(), true, true)?;
        let d_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), d.clone())?;
        let dt = d_type.clone();
        term_trace(m, |m| {
            let i = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                m, dt,
            )?);
            Ok(dm::msg(vec![
                text("discr "),
                dm::of_expr(&d),
                text(" : "),
                dm::of_expr(&i),
            ]))
        })?;
        crate::elab::term::term_elab_m::try_postpone_if_mvar(m, d_type)?;
    }
    Ok(())
}

/// `withFreshMacroScope (MonadQuotation.addMacroScope n)` in `TermElabM`.
fn term_fresh_binder_name(m: &mut TermM<'_>) -> Name {
    use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
    let core = m.inner_mut().inner_mut();
    // `withFreshMacroScope`: the next macro scope, which `addMacroScope` then reads as current.
    let fresh = core.with_state(|s| s.next_macro_scope().clone());
    core.state().update(|s| {
        let n = s.next_macro_scope().add(&Nat::small(1));
        s.with_next_macro_scope(n)
    });
    // `MonadQuotation.addMacroScope`: in the quotation context.
    let quot_context = core.ctx().to_cold().quot_context().clone();
    slean_init::core_data::init::prelude::add_macro_scope(quot_context, name_of(&["x"]), fresh)
}

/// `mkUserNameFor e` (private): a fresh user name, after `e`'s when it is a variable.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.mkUserNameFor",
    boxed
)]
pub fn mk_user_name_for(m: &mut TermM<'_>, e: Expr) -> R<Name> {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            let n = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                m.inner_mut(),
                fvar_id.clone(),
            )?;
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), n)
        }
        _ => Ok(term_fresh_binder_name(m)),
    }
}

/// `elabDiscrs discrStxs` (private): the elaborated discriminants and their equation names.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabDiscrs", boxed)]
pub fn elab_discrs(m: &mut TermM<'_>, discr_stxs: &Obj) -> R<LArray<Discr>> {
    let mut discrs = Vec::new();
    for discr_stx in LArray::<Syntax>::cast_ref(discr_stxs).iter() {
        let Some((h_q, term)) = match_discr(discr_stx) else {
            return throw_unsupported_syntax();
        };
        let discr =
            crate::elab::term::term_elab_m::elab_term(m, term, LOption::none(), true, true)?;
        let discr = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m, discr,
        )?);
        let h_q = match h_q {
            Some(stx) if is_kind(&stx, &K_HOLE) => {
                let n = crate::env::core_m_ops::mk_fresh_user_name(
                    m.inner_mut().inner_mut(),
                    name_of(&["h"]),
                )?;
                Some(raw(
                    &slean_init::core_data::init::meta::defs::mk_ident_from(&stx, n, false),
                ))
            }
            other => other,
        };
        discrs.push(Discr::mk(discr, LOption::from_option(h_q)));
    }
    Ok(larray(discrs))
}

/// `elabPatterns patternStxs numDiscrs matchType` (private): the alternative's patterns against
/// the motive's binder types.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabPatterns",
    boxed
)]
pub fn elab_patterns(
    m: &mut TermM<'_>,
    pattern_stxs: LArray<Syntax>,
    num_discrs: &Nat,
    match_type: Expr,
) -> R<LArray<Expr>> {
    let num_discrs = num_discrs.clone();
    use lean_types::lean::elab::term::term_elab_m::ContextApi;
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_implicit_lambda(false);
    let mut t = m.rebind(&ctx);
    let m = &mut t;
    let mut patterns = Vec::new();
    let mut match_type = match_type;
    let pattern_stxs = crate::elab::match_elab::check_num_patterns(m, num_discrs, pattern_stxs)?;
    for pattern_stx in pattern_stxs.iter() {
        match_type = crate::meta::whnf::exports::whnf_imp(m.inner_mut(), match_type)?;
        let (discr_type, body) = match match_type.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => {
                return crate::elab_decl::do_::basic::term_throw_error(
                    m,
                    dm::msg(vec![
                        text("unexpected match type "),
                        dm::of_expr(&match_type),
                    ]),
                );
            }
        };
        let (ps, dt) = (pattern_stx.clone(), discr_type.clone());
        let elab = dm::term_closure(0, move |m, _| {
            let (ps, dt) = (ps.clone(), dt.clone());
            let inner = dm::term_closure(0, move |m, _| {
                Ok(crate::elab::term::term_elab_m::elab_term_ensuring_type(
                    m,
                    ps.clone(),
                    LOption::some(dt.clone()),
                    true,
                    true,
                    LOption::none(),
                )?
                .into_obj())
            });
            crate::elab::match_elab::with_pattern_elab_config(m, inner.into_obj())
        });
        let pattern = Expr::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
            m,
            elab.into_obj(),
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
        )?);
        patterns.push(pattern.clone());
        match_type = slean_leanobj::instantiate::instantiate1(&body, &pattern);
    }
    Ok(larray(patterns))
}

/// `withElaboratedLHS patternVarDecls patternStxs lhsStx numDiscrs matchType k`: `k` on the
/// alternative's elaborated left-hand side.
#[lean_obj::lean_export("Lean.Elab.Do.withElaboratedLHS", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn with_elaborated_lhs(
    m: &mut TermM<'_>,
    pattern_var_decls: LArray<lean_types::lean::elab::r#match::PatternVarDecl>,
    pattern_stxs: LArray<Syntax>,
    lhs_stx: Syntax,
    num_discrs: Nat,
    match_type: Expr,
    k: Obj,
) -> R<Obj> {
    let (ps, ls, mt) = (pattern_stxs, lhs_stx.clone(), match_type.clone());
    let elab = dm::term_closure(0, move |m, _| {
        let (ps, nd, mt) = (ps.clone(), num_discrs.clone(), mt.clone());
        Ok(dm::term_with_ref(m, &ls, |m| elab_patterns(m, ps, &nd, mt))?.into_obj())
    });
    let patterns = LArray::<Expr>::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        elab.into_obj(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
    )?);
    {
        let p = patterns.clone();
        term_trace(m, |_| {
            Ok(dm::msg(vec![text("patterns: "), of_array(&p, dm::of_expr)]))
        })?;
    }
    let cont =
        Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(3, move |m, args| {
            let local_decls =
                LArray::<lean_types::lean::local_context::LocalDecl>::from_obj(args[0].clone());
            let patterns = LArray::<lean_types::lean::meta::r#match::basic::Pattern>::from_obj(
                args[1].clone(),
            );
            let alt_lhs = AltLHS::mk(
                lhs_stx.clone(),
                List::from_vec(local_decls.iter().cloned().collect()),
                List::from_vec(patterns.iter().cloned().collect()),
            );
            Closure::cast_ref(&k).call(m, vec![alt_lhs.into_obj()])
        });
    crate::elab::match_elab::with_dep_elim_patterns(
        m,
        pattern_var_decls,
        patterns,
        match_type,
        cont.into_obj(),
    )
}

/// `elabMatchAlt discrs matchType alt dec` (private): an alternative's left-hand side, and its
/// right-hand side abstracted over the pattern variables and equations.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabMatchAlt",
    boxed
)]
pub fn elab_match_alt(
    m: &mut DoElabM<'_>,
    discrs: LArray<Discr>,
    match_type: Expr,
    alt: MatchAltView,
    dec: DoElemCont,
) -> R<Prod<AltLHS, Expr>> {
    let alt_ref = alt.r#ref().clone();
    dm::with_ref(m, &alt_ref, |m| {
        // `DoMatchAltView := Term.MatchAltView ``doSeq`
        let k = List::from_vec(vec![name_of(&["Lean", "Parser", "Term", "doSeq"])]);
        let r = crate::elab_decl::pattern_var::collect_pattern_vars(dm::term(m), &k, alt)?;
        let (pattern_vars, alt) = r.view();
        let (pattern_vars, alt) = (pattern_vars.clone(), alt.clone());
        {
            let pv = pattern_vars.clone();
            dm::trace(m, ELAB_DO_MATCH.get(), || {
                dm::msg(vec![text("patternVars: "), of_array(&pv, dm::of_syntax)])
            })?;
        }
        // `controlAtTermElabM fun runInBase => …`
        let ctx = dm::ctx(m).clone();
        let k1 = dm::term_closure(1, move |m, args| {
            let pattern_var_decls =
                LArray::<lean_types::lean::elab::r#match::PatternVarDecl>::from_obj(
                    args[0].clone(),
                );
            let (alt2, discrs2, ctx2, dec2) =
                (alt.clone(), discrs.clone(), ctx.clone(), dec.clone());
            let num_discrs = Nat::small(discrs.len());
            let k2 = dm::term_closure(1, move |m, args| {
                let alt_lhs = AltLHS::from_obj(args[0].clone());
                let (alt3, ctx3, dec3, lhs3) =
                    (alt2.clone(), ctx2.clone(), dec2.clone(), alt_lhs.clone());
                let k3 = dm::term_closure(1, move |m, args| {
                    let eqs = LArray::<Expr>::from_obj(args[0].clone());
                    let (alt4, dec4, lhs4) = (alt3.clone(), dec3.clone(), lhs3.clone());
                    let body = dm::term_fn(ctx3.clone(), 0, move |m, _| {
                        {
                            let lhs = alt4.lhs().clone();
                            dm::trace(m, ELAB_DO_MATCH.get(), || {
                                dm::msg(vec![text("elabMatchAlt: "), dm::of_syntax(&lhs)])
                            })?;
                        }
                        let rhs = elab_do_seq(m, alt4.rhs().clone(), dec4.clone(), true)?;
                        let mut xs: Vec<Expr> = lhs4
                            .fvar_decls()
                            .iter()
                            .map(crate::elab_decl::do_::basic::decl_to_expr)
                            .collect();
                        xs.extend(eqs.iter().cloned());
                        let rhs = if xs.is_empty() {
                            crate::data::vocab::expr::mk_simple_thunk(rhs)
                        } else {
                            crate::elab_decl::do_::basic::mk_lambda_fvars(m, &larray(xs), rhs)?
                        };
                        {
                            let r = rhs.clone();
                            dm::trace(m, ELAB_DO_MATCH.get(), || {
                                dm::msg(vec![text("rhs: "), dm::of_expr(&r)])
                            })?;
                        }
                        Ok(Prod::new(lhs4.clone(), rhs).into_obj())
                    });
                    let decls: Vec<_> = lhs3.fvar_decls().iter().cloned().collect();
                    crate::elab::term::term_elab_m::with_local_instances_with(m, &decls, |t| {
                        body.call(t, vec![])
                            .map_err(lean_types::lean::exception::Exception::from_obj)
                    })
                });
                crate::elab::match_elab::with_eqs(
                    m,
                    discrs2.clone(),
                    alt_lhs.patterns().clone(),
                    k3.into_obj(),
                )
            });
            with_elaborated_lhs(
                m,
                pattern_var_decls,
                alt.patterns().clone(),
                alt.lhs().clone(),
                num_discrs,
                match_type.clone(),
                k2.into_obj(),
            )
        });
        Ok(Prod::<AltLHS, Expr>::from_obj(
            crate::elab::match_elab::with_pattern_vars(dm::term(m), pattern_vars, k1.into_obj())?,
        ))
    })
}

/// `elabMatchAlts discrs alts dec` (private): the motive and each alternative's left-hand side
/// and right-hand side.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabMatchAlts",
    boxed
)]
pub fn elab_match_alts(
    m: &mut DoElabM<'_>,
    discrs: LArray<Discr>,
    alts: LArray<MatchAltView>,
    dec: DoElemCont,
) -> R<Prod<Expr, Prod<LArray<AltLHS>, LArray<Expr>>>> {
    {
        // `DoMatchAltView := Term.MatchAltView ``doSeq`
        let k = List::from_vec(vec![name_of(&["Lean", "Parser", "Term", "doSeq"])]);
        let alts = crate::elab::match_elab::expand_macros_in_patterns(dm::term(m), &k, alts)?;
        let gamma = dm::ctx(m).do_block_result_type().clone();
        let m_gamma = mk_monad_app(m, gamma)?;
        let match_type = mk_dep_match_motive(dm::term(m), &discrs, m_gamma)?;
        let mut lhss = Vec::with_capacity(alts.len());
        let mut rhss = Vec::with_capacity(alts.len());
        for alt in alts.iter() {
            let r = elab_match_alt(
                m,
                discrs.clone(),
                match_type.clone(),
                alt.clone(),
                dec.clone(),
            )?;
            let (lhs, rhs) = r.view();
            lhss.push(lhs.clone());
            rhss.push(rhs.clone());
        }
        Ok(Prod::new(match_type, Prod::new(larray(lhss), larray(rhss))))
    }
}

/// `compileMatch discrs matchType lhss rhss` (private): the matcher, added to the environment,
/// applied to the motive, the discriminants and the alternatives.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.compileMatch",
    boxed
)]
pub fn compile_match(
    m: &mut DoElabM<'_>,
    discrs: LArray<Discr>,
    match_type: Expr,
    lhss: List<AltLHS>,
    rhss: &LArray<Expr>,
) -> R<Expr> {
    use lean_types::lean::meta::r#match::basic::MatcherResultApi;
    use lean_types::lean::meta::r#match::r#match::{MkMatcherInput, MkMatcherInputApi};
    use lean_types::lean::meta::r#match::matcher_info::{DiscrInfo, DiscrInfoApi};
    let num_discrs = discrs.len();
    let matcher_name =
        crate::elab::term::term_elab_m::mk_aux_name(dm::term(m), name_of(&["match"]))?;
    let discr_infos: LArray<DiscrInfo> = discrs.iter().fold(LArray::new(), |a, d| {
        a.push(DiscrInfo::mk(LOption::from_option(
            d.h_q().get().map(get_id),
        )))
    });
    let input = MkMatcherInput::mk(
        matcher_name,
        match_type.clone(),
        discr_infos,
        lhss.clone(),
        LOption::none(),
    );
    let matcher_result =
        crate::meta_match::match_::match_::exports::mk_matcher(dm::meta(m), input)?;
    crate::elab::match_elab::report_matcher_result_errors(
        dm::term(m),
        &lhss,
        matcher_result.clone(),
    )?;
    dm::run_meta(m, matcher_result.add_matcher(), vec![])?;
    // `forallBoundedTelescope matchType numDiscrs fun xs matchType => mkLambdaFVars xs matchType`
    let motive = crate::elab::term::term_elab_m::forall_bounded_telescope_with(
        dm::term(m),
        match_type,
        Some(num_discrs),
        false,
        false,
        |t, xs, body| {
            let xs = LArray::from_vec(xs.to_vec());
            crate::meta::binding::exports::mk_lambda_fvars(
                t.inner_mut(),
                &xs,
                body,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
            )
        },
    )?;
    let r = crate::data::vocab::expr::mk_app(matcher_result.matcher().clone(), motive);
    let r = discrs.iter().fold(r, |r, d| {
        crate::data::vocab::expr::mk_app(r, d.expr().clone())
    });
    let r = rhss
        .iter()
        .fold(r, |r, rhs| crate::data::vocab::expr::mk_app(r, rhs.clone()));
    {
        let r2 = r.clone();
        dm::trace(m, ELAB_DO_MATCH.get(), || {
            dm::msg(vec![text("result: "), dm::of_expr(&r2)])
        })?;
    }
    Ok(r)
}

/// `elabDoMatchCore discrs alts nondupDec` (private): the non-dependent `match`, its
/// continuation shared by the alternatives.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.elabDoMatchCore",
    boxed
)]
pub fn elab_do_match_core(
    m: &mut DoElabM<'_>,
    discrs: Obj,
    alts: LArray<MatchAltView>,
    nondup_dec: DoElemCont,
) -> R<Expr> {
    let mut info = crate::elab_decl::do_::infer_control_info::EMPTY
        .get()
        .clone();
    for alt in alts.iter() {
        let rhs_info = infer_control_info_seq(dm::term(m), alt.rhs().clone())?;
        info = control_info_alternative(info, rhs_info);
    }
    let nd = nondup_dec.clone();
    with_duplicable_cont_r(
        m,
        nondup_dec,
        info,
        std::rc::Rc::new(move |m, dec| {
            if crate::core::rt::trace::is_tracing_enabled_for(dm::core(m), ELAB_DO_MATCH.get()) {
                use lean_types::lean::elab::term::term_elab_m::ContextApi;
                let may_postpone = dm::term_ctx(m).may_postpone();
                let b = crate::data::vocab::message::message_of_format(
                    <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
                        lean_obj::LString::new(if may_postpone { "true" } else { "false" }),
                    ),
                );
                let d = dm::msg(vec![
                    text("discrs: "),
                    of_array(LArray::<Syntax>::cast_ref(&discrs), dm::of_syntax),
                    text(", nondupDec.resultType: "),
                    dm::of_expr(nd.result_type()),
                    text(", may postpone: "),
                    b,
                ]);
                crate::core::rt::trace::add_trace(dm::core(m), ELAB_DO_MATCH.get(), d)?;
            }
            try_postpone_if_discr_type_is_m_var(dm::term(m), &discrs)?;
            let ctx = dm::ctx(m).clone();
            let (ds, al, dec2) = (discrs.clone(), alts.clone(), dec.clone());
            let body = dm::term_fn(ctx, 0, move |m, _| {
                let ds2 = ds.clone();
                let elab = dm::term_closure(0, move |m, _| Ok(elab_discrs(m, &ds2)?.into_obj()));
                let discrs =
                    LArray::<Discr>::from_obj(crate::elab::synthetic_m_vars::with_synthesize_imp(
                        dm::term(m),
                        elab.into_obj(),
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
                    )?);
                let r = elab_match_alts(m, discrs.clone(), al.clone(), dec2.clone())?;
                let (match_type, rest) = r.view();
                let (lhss, rhss) = rest.view();
                // `Term.synthesizeSyntheticMVars` (postpone := .yes)
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                    dm::term(m),
                    lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
                    false,
                )?;
                let lhss =
                    crate::elab::match_elab::instantiate_alt_lhss(dm::term(m), lhss.clone())?;
                Ok(Prod::new(
                    discrs,
                    Prod::new(match_type.clone(), Prod::new(lhss, rhss.clone())),
                )
                .into_obj())
            });
            let r = Prod::<LArray<Discr>, Prod<Expr, Prod<List<AltLHS>, LArray<Expr>>>>::from_obj(
                crate::elab::term::term_elab_m::commit_if_did_not_postpone(
                    dm::term(m),
                    body.into_obj(),
                )?,
            );
            let (discrs, rest) = r.view();
            let (match_type, rest) = rest.view();
            let (lhss, rhss) = rest.view();
            compile_match(m, discrs.clone(), match_type.clone(), lhss.clone(), rhss)
        }),
    )
}

/// `isSyntaxMatch alts`: some alternative has a syntax-quotation pattern.
#[lean_obj::lean_export("Lean.Elab.Do.isSyntaxMatch", boxed)]
pub fn is_syntax_match(alts: &LArray<TSyntax>) -> bool {
    alts.iter().any(|alt| {
        // `(matchAltExpr| | $pats,* => $_)`
        let a = raw(alt);
        let groups = arg(&a, 1);
        if !(is_kind(&a, &K_MATCH_ALT) && matches_null(&groups, 1)) {
            return false;
        }
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&groups, 0))
            .iter()
            .step_by(2)
            .any(|pat| {
                // `($_@$pat)`
                if is_kind(pat, &K_NAMED_PATTERN) && matches_null(&arg(pat, 2), 0) {
                    crate::data::vocab::syntax::is_quot(&arg(pat, 3))
                } else {
                    crate::data::vocab::syntax::is_quot(pat)
                }
            })
    })
}

/// `getAltsPatternVars alts`: the variables the alternatives' patterns bind.
#[lean_obj::lean_export("Lean.Elab.Do.getAltsPatternVars", boxed)]
pub fn get_alts_pattern_vars(m: &mut TermM<'_>, alts: &Obj) -> R<LArray<TSyntax>> {
    let mut vars: Vec<TSyntax> = Vec::new();
    for alt in LArray::<Syntax>::cast_ref(alts).iter() {
        // `(matchAltExpr| | $patterns,* => $_)`
        let groups = arg(alt, 1);
        if !(is_kind(alt, &K_MATCH_ALT) && matches_null(&groups, 1)) {
            return throw_unsupported_syntax();
        }
        let patterns: LArray<TSyntax> =
            slean_init::core_data::init::prelude::syntax_get_args(&arg(&groups, 0))
                .iter()
                .step_by(2)
                .fold(LArray::new(), |a, p| {
                    a.push(TSyntax::from_obj(p.clone().into_obj()))
                });
        let pattern_vars = get_patterns_vars_ex(m, &patterns)?;
        vars.extend(pattern_vars.iter().cloned());
    }
    Ok(larray(vars))
}

static K_DO_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doMatch"]));
static K_DEPENDENT_PARAM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "dependentParam"]));
static K_GENERALIZING_PARAM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "generalizingParam"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_TRUE_VAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "trueVal"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqItem"]));
static K_DO_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLet"]));
static K_LET_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static K_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_LET_ID: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letId"]));
static K_DO_NESTED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doNested"]));
static K_DO_SEQ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeq"]));

/// `$[$x:k]?` with `x := stx[0][i]`: `Ok(None)`, `Ok(Some x)`, or `Err(())`.
fn opt_param(s: &Syntax, k: &'static LeanLazy<Name>, i: u64) -> Result<Option<Syntax>, ()> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Ok(None)
    } else if matches_null(s, 1) && is_kind(&arg(s, 0), k) {
        Ok(Some(arg(&arg(s, 0), i)))
    } else {
        Err(())
    }
}

/// `expandNonAtomicDiscrs? discrs` (private): the discriminants with each non-atomic one
/// elaborated on its own (cf. `Term.expandNonAtomicDiscrs?`), or `none` when all are atomic.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.expandNonAtomicDiscrs?",
    boxed
)]
pub fn expand_non_atomic_discrs_q(m: &mut DoElabM<'_>, discrs: &Obj) -> R<LOption<Obj>> {
    let discrs = LArray::<Syntax>::cast_ref(discrs).clone();
    // matchDiscr := leading_parser optional (ident >> ":") >> termParser
    let mut all_atomic = true;
    for discr in discrs.iter() {
        if !crate::elab::match_elab::is_atomic_discr(dm::term(m), arg(discr, 1))? {
            all_atomic = false;
            break;
        }
    }
    if all_atomic {
        return Ok(LOption::none());
    }
    let mut new_discrs = Vec::with_capacity(discrs.len());
    for discr in discrs.iter() {
        // `(matchDiscr| $[$h? :]? $term)`
        let Some((h_q, term)) = match_discr(discr) else {
            return throw_unsupported_syntax();
        };
        if crate::elab::match_elab::is_atomic_discr(dm::term(m), term.clone())? {
            new_discrs.push(discr.clone());
        } else {
            if crate::core::rt::trace::is_tracing_enabled_for(dm::core(m), ELAB_DO_MATCH.get()) {
                let d = dm::msg(vec![text("elabNonAtomicDiscrs: "), dm::of_syntax(&term)]);
                crate::core::rt::trace::add_trace(dm::core(m), ELAB_DO_MATCH.get(), d)?;
            }
            let e = crate::elab::term::term_elab_m::elab_term(
                dm::term(m),
                term,
                LOption::none(),
                true,
                true,
            )?;
            let t = raw(&crate::elab::term::term_elab_m::expr_to_syntax(
                dm::term(m),
                e,
            )?);
            // `(matchDiscr| $[$h? :]? $(← Term.exprToSyntax e))`
            let q = Q::of_core(dm::core_ctx(m));
            let h_part = match h_q {
                Some(h) => q.null(vec![h, q.atom(":")]),
                None => q.null(vec![]),
            };
            new_discrs.push(q.node(K_MATCH_DISCR.get(), vec![h_part, t]));
        }
    }
    Ok(LOption::some(larray(new_discrs).into_obj()))
}

/// `elabDoMatch`: a `match` element.
#[lean_obj::builtin_do_elem_elab(
    "Lean.Parser.Term.doMatch",
    decl = "Lean.Elab.Do.elabDoMatch",
    lean_src = "Lean/Elab/BuiltinDo/Match.lean:236"
)]
#[lean_obj::lean_export("Lean.Elab.Do.elabDoMatch", boxed)]
pub fn elab_do_match(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doMatch| match $[(dependent := $dep)]? $[(generalizing := $gen?)]? $(motive?)? $discrs,* with $alts:matchAlt*)`
    let s = raw(&stx);
    if !is_kind(&s, &K_DO_MATCH) {
        return throw_unsupported_syntax();
    }
    let (Ok(dep), Ok(gen_q)) = (
        opt_param(&arg(&s, 1), &K_DEPENDENT_PARAM, 3),
        opt_param(&arg(&s, 2), &K_GENERALIZING_PARAM, 3),
    ) else {
        return throw_unsupported_syntax();
    };
    let motive_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&s, 3))
        .get()
        .cloned();
    let discrs_sep = slean_init::core_data::init::prelude::syntax_get_args(&arg(&s, 4));
    let alts_node = arg(&s, 6);
    if !is_kind(&alts_node, &K_MATCH_ALTS) {
        return throw_unsupported_syntax();
    }
    let alts = slean_init::core_data::init::prelude::syntax_get_args(&arg(&alts_node, 0));
    let discrs: LArray<Syntax> = discrs_sep
        .iter()
        .step_by(2)
        .fold(LArray::new(), |a, d| a.push(d.clone()));

    // Expand alts
    let s2 = s.clone();
    let x = Closure::from_fn_local(2, move |args| {
        crate::elab::binders_util::expand_match_alts_q(
            s2.clone(),
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let stx_new = LOption::<Syntax>::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
    if let Some(stx_new) = stx_new.get().cloned() {
        return with_macro_expansion_elab(m, s, stx_new, dec);
    }

    // Expand non-atomic discriminants for independent elaboration problems
    if let Some(new_discrs) = expand_non_atomic_discrs_q(m, discrs.as_obj())?
        .get()
        .cloned()
    {
        let new_discrs = LArray::<Syntax>::from_obj(new_discrs);
        // `(doElem| match $[(generalizing := $gen?)]? $(motive?)? $discrs,* with $alts:matchAlt*)`
        let q = Q::of_core(dm::core_ctx(m));
        let gen_part = match &gen_q {
            Some(g) => q.null(vec![q.node(
                K_GENERALIZING_PARAM.get(),
                vec![
                    q.atom("("),
                    q.atom("generalizing"),
                    q.atom(":="),
                    g.clone(),
                    q.atom(")"),
                ],
            )]),
            None => q.null(vec![]),
        };
        let sep = Syntax::atom(
            lean_types::init::prelude::SourceInfo::none(),
            lean_obj::LString::new(","),
        );
        let discrs_node = Syntax::node(
            q.info.clone(),
            name_of(&["null"]),
            slean_init::core_data::init::meta::defs::mk_sep_array(&new_discrs, sep),
        );
        let new_stx = q.node(
            K_DO_MATCH.get(),
            vec![
                q.atom("match"),
                q.null(vec![]),
                gen_part,
                q.null(motive_q.iter().cloned().collect()),
                discrs_node,
                q.atom("with"),
                q.node(
                    K_MATCH_ALTS.get(),
                    vec![q.null(alts.iter().cloned().collect())],
                ),
            ],
        );
        // We use `mkSaveInfoAnnotation` to make sure the info trees for the discriminants are
        // saved even if the inner match elaboration is postponed (returning a metavariable).
        let e = with_macro_expansion_elab(m, s, new_stx, dec)?;
        return Ok(crate::elab::term::term_elab_m::mk_save_info_annotation(e));
    }

    // Lean v4.38 (`BuiltinDo/Match.lean`, lean4#17048): reject shadowing mutable variables in
    // `match h : e with ...` discriminant equation binders.
    let mut discr_hs: Vec<TSyntax> = Vec::new();
    for d in discrs.iter() {
        if let Some((Some(h), _)) = match_discr(d) {
            if matches!(
                h.view(),
                lean_types::init::prelude::SyntaxView::Ident { .. }
            ) {
                discr_hs.push(TSyntax::from_obj(h.into_obj()));
            }
        }
    }
    if !discr_hs.is_empty() {
        crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(m, &LArray::from_vec(discr_hs))?;
    }

    // Expand simple matches to `let`
    // `(matchAltExpr| | $y:ident => $seq)`
    let alt0 = alts.iter().next().cloned().unwrap_or_else(Syntax::missing);
    let pats = arg(&alt0, 1);
    if is_kind(&alt0, &K_MATCH_ALT)
        && matches_null(&pats, 1)
        && matches_null(&arg(&pats, 0), 1)
        && is_kind(&arg(&arg(&pats, 0), 0), &K_IDENT)
    {
        let (y, seq) = (arg(&arg(&pats, 0), 0), arg(&alt0, 3));
        // `(matchDiscr| $discr:term)`
        let d0 = discrs
            .iter()
            .next()
            .cloned()
            .unwrap_or_else(Syntax::missing);
        if is_kind(&d0, &K_MATCH_DISCR) && matches_null(&arg(&d0, 0), 0) {
            let discr = arg(&d0, 1);
            // The nested `(← Term.isPatternVar y)` runs before the condition.
            let pattern_var = crate::elab::match_elab::is_pattern_var(dm::term(m), y.clone())?;
            if alts.len() == 1 && pattern_var {
                // `(doSeq| let $y:ident := $discr; do $(⟨seq⟩))`
                let q = Q::of_core(dm::core_ctx(m));
                let let_decl = q.node(
                    K_LET_DECL.get(),
                    vec![q.node(
                        K_LET_ID_DECL.get(),
                        vec![
                            q.node(K_LET_ID.get(), vec![y]),
                            q.null(vec![]),
                            q.null(vec![]),
                            q.atom(":="),
                            discr,
                        ],
                    )],
                );
                let do_let = q.node(
                    K_DO_LET.get(),
                    vec![
                        q.atom("let"),
                        q.null(vec![]),
                        q.node(K_LET_CONFIG.get(), vec![q.null(vec![])]),
                        let_decl,
                    ],
                );
                let nested = q.node(K_DO_NESTED.get(), vec![q.atom("do"), seq]);
                let new_stx = q.node(
                    K_DO_SEQ_INDENT.get(),
                    vec![q.null(vec![
                        q.node(K_DO_SEQ_ITEM.get(), vec![do_let, q.null(vec![q.atom(";")])]),
                        q.node(K_DO_SEQ_ITEM.get(), vec![nested, q.null(vec![])]),
                    ])],
                );
                let ns = new_stx.clone();
                let k = dm::do_fn(0, move |m, _| {
                    Ok(elab_do_seq(
                        m,
                        TSyntax::from_obj(ns.clone().into_obj()),
                        dec.clone(),
                        true,
                    )?
                    .into_obj())
                });
                return Ok(Expr::from_obj(
                    crate::elab::term::term_elab_m::with_macro_expansion_in_do(
                        m,
                        s,
                        new_stx,
                        |m| crate::elab_decl::dm::run(m, k.as_obj(), vec![]),
                    )?,
                ));
            }
        }
    }

    // Expand syntax_match to a term match. This is OK because it is never dependent.
    let alts_t: LArray<TSyntax> = alts.iter().fold(LArray::new(), |a, x| {
        a.push(TSyntax::from_obj(x.clone().into_obj()))
    });
    if is_syntax_match(&alts_t) {
        return expand_to_term_match(m, stx, dec);
    }
    // If the user has explicitly requested a dependent match, we expand to a term match as well.
    if is_kind(&dep.unwrap_or_else(Syntax::missing), &K_TRUE_VAL) {
        return expand_to_term_match(m, stx, dec);
    }
    if let Some(stx) = motive_q {
        return crate::elab_decl::do_::basic::throw_error_at(
            m,
            &stx,
            text(
                "The `do` elaborator does not support custom motives.\nIf you want a dependent match, try `(dependent := true)`.\nIf you want to provide an expected type, do so via type ascription on the bind.",
            ),
        );
    }
    if let Some(stx) = gen_q {
        return crate::elab_decl::do_::basic::throw_error_at(
            m,
            &stx,
            text(
                "The `do` elaborator does not support dependent matches and generalization by default. Try `(dependent := true)`.",
            ),
        );
    }
    let vars = get_alts_pattern_vars(dm::term(m), alts.as_obj())?;
    crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(m, &vars)?;
    let k = List::from_vec(vec![K_DO_SEQ.get().clone()]);
    let views: Vec<MatchAltView> = alts
        .iter()
        .filter_map(|a| {
            crate::elab::match_elab::get_match_alt(&k, a.clone())
                .get()
                .cloned()
        })
        .collect();
    elab_do_match_core(m, discrs.into_obj(), larray(views), dec)
}

/// `Term.withMacroExpansion stx stxNew <| elabDoElem ⟨stxNew⟩ dec`.
fn with_macro_expansion_elab(
    m: &mut DoElabM<'_>,
    stx: Syntax,
    stx_new: Syntax,
    dec: DoElemCont,
) -> R<Expr> {
    let sn = stx_new.clone();
    let k = dm::do_fn(0, move |m, _| {
        Ok(crate::elab_decl::do_::basic::elab_do_elem(
            m,
            TSyntax::from_obj(sn.clone().into_obj()),
            dec.clone(),
            true,
        )?
        .into_obj())
    });
    Ok(Expr::from_obj(
        crate::elab::term::term_elab_m::with_macro_expansion_in_do(m, stx, stx_new, |m| {
            crate::elab_decl::dm::run(m, k.as_obj(), vec![])
        })?,
    ))
}

static K_TERM_MATCH: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "match"]));
static K_MOTIVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "motive"]));

/// `expandToTermMatch stx dec` (private): a `doMatch` as a term-level `match` whose right-hand
/// sides are elaborated `do` sequences (for `match_syntax` and `match (dependent := true)`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinDo.Match.0.Lean.Elab.Do.expandToTermMatch",
    boxed
)]
pub fn expand_to_term_match(m: &mut DoElabM<'_>, stx: TSyntax, dec: DoElemCont) -> R<Expr> {
    // `(doMatch| match $[(dependent := $dep?)]? $[(generalizing := $gen?)]? $[(motive := $motive?)]? $discrs:matchDiscr,* with $alts:matchAlt*)`
    let s = raw(&stx);
    if !is_kind(&s, &K_DO_MATCH) {
        return throw_unsupported_syntax();
    }
    let (Ok(dep_q), Ok(gen_q), Ok(motive_q)) = (
        opt_param(&arg(&s, 1), &K_DEPENDENT_PARAM, 3),
        opt_param(&arg(&s, 2), &K_GENERALIZING_PARAM, 3),
        opt_param(&arg(&s, 3), &K_MOTIVE, 3),
    ) else {
        return throw_unsupported_syntax();
    };
    let alts_node = arg(&s, 6);
    if !is_kind(&alts_node, &K_MATCH_ALTS) {
        return throw_unsupported_syntax();
    }
    let discrs: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&s, 4))
        .iter()
        .step_by(2)
        .cloned()
        .collect();
    let alts: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&alts_node, 0))
            .iter()
            .cloned()
            .collect();
    let do_block_result_type = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = crate::elab_decl::do_::basic::mk_monad_app(m, do_block_result_type.clone())?;
    let info = crate::elab_decl::do_::infer_control_info::infer_control_info_elem(
        dm::term(m),
        stx.clone(),
    )?;
    let dependent = is_kind(&dep_q.unwrap_or_else(Syntax::missing), &K_TRUE_VAL);
    if crate::core::rt::trace::is_tracing_enabled_for(dm::core(m), ELAB_DO_MATCH.get()) {
        let b = crate::data::vocab::message::message_of_format(
            <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
                lean_obj::LString::new(if dependent { "true" } else { "false" }),
            ),
        );
        let d = dm::msg(vec![
            text("expandToTermMatch. dependent: "),
            b,
            text(", doBlockResultType: "),
            dm::of_expr(&do_block_result_type),
            text(", dec.resultType: "),
            dm::of_expr(dec.result_type()),
        ]);
        crate::core::rt::trace::add_trace(dm::core(m), ELAB_DO_MATCH.get(), d)?;
    }
    if dependent {
        let (rt, dbrt) = (dec.result_type().clone(), do_block_result_type.clone());
        let complex = dm::with_new_mctx_depth(m, false, |m| {
            Ok(!crate::meta::basic_misc::exports::is_def_eq_guarded(
                dm::meta(m),
                rt,
                dbrt,
            )?)
        })?;
        if complex {
            let msg = dm::msg(vec![
                text("Dependent match is not supported when the result type of the `do` block "),
                crate::data::vocab::message_format::indent_expr_port(do_block_result_type),
                text("\n is different to the result type of the `match` "),
                crate::data::vocab::message_format::indent_expr_port(dec.result_type().clone()),
            ]);
            return crate::elab_decl::do_::basic::throw_error(m, msg);
        }
    }
    let st = std::rc::Rc::new((discrs, gen_q, motive_q, m_gamma, dependent));
    with_duplicable_cont_r(
        m,
        dec,
        info,
        std::rc::Rc::new(move |m, dec| {
            expand_to_term_match_loop(m, st.clone(), dec, 0, alts.clone())
        }),
    )
}

type TermMatchState = std::rc::Rc<(Vec<Syntax>, Option<Syntax>, Option<Syntax>, Expr, bool)>;

/// `expandToTermMatch.loop i alts`: each alternative's right-hand side elaborated to syntax, then
/// the term `match`.
fn expand_to_term_match_loop(
    m: &mut DoElabM<'_>,
    st: TermMatchState,
    dec: DoElemCont,
    i: usize,
    alts: Vec<Syntax>,
) -> R<Expr> {
    let (discrs, gen_q, motive_q, m_gamma, dependent) = (&st.0, &st.1, &st.2, &st.3, st.4);
    if i < alts.len() {
        // `(matchAltExpr| | $patterns,* => $seq)`
        let alt = &alts[i];
        let groups = arg(alt, 1);
        if !(is_kind(alt, &K_MATCH_ALT) && matches_null(&groups, 1)) {
            return throw_unsupported_syntax();
        }
        let patterns_sep = slean_init::core_data::init::prelude::syntax_get_args(&arg(&groups, 0));
        let seq = arg(alt, 3);
        let patterns: LArray<Syntax> = patterns_sep
            .iter()
            .step_by(2)
            .fold(LArray::new(), |a, p| a.push(p.clone()));
        let pats_t: LArray<TSyntax> = patterns.iter().fold(LArray::new(), |a, p| {
            a.push(TSyntax::from_obj(p.clone().into_obj()))
        });
        let vars = get_patterns_vars_ex(dm::term(m), &pats_t)?;
        crate::elab_decl::do_::basic::check_mut_vars_for_shadowing(m, &vars)?;
        let (seq2, dec2) = (seq.clone(), dec.clone());
        let elab_rhs = move |m: &mut DoElabM<'_>, ty_q: LOption<Expr>| {
            let seq = TSyntax::from_obj(seq2.clone().into_obj());
            match (dependent, ty_q.get()) {
                (true, Some(ty)) => elab_do_seq_with_refined_type(m, ty.clone(), seq, dec2.clone()),
                _ => elab_do_seq(m, seq, dec2.clone(), true),
            }
        };
        let hint = dm::msg(vec![
            text("match_syntax alternative "),
            of_array(&patterns, dm::of_syntax),
        ]);
        let (st2, dec3) = (st.clone(), dec.clone());
        let r = crate::elab_decl::do_::basic::do_elab_to_syntax_with_expected_type_r(
            m,
            hint,
            elab_rhs,
            move |m, rhs| {
                // `(matchAltExpr| | $patterns,* => $rhs)`
                let q = Q::of_core(dm::core_ctx(m));
                let new_alt = q.node(
                    K_MATCH_ALT.get(),
                    vec![
                        q.atom("|"),
                        q.null(vec![q.null(patterns_sep.iter().cloned().collect())]),
                        q.atom("=>"),
                        raw(&rhs),
                    ],
                );
                let mut alts2 = alts.clone();
                alts2[i] = new_alt;
                Ok(
                    expand_to_term_match_loop(m, st2.clone(), dec3.clone(), i + 1, alts2)?
                        .into_obj(),
                )
            },
            &seq,
        )?;
        return Ok(Expr::from_obj(r));
    }
    // `(match $[(generalizing := $gen?)]? $[(motive := $motive?)]? $[$discrs],* with $alts:matchAlt*)`
    let q = Q::of_core(dm::core_ctx(m));
    let gen_part = q.null(
        gen_q
            .iter()
            .map(|g| {
                q.node(
                    K_GENERALIZING_PARAM.get(),
                    vec![
                        q.atom("("),
                        q.atom("generalizing"),
                        q.atom(":="),
                        g.clone(),
                        q.atom(")"),
                    ],
                )
            })
            .collect(),
    );
    let motive_part = q.null(
        motive_q
            .iter()
            .map(|mt| {
                q.node(
                    K_MOTIVE.get(),
                    vec![
                        q.atom("("),
                        q.atom("motive"),
                        q.atom(":="),
                        mt.clone(),
                        q.atom(")"),
                    ],
                )
            })
            .collect(),
    );
    let sep = Syntax::atom(
        lean_types::init::prelude::SourceInfo::none(),
        lean_obj::LString::new(","),
    );
    let discrs_node = Syntax::node(
        q.info.clone(),
        name_of(&["null"]),
        slean_init::core_data::init::meta::defs::mk_sep_array(&larray(discrs.clone()), sep),
    );
    let term = q.node(
        K_TERM_MATCH.get(),
        vec![
            q.atom("match"),
            gen_part,
            motive_part,
            discrs_node,
            q.atom("with"),
            q.node(K_MATCH_ALTS.get(), vec![q.null(alts)]),
        ],
    );
    crate::elab::term::term_elab_m::elab_term(
        dm::term(m),
        term,
        LOption::some(m_gamma.clone()),
        true,
        true,
    )
}

/// `mkDepMatchMotive discrs body`: `body` under one binder per discriminant, the first outermost,
/// each typed by its discriminant's type (let-bound values only where used, the earlier
/// discriminants abstracted, the closest earlier one as de Bruijn index 0).
fn mk_dep_match_motive(m: &mut TermM<'_>, discrs: &LArray<Discr>, body: Expr) -> R<Expr> {
    use crate::meta::basic::MetaOps;
    let mut match_type = body;
    let n = discrs.len();
    for i in 0..n {
        let idx = n - 1 - i;
        let discr = discrs.get(idx).expect("an index below the size");
        let meta = m.inner_mut();
        let discr_type = meta.infer_type(discr.expr().clone())?;
        let discr_type = meta.instantiate_mvars(discr_type);
        let discr_type = crate::meta::transform::transform(
            meta,
            &discr_type,
            &mut crate::meta::transform::meta_continue,
            &mut crate::meta::transform::meta_done,
            true,
            false,
        )?;
        // `discrs[:idx].toArray.map (·.expr) |>.reverse`: non-fvar discriminants keep their slots
        let mut earlier: Vec<Expr> = discrs.iter().take(idx).map(|d| d.expr().clone()).collect();
        earlier.reverse();
        let earlier = LArray::from_vec(earlier);
        let discr_type = if earlier.is_empty() {
            discr_type
        } else {
            slean_leanobj::abstract_::abstract_range(
                &discr_type,
                &Nat::from_u64(earlier.len() as u64),
                &earlier,
            )
        };
        let user_name = crate::elab::match_elab::mk_user_name_for(m, discr.expr().clone())?;
        // `.default` binder
        match_type = crate::data::vocab::expr::mk_forall(
            user_name,
            lean_types::lean::expr::BinderInfo::from_repr(0),
            discr_type,
            match_type,
        );
    }
    Ok(match_type)
}
