//! `Lean.Elab.Tactic.VCGen.Frontend` (`Lean/Elab/Tactic/VCGen/Frontend.lean`): the `vcgen`
//! tactic's frontend.
//!
//! Stays compiled: the elaborators and argument parsing (built from syntax quotations or over
//! `TermElabM` state: `runTacticM`, `mkContext`, `parseInvariantMap`, `elabFrameDB`,
//! `elabUntilPattern`, `elabVCGen`, …) and the `Sym.Simp` method builders.

use super::util::synth_instance_opt_q;
use super::wp_app::{is_wp_app_q, prog_ty};
use crate::name;
use crate::util::{app_q4, consume_mdata, get_app_args, get_app_fn, is_const_of};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

name! {
    WP_MONAD = "Std.WP.WPMonad",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TRIPLE = "Std.WP.Triple",
}

/// `isWPMonad m`: whether `m` carries a `WPMonad m _ _` instance.
pub fn is_wp_monad(m: &mut MetaM<'_>, mo: &Expr) -> MetaResult<bool> {
    m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |m| {
            lean_obj::except::try_catch(
                m,
                |m| Ok(synth_instance_opt_q(m, WP_MONAD.get(), &[Some(mo.clone())])?.is_some()),
                |_, _| Ok(false),
            )
        },
    )
}

/// `inferProgType? goalType`: the program type of a `vcgen` goal (its monad when it is a
/// `WPMonad`).
pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: &Expr) -> MetaResult<Option<Expr>> {
    m.with_reducible(|m| {
        m.forall_telescope_reducing(goal_type.clone(), false, false, |m, _, body| {
            let body = consume_mdata(&body);
            let prog_ty_q = if let Some(info) = is_wp_app_q(&body) {
                Some(prog_ty(&info))
            } else if let Some((_, _, _, rhs)) = app_q4(&body, PARTIAL_ORDER_REL.get()) {
                is_wp_app_q(&rhs).map(|i| prog_ty(&i))
            } else {
                let args = get_app_args(&body);
                if is_const_of(get_app_fn(&body), TRIPLE.get()) && args.len() >= 3 {
                    Some(args[2].clone())
                } else {
                    None
                }
            };
            let Some(pt) = prog_ty_q else {
                return Ok(None);
            };
            let pt = m.whnf(pt)?;
            if let ExprView::App { r#fn, .. } = pt.view() {
                let f = r#fn.clone();
                if is_wp_monad(m, &f)? {
                    return Ok(Some(f));
                }
            }
            Ok(Some(pt))
        })
    })
}

/// `warnIgnoredConfig config`: a warning for each config option the parser accepts but `vcgen`
/// ignores (`leave` and `trivial` away from their defaults, both `true`).
pub fn warn_ignored_config(
    m: &mut MetaM<'_>,
    config: &lean_types::lean_std::tactic::r#do::syntax::Config,
) -> MetaResult<()> {
    let v = config.view();
    if !v.leave {
        lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(
            m,
            slean_core::rt::message::of_text(
                "vcgen: the `leave` config option is currently ignored.",
            ),
        )?;
    }
    if !v.trivial {
        lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(
            m,
            slean_core::rt::message::of_text(
                "vcgen: the `trivial` config option is currently ignored.",
            ),
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The `invariants` clause of `vcgen`.

crate::name! {
    FE_INVARIANT_ALTS = "Lean.Parser.Tactic.invariantAlts",
    FE_INVARIANTS_KW = "Lean.Parser.Tactic.invariantsKW",
    FE_INVARIANT_DOT_ALT = "Lean.Parser.Tactic.invariantDotAlt",
    FE_INVARIANT_CASE_ALT = "Lean.Parser.Tactic.invariantCaseAlt",
    FE_CDOT_TK = "Lean.cdotTk",
    FE_CASE_ARG = "Lean.Parser.Tactic.caseArg",
    FE_BINDER_IDENT = "Lean.binderIdent",
    FE_IDENT = "ident",
}

/// `` `token.«invariants? »` ``.
fn token_invariants_q() -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi};
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("token")),
        lean_obj::LString::new("invariants? "),
    )
}

/// `s.dropPrefix? "inv" >>= String.Slice.toNat?`.
fn inv_label_index(s: &str) -> Option<usize> {
    let rest = s.strip_prefix("inv")?;
    let mut last_was_digit = false;
    for c in rest.chars() {
        if c == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    Some(rest.chars().filter(|c| *c != '_').fold(0usize, |n, c| {
        n.wrapping_mul(10).wrapping_add(c as usize - '0' as usize)
    }))
}

/// The string of a name `.str .anonymous s`.
fn atomic_name_str(n: &lean_types::init::prelude::Name) -> Option<String> {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            Some(str.as_str().to_string())
        }
        _ => None,
    }
}

/// `parseInvariantMap stx`: the `invariants` clause as a map from invariant number to its
/// alternative (`· rhs` by position, `| inv<n> args => rhs` by label); `none` without a clause.
pub fn parse_invariant_map(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> Result<
    Option<
        lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            lean_types::init::prelude::Syntax,
        >,
    >,
    lean_types::lean::exception::Exception,
> {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_core::m;
    let Some(alts_stx) = crate::util::get_optional_q(stx) else {
        return Ok(None);
    };
    let kw = crate::util::arg(&alts_stx, 0);
    if crate::util::is_of_kind(&alts_stx, FE_INVARIANT_ALTS.get())
        && crate::util::is_of_kind(&kw, FE_INVARIANTS_KW.get())
        && crate::util::is_of_kind(&crate::util::arg(&kw, 0), &token_invariants_q())
    {
        lean_calls::lean::elab::tactic::vc_gen::frontend::log_warning_at_term(
            m,
            &kw,
            slean_core::rt::message::of_text(
                "Invariant suggestions have not been ported from `mvcgen` and the feature is slated for removal. If you found the old feature useful, send Sebastian Graf a message.",
            ),
        )?;
    }
    if !crate::util::is_of_kind(&alts_stx, FE_INVARIANT_ALTS.get()) {
        return Ok(None);
    }
    let alts = crate::util::get_args(&crate::util::arg(&alts_stx, 1));
    if alts.is_empty() {
        return Ok(Some(HashMap::empty()));
    }
    let mut map: HashMap<lean_obj::Nat, lean_types::init::prelude::Syntax> = HashMap::empty();
    let mut dot_or_case: Option<bool> = None;
    for (i, alt) in alts.iter().enumerate() {
        if crate::util::is_of_kind(alt, FE_INVARIANT_DOT_ALT.get())
            && crate::util::is_of_kind(&crate::util::arg(alt, 0), FE_CDOT_TK.get())
        {
            if dot_or_case == Some(false) {
                return lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_term::<
                    lean_obj::Obj,
                >(
                    m,
                    alt,
                    m!("Alternation between labelled and bulleted invariants is not supported."),
                )
                .map(|_| None);
            }
            dot_or_case = Some(true);
            map = map.insert(lean_obj::Nat::small(i + 1), alt.clone());
        } else if crate::util::is_of_kind(alt, FE_INVARIANT_CASE_ALT.get())
            && crate::util::is_of_kind(&crate::util::arg(alt, 1), FE_CASE_ARG.get())
        {
            if dot_or_case == Some(true) {
                return lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_term::<
                    lean_obj::Obj,
                >(
                    m,
                    alt,
                    m!("Alternation between labelled and bulleted invariants is not supported."),
                )
                .map(|_| None);
            }
            dot_or_case = Some(false);
            let tag = crate::util::arg(&crate::util::arg(alt, 1), 0);
            let n_q = if crate::util::is_of_kind(&tag, FE_BINDER_IDENT.get())
                && crate::util::is_of_kind(&crate::util::arg(&tag, 0), FE_IDENT.get())
            {
                let id = lean_calls::init::prelude::get_id(&crate::util::arg(&tag, 0));
                atomic_name_str(&id).and_then(|s| inv_label_index(&s))
            } else {
                // positional fallback
                Some(i + 1)
            };
            let Some(n) = n_q else {
                return lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_term::<
                    lean_obj::Obj,
                >(
                    m,
                    &tag,
                    slean_core::rt::message::of_text(
                        "Could not parse invariant label; expected `inv<n>`.",
                    ),
                )
                .map(|_| None);
            };
            if map.contains(&lean_obj::Nat::small(n)) {
                return lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_term::<
                    lean_obj::Obj,
                >(
                    m,
                    &tag,
                    slean_core::rt::message::of_text(&format!(
                        "Duplicate invariant alternative for `inv{n}`."
                    )),
                )
                .map(|_| None);
            }
            map = map.insert(lean_obj::Nat::small(n), alt.clone());
        } else {
            return lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_term::<
                lean_obj::Obj,
            >(
                m,
                alt,
                m!("Expected `invariantDotAlt` or `invariantCaseAlt`."),
            )
            .map(|_| None);
        }
    }
    Ok(Some(map))
}

/// `elabRemainingInvariants alts invariants inlineHandled`: after VC generation, the alternatives
/// for the invariant goals not elaborated inline by the driver; a warning for an alternative that
/// matches no invariant goal.
pub fn elab_remaining_invariants(
    s: &mut lean_types::monad::SymM<'_>,
    alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        lean_types::init::prelude::Syntax,
    >,
    invariants: &[lean_types::lean::expr::MVarId],
    inline_handled: &lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_containers::hash_map::HashMapExt;
    use lean_containers::hash_set::HashSetExt;
    let mut handled = inline_handled.clone();
    for (i, inv) in invariants.iter().enumerate() {
        let n = lean_obj::Nat::small(i + 1);
        if handled.contains(&n) {
            continue;
        }
        if alts.get(&n).is_none() {
            continue;
        }
        handled = handled.insert(n.clone());
        lean_calls::lean::elab::tactic::vc_gen::driver::elab_invariant(s, alts, &n, inv.clone())?;
    }
    let entries: Vec<(lean_obj::Nat, lean_types::init::prelude::Syntax)> =
        alts.fold(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    for (n, alt) in entries {
        if !handled.contains(&n) {
            lean_calls::lean::elab::tactic::vc_gen::frontend::log_warning_at_sym(
                s,
                &alt,
                slean_core::rt::message::of_text(&format!(
                    "Invariant alternative `inv{}` does not match any invariant goal.",
                    n
                )),
            )?;
        }
    }
    Ok(())
}

/// `mkUntilPattern xs e`: a `Sym.Pattern` from `e` with the metavariables `xs` abstracted into
/// pattern variables (`checkTypeMask? := none`: `until` holes are function arguments, whose types
/// the enclosing application already constrains).
pub fn mk_until_pattern(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: &Expr,
) -> MetaResult<lean_types::lean::meta::sym::pattern::Pattern> {
    use lean_types::lean::data::assoc_list::{AssocList, AssocListApi};
    use lean_types::lean::meta::sym::pattern::{Pattern, PatternApi};
    let xs_arr = lean_obj::LArray::from_vec(xs.to_vec());
    let pattern = lean_calls::lean::expr::r_abstract(e, &xs_arr);
    let mut var_types = Vec::with_capacity(xs.len());
    for (i, x) in xs.iter().enumerate() {
        let ty = m.infer_type(x.clone())?;
        var_types.push(lean_calls::lean::expr::abstract_range(
            &ty,
            &lean_obj::Nat::small(i),
            &xs_arr,
        ));
    }
    let mut fn_infos = AssocList::nil();
    for decl_name in slean_data::util::fold_consts::get_used_constants(pattern.clone()).iter() {
        if let Some(info) =
            slean_sym::proof_inst_info::mk_proof_inst_info_q(m, decl_name.clone())?.get()
        {
            fn_infos = AssocList::cons(decl_name.clone(), info.clone(), fn_infos);
        }
    }
    let var_infos_q = slean_sym::proof_inst_info::mk_proof_inst_arg_info_q(m, xs)?;
    Ok(Pattern::mk(
        lean_types::List::nil(),
        lean_obj::LArray::from_vec(var_types),
        var_infos_q,
        pattern,
        fn_infos,
        lean_types::Option::none(),
    ))
}

/// `elabSimplifyingAssumptions simpClause`: the `Sym.simp` methods of `vcgen`'s
/// `simplifying_assumptions [thm, …]` clause; `none` without it.
pub fn elab_simplifying_assumptions(
    m: &mut MetaM<'_>,
    simp_clause: &lean_types::init::prelude::Syntax,
) -> MetaResult<Option<lean_types::lean::meta::sym::simp::simp_m::Methods>> {
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};
    let num_args = |s: &lean_types::init::prelude::Syntax| crate::util::get_args(s).len();
    if num_args(simp_clause) == 0 {
        return Ok(None);
    }
    let a1 = crate::util::arg(simp_clause, 1);
    let variant_id_q = if num_args(&a1) != 0 {
        lean_types::Option::some(TSyntax::mk(crate::util::arg(&a1, 0)))
    } else {
        lean_types::Option::none()
    };
    let a2 = crate::util::arg(simp_clause, 2);
    let extra_ids_q = if num_args(&a2) != 0 {
        let ids: Vec<TSyntax> =
            lean_calls::init::meta::defs::get_sep_args(&crate::util::arg(&a2, 1))
                .iter()
                .map(|s| TSyntax::mk(s.clone()))
                .collect();
        lean_types::Option::some(lean_obj::LArray::from_vec(ids))
    } else {
        lean_types::Option::none()
    };
    Ok(Some(
        lean_calls::lean::elab::tactic::vc_gen::frontend::elab_sym_simp_parts(
            m,
            &variant_id_q,
            &extra_ids_q,
        )?,
    ))
}

/// `withRef ref k` at `TermElabM`.
fn with_ref_term<R>(
    m: &mut lean_types::monad::TermM<'_>,
    r: &lean_types::init::prelude::Syntax,
    k: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = lean_calls::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx)), k)
}

/// `withPatternElab k`: `k` in the goal context ignoring type-class failures, without `sorry`
/// elaboration, the meta state restored afterwards (info trees kept, for hovers on the pattern).
pub fn with_pattern_elab(
    m: &mut lean_types::monad::TermM<'_>,
    k: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    use lean_types::monad::TermFamily;
    let outer = Closure::from_monadic_fn::<TermFamily>(0, move |m, _| {
        let ctx = m.ctx().clone().with_ignore_tc_failures(true);
        let k2 = k.clone();
        m.with_ctx(&ctx, |m| {
            lean_calls::lean::elab::term::term_elab_m::without_err_to_sorry_imp::<lean_obj::Obj>(
                m,
                lean_obj::Value::into_obj(k2),
            )
            .map_err(lean_obj::Value::into_obj)
        })
    });
    lean_calls::lean::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info::<
        lean_obj::Obj,
    >(m, lean_obj::Value::into_obj(outer))
}

/// `elabProgPattern progTy p`: the program pattern `p` elaborated against the program type
/// (`m _` for a monad, so overloaded heads resolve); its holes become the pattern variables.
pub fn elab_prog_pattern(
    m: &mut lean_types::monad::TermM<'_>,
    prog_ty: &Expr,
    p: &lean_types::init::prelude::Syntax,
) -> Result<
    (Vec<Expr>, lean_types::lean::meta::sym::pattern::Pattern),
    lean_types::lean::exception::Exception,
> {
    let pty = m.inner_mut().infer_type(prog_ty.clone())?;
    let expected_ty = if lean_calls::lean::expr::is_arrow(&pty) {
        let t = slean_meta::meta_basic::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            lean_types::init::prelude::Name::anonymous(),
        );
        Expr::app(prog_ty.clone(), t)
    } else {
        prog_ty.clone()
    };
    let e = lean_calls::lean::elab::term::term_elab_m::elab_term(
        m,
        p.clone(),
        lean_types::Option::some(expected_ty),
        true,
        true,
    )?;
    let e = m.inner_mut().instantiate_mvars(e);
    use lean_containers::hash_set::HashSetExt;
    use lean_types::lean::util::collect_m_vars::{
        State as CollectMVarsState, StateApi as CollectMVarsStateApi,
    };
    let st = slean_data::util::collect_mvars::collect_mvars(
        CollectMVarsState::mk(
            lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
            lean_obj::LArray::new(),
        ),
        e.clone(),
    );
    let xs: Vec<Expr> = st
        .result()
        .iter()
        .map(|mv| Expr::mvar(mv.clone()))
        .collect();
    let pat = mk_until_pattern(m.inner_mut(), &xs, &e)?;
    Ok((xs, pat))
}

/// `elabUntilPattern progTy p`: the `until` pattern (holes allowed, as in `conv in $t`).
pub fn elab_until_pattern(
    m: &mut lean_types::monad::TermM<'_>,
    prog_ty: &Expr,
    p: &lean_types::init::prelude::Syntax,
) -> Result<lean_types::lean::meta::sym::pattern::Pattern, lean_types::lean::exception::Exception> {
    use lean_obj::closure::Closure;
    use lean_types::monad::TermFamily;
    let (prog_ty, p) = (prog_ty.clone(), p.clone());
    let k = Closure::from_monadic_fn::<TermFamily>(0, move |m, _| {
        with_ref_term(m, &p, |m| elab_prog_pattern(m, &prog_ty, &p))
            .map(|(_, pat)| lean_obj::Value::into_obj(pat))
            .map_err(lean_obj::Value::into_obj)
    });
    let r = with_pattern_elab(m, k)?;
    Ok(<lean_types::lean::meta::sym::pattern::Pattern as lean_obj::Value>::from_obj(r))
}

crate::name! {
    MVCGEN_ELABORATOR = "mvcgen",
    EXPERIMENTAL_VCGEN = "experimental.vcgen",
}

/// `runTacticM x goals`: `x` run from `TermElabM` in a fresh `TacticM` context (`elaborator :=
/// `mvcgen`) over `goals`.
pub fn run_tactic_m<R>(
    m: &mut lean_types::monad::TermM<'_>,
    goals: lean_types::List<lean_types::lean::expr::MVarId>,
    x: impl FnOnce(
        &mut lean_types::monad::TacticM<'_>,
    ) -> Result<R, lean_types::lean::exception::Exception>,
) -> Result<R, lean_types::lean::exception::Exception> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::tactic::basic::{
        Context as TacticContext, ContextApi as TacticContextApi,
    };
    use lean_types::lean::elab::term::term_elab_m::{TacticState, TacticStateApi};
    let ctx = TacticContext::mk(MVCGEN_ELABORATOR.get().clone(), true);
    let st = TacticState::mk(goals);
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |t| {
        let mut t2 = t.reborrow();
        x(&mut t2)
    });
    r
}

/// `parseArgs stx goal`: the `vcgen` arguments (config, lemmas, `until` pattern, `frames`,
/// `invariants`, `simplifying_assumptions`) parsed in `goal`'s context.
pub fn parse_args(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    goal: &lean_types::lean::expr::MVarId,
) -> Result<
    lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgs,
    lean_types::lean::exception::Exception,
> {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi as VCGenContextApi;
    use lean_types::lean::elab::tactic::vc_gen::frontend::{ParsedArgs, ParsedArgsApi};
    use lean_types::lean_std::tactic::r#do::syntax::{Config, ConfigApi};
    use slean_core::m;
    let mctx = m
        .inner_mut()
        .with_mvar_context(goal, |mm| Ok(mm.ctx().clone()))?;
    m.with_inner(
        |meta| meta.rebind(&mctx),
        |m| {
            let opts = lean_calls::lean::core_m::checked_options(m.inner().inner().ctx());
            if !lean_calls::lean::data::options::option_get_bool(opts, EXPERIMENTAL_VCGEN.get().clone(), false) {
                lean_calls::lean::elab::tactic::vc_gen::frontend::log_warning_at_term(
                    m,
                    stx,
                    slean_core::rt::message::of_text(
                        "The `vcgen` tactic is an experimental drop-in replacement for `mvcgen` that will eventually replace it; `set_option experimental.vcgen true` acknowledges its experimental status and silences this warning.",
                    ),
                )?;
            }
            let cfg_stx = crate::util::arg(stx, 1);
            let config: Config = run_tactic_m(m, lean_types::List::nil(), |t| {
                lean_calls::lean::elab::tactic::r#do::vc_gen::basic::elab_config(
                    t,
                    cfg_stx,
                    Config::mk(true, true, true, false, lean_types::Option::none(), true, false, true),
                    true,
                )
            })?;
            warn_ignored_config(m.inner_mut(), &config)?;
            let ctx_scope = lean_calls::lean::elab::tactic::vc_gen::frontend::mk_context(
                m,
                &crate::util::arg(stx, 2),
                goal.clone(),
                false,
            )?;
            let (ctx, scope) = (ctx_scope.fst().clone(), ctx_scope.snd().clone());
            let goal_ty = slean_tactic::meta::tactic::util::get_type(m.inner_mut(), goal)?;
            let Some(prog_ty) = infer_prog_type_q(m.inner_mut(), &goal_ty)? else {
                return slean_tactic::meta::tactic::util::throw_error(
                    m.inner_mut(),
                    m!("vcgen: could not determine the program type of the goal"),
                );
            };
            let frame_procs = lean_calls::lean::elab::tactic::vc_gen::frontend::get_frame_procs_term(m)?;
            let a3 = crate::util::arg(stx, 3);
            let until_pat_q = if lean_calls::init::meta::defs::is_none(&a3) {
                None
            } else {
                Some(elab_until_pattern(m, &prog_ty, &crate::util::arg(&a3, 1))?)
            };
            let a4 = crate::util::arg(stx, 4);
            let frame_db = if lean_calls::init::meta::defs::is_none(&a4) {
                use lean_types::lean::elab::tactic::vc_gen::context::{FrameDB, FrameDBApi};
                FrameDB::mk(
                    lean_calls::lean::meta::discr_tree::basic::empty::<lean_obj::Nat>(),
                    lean_obj::LArray::new(),
                )
            } else {
                lean_calls::lean::elab::tactic::vc_gen::frontend::elab_frame_db(
                    m,
                    prog_ty.clone(),
                    lean_calls::init::prelude::get_args(&crate::util::arg(&a4, 1)),
                )?
            };
            let invariant_alts_q = parse_invariant_map(m, &crate::util::arg(stx, 5))?;
            let hyp_simp_methods = elab_simplifying_assumptions(m.inner_mut(), &crate::util::arg(stx, 6))?;
            let ctx = ctx
                .with_hyp_simp_methods(lean_types::Option::from_option(hyp_simp_methods))
                .with_frame_procs(frame_procs)
                .with_use_jp(config.jp())
                .with_error_on_missing_spec(config.error_on_missing_spec())
                .with_debug(config.debug())
                .with_internalize(config.internalize())
                .with_invariant_alts(invariant_alts_q.clone().unwrap_or_else(
                    lean_types::lean_std::data::hash_map::basic::HashMap::empty,
                ))
                .with_until_pat_q(lean_types::Option::from_option(until_pat_q));
            Ok(ParsedArgs::mk(
                config,
                ctx,
                scope,
                lean_types::Option::from_option(invariant_alts_q),
                frame_db,
            ))
        },
    )
}

/// `evalSymVCGen`: the `vcgen` step inside `sym => …` blocks.
pub fn eval_sym_vcgen(
    t: &mut lean_types::monad::GrindTacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::tactic::vc_gen::driver::{
        Result as DriverResult, ResultApi as DriverResultApi,
    };
    use lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgsApi;
    use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi};
    use lean_types::lean_std::tactic::r#do::syntax::ConfigApi;
    use lean_types::monad::GrindFamily;
    use slean_core::m;
    let goal = lean_calls::lean::elab::tactic::grind::basic::get_main_goal(t)?;
    let args = parse_args(t.inner_mut(), stx, goal.mvar_id())?;
    let (goal2, args2) = (goal.clone(), args.clone());
    let k = Closure::from_monadic_fn::<GrindFamily>(0, move |g, _| {
        let res = lean_calls::lean::elab::tactic::vc_gen::driver::run(
            g,
            goal2.clone(),
            args2.ctx().clone(),
            args2.scope().clone(),
            args2.config().step_limit().clone(),
            args2.frame_db().clone(),
        )
        .map_err(Value::into_obj)?;
        if let Some(alts) = args2.invariant_alts_q().get() {
            let invs: Vec<lean_types::lean::expr::MVarId> =
                res.invariants().iter().cloned().collect();
            let sym = g.inner_mut().inner_mut();
            elab_remaining_invariants(sym, alts, &invs, res.inline_handled_invariants())
                .map_err(Value::into_obj)?;
        }
        Ok(Value::into_obj(res))
    });
    let result: DriverResult =
        lean_calls::lean::elab::tactic::grind::basic::lift_grind_m(t, Value::into_obj(k))?;
    if let Some(frame_stx) = result.unmatched_frames().iter().next() {
        return slean_tactic::calls::throw_error_at(
            t.inner_mut().inner_mut(),
            frame_stx,
            m!("`frames` alternative matched no program in the goal"),
        );
    }
    let invariants: Vec<lean_types::lean::expr::MVarId> = result
        .invariants()
        .iter()
        .filter(|mv| !slean_tactic::meta::tactic::util::is_assigned(t.inner_mut().inner_mut(), mv))
        .cloned()
        .collect();
    let vcs: Vec<Goal> = result.vcs().iter().cloned().collect();
    let k2 = Closure::from_monadic_fn::<GrindFamily>(0, move |g, _| {
        let mut goals = Vec::with_capacity(invariants.len() + vcs.len());
        for mv in invariants.iter() {
            goals.push(
                lean_calls::lean::meta::tactic::grind::main::mk_goal_core(g, mv.clone())
                    .map_err(Value::into_obj)?,
            );
        }
        goals.extend(vcs.iter().cloned());
        Ok(Value::into_obj(lean_types::List::from_vec(goals)))
    });
    let new_goals: lean_types::List<Goal> =
        lean_calls::lean::elab::tactic::grind::basic::lift_grind_m(t, Value::into_obj(k2))?;
    lean_calls::lean::elab::tactic::grind::basic::replace_main_goal(t, new_goals).map(drop)
}

crate::name! {
    KIND_VCGEN_DISCHARGE_GRIND = "Lean.Parser.Tactic.vcgenDischargeGrind",
}

/// `elabVCGenDischarge w?`: the `grind`-mode step of `vcgen … with`; a general tactic is an
/// error.
pub fn elab_vcgen_discharge(
    t: &mut lean_types::monad::TacticM<'_>,
    w_q: Option<&lean_types::init::prelude::Syntax>,
) -> Result<Option<lean_types::init::prelude::Syntax>, lean_types::lean::exception::Exception> {
    use slean_core::m;
    let Some(w) = w_q else {
        return Ok(None);
    };
    if crate::util::name_eq(
        &lean_calls::init::prelude::get_kind(w.clone()),
        KIND_VCGEN_DISCHARGE_GRIND.get(),
    ) {
        return Ok(Some(crate::util::arg(w, 0)));
    }
    let msg = m!(
        "`vcgen … with` expects a `grind`-mode discharging step, not a general tactic",
        slean_data::vocab::message::message_hint_prime(m!(
            "Examples: `vcgen … with finish`, `vcgen … with intro`."
        ))
    );
    lean_calls::lean::elab::tactic::vc_gen::frontend::throw_error_at_tactic::<lean_obj::Obj>(
        t, w, msg,
    )
    .map(|_| None)
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn eval_sym_vcgen(
        t: &mut lean_types::monad::GrindTacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::util::init();
        super::eval_sym_vcgen(t, &stx)
    }

    pub fn run_tactic_m(
        m: &mut lean_types::monad::TermM<'_>,
        x: lean_obj::Obj,
        goals: lean_types::List<lean_types::lean::expr::MVarId>,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::util::init();
        let f = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(x);
        super::run_tactic_m(m, goals, |t| {
            f.call(t, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn parse_args(
        m: &mut lean_types::monad::TermM<'_>,
        stx: lean_types::init::prelude::Syntax,
        goal: lean_types::lean::expr::MVarId,
    ) -> Result<
        lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgs,
        lean_types::lean::exception::Exception,
    > {
        crate::util::init();
        super::parse_args(m, &stx, &goal)
    }

    pub fn with_pattern_elab(
        m: &mut lean_types::monad::TermM<'_>,
        k: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::util::init();
        super::with_pattern_elab(
            m,
            <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k),
        )
    }

    pub fn elab_prog_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<
        lean_types::Prod<lean_obj::LArray<Expr>, lean_types::lean::meta::sym::pattern::Pattern>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::TSyntaxApi;
        crate::util::init();
        let (xs, pat) = super::elab_prog_pattern(m, &prog_ty, p.raw())?;
        use lean_types::ProdApi;
        Ok(lean_types::Prod::new(lean_obj::LArray::from_vec(xs), pat))
    }

    pub fn elab_until_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<lean_types::lean::meta::sym::pattern::Pattern, lean_types::lean::exception::Exception>
    {
        use lean_types::init::prelude::TSyntaxApi;
        crate::util::init();
        super::elab_until_pattern(m, &prog_ty, p.raw())
    }

    pub fn elab_simplifying_assumptions(
        m: &mut MetaM<'_>,
        simp_clause: &lean_types::init::prelude::Syntax,
    ) -> MetaResult<lean_types::Option<lean_types::lean::meta::sym::simp::simp_m::Methods>> {
        crate::util::init();
        super::elab_simplifying_assumptions(m, simp_clause).map(lean_types::Option::from_option)
    }

    pub fn mk_until_pattern(
        m: &mut MetaM<'_>,
        xs: &lean_obj::LArray<Expr>,
        e: &Expr,
    ) -> MetaResult<lean_types::lean::meta::sym::pattern::Pattern> {
        crate::util::init();
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_until_pattern(m, &xs, e)
    }

    pub fn elab_vcgen_discharge(
        t: &mut lean_types::monad::TacticM<'_>,
        w_q: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> Result<
        lean_types::Option<lean_types::init::prelude::TSyntax>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::{TSyntax, TSyntaxApi};
        crate::util::init();
        let w = w_q.get().map(|w| w.raw().clone());
        super::elab_vcgen_discharge(t, w.as_ref())
            .map(|r| lean_types::Option::from_option(r.map(TSyntax::mk)))
    }

    pub fn parse_invariant_map(
        m: &mut lean_types::monad::TermM<'_>,
        stx: &lean_types::init::prelude::Syntax,
    ) -> Result<
        lean_types::Option<
            lean_types::lean_std::data::hash_map::basic::HashMap<
                lean_obj::Nat,
                lean_types::init::prelude::Syntax,
            >,
        >,
        lean_types::lean::exception::Exception,
    > {
        crate::util::init();
        super::parse_invariant_map(m, stx).map(lean_types::Option::from_option)
    }

    pub fn elab_remaining_invariants(
        s: &mut lean_types::monad::SymM<'_>,
        alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            lean_types::init::prelude::Syntax,
        >,
        invariants: &lean_obj::LArray<lean_types::lean::expr::MVarId>,
        inline_handled: lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::util::init();
        let invs: Vec<lean_types::lean::expr::MVarId> = invariants.iter().cloned().collect();
        super::elab_remaining_invariants(s, alts, &invs, &inline_handled)
    }
    use lean_types::Option as LOption;

    pub fn is_wp_monad(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<bool> {
        super::is_wp_monad(m, &mo)
    }

    pub fn warn_ignored_config(
        m: &mut MetaM<'_>,
        config: &lean_types::lean_std::tactic::r#do::syntax::Config,
    ) -> MetaResult<()> {
        super::warn_ignored_config(m, config)
    }

    pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::infer_prog_type_q(
            m, &goal_type,
        )?))
    }
}
