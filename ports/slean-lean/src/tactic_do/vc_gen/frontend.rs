//! `Lean.Elab.Tactic.VCGen.Frontend` (`Lean/Elab/Tactic/VCGen/Frontend.lean`): the `vcgen`
//! tactic's frontend.
//!
//! Stays compiled: the elaborators and argument parsing (built from syntax quotations or over
//! `TermElabM` state: `runTacticM`, `mkContext`, `parseInvariantMap`, `elabFrameDB`,
//! `elabUntilPattern`, `elabVCGen`, …) and the `Sym.Simp` method builders.

use super::util::synth_instance_opt_q;
use super::wp_app::{is_wp_app_q, prog_ty};
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do::util::{app_q4, consume_mdata, get_app_args, get_app_fn, is_const_of};
use crate::tactic_do_name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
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
        crate::core::rt::log::log_warning(
            m,
            crate::core::rt::message::of_text(
                "vcgen: the `leave` config option is currently ignored.",
            ),
        )?;
    }
    if !v.trivial {
        crate::core::rt::log::log_warning(
            m,
            crate::core::rt::message::of_text(
                "vcgen: the `trivial` config option is currently ignored.",
            ),
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The `invariants` clause of `vcgen`.

crate::tactic_do_name! {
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
    use crate::m;
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt;
    let Some(alts_stx) = crate::tactic_do::util::get_optional_q(stx) else {
        return Ok(None);
    };
    let kw = crate::tactic_do::util::arg(&alts_stx, 0);
    if crate::tactic_do::util::is_of_kind(&alts_stx, FE_INVARIANT_ALTS.get())
        && crate::tactic_do::util::is_of_kind(&kw, FE_INVARIANTS_KW.get())
        && crate::tactic_do::util::is_of_kind(
            &crate::tactic_do::util::arg(&kw, 0),
            &token_invariants_q(),
        )
    {
        crate::core::rt::log::log_warning_at(
            m,
            &kw,
            crate::core::rt::message::of_text(
                "Invariant suggestions have not been ported from `mvcgen` and the feature is slated for removal. If you found the old feature useful, send Sebastian Graf a message.",
            ),
        )?;
    }
    if !crate::tactic_do::util::is_of_kind(&alts_stx, FE_INVARIANT_ALTS.get()) {
        return Ok(None);
    }
    let alts = crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(&alts_stx, 1));
    if alts.is_empty() {
        return Ok(Some(HashMap::empty()));
    }
    let mut map: HashMap<lean_obj::Nat, lean_types::init::prelude::Syntax> = HashMap::empty();
    let mut dot_or_case: Option<bool> = None;
    for (i, alt) in alts.iter().enumerate() {
        if crate::tactic_do::util::is_of_kind(alt, FE_INVARIANT_DOT_ALT.get())
            && crate::tactic_do::util::is_of_kind(
                &crate::tactic_do::util::arg(alt, 0),
                FE_CDOT_TK.get(),
            )
        {
            if dot_or_case == Some(false) {
                return crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(
                    m,
                    alt,
                    m!("Alternation between labelled and bulleted invariants is not supported."),
                )
                .map(|_| None);
            }
            dot_or_case = Some(true);
            map = map.insert(lean_obj::Nat::small(i + 1), alt.clone());
        } else if crate::tactic_do::util::is_of_kind(alt, FE_INVARIANT_CASE_ALT.get())
            && crate::tactic_do::util::is_of_kind(
                &crate::tactic_do::util::arg(alt, 1),
                FE_CASE_ARG.get(),
            )
        {
            if dot_or_case == Some(true) {
                return crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(
                    m,
                    alt,
                    m!("Alternation between labelled and bulleted invariants is not supported."),
                )
                .map(|_| None);
            }
            dot_or_case = Some(false);
            let tag = crate::tactic_do::util::arg(&crate::tactic_do::util::arg(alt, 1), 0);
            let n_q = if crate::tactic_do::util::is_of_kind(&tag, FE_BINDER_IDENT.get())
                && crate::tactic_do::util::is_of_kind(
                    &crate::tactic_do::util::arg(&tag, 0),
                    FE_IDENT.get(),
                ) {
                let id = slean_init::core_data::init::prelude::syntax_get_id(
                    &crate::tactic_do::util::arg(&tag, 0),
                );
                atomic_name_str(&id).and_then(|s| inv_label_index(&s))
            } else {
                // positional fallback
                Some(i + 1)
            };
            let Some(n) = n_q else {
                return crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(
                    m,
                    &tag,
                    crate::core::rt::message::of_text(
                        "Could not parse invariant label; expected `inv<n>`.",
                    ),
                )
                .map(|_| None);
            };
            if map.contains(&lean_obj::Nat::small(n)) {
                return crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(
                    m,
                    &tag,
                    crate::core::rt::message::of_text(&format!(
                        "Duplicate invariant alternative for `inv{n}`."
                    )),
                )
                .map(|_| None);
            }
            map = map.insert(lean_obj::Nat::small(n), alt.clone());
        } else {
            return crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(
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
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::hash_set::HashSetExt;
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
        crate::tactic_do::vc_gen::driver::exports::elab_invariant(s, alts, &n, inv.clone())?;
    }
    let entries: Vec<(lean_obj::Nat, lean_types::init::prelude::Syntax)> =
        alts.fold(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    for (n, alt) in entries {
        if !handled.contains(&n) {
            crate::core::rt::log::log_warning_at(
                s,
                &alt,
                crate::core::rt::message::of_text(&format!(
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
    let pattern = slean_leanobj::abstract_::abstract_(e, &xs_arr);
    let mut var_types = Vec::with_capacity(xs.len());
    for (i, x) in xs.iter().enumerate() {
        let ty = m.infer_type(x.clone())?;
        var_types.push(slean_leanobj::abstract_::abstract_range(
            &ty,
            &lean_obj::Nat::small(i),
            &xs_arr,
        ));
    }
    let mut fn_infos = AssocList::nil();
    for decl_name in crate::data::util::fold_consts::get_used_constants(pattern.clone()).iter() {
        if let Some(info) =
            crate::sym::proof_inst_info::mk_proof_inst_info_q(m, decl_name.clone())?.get()
        {
            fn_infos = AssocList::cons(decl_name.clone(), info.clone(), fn_infos);
        }
    }
    let var_infos_q = crate::sym::proof_inst_info::mk_proof_inst_arg_info_q(m, xs)?;
    Ok(Pattern::mk(
        lean_types::List::nil(),
        lean_obj::LArray::from_vec(var_types),
        var_infos_q,
        pattern,
        fn_infos,
        lean_types::Option::none(),
    ))
}

type SimprocFn = std::rc::Rc<
    dyn Fn(
        &mut lean_types::monad::SimpM<'_>,
        Expr,
    )
        -> crate::meta::imports::MetaResult<lean_types::lean::meta::sym::simp::simp_m::Result>,
>;

/// `f >> g` for simprocs (`Simproc.andThen`, `Lean/Meta/Sym/Simp/Simproc.lean`): `g` after `f`
/// unless `f` is done, its context dependence carried over.
fn simproc_and_then(f: SimprocFn, g: SimprocFn) -> SimprocFn {
    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
    std::rc::Rc::new(move |d, e1| {
        let r = f(d, e1.clone())?;
        match r.view() {
            ResultView::Step { done: true, .. } | ResultView::Rfl { done: true, .. } => Ok(r),
            ResultView::Rfl {
                done: false,
                context_dependent: cd1,
            } => {
                let r2 = g(d, e1)?;
                let r2_cd = match r2.view() {
                    ResultView::Rfl {
                        context_dependent, ..
                    }
                    | ResultView::Step {
                        context_dependent, ..
                    } => context_dependent,
                    _ => false,
                };
                Ok(if cd1 && !r2_cd {
                    crate::sym::simp::simp_m::result_with_context_dependent(r2)
                } else {
                    r2
                })
            }
            ResultView::Step {
                e_prime,
                proof,
                done: false,
                context_dependent: cd1,
            } => {
                let (e2, h1) = (e_prime.clone(), proof.clone());
                let r2 = g(d, e2.clone())?;
                crate::sym::simp::result::mk_eq_trans_result(
                    d.inner_mut().inner_mut(),
                    &e1,
                    e2,
                    h1,
                    &r2,
                    cd1,
                )
            }
            _ => Ok(r),
        }
    })
}

/// `thms.rewrite Sym.Simp.dischargeSimpSelf` as a simproc.
fn theorems_rewrite_simproc(
    thms: lean_types::lean::meta::sym::simp::theorems::Theorems,
) -> SimprocFn {
    use lean_obj::Value;
    std::rc::Rc::new(move |d, e| {
        let discharge = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::SimpFamily>(
            1,
            |d, args| {
                crate::sym::simp::discharger::discharge_simp_self(
                    d,
                    <Expr as Value>::from_obj(args[0].clone()),
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            },
        );
        crate::sym::simp::rewrite::entry_theorems_rewrite(d, &thms, discharge.into_obj(), e)
    })
}

/// A simproc as the `Sym.Simp.Simproc` closure the methods carry.
fn simproc_closure(f: SimprocFn) -> lean_obj::Obj {
    use lean_obj::Value;
    lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::SimpFamily>(
        1,
        move |d, args| {
            f(d, <Expr as Value>::from_obj(args[0].clone()))
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    )
    .into_obj()
}

/// `vcgen`'s simp methods over the theorems `thms`: `pre := Sym.Simp.beta >> Sym.Simp.reduceProj >>
/// Sym.Simp.reduceControl`, `post := Sym.Simp.evalGround >> thms.rewrite
/// Sym.Simp.dischargeSimpSelf`.
fn vcgen_simp_methods(
    thms: lean_types::lean::meta::sym::simp::theorems::Theorems,
) -> lean_types::lean::meta::sym::simp::simp_m::Methods {
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
    use lean_types::lean::meta::sym::simp::simp_m::{Methods, MethodsApi};
    let beta: SimprocFn = std::rc::Rc::new(|d, e| crate::sym::simp::reduce::beta(d, e));
    let reduce_proj: SimprocFn =
        std::rc::Rc::new(|d, e| crate::sym::simp::reduce::reduce_proj(d, e));
    let reduce_control: SimprocFn =
        std::rc::Rc::new(|d, e| crate::sym::simp::control_flow::reduce_control(d, e));
    let pre = simproc_and_then(simproc_and_then(beta, reduce_proj), reduce_control);
    // `evalGround`'s default configuration.
    let cfg = EvalStepConfig::mk(lean_obj::Nat::small(255), lean_obj::Nat::small(65536), true);
    let eval_ground: SimprocFn =
        std::rc::Rc::new(move |d, e| crate::sym::simp::eval_ground::eval_ground_core(d, &cfg, e));
    let post = simproc_and_then(eval_ground, theorems_rewrite_simproc(thms));
    Methods::mk(simproc_closure(pre), simproc_closure(post))
}

/// `Term.resolveId? term (withInfo := true) <|> Term.elabCDotFunctionAlias? ⟨term⟩`, the first under
/// `Term.withoutCheckDeprecated` when `without_check_deprecated`.
fn resolve_id_or_cdot_alias(
    m: &mut lean_types::monad::TermM<'_>,
    term: &lean_types::init::prelude::Syntax,
    without_check_deprecated: bool,
) -> Result<lean_types::Option<Expr>, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};
    let saved = crate::meta::basic_state::exports::save_state(m.inner_mut())?;
    let resolve = |m: &mut lean_types::monad::TermM<'_>| {
        crate::elab::term::term_elab_m::resolve_id_q(
            m,
            term.clone(),
            lean_obj::LString::new("term"),
            true,
        )
    };
    let r = if without_check_deprecated {
        crate::elab::term::term_elab_m::without_check_deprecated(m, resolve)
    } else {
        resolve(m)
    };
    match r {
        Ok(r) => Ok(r),
        Err(e) => {
            if crate::env::exception::is_interrupt(&e) || crate::env::core_m::is_runtime(e.clone())
            {
                return Err(e);
            }
            crate::meta::basic_state::exports::saved_state_restore(m.inner_mut(), saved)?;
            crate::elab::builtin_notation::elab_cdot_function_alias_q(m, TSyntax::mk(term.clone()))
        }
    }
}

/// `elabProofArg term`: a term of a `[...]` argument list elaborated once, as `simp` does: the
/// proof with its metavariables abstracted, and the level parameters that the abstraction
/// introduces; `none` when it elaborates to a `sorry`.
pub fn elab_proof_arg(
    m: &mut lean_types::monad::TermM<'_>,
    term: &lean_types::init::prelude::Syntax,
) -> Result<
    Option<(lean_obj::LArray<lean_types::init::prelude::Name>, Expr)>,
    lean_types::lean::exception::Exception,
> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::ProdApi;
    let term2 = term.clone();
    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
        with_ref_term(m, &term2, |m| elab_spec_term(m, &term2))
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let r: lean_types::Option<
        lean_types::Prod<lean_obj::LArray<lean_types::init::prelude::Name>, Expr>,
    > = ::lean_obj::retype(
        crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(
            m,
            Value::into_obj(k),
        )?,
    );
    Ok(r.get().map(|p| (p.fst().clone(), p.snd().clone())))
}

crate::tactic_do_name! {
    KIND_SIMP_ERASE_T = "Lean.Parser.Tactic.simpErase",
    KIND_SIMP_STAR_T = "Lean.Parser.Tactic.simpStar",
    KIND_SIMP_LEMMA_T = "Lean.Parser.Tactic.simpLemma",
}

/// `elabSimpTheorems args`: the theorems of `vcgen`'s simp set: the `@[vcgen_simp]` theorems and the
/// arguments `args` of the `simp [...]` clause (a theorem or definition name, a local hypothesis, a
/// proof term, or `*` for every local hypothesis that is a proposition).
pub fn elab_simp_theorems(
    m: &mut lean_types::monad::TermM<'_>,
    args: &[lean_types::init::prelude::Syntax],
) -> Result<
    lean_types::lean::meta::sym::simp::theorems::Theorems,
    lean_types::lean::exception::Exception,
> {
    use crate::m;
    let ext = crate::lean_globals::lean::elab::tactic::vc_gen::simp_attr::VCGEN_SIMP_EXT
        .get()
        .clone();
    let mut thms = crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        m.inner_mut().inner_mut(),
        &ext,
    )?;
    for arg in args {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(arg.clone());
        if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_ERASE_T.get()) {
            return crate::elab::log::term_throw_error_at(
                m,
                arg,
                m!("`vcgen simp [...]` cannot erase a theorem"),
            );
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_STAR_T.get()) {
            let fvars = crate::tactic::meta::tactic::util::get_prop_hyps(m.inner_mut())?;
            for fvar in fvars.iter() {
                let e = crate::data::vocab::expr::mk_fvar(fvar.clone());
                let thm = crate::sym::simp::theorems::mk_theorem_from_expr(m.inner_mut(), &e)?;
                thms = crate::sym::simp::theorems::theorems_insert(thms, thm);
            }
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_LEMMA_T.get()) {
            if !(slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(arg, 0),
            ) && slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(arg, 1),
            )) {
                return crate::elab::log::term_throw_error_at(
                    m,
                    arg,
                    m!("`vcgen simp [...]` takes no `←`, `↑` or `↓` modifier"),
                );
            }
            let term = crate::tactic_do::util::arg(arg, 2);
            let resolved = resolve_id_or_cdot_alias(m, &term, false)?;
            match resolved.get().map(|e| e.view()) {
                Some(ExprView::Const { decl_name, .. }) => {
                    let decl_name = decl_name.clone();
                    for thm in crate::sym::simp::theorems::mk_theorems_from_decl(
                        m.inner_mut(),
                        &decl_name,
                    )?
                    .iter()
                    {
                        thms = crate::sym::simp::theorems::theorems_insert(thms, thm.clone());
                    }
                }
                Some(ExprView::Fvar { fvar_id }) => {
                    let e = crate::data::vocab::expr::mk_fvar(fvar_id.clone());
                    let thm = crate::sym::simp::theorems::mk_theorem_from_expr(m.inner_mut(), &e)?;
                    thms = crate::sym::simp::theorems::theorems_insert(thms, thm);
                }
                _ => {
                    let Some((level_params, proof)) = elab_proof_arg(m, &term)? else {
                        continue;
                    };
                    if !level_params.is_empty() {
                        return crate::elab::log::term_throw_error_at(
                            m,
                            &term,
                            m!("`vcgen simp [...]` takes no universe-polymorphic proof term"),
                        );
                    }
                    let thm =
                        crate::sym::simp::theorems::mk_theorem_from_expr(m.inner_mut(), &proof)?;
                    thms = crate::sym::simp::theorems::theorems_insert(thms, thm);
                }
            }
        } else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
    }
    Ok(thms)
}

crate::tactic_do_name! {
    STD_WP_TRIPLE_INTRO = "Std.WP.Triple.intro",
    STD_DO_TRIPLE = "Std.Do.Triple",
    STD_DO_SPRED_ENTAILS = "Std.Do.SPred.entails",
    STD_TACTIC_DO_MGOAL_ENTAILS = "Std.Tactic.Do.MGoalEntails",
}

/// `checkStdWPGoal goal`: an error naming the fix when the goal belongs to the `Std.Do` program
/// logic, or when the environment lacks the `Std.WP` theory that `vcgen` works with.
pub fn check_std_wp_goal(
    m: &mut MetaM<'_>,
    goal: &lean_types::lean::expr::MVarId,
) -> MetaResult<()> {
    use crate::m;
    let has_std_wp =
        crate::env::environment::contains(m.env(), STD_WP_TRIPLE_INTRO.get().clone(), false);
    let ty = crate::tactic::meta::tactic::util::get_type(m, goal)?;
    let is_std_do = m.with_reducible(|m| {
        m.forall_telescope_reducing(ty, false, false, |_, _, body| {
            let body = crate::tactic_do::util::consume_mdata(&body);
            let head = crate::tactic_do::util::get_app_fn(&body);
            Ok(
                crate::tactic_do::util::is_const_of(head, STD_DO_TRIPLE.get())
                    || crate::tactic_do::util::is_const_of(head, STD_DO_SPRED_ENTAILS.get())
                    || crate::tactic_do::util::is_const_of(head, STD_TACTIC_DO_MGOAL_ENTAILS.get()),
            )
        })
    })?;
    if is_std_do {
        let import_hint = if has_std_wp {
            m!("")
        } else {
            m!("add `import Std.WP` and ")
        };
        let hint = crate::data::vocab::message::message_hint_prime(m!(
            "To use `vcgen`, ",
            import_hint,
            "restate the goal and its specifications with the definitions from `Std.WP`, such as `Std.WP.Triple`."
        ));
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            m!(
                "vcgen: the goal is stated in the `Std.Do` program logic, but `vcgen` works on `Std.WP` triples",
                hint
            ),
        );
    }
    if !has_std_wp {
        let hint = crate::data::vocab::message::message_hint_prime(m!("Add `import Std.WP`."));
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            m!("vcgen: the `Std.WP` program logic is not available", hint),
        );
    }
    Ok(())
}

/// `withRef ref k` at `TermElabM`.
fn with_ref_term<R>(
    m: &mut lean_types::monad::TermM<'_>,
    r: &lean_types::init::prelude::Syntax,
    k: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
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
    let outer = Closure::from_monadic_fn_local::<TermFamily>(0, move |m, _| {
        let ctx = m.ctx().clone().with_ignore_tc_failures(true);
        let k2 = k.clone();
        m.with_ctx(&ctx, |m| {
            crate::elab::term::term_elab_m::without_err_to_sorry_imp(
                m,
                lean_obj::Value::into_obj(k2),
            )
            .map_err(lean_obj::Value::into_obj)
        })
    });
    crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(
        m,
        lean_obj::Value::into_obj(outer),
    )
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
    let expected_ty = if crate::data::vocab::expr::is_arrow(&pty) {
        let t = crate::meta::meta_basic::mk_fresh_type_mvar(
            m.inner_mut(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            lean_types::init::prelude::Name::anonymous(),
        );
        Expr::app(prog_ty.clone(), t)
    } else {
        prog_ty.clone()
    };
    let e = crate::elab::term::term_elab_m::elab_term(
        m,
        p.clone(),
        lean_types::Option::some(expected_ty),
        true,
        true,
    )?;
    let e = m.inner_mut().instantiate_mvars(e);
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    // `{}`: the empty `CollectMVars.State`.
    let st = crate::data::util::collect_mvars::collect_mvars(
        lean_obj::Value::from_obj(crate::data::util::collect_mvars::inst_inhabited_state()),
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
    let k = Closure::from_monadic_fn_local::<TermFamily>(0, move |m, _| {
        with_ref_term(m, &p, |m| elab_prog_pattern(m, &prog_ty, &p))
            .map(|(_, pat)| lean_obj::Value::into_obj(pat))
            .map_err(lean_obj::Value::into_obj)
    });
    let r = with_pattern_elab(m, k)?;
    Ok(<lean_types::lean::meta::sym::pattern::Pattern as lean_obj::Value>::from_obj(r))
}

crate::tactic_do_name! {
    KIND_SIMP_ERASE_V = "Lean.Parser.Tactic.simpErase",
    KIND_SIMP_LEMMA_V = "Lean.Parser.Tactic.simpLemma",
    KIND_SIMP_STAR_V = "Lean.Parser.Tactic.simpStar",
}

/// `mkContext lemmas goal ignoreStarArg`: `vcgen`'s `[...]` arguments split into spec theorems
/// (inserted or erased in the registered database) and simp lemmas (a simp set from which
/// equational specs are added), and the context and scope built from them.
pub fn mk_context(
    m: &mut lean_types::monad::TermM<'_>,
    lemmas: &lean_types::init::prelude::Syntax,
    goal: &lean_types::lean::expr::MVarId,
    ignore_star_arg: bool,
) -> Result<
    (
        lean_types::lean::elab::tactic::vc_gen::context::Context,
        lean_types::lean::elab::tactic::vc_gen::context::Scope,
    ),
    lean_types::lean::exception::Exception,
> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::ProdApi;
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::elab::tactic::r#do::attr::{
        VCGenSpecAttrSpecProof, VCGenSpecAttrSpecProofApi, VCGenSpecAttrSpecTheorem,
        VCGenSpecAttrSpecTheoremApi, VCGenSpecAttrSpecTheorems,
    };
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::elab::tactic::vc_gen::context::{
        Context as VContext, ContextApi as VContextApi, Scope, ScopeApi,
    };
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{FrameProcs, FrameProcsApi};
    use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi, SimpTheorem};
    use lean_types::lean::meta::tactic::simp::types::ContextApi as SimpContextApi;
    use slean_rt::containers::hash_map::HashMapExt;
    let mut spec_thms: VCGenSpecAttrSpecTheorems =
        crate::tactic_do::do_::attr::get_spec_theorems(m.inner_mut().inner_mut());
    let mut simp_stuff: Vec<Syntax> = Vec::new();
    let mut simp_term_thms: Vec<SimpTheorem> = Vec::new();
    let mut star_arg = false;
    let explicit_prio = crate::tactic_do::do_::attr::explicit_spec_prio();
    let default_prio = lean_obj::Nat::small(1000);
    let is_runtime_like = |e: &lean_types::lean::exception::Exception| {
        crate::env::exception::is_interrupt(e) || crate::env::core_m::is_runtime(e.clone())
    };
    for a in slean_init::core_data::init::meta::defs::syntax_get_sep_args(
        &crate::tactic_do::util::arg(lemmas, 1),
    )
    .iter()
    {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(a.clone());
        if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_ERASE_V.get()) {
            let before = spec_thms.clone();
            let r: lean_types::Prod<VCGenSpecAttrSpecTheorems, lean_types::Boxed<bool>> =
                lean_obj::except::try_catch(
                    m,
                    |m| {
                        let mut st = before.clone();
                        let mut erased = false;
                        let id = crate::tactic_do::util::arg(a, 1);
                        let local =
                            crate::elab::term::term_elab_m::is_local_ident_q(m, id.clone())?;
                        match local.get() {
                        Some(e) => {
                            let fvar_id = crate::data::vocab::expr::fvar_id_bang(e);
                            if let Some(thm) = crate::tactic_do::do_::attr::mk_spec_theorem_from_local(m.inner_mut(), &fvar_id, &default_prio)? {
                                st = crate::tactic_do::do_::attr::spec_theorems_erase(st, thm.proof().clone());
                                erased = true;
                            }
                        }
                        None => {
                            match crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                                m.inner_mut().inner_mut(),
                                id.clone(),
                                lean_types::Option::none(),
                            ) {
                                Ok(decl_name) => {
                                    for proof in crate::tactic_do::do_::attr::spec_erase_proofs(m.inner_mut(), &decl_name)? {
                                        st = crate::tactic_do::do_::attr::spec_theorems_erase(st, proof);
                                        erased = true;
                                    }
                                }
                                Err(e) if is_runtime_like(&e) => return Err(e),
                                Err(_) => {
                                    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                                        &slean_init::core_data::init::prelude::syntax_get_id(&id),
                                    );
                                    return crate::core::rt::monad_env::throw_unknown_constant_at(m, &id, n);
                                }
                            }
                        }
                    }
                        Ok(lean_types::Prod::new(st, lean_types::Boxed::new(erased)))
                    },
                    |_m, _e| {
                        Ok(lean_types::Prod::new(
                            before.clone(),
                            lean_types::Boxed::new(false),
                        ))
                    },
                )?;
            spec_thms = r.fst().clone();
            if !r.snd().get() {
                simp_stuff.push(a.clone());
            }
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_LEMMA_V.get()) {
            if !(slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(a, 0),
            ) && slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(a, 1),
            )) {
                simp_stuff.push(a.clone());
                continue;
            }
            let term = crate::tactic_do::util::arg(a, 2);
            // Deprecated constants are reported below if they are used as a spec, and by `simp`
            // otherwise.
            let resolved = resolve_id_or_cdot_alias(m, &term, true)?;
            match resolved.get().map(|e| e.view()) {
                Some(ExprView::Const { decl_name, .. }) => {
                    let decl_name = decl_name.clone();
                    let r: lean_types::Option<VCGenSpecAttrSpecTheorem> =
                        lean_obj::except::try_catch(
                            m,
                            |m| {
                                crate::tactic_do::do_::attr::mk_spec_theorem_from_const(
                                    m.inner_mut(),
                                    &decl_name,
                                    &explicit_prio,
                                )
                                .map(lean_types::Option::from_option)
                            },
                            |_m, _e| Ok(lean_types::Option::none()),
                        )?;
                    match r.get().cloned() {
                        Some(thm) => {
                            spec_thms =
                                crate::tactic_do::do_::attr::spec_theorems_insert(spec_thms, thm);
                            with_ref_term(m, &term, |m| {
                                crate::elab::term::term_elab_m::check_deprecated_core(
                                    m,
                                    decl_name.clone(),
                                    lean_types::lean::linter::deprecated::DeprecationHint::ident(),
                                )
                            })?;
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                Some(ExprView::Fvar { fvar_id }) => {
                    let fvar_id = fvar_id.clone();
                    let r: lean_types::Option<VCGenSpecAttrSpecTheorem> =
                        lean_obj::except::try_catch(
                            m,
                            |m| {
                                crate::tactic_do::do_::attr::mk_spec_theorem_from_local(
                                    m.inner_mut(),
                                    &fvar_id,
                                    &explicit_prio,
                                )
                                .map(lean_types::Option::from_option)
                            },
                            |_m, _e| Ok(lean_types::Option::none()),
                        )?;
                    match r.get().cloned() {
                        Some(thm) => {
                            spec_thms =
                                crate::tactic_do::do_::attr::spec_theorems_insert(spec_thms, thm)
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                _ => {
                    if let Some((level_params, proof)) = elab_proof_arg(m, &term)? {
                        match crate::tactic_do::do_::attr::mk_spec_theorem_from_stx(
                            m.inner_mut(),
                            &term,
                            &proof,
                            &explicit_prio,
                        )? {
                            Some(thm) => {
                                spec_thms = crate::tactic_do::do_::attr::spec_theorems_insert(
                                    spec_thms, thm,
                                )
                            }
                            None => {
                                let id = m.inner_mut().mk_fresh_id();
                                let thms = crate::simp::simp_theorems::exports::mk_simp_theorem_from_expr(
                                    m.inner_mut(),
                                    Origin::stx(id, a.clone()),
                                    level_params,
                                    proof,
                                    false,
                                    true,
                                    lean_obj::Nat::small(1000),
                                    crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG.get().clone(),
                                )?;
                                simp_term_thms.extend(thms.iter().cloned());
                            }
                        }
                    }
                }
            }
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_STAR_V.get()) {
            star_arg = true;
            simp_stuff.push(a.clone());
        } else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
    }
    let core_ctx = m.inner().inner().ctx().clone();
    let stx = crate::tactic_do::do_::vc_gen::basic::mk_simp_call_stx_at(&core_ctx, &simp_stuff);
    let pure_empty = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |_c, _| {
        Ok(Value::into_obj(
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT.get().clone(),
        ))
    });
    let res = run_tactic_m(m, lean_types::List::from_vec(vec![goal.clone()]), |t| {
        crate::tactic::elab::tactic::simp::exports::mk_simp_context(
            t,
            &stx,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
            ignore_star_arg,
            Value::into_obj(pure_empty),
        )
    })?;
    let mut simp_thms = res
        .ctx()
        .simp_theorems()
        .iter()
        .next()
        .cloned()
        .unwrap_or_else(|| crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT.get().clone());
    for thm in simp_term_thms {
        simp_thms = crate::simp::simp_theorems::exports::add_simp_theorem(simp_thms, thm);
    }
    if star_arg && !ignore_star_arg {
        let fvars = crate::tactic::meta::tactic::util::get_prop_hyps(m.inner_mut())?;
        let star_prio = crate::tactic_do::do_::attr::star_spec_prio();
        for fvar in fvars.iter() {
            if crate::tactic_do::do_::attr::spec_theorems_is_erased(
                &spec_thms,
                &VCGenSpecAttrSpecProof::local(fvar.clone()),
            ) {
                continue;
            }
            let r: lean_types::Option<VCGenSpecAttrSpecTheorem> = lean_obj::except::try_catch(
                m,
                |m| {
                    crate::tactic_do::do_::attr::mk_spec_theorem_from_local(
                        m.inner_mut(),
                        fvar,
                        &star_prio,
                    )
                    .map(lean_types::Option::from_option)
                },
                |_m, _e| Ok(lean_types::Option::none()),
            )?;
            if let Some(thm) = r.get().cloned() {
                spec_thms = crate::tactic_do::do_::attr::spec_theorems_insert(spec_thms, thm);
            }
        }
    }
    let backward_rules =
        crate::tactic_do::vc_gen::context::exports::mk_backward_rules(m.inner_mut())?;
    let all_spec_thms = crate::tactic_do::vc_gen::spec_db::exports::add_simp_specs(
        m.inner_mut(),
        spec_thms,
        &simp_thms,
    )?;
    let rintros = super::r_intro_attr::get_rintros(m.inner_mut())?;
    let ctx = VContext::mk(
        backward_rules,
        FrameProcs::mk(lean_types::lean_std::data::hash_map::basic::HashMap::empty()),
        rintros,
        lean_types::Option::none(),
        crate::lean_globals::lean::meta::sym::simp::simp_m::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone(),
        false,
        true,
        false,
        true,
        lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
        lean_types::Option::none(),
    );
    let scope = Scope::mk(
        all_spec_thms,
        lean_types::Option::none(),
        lean_obj::Nat::small(0),
        // `joinPoints := {}`: the empty tree map, `Impl.leaf`.
        lean_obj::Obj::boxed(1),
    );
    Ok((ctx, scope))
}

/// The term-argument case of `mkContext`: `term` elaborated (no postponing, stuck instances
/// ignored); `none` when it has a synthetic `sorry`, else its η-reduced value with its
/// metavariables abstracted into level parameters.
fn elab_spec_term(
    m: &mut lean_types::monad::TermM<'_>,
    term: &lean_types::init::prelude::Syntax,
) -> Result<
    lean_types::Option<lean_types::Prod<lean_obj::LArray<lean_types::init::prelude::Name>, Expr>>,
    lean_types::lean::exception::Exception,
> {
    use lean_types::ProdApi;
    use lean_types::lean::meta::basic::AbstractMVarsResultApi;
    let e = crate::elab::term::term_elab_m::elab_term(
        m,
        term.clone(),
        lean_types::Option::none(),
        true,
        true,
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
        true,
    )?;
    let e = m.inner_mut().instantiate_mvars(e);
    if crate::data::util::sorry::has_synthetic_sorry(&e) {
        return Ok(lean_types::Option::none());
    }
    let e = crate::data::vocab::expr3::eta(e);
    if crate::data::vocab::expr::has_mvar(&e) {
        let r = crate::meta::abstract_mvars::exports::abstract_mvars(m.inner_mut(), e, true)?;
        Ok(lean_types::Option::some(lean_types::Prod::new(
            r.param_names().clone(),
            r.expr().clone(),
        )))
    } else {
        Ok(lean_types::Option::some(lean_types::Prod::new(
            lean_obj::LArray::new(),
            e,
        )))
    }
}

crate::tactic_do_name! {
    KIND_FRAME_ALT = "Lean.Parser.Tactic.frameAlt",
    KIND_IDENT = "ident",
    KIND_BINDER_IDENT = "Lean.binderIdent",
    KIND_SYNTHETIC_HOLE = "Lean.Parser.Term.syntheticHole",
    KIND_HOLE = "Lean.Parser.Term.hole",
    KIND_APP = "Lean.Parser.Term.app",
    KIND_NULL_NODE = "null",
    TRACE_VCGEN = "Elab.Tactic.Do.vcgen",
}

/// `elabFrameDB progTy alts`: the `frames` database: each alternative's program pattern (its head
/// applied to `?x` for a named binder `x` and `_` otherwise) elaborated at `progTy`, keyed in a
/// discrimination tree to its index.
pub fn elab_frame_db(
    m: &mut lean_types::monad::TermM<'_>,
    prog_ty: &Expr,
    alts: &[lean_types::init::prelude::Syntax],
) -> Result<
    lean_types::lean::elab::tactic::vc_gen::context::FrameDB,
    lean_types::lean::exception::Exception,
> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    let (prog_ty, alts) = (prog_ty.clone(), alts.to_vec());
    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |m, _| {
        elab_frame_db_body(m, &prog_ty, &alts)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let r = with_pattern_elab(m, k)?;
    Ok(<lean_types::lean::elab::tactic::vc_gen::context::FrameDB as Value>::from_obj(r))
}

/// The body of `elabFrameDB` (under `withPatternElab`).
fn elab_frame_db_body(
    m: &mut lean_types::monad::TermM<'_>,
    prog_ty: &Expr,
    alts: &[lean_types::init::prelude::Syntax],
) -> Result<
    lean_types::lean::elab::tactic::vc_gen::context::FrameDB,
    lean_types::lean::exception::Exception,
> {
    use crate::core::rt::trace::trace;
    use crate::m;
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, Syntax};
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    use lean_types::lean::elab::tactic::vc_gen::context::{
        FrameDB, FrameDBApi, FrameEntry, FrameEntryApi,
    };
    use lean_types::lean::meta::sym::pattern::PatternApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mut tree = ::lean_obj::retype(crate::meta::discr_tree::basic::exports::empty());
    let mut entries: Vec<FrameEntry> = Vec::new();
    for (i, alt) in alts.iter().enumerate() {
        let head = crate::tactic_do::util::arg(alt, 1);
        if !crate::tactic_do::util::is_of_kind(alt, KIND_FRAME_ALT.get())
            || !crate::tactic_do::util::is_of_kind(&head, KIND_IDENT.get())
        {
            return crate::core::rt::monad_env::throw_error_at(
                m,
                alt,
                m!("Expected a `frames` alternative `| f a _ c => frame`."),
            );
        }
        let args = crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(alt, 2));
        let frame = crate::tactic_do::util::arg(alt, 4);
        let r = m.inner().inner().ctx().r#ref().clone();
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
        let arg_terms: Vec<Syntax> = args
            .iter()
            .map(|a| {
                let x = crate::tactic_do::util::arg(a, 0);
                if crate::tactic_do::util::is_of_kind(a, KIND_BINDER_IDENT.get())
                    && crate::tactic_do::util::is_of_kind(&x, KIND_IDENT.get())
                {
                    Syntax::node(
                        SourceInfo::none(),
                        KIND_SYNTHETIC_HOLE.get().clone(),
                        lean_obj::LArray::from_vec(vec![
                            Syntax::atom(SourceInfo::none(), lean_obj::LString::new("?")),
                            x,
                        ]),
                    )
                } else {
                    Syntax::node(
                        info.clone(),
                        KIND_HOLE.get().clone(),
                        lean_obj::LArray::from_vec(vec![Syntax::atom(
                            info.clone(),
                            lean_obj::LString::new("_"),
                        )]),
                    )
                }
            })
            .collect();
        let prog_pat = Syntax::node(
            info.clone(),
            KIND_APP.get().clone(),
            lean_obj::LArray::from_vec(vec![
                head.clone(),
                Syntax::node(
                    info.clone(),
                    KIND_NULL_NODE.get().clone(),
                    lean_obj::LArray::from_vec(arg_terms),
                ),
            ]),
        );
        let (xs, pat) = with_ref_term(m, alt, |m| elab_prog_pattern(m, prog_ty, &prog_pat))?;
        let mut var_names = Vec::with_capacity(xs.len());
        for x in &xs {
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(x);
            let decl = m.inner_mut().get_mvar_decl(&mvar_id)?;
            let nm = decl.user_name().clone();
            var_names.push(if crate::data::data::name::is_anonymous(&nm) {
                lean_types::Option::none()
            } else {
                lean_types::Option::some(nm)
            });
        }
        let idx = lean_obj::Nat::small(i);
        entries.push(FrameEntry::mk(
            pat.clone(),
            lean_obj::LArray::from_vec(var_names),
            frame,
            idx.clone(),
            false,
        ));
        tree = insert_pattern_nat(tree, pat.clone(), idx);
        trace(m, TRACE_VCGEN.get(), || {
            m!("`frames` pattern elaborated to ", pat.pattern().clone())
        })?;
    }
    Ok(FrameDB::mk(tree, lean_obj::LArray::from_vec(entries)))
}

crate::tactic_do_name! {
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
/// `invariants`, `simp [...]`) parsed in `goal`'s context, after `checkStdWPGoal`.
pub fn parse_args(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    goal: &lean_types::lean::expr::MVarId,
) -> Result<
    lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgs,
    lean_types::lean::exception::Exception,
> {
    use crate::m;
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi as VCGenContextApi;
    use lean_types::lean::elab::tactic::vc_gen::frontend::{ParsedArgs, ParsedArgsApi};
    use lean_types::lean_std::tactic::r#do::syntax::{Config, ConfigApi};
    use slean_rt::containers::hash_map::HashMapExt;
    let mctx = m
        .inner_mut()
        .with_mvar_context(goal, |mm| Ok(mm.ctx().clone()))?;
    m.with_inner(
        |meta| meta.rebind(&mctx),
        |m| {
            check_std_wp_goal(m.inner_mut(), goal)?;
            let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
            if !crate::data::data::options::option_get_bool(opts, EXPERIMENTAL_VCGEN.get().clone(), false) {
                crate::core::rt::log::log_warning_at(
                    m,
                    stx,
                    crate::core::rt::message::of_text(
                        "The `vcgen` tactic is an experimental drop-in replacement for `mvcgen` that will eventually replace it; `set_option experimental.vcgen true` acknowledges its experimental status and silences this warning.",
                    ),
                )?;
            }
            let cfg_stx = crate::tactic_do::util::arg(stx, 1);
            let config: Config = run_tactic_m(m, lean_types::List::nil(), |t| {
                crate::tactic_do::do_::vc_gen::basic::elab_config(
                    t,
                    cfg_stx,
                    crate::tactic_do::do_::vc_gen::basic::default_config(),
                    true,
                )
            })?;
            warn_ignored_config(m.inner_mut(), &config)?;
            let (ctx, scope) = mk_context(m, &crate::tactic_do::util::arg(stx, 2), goal, false)?;
            let goal_ty = crate::tactic::meta::tactic::util::get_type(m.inner_mut(), goal)?;
            let Some(prog_ty) = infer_prog_type_q(m.inner_mut(), &goal_ty)? else {
                return crate::core::rt::monad_env::throw_error(
                    m,
                    m!("vcgen: could not determine the program type of the goal"),
                );
            };
            let frame_procs = get_frame_procs(m);
            let a3 = crate::tactic_do::util::arg(stx, 3);
            let until_pat_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&a3) {
                None
            } else {
                Some(elab_until_pattern(m, &prog_ty, &crate::tactic_do::util::arg(&a3, 1))?)
            };
            let a4 = crate::tactic_do::util::arg(stx, 4);
            let frame_db = if slean_init::core_data::init::meta::defs::syntax_is_none(&a4) {
                use lean_types::lean::elab::tactic::vc_gen::context::{FrameDB, FrameDBApi};
                FrameDB::mk(
                    ::lean_obj::retype(crate::meta::discr_tree::basic::exports::empty()),
                    lean_obj::LArray::new(),
                )
            } else {
                let alts: Vec<_> = slean_init::core_data::init::prelude::syntax_get_args(&crate::tactic_do::util::arg(&a4, 1))
                    .iter()
                    .cloned()
                    .collect();
                elab_frame_db(m, &prog_ty, &alts)?
            };
            let invariant_alts_q = parse_invariant_map(m, &crate::tactic_do::util::arg(stx, 5))?;
            let a6 = crate::tactic_do::util::arg(stx, 6);
            let simp_args: Vec<lean_types::init::prelude::Syntax> =
                if slean_init::core_data::init::meta::defs::syntax_is_none(&a6) {
                    Vec::new()
                } else {
                    slean_init::core_data::init::meta::defs::syntax_get_sep_args(
                        &crate::tactic_do::util::arg(&a6, 2),
                    )
                    .iter()
                    .cloned()
                    .collect()
                };
            let simp_methods = if config.simp() {
                let thms = elab_simp_theorems(m, &simp_args)?;
                Some(vcgen_simp_methods(thms))
            } else if simp_args.is_empty() {
                None
            } else {
                return crate::elab::log::term_throw_error_at(
                    m,
                    &a6,
                    m!("`vcgen simp [...]` conflicts with the config option `simp := false`"),
                );
            };
            let simp_config = {
                use lean_types::lean::meta::sym::simp::simp_m::{
                    Config as SimpConfig, ConfigApi as SimpConfigApi,
                };
                SimpConfig::mk(
                    config.simp_max_steps().clone(),
                    config.simp_max_discharge_depth().clone(),
                )
            };
            let ctx = ctx
                .with_simp_methods(lean_types::Option::from_option(simp_methods))
                .with_simp_config(simp_config)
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
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.vcgen",
    decl = "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.evalSymVCGen",
    lean_src = "Lean/Elab/Tactic/VCGen/Frontend.lean:426"
)]
pub fn eval_sym_vcgen(
    t: &mut lean_types::monad::GrindTacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use crate::m;
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::tactic::vc_gen::driver::{
        Result as DriverResult, ResultApi as DriverResultApi,
    };
    use lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgsApi;
    use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi};
    use lean_types::lean_std::tactic::r#do::syntax::ConfigApi;
    use lean_types::monad::GrindFamily;
    let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
    let args = parse_args(t.inner_mut(), stx, goal.mvar_id())?;
    let (goal2, args2) = (goal.clone(), args.clone());
    let k = Closure::from_monadic_fn_local::<GrindFamily>(0, move |g, _| {
        let res = crate::tactic_do::vc_gen::driver::run(
            g,
            &goal2,
            args2.ctx(),
            args2.scope(),
            args2.config().step_limit().get(),
            args2.frame_db(),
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
    let result: DriverResult = ::lean_obj::retype(
        crate::tactic_meta::grind_elab::basic::exports::lift_grind_m(t, Value::into_obj(k))?,
    );
    if let Some(frame_stx) = result.unmatched_frames().iter().next() {
        return crate::tactic::calls::throw_error_at(
            t.inner_mut().inner_mut(),
            frame_stx,
            m!("`frames` alternative matched no program in the goal"),
        );
    }
    let invariants: Vec<lean_types::lean::expr::MVarId> = result
        .invariants()
        .iter()
        .filter(|mv| !crate::tactic::meta::tactic::util::is_assigned(t.inner_mut().inner_mut(), mv))
        .cloned()
        .collect();
    let vcs: Vec<Goal> = result.vcs().iter().cloned().collect();
    let k2 = Closure::from_monadic_fn_local::<GrindFamily>(0, move |g, _| {
        let mut goals = Vec::with_capacity(invariants.len() + vcs.len());
        for mv in invariants.iter() {
            goals.push(
                crate::grind::main_run::mk_goal_core(g, mv.clone()).map_err(Value::into_obj)?,
            );
        }
        goals.extend(vcs.iter().cloned());
        Ok(Value::into_obj(lean_types::List::from_vec(goals)))
    });
    let new_goals: lean_types::List<Goal> = ::lean_obj::retype(
        crate::tactic_meta::grind_elab::basic::exports::lift_grind_m(t, Value::into_obj(k2))?,
    );
    crate::tactic_meta::grind_elab::basic::replace_main_goal(t, new_goals).map(drop)
}

crate::tactic_do_name! {
    KIND_VCGEN_DISCHARGE_GRIND = "Lean.Parser.Tactic.vcgenDischargeGrind",
}

/// `elabVCGenDischarge w?`: the `grind`-mode step of `vcgen … with`; a general tactic is an
/// error.
pub fn elab_vcgen_discharge(
    t: &mut lean_types::monad::TacticM<'_>,
    w_q: Option<&lean_types::init::prelude::Syntax>,
) -> Result<Option<lean_types::init::prelude::Syntax>, lean_types::lean::exception::Exception> {
    use crate::m;
    let Some(w) = w_q else {
        return Ok(None);
    };
    if crate::tactic_do::util::name_eq(
        &slean_init::core_data::init::prelude::syntax_get_kind(w.clone()),
        KIND_VCGEN_DISCHARGE_GRIND.get(),
    ) {
        return Ok(Some(crate::tactic_do::util::arg(w, 0)));
    }
    let msg = m!(
        "`vcgen … with` expects a `grind`-mode discharging step, not a general tactic",
        crate::data::vocab::message::message_hint_prime(m!(
            "Examples: `vcgen … with finish`, `vcgen … with intro`."
        ))
    );
    crate::core::rt::monad_env::throw_error_at::<_, lean_obj::Obj>(t, w, msg).map(|_| None)
}

crate::tactic_do_name! {
    KIND_TACTIC_VCGEN = "Lean.Parser.Tactic.vcgen",
    KIND_GRIND_VCGEN = "Lean.Parser.Tactic.Grind.vcgen",
    KIND_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grind_<;>_",
    KIND_OPT_CONFIG_V = "Lean.Parser.Tactic.optConfig",
    KIND_CONFIG_ITEM_V = "Lean.Parser.Tactic.configItem",
    KIND_NEG_CONFIG_ITEM_V = "Lean.Parser.Tactic.negConfigItem",
    KIND_NULL_V = "null",
    NAME_INTERNALIZE = "internalize",
}

/// `{ clean := false }` for `Grind.mkDefaultParams` (the other fields their declared defaults,
/// `Init/Grind/Config.lean`).
fn grind_config_no_clean() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi as _;
    crate::tactic::elab::tactic::bv_decide::default_grind_config().with_clean(false)
}

/// `elabVCGen stx` (tactic `vcgen`): the grind-mode implementation run on the input re-quoted as
/// `Grind.vcgen …` (with `-internalize` unless a `with` discharger reads the E-graph, and `<;> $g`
/// for it), in a `GrindTacticM` context at the main goal; the leftover goals become the new
/// tactic goals.
pub fn elab_vcgen(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
    use lean_obj::Value;
    use lean_types::ProdApi;
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::core_m::{ColdApi as CoreColdApi, ContextApi as CoreContextApi};
    use lean_types::lean::elab::tactic::grind::basic::{
        State as GrindTacticState, StateApi as GrindTacticStateApi,
    };
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    let is_vcgen = slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        KIND_TACTIC_VCGEN.get(),
    );
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        if !is_vcgen {
            return throw_unsupported_syntax();
        }
        let arg = |s: &Syntax, i: usize| {
            slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::small(i))
        };
        let is_none = |s: &Syntax| slean_init::core_data::init::meta::defs::syntax_is_none(s);
        let matches_null = |s: &Syntax, n: usize| {
            slean_init::core_data::init::prelude::syntax_matches_null(
                s.clone(),
                &lean_obj::Nat::small(n),
            )
        };
        let cfg = arg(stx, 1);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            cfg.clone(),
            KIND_OPT_CONFIG_V.get(),
        ) {
            return throw_unsupported_syntax();
        }
        let a2 = arg(stx, 2);
        let lems = if is_none(&a2) {
            None
        } else if matches_null(&a2, 3) {
            Some(slean_init::core_data::init::prelude::syntax_get_args(&arg(
                &a2, 1,
            )))
        } else {
            return throw_unsupported_syntax();
        };
        let a3 = arg(stx, 3);
        let until = if is_none(&a3) {
            None
        } else if matches_null(&a3, 2) {
            Some(arg(&a3, 1))
        } else {
            return throw_unsupported_syntax();
        };
        let a4 = arg(stx, 4);
        let frames = if is_none(&a4) {
            None
        } else if matches_null(&a4, 2) {
            Some(slean_init::core_data::init::prelude::syntax_get_args(&arg(
                &a4, 1,
            )))
        } else {
            return throw_unsupported_syntax();
        };
        let invs_node = arg(stx, 5);
        let a6 = arg(stx, 6);
        // `$[simp [$simpArgs,*]]?`
        let simp = if is_none(&a6) {
            None
        } else if matches_null(&a6, 4) {
            Some(slean_init::core_data::init::prelude::syntax_get_args(&arg(
                &a6, 2,
            )))
        } else {
            return throw_unsupported_syntax();
        };
        let a7 = arg(stx, 7);
        let w = if is_none(&a7) {
            None
        } else if matches_null(&a7, 2) {
            Some(arg(&a7, 1))
        } else {
            return throw_unsupported_syntax();
        };
        let invs = slean_init::core_data::init::prelude::syntax_get_optional_q(&invs_node)
            .get()
            .cloned();
        let g = elab_vcgen_discharge(t, w.as_ref())?;
        let core_ctx = t.inner().inner().inner().ctx().clone();
        let info =
            slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
        let atom = |v: &str| Syntax::atom(info.clone(), lean_obj::LString::new(v));
        let null = |args: Vec<Syntax>| {
            Syntax::node(
                info.clone(),
                KIND_NULL_V.get().clone(),
                lean_obj::LArray::from_vec(args),
            )
        };
        let cfg = match g {
            Some(_) => cfg,
            None => {
                let ident = Syntax::ident(
                    info.clone(),
                    slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                        lean_obj::LString::new("internalize"),
                    ),
                    slean_init::core_data::init::prelude::add_macro_scope(
                        core_ctx.to_cold().quot_context().clone(),
                        NAME_INTERNALIZE.get().clone(),
                        core_ctx.to_cold().curr_macro_scope().clone(),
                    ),
                    lean_types::List::nil(),
                );
                let neg = slean_init::core_data::init::prelude::syntax_node2(
                    info.clone(),
                    KIND_NEG_CONFIG_ITEM_V.get().clone(),
                    atom("-"),
                    ident,
                );
                let item = slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    KIND_CONFIG_ITEM_V.get().clone(),
                    neg,
                );
                let items = slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    KIND_NULL_V.get().clone(),
                    item,
                );
                let off = slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    KIND_OPT_CONFIG_V.get().clone(),
                    items,
                );
                slean_init::core_data::init::meta::defs::tactic_append_config(off, cfg)
                    .raw()
                    .clone()
            }
        };
        let tk = arg(stx, 0);
        let vcgen_atom = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&tk, true),
            lean_obj::LString::new("vcgen"),
        );
        let lems_node = null(match lems {
            Some(l) => vec![atom("["), null(l.iter().cloned().collect()), atom("]")],
            None => vec![],
        });
        let until_node = null(match until {
            Some(u) => vec![atom("until"), u],
            None => vec![],
        });
        let frames_node = null(match frames {
            Some(f) => vec![atom("frames"), null(f.iter().cloned().collect())],
            None => vec![],
        });
        let invs_node = null(invs.into_iter().collect());
        let simp_node = null(match simp {
            Some(args) => vec![
                atom("simp"),
                atom("["),
                null(args.iter().cloned().collect()),
                atom("]"),
            ],
            None => vec![],
        });
        let core = Syntax::node(
            info.clone(),
            KIND_GRIND_VCGEN.get().clone(),
            lean_obj::LArray::from_vec(vec![
                vcgen_atom,
                cfg,
                lems_node,
                until_node,
                frames_node,
                invs_node,
                simp_node,
            ]),
        );
        let step = match g {
            Some(g) => slean_init::core_data::init::prelude::syntax_node3(
                info.clone(),
                KIND_GRIND_SEQ.get().clone(),
                core,
                atom("<;>"),
                g,
            ),
            None => core,
        };
        let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let params = crate::grind::main_driver::exports::mk_default_params(
            t.inner_mut().inner_mut(),
            grind_config_no_clean(),
        )?;
        let k = lean_obj::closure::Closure::from_monadic_fn_local::<
            lean_types::monad::GrindTacticFamily,
        >(0, move |gt, _| {
            let goals = crate::tactic_meta::grind_elab::basic::get_unsolved_goals(gt)
                .map_err(Value::into_obj)?;
            if goals.iter().next().is_some() {
                crate::tactic_meta::grind_elab::basic::eval_grind_tactic(gt, step.clone())
                    .map_err(Value::into_obj)?;
            }
            Ok(lean_obj::Obj::boxed(0))
        });
        let p = crate::tactic_meta::grind_elab::basic::entry_grind_tactic_m_run_at_goal(
            t,
            goal,
            params,
            k.into_obj(),
            true,
        )?;
        let state: GrindTacticState = p.snd().clone();
        let goals: Vec<lean_types::lean::expr::MVarId> =
            state.goals().iter().map(|g| g.mvar_id().clone()).collect();
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &lean_types::List::from_vec(goals))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {

    /// Tactic-level `vcgen`. Reuses the grind-mode implementation by re-quoting the
    /// input as `Grind.vcgen …` and running it inside a `GrindTacticM` context built
    /// without `withProtectedMCtx`, so leftover `Grind.Goal`s flow back as the new tactic
    /// goals. The optional `with $g:grind` clause runs as `<;> $g` and lets the user-supplied
    /// grind step share an internalised E-graph with `vcgen`.
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.vcgen",
        decl = "Lean.Elab.Tactic.VCGen.elabVCGen",
        lean_src = "Lean/Elab/Tactic/VCGen/Frontend.lean:465",
        doc
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.elabVCGen", boxed)]
    pub fn elab_vcgen(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_vcgen(t, &stx)
    }

<<<<<<< branch
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabProofArg",
        boxed
    )]
    pub fn elab_proof_arg(
        m: &mut lean_types::monad::TermM<'_>,
        term: lean_types::init::prelude::Syntax,
    ) -> Result<
        lean_types::Option<
            lean_types::Prod<lean_obj::LArray<lean_types::init::prelude::Name>, Expr>,
        >,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        Ok(lean_types::Option::from_option(
            super::elab_proof_arg(m, &term)?.map(|(ps, e)| lean_types::Prod::new(ps, e)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabSimpTheorems",
        boxed
    )]
    pub fn elab_simp_theorems(
        m: &mut lean_types::monad::TermM<'_>,
        args: &lean_obj::LArray<lean_types::init::prelude::Syntax>,
    ) -> Result<
        lean_types::lean::meta::sym::simp::theorems::Theorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        let args: Vec<lean_types::init::prelude::Syntax> = args.iter().cloned().collect();
        super::elab_simp_theorems(m, &args)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.checkStdWPGoal",
        boxed
    )]
    pub fn check_std_wp_goal(
        m: &mut MetaM<'_>,
        goal: lean_types::lean::expr::MVarId,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::check_std_wp_goal(m, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkContext", boxed)]
||||||| base
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabSymSimpParts",
        boxed
    )]
    pub fn elab_sym_simp_parts(
        m: &mut lean_types::monad::MetaM<'_>,
        variant_id_q: &lean_types::Option<lean_types::init::prelude::TSyntax>,
        extra_ids_q: &lean_types::Option<lean_obj::LArray<lean_types::init::prelude::TSyntax>>,
    ) -> MetaResult<lean_types::lean::meta::sym::simp::simp_m::Methods> {
        crate::tactic_do::util::init();
        super::elab_sym_simp_parts(m, variant_id_q, extra_ids_q)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkContext", boxed)]
=======
>>>>>>> main
    pub fn mk_context(
        m: &mut lean_types::monad::TermM<'_>,
        lemmas: &lean_types::init::prelude::Syntax,
        goal: lean_types::lean::expr::MVarId,
        ignore_star_arg: bool,
    ) -> Result<
        lean_types::Prod<
            lean_types::lean::elab::tactic::vc_gen::context::Context,
            lean_types::lean::elab::tactic::vc_gen::context::Scope,
        >,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let (c, s) = super::mk_context(m, lemmas, &goal, ignore_star_arg)?;
        Ok(lean_types::Prod::new(c, s))
    }

    /// `vcgen` step inside `sym => …` blocks.
    #[lean_obj::builtin_grind_tactic(
        "Lean.Parser.Tactic.Grind.vcgen",
        decl = "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.evalSymVCGen",
        lean_src = "Lean/Elab/Tactic/VCGen/Frontend.lean:427",
        doc
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.evalSymVCGen",
        boxed
    )]
    pub fn eval_sym_vcgen(
        t: &mut lean_types::monad::GrindTacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        super::eval_sym_vcgen(t, &stx)
    }

    pub fn parse_args(
        m: &mut lean_types::monad::TermM<'_>,
        stx: lean_types::init::prelude::Syntax,
        goal: lean_types::lean::expr::MVarId,
    ) -> Result<
        lean_types::lean::elab::tactic::vc_gen::frontend::ParsedArgs,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        super::parse_args(m, &stx, &goal)
    }
<<<<<<< branch

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.withPatternElab", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_pattern_elab(
        m: &mut lean_types::monad::TermM<'_>,
        k: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        super::with_pattern_elab(
            m,
            <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabProgPattern",
        boxed
    )]
    pub fn elab_prog_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<
        lean_types::Prod<lean_obj::LArray<Expr>, lean_types::lean::meta::sym::pattern::Pattern>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        let (xs, pat) = super::elab_prog_pattern(m, &prog_ty, p.raw())?;
        use lean_types::ProdApi;
        Ok(lean_types::Prod::new(lean_obj::LArray::from_vec(xs), pat))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabUntilPattern",
        boxed
    )]
    pub fn elab_until_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<lean_types::lean::meta::sym::pattern::Pattern, lean_types::lean::exception::Exception>
    {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        super::elab_until_pattern(m, &prog_ty, p.raw())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.mkUntilPattern",
        boxed
    )]
    pub fn mk_until_pattern(
        m: &mut MetaM<'_>,
        xs: &lean_obj::LArray<Expr>,
        e: &Expr,
    ) -> MetaResult<lean_types::lean::meta::sym::pattern::Pattern> {
        crate::tactic_do::util::init();
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_until_pattern(m, &xs, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabVCGenDischarge",
        boxed
    )]
    pub fn elab_vcgen_discharge(
        t: &mut lean_types::monad::TacticM<'_>,
        w_q: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> Result<
        lean_types::Option<lean_types::init::prelude::TSyntax>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::{TSyntax, TSyntaxApi};
        crate::tactic_do::util::init();
        let w = w_q.get().map(|w| w.raw().clone());
        super::elab_vcgen_discharge(t, w.as_ref())
            .map(|r| lean_types::Option::from_option(r.map(TSyntax::mk)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.parseInvariantMap",
        boxed
    )]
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
        crate::tactic_do::util::init();
        super::parse_invariant_map(m, stx).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabRemainingInvariants",
        boxed
    )]
    pub fn elab_remaining_invariants(
        s: &mut lean_types::monad::SymM<'_>,
        alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            lean_types::init::prelude::Syntax,
        >,
        invariants: &lean_obj::LArray<lean_types::lean::expr::MVarId>,
        inline_handled: lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        let invs: Vec<lean_types::lean::expr::MVarId> = invariants.iter().cloned().collect();
        super::elab_remaining_invariants(s, alts, &invs, &inline_handled)
    }
    use lean_types::Option as LOption;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.isWPMonad",
        boxed
    )]
    pub fn is_wp_monad(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<bool> {
        super::is_wp_monad(m, &mo)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.warnIgnoredConfig",
        boxed
    )]
    pub fn warn_ignored_config(
        m: &mut MetaM<'_>,
        config: &lean_types::lean_std::tactic::r#do::syntax::Config,
    ) -> MetaResult<()> {
        super::warn_ignored_config(m, config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.inferProgType?", boxed)]
    pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::infer_prog_type_q(
            m, &goal_type,
        )?))
    }
||||||| base

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.withPatternElab", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_pattern_elab(
        m: &mut lean_types::monad::TermM<'_>,
        k: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        super::with_pattern_elab(
            m,
            <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabProgPattern",
        boxed
    )]
    pub fn elab_prog_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<
        lean_types::Prod<lean_obj::LArray<Expr>, lean_types::lean::meta::sym::pattern::Pattern>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        let (xs, pat) = super::elab_prog_pattern(m, &prog_ty, p.raw())?;
        use lean_types::ProdApi;
        Ok(lean_types::Prod::new(lean_obj::LArray::from_vec(xs), pat))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabUntilPattern",
        boxed
    )]
    pub fn elab_until_pattern(
        m: &mut lean_types::monad::TermM<'_>,
        prog_ty: Expr,
        p: lean_types::init::prelude::TSyntax,
    ) -> Result<lean_types::lean::meta::sym::pattern::Pattern, lean_types::lean::exception::Exception>
    {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        super::elab_until_pattern(m, &prog_ty, p.raw())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabSimplifyingAssumptions",
        boxed
    )]
    pub fn elab_simplifying_assumptions(
        m: &mut MetaM<'_>,
        simp_clause: &lean_types::init::prelude::Syntax,
    ) -> MetaResult<lean_types::Option<lean_types::lean::meta::sym::simp::simp_m::Methods>> {
        crate::tactic_do::util::init();
        super::elab_simplifying_assumptions(m, simp_clause).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.mkUntilPattern",
        boxed
    )]
    pub fn mk_until_pattern(
        m: &mut MetaM<'_>,
        xs: &lean_obj::LArray<Expr>,
        e: &Expr,
    ) -> MetaResult<lean_types::lean::meta::sym::pattern::Pattern> {
        crate::tactic_do::util::init();
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_until_pattern(m, &xs, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabVCGenDischarge",
        boxed
    )]
    pub fn elab_vcgen_discharge(
        t: &mut lean_types::monad::TacticM<'_>,
        w_q: lean_types::Option<lean_types::init::prelude::TSyntax>,
    ) -> Result<
        lean_types::Option<lean_types::init::prelude::TSyntax>,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::init::prelude::{TSyntax, TSyntaxApi};
        crate::tactic_do::util::init();
        let w = w_q.get().map(|w| w.raw().clone());
        super::elab_vcgen_discharge(t, w.as_ref())
            .map(|r| lean_types::Option::from_option(r.map(TSyntax::mk)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.parseInvariantMap",
        boxed
    )]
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
        crate::tactic_do::util::init();
        super::parse_invariant_map(m, stx).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.elabRemainingInvariants",
        boxed
    )]
    pub fn elab_remaining_invariants(
        s: &mut lean_types::monad::SymM<'_>,
        alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            lean_types::init::prelude::Syntax,
        >,
        invariants: &lean_obj::LArray<lean_types::lean::expr::MVarId>,
        inline_handled: lean_types::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        let invs: Vec<lean_types::lean::expr::MVarId> = invariants.iter().cloned().collect();
        super::elab_remaining_invariants(s, alts, &invs, &inline_handled)
    }
    use lean_types::Option as LOption;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.isWPMonad",
        boxed
    )]
    pub fn is_wp_monad(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<bool> {
        super::is_wp_monad(m, &mo)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Frontend.0.Lean.Elab.Tactic.VCGen.warnIgnoredConfig",
        boxed
    )]
    pub fn warn_ignored_config(
        m: &mut MetaM<'_>,
        config: &lean_types::lean_std::tactic::r#do::syntax::Config,
    ) -> MetaResult<()> {
        super::warn_ignored_config(m, config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.inferProgType?", boxed)]
    pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::infer_prog_type_q(
            m, &goal_type,
        )?))
    }
=======
>>>>>>> main
}

/// `Sym.insertPattern d p idx` at `DiscrTree Nat` (slean-sym's port; Nat's `BEq` is its
/// decidable equality, the instance `elabFrameDB`'s compiled call uses).
fn insert_pattern_nat(
    d: lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Nat>,
    p: lean_types::lean::meta::sym::pattern::Pattern,
    v: lean_obj::Nat,
) -> lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Nat> {
    use lean_obj::Value as _;
    let beq = lean_obj::closure::Closure::from_fn_with(Vec::new(), 2, |_, args| {
        let (a, b) = (
            lean_obj::Nat::cast_ref(&args[0]),
            lean_obj::Nat::cast_ref(&args[1]),
        );
        lean_obj::Obj::boxed(usize::from(
            slean_init::core_data::init::prelude::inst_decidable_eq_nat(a, b),
        ))
    });
    let beq = lean_types::init::prelude::BEq::<lean_obj::Obj>::from_obj(beq.into_obj());
    let d = lean_types::lean::meta::discr_tree::types::DiscrTree::<lean_obj::Obj>::from_obj(
        d.into_obj(),
    );
    let r = crate::sym::simp::discr_tree::insert_pattern(beq, d, p, v.into_obj());
    lean_types::lean::meta::discr_tree::types::DiscrTree::<lean_obj::Nat>::from_obj(r.into_obj())
}

/// `getFrameProcs`: `frameProcExt.getState (← getEnv)`.
fn get_frame_procs(
    m: &mut lean_types::monad::TermM<'_>,
) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = crate::lean_globals::lean::elab::tactic::vc_gen::frame_proc_attr::FRAME_PROC_EXT
        .get()
        .clone();
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let env = m.inner().inner().env();
    crate::env::typed::scoped_ext_get_state(
        crate::lean_globals::lean::elab::tactic::vc_gen::frame_proc::INST_INHABITED_FRAME_PROCS
            .get(),
        &ext,
        env,
        &async_mode,
        false,
    )
}
