//! `Lean.Elab.Tactic.Ext` (`Lean/Elab/Tactic/Ext.lean`): the `ext` machinery that applies
//! extensionality theorems (`applyExtTheoremAt`, `apply_ext_theorem`, `extCore`).
//!
//! `evalExt` (the `ext` tactic) and the `@[ext]` structure-lemma types (`withExtHyps`, `mkExtType`,
//! `mkExtIffType`) are the tactic-meta track's. Not ported (the compiled originals run): the
//! `@[ext]` attribute itself and `realizeExtTheorem`/`realizeExtIffTheorem` (their proofs are
//! elaborated tactic-block quotations).

use crate::calls;
use crate::elab::tactic::rcases::rintro;
use crate::meta::tactic::apply::apply;
use crate::meta::tactic::intro::intros;
use crate::meta::tactic::util::{get_type_prime, throw_error};
use crate::names;
use crate::runtime::TacticResult;
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::expr::{ExprView, MVarId};
use lean_types::lean::meta::tactic::ext::{ExtTheorem, ExtTheoremApi};
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::{MetaOps, TransparencyMode};
use slean_meta::imports::MetaResult;

static NAME_EQ: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_EQ.set(names::simple("Eq"));
    K_EXT.set(
        ["Lean", "Elab", "Tactic", "Ext", "ext"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

/// `applyExtTheoremAt goal`: the first `@[ext]` theorem for the equality's type that applies.
pub fn apply_ext_theorem_at(m: &mut MetaM<'_>, goal: &MVarId) -> MetaResult<List<MVarId>> {
    m.with_mvar_context(goal, |m| {
        let tgt = get_type_prime(m, goal)?;
        let is_eq3 = tgt.get_app_num_args() == 3
            && matches!(tgt.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_EQ.get()));
        if !is_eq3 {
            let msg = m!(
                "This extensionality tactic only applies to equalities, not",
                indent_expr(&tgt)
            );
            return throw_error(m, msg);
        }
        let ty = tgt.get_app_args().into_iter().next().expect("three arguments");
        let s = m.save_state()?;
        let lemmas: LArray<ExtTheorem> =
            lean_calls::lean::meta::tactic::ext::get_ext_theorems(m, ty.clone())?;
        for lem in lemmas.iter() {
            let decl_name = lem.decl_name().clone();
            let attempt = lean_obj::except::try_catch(
                m,
                |m| {
                    m.with_new_mctx_depth(false, |m| -> MetaResult<()> {
                        let c = lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(
                            m,
                            decl_name.clone(),
                        )?;
                        let c_ty = m.infer_type(c)?;
                        let r = m.with_transparency(TransparencyMode::Default, |m| {
                            lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
                                m,
                                c_ty,
                                lean_types::Option::none(),
                                0,
                            )
                        })?;
                        let decl_ty = r.snd().snd().clone();
                        if !m.is_def_eq(tgt.clone(), decl_ty)? {
                            // `guard` fails.
                            return throw_error(m, calls::string_to_message_data("failed"));
                        }
                        Ok(())
                    })?;
                    let c = lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(
                        m,
                        decl_name.clone(),
                    )?;
                    let cfg = ApplyConfig::mk(ApplyNewGoals::All, true, false, true);
                    apply(m, goal, c, &cfg, None).map(Some)
                },
                |m, _| {
                    m.restore(&s)?;
                    Ok(None)
                },
            )?;
            if let Some(gs) = attempt {
                return Ok(gs);
            }
        }
        let note = lean_calls::lean::message::note(m!(
            "Extensionality theorems can be registered by marking them with the `[ext]` attribute"
        ));
        let msg = calls::message_append(
            m!("No applicable extensionality theorem found for type", indent_expr(&ty)),
            note,
        );
        throw_error(m, msg)
    })
}

/// `evalApplyExtTheorem`: `apply_ext_theorem` on the main goal.
pub fn eval_apply_ext_theorem(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    crate::elab::tactic::basic::lift_meta_tactic(t, |m, g| apply_ext_theorem_at(m, &g))
}

/// The goals `extCore` collects, each with the patterns it did not consume.
type Acc = Vec<(MVarId, Vec<TSyntax>)>;

/// `tryIntros g pats k` with `k := withExtN · · depth (failIfUnchanged := false)`.
fn try_intros(
    t: &mut TermM<'_>,
    g: &MVarId,
    pats: &[TSyntax],
    acc: &mut Acc,
    depth: usize,
) -> MetaResult<usize> {
    match pats.split_first() {
        None => {
            let (_, g) = intros(t.inner_mut(), g)?;
            with_ext_n(t, &g, &[], acc, depth, false)
        }
        Some((p, ps)) => {
            let ty = t
                .inner_mut()
                .with_mvar_context(g, |m| get_type_prime(m, g))?;
            if matches!(ty.view(), ExprView::ForallE { .. }) {
                let mut n = 0;
                let p = crate::elab::tactic::rcases::rcases_pat_to_rintro_pat(&Syntax::from_obj(
                    p.clone().into_obj(),
                ));
                for g in rintro(t, &[p], None, g.clone())? {
                    n = n.max(try_intros(t, &g, ps, acc, depth)?);
                }
                Ok(n + 1)
            } else {
                with_ext_n(t, g, pats, acc, depth, false)
            }
        }
    }
}

/// `withExt1 g pats k`: one extensionality theorem, then `tryIntros` on each new goal.
fn with_ext1(
    t: &mut TermM<'_>,
    g: &MVarId,
    pats: &[TSyntax],
    acc: &mut Acc,
    depth: usize,
) -> MetaResult<usize> {
    let mut n = 0;
    for g in apply_ext_theorem_at(t.inner_mut(), g)?.iter() {
        n = n.max(try_intros(t, g, pats, acc, depth)?);
    }
    Ok(n)
}

/// `withExtN g pats k depth failIfUnchanged`, `k` pushing the goal and its patterns.
fn with_ext_n(
    t: &mut TermM<'_>,
    g: &MVarId,
    pats: &[TSyntax],
    acc: &mut Acc,
    depth: usize,
    fail_if_unchanged: bool,
) -> MetaResult<usize> {
    if depth == 0 {
        acc.push((g.clone(), pats.to_vec()));
        return Ok(0);
    }
    if fail_if_unchanged {
        return with_ext1(t, g, pats, acc, depth - 1);
    }
    // `try … catch`: the `StateT` accumulator is rolled back with the exception.
    let saved = acc.len();
    match with_ext1(t, g, pats, acc, depth - 1) {
        Err(ex)
            if !(lean_obj::except::LeanException::is_interrupt(&ex)
                || lean_obj::except::LeanException::is_runtime(&ex)) =>
        {
            acc.truncate(saved);
            acc.push((g.clone(), pats.to_vec()));
            Ok(0)
        }
        r => r,
    }
}

/// `extCore g pats depth failIfUnchanged`: extensionality theorems applied as much as possible;
/// the number of patterns used, and the goals with the patterns left for each.
pub fn ext_core(
    t: &mut TermM<'_>,
    g: &MVarId,
    pats: &[TSyntax],
    depth: usize,
    fail_if_unchanged: bool,
) -> MetaResult<(usize, Acc)> {
    let mut acc = Vec::new();
    let n = with_ext_n(t, g, pats, &mut acc, depth, fail_if_unchanged)?;
    Ok((n, acc))
}

static K_EXT: LeanStatic<Name> = LeanStatic::new();

/// `evalExt`: `ext pats* (: n)?` — extensionality theorems applied as much as possible (depth
/// `n`, by default 100), introducing variables with the `rintro` patterns; the
/// unused-`rcases`-pattern lint names the patterns left over.
pub fn eval_ext(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::syntax;
    use slean_core::rt::core_m::CoreOps as _;
    if !syntax::is_of_kind(stx, K_EXT.get()) {
        return crate::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let n_stx = syntax::arg(stx, 2);
    let n_q = if syntax::is_none(&n_stx) {
        None
    } else if syntax::is_node_of(&n_stx, syntax::null_kind(), 2) {
        Some(syntax::arg(&n_stx, 1).clone())
    } else {
        return crate::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let pats_in: LArray<TSyntax> = LArray::from_vec(
        syntax::args(&syntax::arg(stx, 1))
            .iter()
            .map(|s| TSyntax::from_obj(s.clone().into_obj()))
            .collect(),
    );
    let pats = lean_calls::lean::elab::tactic::r_cases::expand_r_intro_pats(
        &pats_in,
        LArray::new(),
        lean_types::Option::none(),
    );
    let pats: Vec<TSyntax> = pats.iter().cloned().collect();
    let depth = match &n_q {
        Some(n) => calls::nat_to_usize(&lean_calls::init::meta::defs::get_nat(&TSyntax::from_obj(
            n.clone().into_obj(),
        ))),
        None => 100,
    };
    let g = crate::elab::tactic::basic::get_main_goal(t)?;
    let (used, gs) = ext_core(t.inner_mut(), &g, &pats, depth, true)?;
    let opts = lean_calls::lean::core_m::checked_options(t.inner().inner().inner().context());
    let linter = lean_calls::lean::elab::tactic::r_cases::UNUSED_R_CASES_PATTERN.get();
    if {
        use lean_types::lean::data::options::OptionApi as _;
        slean_core::rt::options::get_bool(&opts, linter.name(), linter.def_value().get())
    } && used < pats.len()
    {
        let rest = &pats[used..];
        let unused = lean_calls::lean::message::and_list(List::from_vec(
            rest.iter()
                .map(|p| m!("`", slean_core::rt::message::of_syntax(p.raw()), "`"))
                .collect(),
        ));
        let null = Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            crate::syntax::null_kind().clone(),
            LArray::from_vec(rest.iter().map(|p| p.raw().clone()).collect()),
        );
        // `Linter.logLint RCases.linter.unusedRCasesPattern stx msg`: a warning at `stx`.
        let msg = slean_linter::init::lint_message(
            {
                use lean_types::lean::data::options::OptionApi as _;
                linter.name().clone()
            },
            null.clone(),
            m!("`ext` did not consume the patterns ", unused),
        );
        slean_core::rt::log::log_warning_at(t, &null, msg)?;
    }
    crate::elab::tactic::basic::replace_main_goal(
        t,
        &List::from_vec(gs.into_iter().map(|(g, _)| g).collect()),
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn apply_ext_theorem_at(m: &mut MetaM<'_>, goal: MVarId) -> MetaResult<List<MVarId>> {
        crate::init_ports();
        super::apply_ext_theorem_at(m, &goal)
    }

    pub fn eval_apply_ext_theorem(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_apply_ext_theorem(t, stx)
    }

    pub fn eval_ext(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_ext(t, &stx)
    }

    pub fn ext_core(
        t: &mut TermM<'_>,
        g: MVarId,
        pats: List<TSyntax>,
        depth: &lean_obj::Nat,
        fail_if_unchanged: bool,
    ) -> MetaResult<lean_types::Prod<lean_obj::Nat, LArray<lean_types::Prod<MVarId, List<TSyntax>>>>>
    {
        crate::init_ports();
        let pats: Vec<TSyntax> = pats.iter().cloned().collect();
        let depth = calls::nat_to_usize(depth);
        let (n, acc) = super::ext_core(t, &g, &pats, depth, fail_if_unchanged)?;
        let acc: Vec<_> = acc
            .into_iter()
            .map(|(g, ps)| lean_types::Prod::new(g, List::from_vec(ps)))
            .collect();
        Ok(lean_types::Prod::new(
            lean_obj::Nat::from_u64(n as u64),
            LArray::from_vec(acc),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// The `@[ext]` structure-lemma types (tactic-meta track).

type MRes<T> = Result<T, lean_types::lean::exception::Exception>;

/// `withExtHyps struct flat k`: `k params x y hyps` in a context with the structure's parameters
/// (made implicit), two values `x y` of the structure, and the equations `x.f = y.f` (heterogeneous
/// when needed) of its non-proof fields, by field name.
pub fn with_ext_hyps<R>(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    flat: bool,
    k: impl FnOnce(
        &mut MetaM<'_>,
        &[lean_types::lean::expr::Expr],
        lean_types::lean::expr::Expr,
        lean_types::lean::expr::Expr,
        Vec<(Name, lean_types::lean::expr::Expr)>,
    ) -> MRes<R>,
) -> MRes<R> {
    use lean_types::lean::expr::Expr;
    use slean_core::rt::core_m::CoreOps as _;
    if !lean_calls::lean::structure::is_structure(m.inner().env(), struct_name.clone()) {
        return throw_error(
            m,
            m!(
                "Internal error when constructing `ext` hypotheses: `",
                lean_calls::lean::message::of_name(struct_name.clone()),
                "` is not a structure"
            ),
        );
    }
    let struct_c = crate::meta::tactic::util::mk_const_with_level_params(m, struct_name)?;
    let ty = m.infer_type(struct_c.clone())?;
    let struct_name = struct_name.clone();
    m.forall_telescope(ty, false, move |m, params, _| {
        // `withImplicitBinderInfos params`.
        let mut lctx = m.lctx().clone();
        for p in params {
            let ExprView::Fvar { fvar_id } = p.view() else {
                continue;
            };
            lctx = lean_calls::lean::local_context::local_context_set_binder_info(
                lctx,
                fvar_id.clone(),
                1,
            );
        }
        let params: Vec<Expr> = params.to_vec();
        m.with_lctx(lctx, move |m| {
            let sty = params
                .iter()
                .fold(struct_c.clone(), |f, a| Expr::app(f, a.clone()));
            let x_name = Name::str(Name::anonymous(), lean_obj::LString::new("x"));
            let y_name = Name::str(Name::anonymous(), lean_obj::LString::new("y"));
            m.with_local_decl(
                x_name,
                lean_types::lean::expr::BinderInfo::Implicit,
                sty.clone(),
                move |m, x| {
                    m.with_local_decl(
                        y_name,
                        lean_types::lean::expr::BinderInfo::Implicit,
                        sty,
                        move |m, y| {
                            let env = m.inner().env();
                            let fields = if flat {
                                lean_calls::lean::structure::get_structure_fields_flattened(
                                    env,
                                    struct_name.clone(),
                                    false,
                                )
                            } else {
                                lean_calls::lean::structure::get_structure_fields(
                                    env,
                                    struct_name.clone(),
                                )
                            };
                            let mut hyps = Vec::new();
                            for field in fields.iter() {
                                let x_f = lean_calls::lean::meta::app_builder::mk_projection(
                                    m,
                                    x.clone(),
                                    field.clone(),
                                )?;
                                let y_f = lean_calls::lean::meta::app_builder::mk_projection(
                                    m,
                                    y.clone(),
                                    field.clone(),
                                )?;
                                if !lean_calls::lean::meta::infer_type::is_proof(m, x_f.clone())? {
                                    hyps.push((
                                        field.clone(),
                                        lean_calls::lean::meta::app_builder::mk_eq_h_eq(
                                            m, x_f, y_f,
                                        )?,
                                    ));
                                }
                            }
                            k(m, &params, x, y, hyps)
                        },
                    )
                },
            )
        })
    })
}

/// `mkExtType structName flat`: `∀ {params} {x y : Struct}, x.1 = y.1 → … → x = y`.
pub fn mk_ext_type(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    flat: bool,
) -> MRes<lean_types::lean::expr::Expr> {
    use lean_types::lean::expr::{BinderInfo, Expr};
    let empty = lean_types::lean::local_context::LocalContext::from_obj(
        lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    m.with_local_context(empty, LArray::new(), |m| {
        with_ext_hyps(m, struct_name, flat, |m, params, x, y, hyps| {
            let eq = lean_calls::lean::meta::app_builder::mk_eq(m, x.clone(), y.clone())?;
            let ty = hyps.iter().rev().fold(eq, |ty, (f, h)| {
                Expr::forall_e(f.clone(), h.clone(), ty, BinderInfo::Default)
            });
            let mut xs: Vec<Expr> = params.to_vec();
            xs.push(x);
            xs.push(y);
            lean_calls::lean::meta::basic::mk_forall_f_vars(
                m,
                &LArray::from_vec(xs),
                ty,
                false,
                true,
                true,
                1,
            )
        })
    })
}

/// `mkExtIffType extThmName`: the `iff` form of an `ext` theorem, `x = y ↔ h₁ ∧ … ∧ hₙ`, its
/// parameters before `x` and `y` made implicit (instance implicits kept).
pub fn mk_ext_iff_type(
    m: &mut MetaM<'_>,
    ext_thm_name: &Name,
) -> MRes<lean_types::lean::expr::Expr> {
    use lean_types::lean::expr::Expr;
    let empty = lean_types::lean::local_context::LocalContext::from_obj(
        lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let ext_thm_name = ext_thm_name.clone();
    m.with_local_context(empty, LArray::new(), move |m| {
        let info = slean_core::rt::monad_env::get_const_info(m, ext_thm_name.clone())?;
        let ty = lean_calls::lean::declaration::r_type(&info);
        m.forall_telescope_reducing(ty, false, false, move |m, args, ty| {
            let fail_not_eq = |m: &mut MetaM<'_>, ty: &Expr| -> MRes<Expr> {
                throw_error(
                    m,
                    m!(
                        "Expected a theorem proving a proposition of the form `x = y`, but `",
                        lean_calls::lean::message::of_const_name(ext_thm_name.clone(), false),
                        "` proves",
                        indent_expr(ty)
                    ),
                )
            };
            let Some(eq) = lean_calls::lean::util::recognizers::eq_q(&ty).get().cloned() else {
                return fail_not_eq(m, &ty);
            };
            let (x, y) = (eq.snd().fst().clone(), eq.snd().snd().clone());
            let Some(x_idx) = args.iter().position(|a| lean_calls::lean::expr::eqv(a, &x)) else {
                return fail_not_eq(m, &ty);
            };
            let Some(y_idx) = args.iter().position(|a| lean_calls::lean::expr::eqv(a, &y)) else {
                return fail_not_eq(m, &ty);
            };
            if x_idx + 1 != y_idx {
                return throw_error(
                    m,
                    m!(
                        "Expected `",
                        lean_calls::lean::message::of_expr(x.clone()),
                        "` and `",
                        lean_calls::lean::message::of_expr(y.clone()),
                        "` to be consecutive arguments"
                    ),
                );
            }
            let start_idx = y_idx + 1;
            let to_revert: Vec<Expr> = args[start_idx..].to_vec();
            // `collectFVars` over the reverted arguments' types (a syntactic occurrence test).
            let mut rev_types = Vec::new();
            for e in &to_revert {
                rev_types.push(m.infer_type(e.clone())?);
            }
            for fvar in &to_revert {
                if !lean_calls::lean::meta::infer_type::is_proof(m, fvar.clone())? {
                    return throw_error(
                        m,
                        m!(
                            "Argument `",
                            lean_calls::lean::message::of_expr(fvar.clone()),
                            "` is not a proof, but all arguments after `",
                            lean_calls::lean::message::of_expr(x.clone()),
                            "` and `",
                            lean_calls::lean::message::of_expr(y.clone()),
                            "` must be proofs"
                        ),
                    );
                }
                let ExprView::Fvar { fvar_id } = fvar.view() else {
                    unreachable!("forallTelescopeReducing: its variables are free variables")
                };
                if rev_types.iter().any(|t| lean_calls::lean::expr::contains_f_var(t, fvar_id)) {
                    return throw_error(
                        m,
                        m!(
                            "Argument `",
                            lean_calls::lean::message::of_expr(fvar.clone()),
                            "` is depended upon by a subsequent argument, which is not supported for arguments after `",
                            lean_calls::lean::message::of_expr(x.clone()),
                            "` and `",
                            lean_calls::lean::message::of_expr(y.clone()),
                            "`"
                        ),
                    );
                }
            }
            let conj = lean_calls::lean::expr::mk_and_n(List::from_vec(rev_types.clone()));
            // Everything implicit but the instance implicits.
            let mut lctx = m.lctx().clone();
            for fvar in &args[..start_idx] {
                let ExprView::Fvar { fvar_id } = fvar.view() else { continue };
                let bi = lean_calls::lean::meta::basic::get_binder_info(m, fvar_id.clone())?;
                // `.default` (0) or `.strictImplicit` (2).
                if bi == 0 || bi == 2 {
                    lctx = lean_calls::lean::local_context::local_context_set_binder_info(lctx, fvar_id.clone(), 1);
                }
            }
            let prefix = LArray::from_vec(args[..start_idx].to_vec());
            let body = lean_calls::lean::expr::mk_iff(ty.clone(), conj);
            m.with_lctx(lctx, move |m| {
                lean_calls::lean::meta::basic::mk_forall_f_vars(m, &prefix, body, false, true, true, 1)
            })
        })
    })
}

/// Exported entry points (Lean's ABI shapes) of the `@[ext]` structure-lemma types.
pub mod ext_type_exports {
    use super::*;

    /// `withExtHyps struct flat k`, `k` a compiled continuation.
    pub fn with_ext_hyps(
        m: &mut MetaM<'_>,
        struct_name: Name,
        flat: bool,
        k: lean_obj::Obj,
    ) -> MRes<lean_obj::Obj> {
        use lean_obj::Value as _;
        use lean_obj::closure::Closure;
        super::with_ext_hyps(m, &struct_name, flat, move |m, params, x, y, hyps| {
            let hyps = LArray::from_vec(
                hyps.into_iter()
                    .map(|(n, h)| lean_types::Prod::new(n, h))
                    .collect::<Vec<_>>(),
            );
            Closure::cast_ref(&k)
                .call(
                    m,
                    vec![
                        LArray::from_vec(params.to_vec()).into_obj(),
                        x.into_obj(),
                        y.into_obj(),
                        hyps.into_obj(),
                    ],
                )
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn mk_ext_type(
        m: &mut MetaM<'_>,
        struct_name: Name,
        flat: bool,
    ) -> MRes<lean_types::lean::expr::Expr> {
        super::mk_ext_type(m, &struct_name, flat)
    }

    pub fn mk_ext_iff_type(
        m: &mut MetaM<'_>,
        ext_thm_name: Name,
    ) -> MRes<lean_types::lean::expr::Expr> {
        super::mk_ext_iff_type(m, &ext_thm_name)
    }
}
