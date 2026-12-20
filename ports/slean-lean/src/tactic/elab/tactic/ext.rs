//! `Lean.Elab.Tactic.Ext` (`Lean/Elab/Tactic/Ext.lean`): the `ext` machinery that applies
//! extensionality theorems (`applyExtTheoremAt`, `apply_ext_theorem`, `extCore`).
//!
//! `evalExt` (the `ext` tactic) and the `@[ext]` structure-lemma types (`withExtHyps`, `mkExtType`,
//! `mkExtIffType`) are the tactic-meta track's.

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::rcases::rintro;
use crate::tactic::meta::tactic::apply::apply;
use crate::tactic::meta::tactic::intro::intros;
use crate::tactic::meta::tactic::util::{get_type_prime, throw_error};
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::expr::{ExprView, MVarId};
use lean_types::lean::meta::tactic::ext::{ExtTheorem, ExtTheoremApi};
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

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

/// `checkExtApplicability lem tgt` (Lean v4.38 `Lean/Elab/Tactic/Ext.lean`).
fn check_ext_applicability(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    tgt: &lean_types::lean::expr::Expr,
) -> MetaResult<bool> {
    m.with_new_mctx_depth(false, |m| {
        let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
            m,
            decl_name.clone(),
        )?;
        let c_ty = m.infer_type(c)?;
        let r = m.with_transparency(TransparencyMode::Default, |m| {
            crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
                m,
                c_ty,
                lean_types::Option::none(),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            )
        })?;
        let decl_ty = r.snd().snd().clone();
        m.is_def_eq(tgt.clone(), decl_ty)
    })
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
            crate::tactic_meta::meta::tactic::ext::exports::get_ext_theorems(m, ty.clone())?;
        let mut first_error: Option<lean_types::lean::message::MessageData> = None;
        for lem in lemmas.iter() {
            let decl_name = lem.decl_name().clone();
            if !check_ext_applicability(m, &decl_name, &tgt)? {
                continue;
            }
            let attempt = lean_obj::except::try_catch(
                m,
                |m| {
                    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(
                        m,
                        decl_name.clone(),
                    )?;
                    let cfg = ApplyConfig::mk(ApplyNewGoals::All, true, false, true);
                    apply(m, goal, c, &cfg, None).map(Some)
                },
                |m, ex| {
                    if first_error.is_none() {
                        let ex_msg = crate::core::rt::imports::exception_to_message_data(ex.clone());
                        first_error = Some(m!(
                            "Cannot apply `",
                            crate::data::vocab::message_format::of_const_name_port(
                                decl_name.clone(),
                                false
                            ),
                            "`. Error: ",
                            ex_msg
                        ));
                    }
                    m.restore(&s)?;
                    Ok(None)
                },
            )?;
            if let Some(gs) = attempt {
                return Ok(gs);
            }
        }
        let note = crate::data::vocab::message::message_note(m!(
            "Extensionality theorems can be registered by marking them with the `[ext]` attribute"
        ));
        let base = m!("No applicable extensionality theorem found for type", indent_expr(&ty));
        let with_err = match first_error {
            Some(err) => calls::message_append(base, m!("\n\n", err)),
            None => base,
        };
        let msg = calls::message_append(with_err, note);
        throw_error(m, msg)
    })
}

/// `evalApplyExtTheorem`: `apply_ext_theorem` on the main goal.
pub fn eval_apply_ext_theorem(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::lift_meta_tactic(t, |m, g| apply_ext_theorem_at(m, &g))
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
                let p = crate::tactic::elab::tactic::rcases::rcases_pat_to_rintro_pat(
                    &Syntax::from_obj(p.clone().into_obj()),
                );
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

/// `withExt1 g pats failIfUnchanged k`: one extensionality theorem, then `tryIntros` on each new
/// goal (`Lean/Elab/Tactic/Ext.lean`, Lean v4.38: only swallows `applyExtTheoremAt` errors, never
/// `rintro`/continuation errors!).
fn with_ext1(
    t: &mut TermM<'_>,
    g: &MVarId,
    pats: &[TSyntax],
    acc: &mut Acc,
    depth: usize,
    fail_if_unchanged: bool,
) -> MetaResult<usize> {
    let gs = match apply_ext_theorem_at(t.inner_mut(), g) {
        Ok(gs) => gs,
        Err(ex)
            if !fail_if_unchanged
                && !(lean_obj::except::LeanException::is_interrupt(&ex)
                    || lean_obj::except::LeanException::is_runtime(&ex)) =>
        {
            acc.push((g.clone(), pats.to_vec()));
            return Ok(0);
        }
        Err(ex) => return Err(ex),
    };
    let mut n = 0;
    for g in gs.iter() {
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
    with_ext1(t, g, pats, acc, depth - 1, fail_if_unchanged)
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
    use crate::core::rt::core_m::CoreOps as _;
    use crate::tactic::syntax;
    if !syntax::is_of_kind(stx, K_EXT.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let n_stx = syntax::arg(stx, 2);
    let n_q = if syntax::is_none(&n_stx) {
        None
    } else if syntax::is_node_of(&n_stx, syntax::null_kind(), 2) {
        Some(syntax::arg(&n_stx, 1).clone())
    } else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let pats_in: LArray<TSyntax> = LArray::from_vec(
        syntax::args(&syntax::arg(stx, 1))
            .iter()
            .map(|s| TSyntax::from_obj(s.clone().into_obj()))
            .collect(),
    );
    let pats = crate::tactic::elab::tactic::rcases::exports::expand_rintro_pats(
        &pats_in,
        LArray::new(),
        lean_types::Option::none(),
    );
    let pats: Vec<TSyntax> = pats.iter().cloned().collect();
    let depth = match &n_q {
        Some(n) => calls::nat_to_usize(&slean_init::core_data::init::meta::defs::tsyntax_get_nat(
            &TSyntax::from_obj(n.clone().into_obj()),
        )),
        None => 100,
    };
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let (used, gs) = ext_core(t.inner_mut(), &g, &pats, depth, true)?;
    let opts = crate::env::core_m_ops::checked_options(t.inner().inner().inner().context());
    let linter = crate::lean_globals::lean::elab::tactic::r_cases::UNUSED_R_CASES_PATTERN.get();
    if {
        use lean_types::lean::data::options::OptionApi as _;
        crate::core::rt::options::get_bool(&opts, linter.name(), linter.def_value().get())
    } && used < pats.len()
    {
        let rest = &pats[used..];
        let unused = crate::data::vocab::message::message_and_list(List::from_vec(
            rest.iter()
                .map(|p| m!("`", crate::core::rt::message::of_syntax(p.raw()), "`"))
                .collect(),
        ));
        let null = Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            crate::tactic::syntax::null_kind().clone(),
            LArray::from_vec(rest.iter().map(|p| p.raw().clone()).collect()),
        );
        // `Linter.logLint RCases.linter.unusedRCasesPattern stx msg`: a warning at `stx`.
        let msg = crate::elab::linter::init::lint_message(
            {
                use lean_types::lean::data::options::OptionApi as _;
                linter.name().clone()
            },
            null.clone(),
            m!("`ext` did not consume the patterns ", unused),
        );
        crate::core::rt::log::log_warning_at(t, &null, msg)?;
    }
    crate::tactic::elab::tactic::basic::replace_main_goal(
        t,
        &List::from_vec(gs.into_iter().map(|(g, _)| g).collect()),
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Ext.applyExtTheoremAt", boxed)]
    pub fn apply_ext_theorem_at(m: &mut MetaM<'_>, goal: MVarId) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::apply_ext_theorem_at(m, &goal)
    }

    /// Apply a single extensionality theorem to the current goal.
    #[lean_obj::builtin_tactic(
        "Lean.Elab.Tactic.Ext.applyExtTheorem",
        decl = "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.evalApplyExtTheorem",
        lean_src = "Lean/Elab/Tactic/Ext.lean:245",
        doc
    )]
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.evalApplyExtTheorem", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_apply_ext_theorem(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply_ext_theorem(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Elab.Tactic.Ext.ext",
        decl = "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.evalExt",
        lean_src = "Lean/Elab/Tactic/Ext.lean:305"
    )]
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.evalExt", boxed)]
    pub fn eval_ext(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_ext(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Ext.extCore", boxed)]
    pub fn ext_core(
        t: &mut TermM<'_>,
        g: MVarId,
        pats: List<TSyntax>,
        depth: &lean_obj::Nat,
        fail_if_unchanged: bool,
    ) -> MetaResult<lean_types::Prod<lean_obj::Nat, LArray<lean_types::Prod<MVarId, List<TSyntax>>>>>
    {
        crate::tactic::init_ports();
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
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::expr::Expr;
    if !crate::env::structure::is_structure(m.inner().env(), struct_name.clone()) {
        return throw_error(
            m,
            m!(
                "Internal error when constructing `ext` hypotheses: `",
                crate::data::vocab::message::message_of_name(struct_name.clone()),
                "` is not a structure"
            ),
        );
    }
    let struct_c = crate::tactic::meta::tactic::util::mk_const_with_level_params(m, struct_name)?;
    let ty = m.infer_type(struct_c.clone())?;
    let struct_name = struct_name.clone();
    m.forall_telescope(ty, false, move |m, params, _| {
        // `withImplicitBinderInfos params`.
        let mut lctx = m.lctx().clone();
        for p in params {
            let ExprView::Fvar { fvar_id } = p.view() else {
                continue;
            };
            lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                lctx,
                fvar_id.clone(),
                lean_types::lean::expr::BinderInfo::from_repr(1),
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
                                crate::env::structure::get_structure_fields_flattened(
                                    env,
                                    struct_name.clone(),
                                    false,
                                )
                            } else {
                                crate::env::structure::get_structure_fields(
                                    env,
                                    struct_name.clone(),
                                )
                            };
                            let mut hyps = Vec::new();
                            for field in fields.iter() {
                                let x_f = crate::meta::app_builder::exports::mk_projection(
                                    m,
                                    x.clone(),
                                    field.clone(),
                                )?;
                                let y_f = crate::meta::app_builder::exports::mk_projection(
                                    m,
                                    y.clone(),
                                    field.clone(),
                                )?;
                                if !crate::meta::infer_type::exports::is_proof(m, x_f.clone())? {
                                    hyps.push((
                                        field.clone(),
                                        crate::meta::app_builder::exports::mk_eq_heq(m, x_f, y_f)?,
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
        crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    m.with_local_context(empty, LArray::new(), |m| {
        with_ext_hyps(m, struct_name, flat, |m, params, x, y, hyps| {
            let eq = crate::meta::app_builder::exports::mk_eq(m, x.clone(), y.clone())?;
            let ty = hyps.iter().rev().fold(eq, |ty, (f, h)| {
                Expr::forall_e(f.clone(), h.clone(), ty, BinderInfo::Default)
            });
            let mut xs: Vec<Expr> = params.to_vec();
            xs.push(x);
            xs.push(y);
            crate::meta::binding::exports::mk_forall_fvars(
                m,
                &LArray::from_vec(xs),
                ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1),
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
        crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let ext_thm_name = ext_thm_name.clone();
    m.with_local_context(empty, LArray::new(), move |m| {
        let info = crate::core::rt::monad_env::get_const_info(m, ext_thm_name.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        m.forall_telescope_reducing(ty, false, false, move |m, args, ty| {
            let fail_not_eq = |m: &mut MetaM<'_>, ty: &Expr| -> MRes<Expr> {
                throw_error(
                    m,
                    m!(
                        "Expected a theorem proving a proposition of the form `x = y`, but `",
                        crate::data::vocab::message_format::of_const_name_port(ext_thm_name.clone(), false),
                        "` proves",
                        indent_expr(ty)
                    ),
                )
            };
            let Some(eq) = crate::data::util::recognizers::eq_q(&ty).get().cloned() else {
                return fail_not_eq(m, &ty);
            };
            let (x, y) = (eq.snd().fst().clone(), eq.snd().snd().clone());
            let Some(x_idx) = args.iter().position(|a| slean_leanobj::expr_eq::expr_eqv(a, &x)) else {
                return fail_not_eq(m, &ty);
            };
            let Some(y_idx) = args.iter().position(|a| slean_leanobj::expr_eq::expr_eqv(a, &y)) else {
                return fail_not_eq(m, &ty);
            };
            if x_idx + 1 != y_idx {
                return throw_error(
                    m,
                    m!(
                        "Expected `",
                        crate::data::vocab::message_format::of_expr_port(x.clone()),
                        "` and `",
                        crate::data::vocab::message_format::of_expr_port(y.clone()),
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
                if !crate::meta::infer_type::exports::is_proof(m, fvar.clone())? {
                    return throw_error(
                        m,
                        m!(
                            "Argument `",
                            crate::data::vocab::message_format::of_expr_port(fvar.clone()),
                            "` is not a proof, but all arguments after `",
                            crate::data::vocab::message_format::of_expr_port(x.clone()),
                            "` and `",
                            crate::data::vocab::message_format::of_expr_port(y.clone()),
                            "` must be proofs"
                        ),
                    );
                }
                let ExprView::Fvar { fvar_id } = fvar.view() else {
                    unreachable!("forallTelescopeReducing: its variables are free variables")
                };
                if rev_types.iter().any(|t| crate::data::vocab::expr2::contains_fvar(t, fvar_id)) {
                    return throw_error(
                        m,
                        m!(
                            "Argument `",
                            crate::data::vocab::message_format::of_expr_port(fvar.clone()),
                            "` is depended upon by a subsequent argument, which is not supported for arguments after `",
                            crate::data::vocab::message_format::of_expr_port(x.clone()),
                            "` and `",
                            crate::data::vocab::message_format::of_expr_port(y.clone()),
                            "`"
                        ),
                    );
                }
            }
            let conj = crate::data::vocab::expr3::mk_and_n(List::from_vec(rev_types.clone()));
            // Everything implicit but the instance implicits.
            let mut lctx = m.lctx().clone();
            for fvar in &args[..start_idx] {
                let ExprView::Fvar { fvar_id } = fvar.view() else { continue };
                let bi = crate::meta::meta_basic::exports::fvar_id_get_binder_info(m, fvar_id.clone())?;
                // `.default` (0) or `.strictImplicit` (2).
                if bi == 0 || bi == 2 {
                    lctx = crate::data::vocab::local_context::lctx_set_binder_info(lctx, fvar_id.clone(), lean_types::lean::expr::BinderInfo::from_repr(1));
                }
            }
            let prefix = LArray::from_vec(args[..start_idx].to_vec());
            let body = crate::data::vocab::expr3::mk_iff(ty.clone(), conj);
            m.with_lctx(lctx, move |m| {
                crate::meta::binding::exports::mk_forall_fvars(m, &prefix, body, false, true, true, lean_types::lean::expr::BinderInfo::from_repr(1))
            })
        })
    })
}

/// Exported entry points (Lean's ABI shapes) of the `@[ext]` structure-lemma types.
pub mod ext_type_exports {
    use super::*;

    /// `withExtHyps struct flat k`, `k` a compiled continuation.
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.withExtHyps", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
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

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.mkExtType",
        boxed
    )]
    pub fn mk_ext_type(
        m: &mut MetaM<'_>,
        struct_name: Name,
        flat: bool,
    ) -> MRes<lean_types::lean::expr::Expr> {
        super::mk_ext_type(m, &struct_name, flat)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.mkExtIffType",
        boxed
    )]
    pub fn mk_ext_iff_type(
        m: &mut MetaM<'_>,
        ext_thm_name: Name,
    ) -> MRes<lean_types::lean::expr::Expr> {
        super::mk_ext_iff_type(m, &ext_thm_name)
    }
}

// ---- `realizeExtTheorem` / `realizeExtIffTheorem` and the `@[ext]` attribute (src/Lean/Elab/Tactic/Ext.lean).

use lean_obj::Value as _;

fn qn(s: &str) -> Name {
    let parts: Vec<&str> = s.split('.').collect();
    crate::core::rt::names::name(&parts)
}

/// `by intro $params* {..} {..}; intros; subst_eqs; rfl` (the quotation of `realizeExtTheorem`),
/// `params` the parameters' holes.
#[rustfmt::skip]
fn ext_proof_stx(q: &crate::tactic::quote::Q, params: &[Syntax]) -> Syntax {
    let n = qn;
    q.node_of(&n("Lean.Parser.Term.byTactic"), vec![
        q.atom("by"),
        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                q.null(vec![
                    q.node_of(&n("Lean.Parser.Tactic.intro"), vec![
                        q.atom("intro"),
                        q.null({
                            let mut v: Vec<Syntax> = params.to_vec();
                            v.extend([
                            q.node_of(&n("Lean.Parser.Term.structInst"), vec![
                                q.atom("{"),
                                q.null(vec![]),
                                q.node_of(&n("Lean.Parser.Term.structInstFields"), vec![
                                    q.null(vec![]),
                                ]),
                                q.node_of(&n("Lean.Parser.Term.optEllipsis"), vec![
                                    q.null(vec![
                                        q.atom(".."),
                                    ]),
                                ]),
                                q.null(vec![]),
                                q.atom("}"),
                            ]),
                            q.node_of(&n("Lean.Parser.Term.structInst"), vec![
                                q.atom("{"),
                                q.null(vec![]),
                                q.node_of(&n("Lean.Parser.Term.structInstFields"), vec![
                                    q.null(vec![]),
                                ]),
                                q.node_of(&n("Lean.Parser.Term.optEllipsis"), vec![
                                    q.null(vec![
                                        q.atom(".."),
                                    ]),
                                ]),
                                q.null(vec![]),
                                q.atom("}"),
                            ]),
                            ]);
                            v
                        }),
                    ]),
                    q.atom(";"),
                    q.node_of(&n("Lean.Parser.Tactic.intros"), vec![
                        q.atom("intros"),
                        q.null(vec![]),
                    ]),
                    q.atom(";"),
                    q.node_of(&n("Lean.Parser.Tactic.substEqs"), vec![
                        q.atom("subst_eqs"),
                    ]),
                    q.atom(";"),
                    q.node_of(&n("Lean.Parser.Tactic.tacticRfl"), vec![
                        q.atom("rfl"),
                    ]),
                ]),
            ]),
        ]),
    ])
}

/// The proof script of `realizeExtIffTheorem`'s quotation, `extName` spliced as a global
/// identifier (`mkCIdent`).
#[rustfmt::skip]
fn ext_iff_proof_stx(q: &crate::tactic::quote::Q, ext_name: &Name) -> Syntax {
    use crate::tactic::quote::decl;
    let n = qn;
    let _ = decl;
    q.node_of(&n("Lean.Parser.Term.byTactic"), vec![
        q.atom("by"),
        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                q.null(vec![
                    q.node_of(&n("Lean.Parser.Tactic.intros"), vec![
                        q.atom("intros"),
                        q.null(vec![]),
                    ]),
                    q.null(vec![]),
                    q.node_of(&n("Lean.Parser.Tactic.refine"), vec![
                        q.atom("refine"),
                        q.node_of(&n("Lean.Parser.Term.anonymousCtor"), vec![
                            q.atom("⟨"),
                            q.null(vec![
                                q.node_of(&n("Lean.Parser.Term.syntheticHole"), vec![
                                    q.atom("?"),
                                    q.atom("_"),
                                ]),
                                q.atom(","),
                                q.node_of(&n("Lean.Parser.Term.syntheticHole"), vec![
                                    q.atom("?"),
                                    q.atom("_"),
                                ]),
                            ]),
                            q.atom("⟩"),
                        ]),
                    ]),
                    q.null(vec![]),
                    q.node_of(&n("Lean.cdot"), vec![
                        q.node_of(&n("Lean.cdotTk"), vec![
                            q.atom("·"),
                        ]),
                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                q.null(vec![
                                    q.node_of(&n("Lean.Parser.Tactic.intro"), vec![
                                        q.atom("intro"),
                                        q.null(vec![
                                            q.ident("h", &n("h"), vec![]),
                                        ]),
                                    ]),
                                    q.atom(";"),
                                    q.node_of(&n("Lean.Parser.Tactic.cases"), vec![
                                        q.atom("cases"),
                                        q.null(vec![
                                            q.node_of(&n("Lean.Parser.Tactic.elimTarget"), vec![
                                                q.null(vec![]),
                                                q.ident("h", &n("h"), vec![]),
                                            ]),
                                        ]),
                                        q.null(vec![]),
                                        q.null(vec![]),
                                    ]),
                                    q.atom(";"),
                                    q.node_of(&n("Lean.Parser.Tactic.tactic_<;>_"), vec![
                                        q.node_of(&n("Lean.Parser.Tactic.tacticAnd_intros"), vec![
                                            q.atom("and_intros"),
                                        ]),
                                        q.atom("<;>"),
                                        q.node_of(&n("Lean.Parser.Tactic.paren"), vec![
                                            q.atom("("),
                                            q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                                q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                    q.null(vec![
                                                        q.node_of(&n("Lean.Parser.Tactic.intros"), vec![
                                                            q.atom("intros"),
                                                            q.null(vec![]),
                                                        ]),
                                                        q.atom(";"),
                                                        q.node_of(&n("Lean.Parser.Tactic.first"), vec![
                                                            q.atom("first"),
                                                            q.null(vec![
                                                                q.node_of(&n("group"), vec![
                                                                    q.atom("|"),
                                                                    q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                                                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                                            q.null(vec![
                                                                                q.node_of(&n("Lean.Parser.Tactic.tacticRfl"), vec![
                                                                                    q.atom("rfl"),
                                                                                ]),
                                                                            ]),
                                                                        ]),
                                                                    ]),
                                                                ]),
                                                                q.node_of(&n("group"), vec![
                                                                    q.atom("|"),
                                                                    q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                                                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                                            q.null(vec![
                                                                                q.node_of(&n("Lean.Parser.Tactic.simp"), vec![
                                                                                    q.atom("simp"),
                                                                                    q.node_of(&n("Lean.Parser.Tactic.optConfig"), vec![
                                                                                        q.null(vec![]),
                                                                                    ]),
                                                                                    q.null(vec![]),
                                                                                    q.null(vec![]),
                                                                                    q.null(vec![]),
                                                                                    q.null(vec![]),
                                                                                ]),
                                                                            ]),
                                                                        ]),
                                                                    ]),
                                                                ]),
                                                                q.node_of(&n("group"), vec![
                                                                    q.atom("|"),
                                                                    q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                                                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                                            q.null(vec![
                                                                                q.node_of(&n("Lean.Parser.Tactic.fail"), vec![
                                                                                    q.atom("fail"),
                                                                                    q.null(vec![
                                                                                        q.node_of(&n("str"), vec![
                                                                                            q.atom("\"Failed to prove converse of ext theorem\""),
                                                                                        ]),
                                                                                    ]),
                                                                                ]),
                                                                            ]),
                                                                        ]),
                                                                    ]),
                                                                ]),
                                                            ]),
                                                        ]),
                                                    ]),
                                                ]),
                                            ]),
                                            q.atom(")"),
                                        ]),
                                    ]),
                                ]),
                            ]),
                        ]),
                    ]),
                    q.null(vec![]),
                    q.node_of(&n("Lean.cdot"), vec![
                        q.node_of(&n("Lean.cdotTk"), vec![
                            q.atom("·"),
                        ]),
                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                q.null(vec![
                                    q.node_of(&n("Lean.Parser.Tactic.intro"), vec![
                                        q.atom("intro"),
                                        q.null(vec![]),
                                    ]),
                                    q.atom(";"),
                                    q.node_of(&n("Lean.Parser.Tactic.paren"), vec![
                                        q.atom("("),
                                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                q.null(vec![
                                                    q.node_of(&n("Lean.Parser.Tactic.tacticRepeat_"), vec![
                                                        q.atom("repeat"),
                                                        q.node_of(&n("Lean.Parser.Tactic.tacticSeq"), vec![
                                                            q.node_of(&n("Lean.Parser.Tactic.tacticSeq1Indented"), vec![
                                                                q.null(vec![
                                                                    q.node_of(&n("Lean.Parser.Tactic.cases"), vec![
                                                                        q.atom("cases"),
                                                                        q.null(vec![
                                                                            q.node_of(&n("Lean.Parser.Tactic.elimTarget"), vec![
                                                                                q.null(vec![]),
                                                                                q.node_of(&n("term‹_›"), vec![
                                                                                    q.atom("‹"),
                                                                                    q.node_of(&n("term_∧_"), vec![
                                                                                        q.node_of(&n("Lean.Parser.Term.hole"), vec![
                                                                                            q.atom("_"),
                                                                                        ]),
                                                                                        q.atom("∧"),
                                                                                        q.node_of(&n("Lean.Parser.Term.hole"), vec![
                                                                                            q.atom("_"),
                                                                                        ]),
                                                                                    ]),
                                                                                    q.atom("›"),
                                                                                ]),
                                                                            ]),
                                                                        ]),
                                                                        q.null(vec![]),
                                                                        q.null(vec![]),
                                                                    ]),
                                                                ]),
                                                            ]),
                                                        ]),
                                                    ]),
                                                ]),
                                            ]),
                                        ]),
                                        q.atom(")"),
                                    ]),
                                    q.atom(";"),
                                    q.node_of(&n("Lean.Parser.Tactic.tactic_<;>_"), vec![
                                        q.node_of(&n("Lean.Parser.Tactic.apply"), vec![
                                            q.atom("apply"),
                                            crate::tactic::quote::mk_c_ident(ext_name),
                                        ]),
                                        q.atom("<;>"),
                                        q.node_of(&n("Lean.Parser.Tactic.assumption"), vec![
                                            q.atom("assumption"),
                                        ]),
                                    ]),
                                ]),
                            ]),
                        ]),
                    ]),
                ]),
            ]),
        ]),
    ])
}

type TermRes<T> = Result<T, lean_types::lean::exception::Exception>;

fn term_env(t: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use crate::core::rt::core_m::CoreOps as _;
    t.inner().inner().env()
}

/// `withLCtx {} {} x` at `TermElabM`: `x` in an empty local context.
fn with_empty_lctx<R>(t: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    use crate::meta::term::TermOps as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let empty = lean_types::lean::local_context::LocalContext::from_obj(
        crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let mctx = t
        .meta()
        .ctx()
        .clone()
        .with_lctx(empty)
        .with_local_instances(LArray::new());
    t.with_meta_ctx(&mctx, x)
}

/// `withDeclName n x` at `TermElabM` through slean-elab's port (the declaration name, the info
/// context's parent and the auxiliary-name prefix, so `match` auxiliaries are `n.match_<i>`).
fn with_decl_name(
    t: &mut TermM<'_>,
    n: &Name,
    x: impl Fn(&mut TermM<'_>) -> TermRes<()> + 'static,
) -> TermRes<()> {
    let (k, _scope) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |t, _| {
            x(t).map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
    crate::elab::term::term_elab_m::with_decl_name(t, n.clone(), k.into_obj())?;
    Ok(())
}

/// `withoutExporting x` at `TermElabM` (src/Lean/Environment.lean): `x` with the environment's
/// exporting flag off in a module, the flag put back afterwards.
fn without_exporting<T>(
    t: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermRes<T>,
) -> TermRes<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = term_env(t);
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(t);
    }
    crate::meta::imports::meta_modify_env(t.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = x(t);
    crate::meta::imports::meta_modify_env(t.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `Name.isAtomic n`: anonymous, or one component.
fn name_is_atomic(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
            matches!(pre.view(), NameView::Anonymous)
        }
        _ => true,
    }
}

/// Whether `try … catch` at `TermElabM` hands `ex` to its handler (runtime exceptions pass).
fn catchable(ex: &lean_types::lean::exception::Exception) -> bool {
    !crate::env::core_m::is_runtime(ex.clone())
}

/// The elaborated proof of a realized theorem: `withoutExporting <| withSynthesize do
/// elabTermEnsuringType (expectedType? := type) (implicitLambda := …) stx`, then its metavariables
/// instantiated (none may remain).
fn elab_realized_proof(
    t: &mut TermM<'_>,
    ty: &lean_types::lean::expr::Expr,
    implicit_lambda: bool,
    what: &str,
    stx: impl FnOnce(&mut TermM<'_>) -> TermRes<Syntax>,
) -> TermRes<lean_types::lean::expr::Expr> {
    let pf = without_exporting(t, |t| {
        crate::elab::synthetic_m_vars::with_synthesize(
            t,
            |t| {
                let stx = stx(t)?;
                crate::elab::term::term_elab_m::elab_term_ensuring_type(
                    t,
                    stx,
                    lean_types::Option::some(ty.clone()),
                    true,
                    implicit_lambda,
                    lean_types::Option::none(),
                )
            },
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::No as u8,
        )
    })?;
    let pf = t.inner_mut().instantiate_mvars(pf);
    if pf.has_mvar() {
        let msg = m!(
            "Internal error: Synthesized `",
            what,
            "` proof contains metavariables",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_expr(&pf))
        );
        return throw_error(t.inner_mut(), msg);
    }
    Ok(pf)
}

/// `addDecl <| Declaration.thmDecl { name, type, value, levelParams }`.
fn add_theorem(
    t: &mut TermM<'_>,
    name: &Name,
    ty: lean_types::lean::expr::Expr,
    value: lean_types::lean::expr::Expr,
    level_params: List<Name>,
) -> TermRes<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, TheoremVal,
        TheoremValApi as _,
    };
    let cv = ConstantVal::mk(name.clone(), level_params, ty);
    let thm = TheoremVal::mk(cv, value, List::cons(name.clone(), List::nil()));
    crate::env::add_decl::add_decl(t.inner_mut().inner_mut(), Declaration::thm_decl(thm), false)?;
    Ok(())
}

/// `realizeExtTheorem structName flat`: the structure's `ext` theorem, generated (and proved by
/// `intro … {..} {..}; intros; subst_eqs; rfl`) unless it exists.
pub fn realize_ext_theorem(t: &mut TermM<'_>, struct_name: &Name, flat: bool) -> TermRes<Name> {
    use lean_types::lean::declaration::InductiveValApi as _;
    let env = term_env(t);
    if !crate::env::structure::is_structure(env.clone(), struct_name.clone()) {
        let msg = m!(
            "Internal error when realizing `ext` theorem: `",
            struct_name.clone(),
            "` is not a structure"
        );
        return throw_error(t.inner_mut(), msg);
    }
    let ext_name = Name::str(struct_name.clone(), lean_obj::LString::new("ext"));
    if !crate::env::environment::contains(env.clone(), ext_name.clone(), true) {
        let r = with_empty_lctx(t, |t| {
            use crate::meta::term::TermOps as _;
            t.without_err_to_sorry(|t| {
                let (sn, en) = (struct_name.clone(), ext_name.clone());
                with_decl_name(t, &ext_name, move |t| -> TermRes<()> {
                    let (struct_name, ext_name) = (&sn, &en);
                    let ty = mk_ext_type(t.inner_mut(), struct_name, flat)?;
                    let pf = elab_realized_proof(t, &ty, false, "ext", |t| {
                        let ind_val = crate::elab::term::term_elab_m::get_const_info_induct(
                            t,
                            struct_name.clone(),
                        )?;
                        let core = t.inner().inner().ctx().clone();
                        let q = crate::tactic::quote::Q::new(&core);
                        let hole = q.node_of(&qn("Lean.Parser.Term.hole"), vec![q.atom("_")]);
                        let n = ind_val.num_params().to_u64().unwrap_or(0) as usize;
                        let params = vec![hole; n];
                        Ok(ext_proof_stx(&q, &params))
                    })?;
                    let info = crate::core::rt::monad_env::get_const_info(t, struct_name.clone())?;
                    add_theorem(
                        t,
                        ext_name,
                        ty,
                        pf,
                        crate::data::vocab::declaration::level_params(&info),
                    )?;
                    let n = ext_name.clone();
                    crate::meta::imports::meta_modify_env(t.inner_mut(), move |env| {
                        crate::core::modifiers::add_protected(env, n)
                    });
                    let r = crate::core::rt::core_m::CoreOps::ref_(t.inner().inner());
                    crate::elab::log::add_declaration_ranges_from_syntax(
                        t,
                        ext_name.clone(),
                        &r,
                        &Syntax::missing(),
                    );
                    Ok(())
                })
            })
        });
        if let Err(e) = r {
            if !catchable(&e) {
                return Err(e);
            }
            let msg = m!(
                "Failed to generate an `ext` theorem for `",
                crate::data::vocab::message_format::of_const_name_port(struct_name.clone(), false),
                "`: ",
                crate::env::exception::to_message_data(e)
            );
            return throw_error(t.inner_mut(), msg);
        }
    }
    Ok(ext_name)
}

/// `realizeExtIffTheorem extName`: the `ext_iff` theorem of an `ext` theorem (`S.ext` →
/// `S.ext_iff`, else `extName.ext_iff`), generated (and proved by its tactic script) unless it
/// exists.
pub fn realize_ext_iff_theorem(t: &mut TermM<'_>, ext_name: &Name) -> TermRes<Name> {
    use lean_types::init::prelude::NameView;
    let ext_iff_name = match ext_name.view() {
        NameView::Str { pre, str, .. } => Name::str(
            pre.clone(),
            lean_obj::LString::new(&format!("{}_iff", str.as_str())),
        ),
        _ => Name::str(ext_name.clone(), lean_obj::LString::new("ext_iff")),
    };
    let env = term_env(t);
    if !crate::env::environment::contains(env.clone(), ext_iff_name.clone(), true) {
        let r = (|| -> TermRes<()> {
            let info = crate::core::rt::monad_env::get_const_info(t, ext_name.clone())?;
            with_empty_lctx(t, |t| {
                use crate::meta::term::TermOps as _;
                t.without_err_to_sorry(|t| {
                    let (en, ein, lps) = (
                        ext_name.clone(),
                        ext_iff_name.clone(),
                        crate::data::vocab::declaration::level_params(&info),
                    );
                    with_decl_name(t, &ext_iff_name, move |t| -> TermRes<()> {
                        let (ext_name, ext_iff_name) = (&en, &ein);
                        let ty = mk_ext_iff_type(t.inner_mut(), ext_name)?;
                        let pf = elab_realized_proof(t, &ty, true, "ext_iff", |t| {
                            let core = t.inner().inner().ctx().clone();
                            let q = crate::tactic::quote::Q::new(&core);
                            Ok(ext_iff_proof_stx(&q, ext_name))
                        })?;
                        add_theorem(t, ext_iff_name, ty, pf, lps.clone())?;
                        // Only declarations in a namespace can be protected.
                        if !name_is_atomic(ext_iff_name) {
                            let n = ext_iff_name.clone();
                            crate::meta::imports::meta_modify_env(t.inner_mut(), move |env| {
                                crate::core::modifiers::add_protected(env, n)
                            });
                        }
                        let r = crate::core::rt::core_m::CoreOps::ref_(t.inner().inner());
                        crate::elab::log::add_declaration_ranges_from_syntax(
                            t,
                            ext_iff_name.clone(),
                            &r,
                            &Syntax::missing(),
                        );
                        Ok(())
                    })
                })
            })
        })();
        if let Err(e) = r {
            if !catchable(&e) {
                return Err(e);
            }
            let msg = lean_types::lean::message::MessageData::compose(
                m!(
                    "Failed to generate an `ext_iff` theorem from `",
                    crate::data::vocab::message_format::of_const_name_port(ext_name.clone(), false),
                    "`: ",
                    crate::env::exception::to_message_data(e)
                ),
                crate::data::vocab::message::message_hint_prime(m!(
                    "Try `@[ext (iff := false)]` to prevent generating an `ext_iff` theorem."
                )),
            );
            return throw_error(t.inner_mut(), msg);
        }
    }
    Ok(ext_iff_name)
}

/// The optional `(iff := false)` / `(flat := false)` group of an `ext` attribute: none (an empty
/// node), the `false` token, or a mismatch.
fn ext_attr_flag(opt: &Syntax, kind: &str) -> Result<Option<Syntax>, ()> {
    let args: Vec<Syntax> = crate::tactic::syntax::args(opt).iter().cloned().collect();
    match args.len() {
        0 => Ok(None),
        1 if crate::tactic::syntax::is_of_kind(&args[0], &qn(kind))
            && crate::tactic::syntax::args(&args[0]).len() == 5 =>
        {
            Ok(Some(crate::tactic::syntax::arg(&args[0], 3)))
        }
        _ => Err(()),
    }
}

/// The `ext` attribute's `add` body at `TermElabM`: a structure gets its `ext` theorem realized; a
/// theorem `x = y` between variables is added to `extExtension` under its type's keys with its
/// priority; then (unless `(iff := false)`) its `ext_iff` theorem is realized.
fn ext_attr_add_term(
    t: &mut TermM<'_>,
    decl_name: &Name,
    stx: &Syntax,
    kind: lean_types::lean::attributes::AttributeKind,
) -> TermRes<()> {
    use lean_types::lean::meta::tactic::ext::ExtTheoremApi as _;
    let invalid = |t: &mut TermM<'_>| -> TermRes<()> {
        throw_error(t.inner_mut(), m!("Invalid `[ext]` attribute syntax"))
    };
    let args: Vec<Syntax> = crate::tactic::syntax::args(stx).iter().cloned().collect();
    if !crate::tactic::syntax::is_of_kind(stx, &qn("Lean.Parser.Attr.ext")) || args.len() != 4 {
        return invalid(t);
    }
    let (Ok(iff_false), Ok(flat_false)) = (
        ext_attr_flag(&args[1], "Lean.Parser.Attr.extIff"),
        ext_attr_flag(&args[2], "Lean.Parser.Attr.extFlat"),
    ) else {
        return invalid(t);
    };
    let prio_args: Vec<Syntax> = crate::tactic::syntax::args(&args[3])
        .iter()
        .cloned()
        .collect();
    let prio = match prio_args.as_slice() {
        [] => None,
        [p] => Some(p.clone()),
        _ => return invalid(t),
    };
    let iff = iff_false.is_none();
    let flat = flat_false.is_none();
    let mut decl_name = decl_name.clone();
    if crate::env::structure::is_structure(term_env(t), decl_name.clone()) {
        let d = decl_name.clone();
        decl_name = crate::tactic::elab::tactic::rcases::with_ref_term_pub(t, stx, |t| {
            realize_ext_theorem(t, &d, flat)
        })?;
    } else if let Some(stx) = flat_false {
        return crate::core::rt::monad_env::throw_error_at(
            t,
            &stx,
            m!("Unexpected `flat` configuration on `[ext]` theorem"),
        );
    }
    let info = crate::core::rt::monad_env::get_const_info(t, decl_name.clone())?;
    let decl_ty = crate::tactic::calls::constant_info_val(&info)
        .r#type()
        .clone();
    let (_, _, decl_ty) = t
        .inner_mut()
        .with_transparency(TransparencyMode::Default, |m| {
            crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
                m,
                decl_ty,
                true,
                None,
                lean_types::lean::metavar_context::MetavarKind::Natural,
            )
        })?;
    let fail_not_eq = |t: &mut TermM<'_>, ty: &lean_types::lean::expr::Expr| -> TermRes<()> {
        throw_error(
            t.inner_mut(),
            m!(
                "`[ext]` attribute only applies to structures and to theorems proving `x = y` where `x` and `y` are variables, but this theorem proves",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_expr(ty))
            ),
        )
    };
    let eq = {
        let f = crate::data::vocab::expr::get_app_fn(&decl_ty);
        let a: Vec<lean_types::lean::expr::Expr> =
            crate::data::vocab::expr::get_app_args(decl_ty.clone())
                .iter()
                .cloned()
                .collect();
        match f.view() {
            ExprView::Const { decl_name: c, .. }
                if calls::name_beq(c, NAME_EQ.get()) && a.len() == 3 =>
            {
                Some((a[0].clone(), a[1].clone(), a[2].clone()))
            }
            _ => None,
        }
    };
    let Some((ty, lhs, rhs)) = eq else {
        return fail_not_eq(t, &decl_ty);
    };
    if !(lhs.is_mvar() && rhs.is_mvar()) {
        return fail_not_eq(t, &decl_ty);
    }
    let keys = t
        .inner_mut()
        .with_reducible(|m| crate::meta::discr_tree::main::mk_path(m, ty, false))?;
    // `liftMacroM <| evalPrio (prio.getD (← `(prio| default)))`
    let prio_stx = match prio {
        Some(p) => p,
        None => {
            let core = t.inner().inner().ctx().clone();
            let q = crate::tactic::quote::Q::new(&core);
            q.node_of(&qn("prioDefault"), vec![q.atom("default")])
        }
    };
    let priority = lean_obj::Nat::from_obj(crate::elab::term::term_elab_m::lift_macro_m_spec(
        t,
        eval_prio_pap(prio_stx.into_obj()).into_obj(),
    )?);
    let entry =
        lean_types::lean::meta::tactic::ext::ExtTheorem::mk(decl_name.clone(), priority, keys);
    let ns = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        t.inner().inner().ctx().to_cold().curr_namespace().clone()
    };
    let ext = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::tactic::ext::EXT_EXTENSION
            .get()
            .clone(),
    );
    crate::meta::imports::meta_modify_env(t.inner_mut(), |env| {
        crate::env::scoped_env_extension::add_core(env, ext, entry.into_obj(), kind, ns)
    });
    if iff {
        crate::tactic::elab::tactic::rcases::with_ref_term_pub(t, stx, |t| {
            realize_ext_iff_theorem(t, &decl_name)
        })?;
    }
    Ok(())
}

lean_obj::import! {
    /// `Lean.evalPrio stx : MacroM Nat` (Init), as a `MacroM` action.
    pap fn eval_prio_pap(stx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_evalPrio___boxed" / 3;
}

/// The `ext` attribute's `add` (`initFn._lam_4`; its six hoisted constants first): the body at
/// `MetaM.run' <| TermElabM.run'`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.initFn._lam_5._@.Lean.Elab.Tactic.Ext.2565641293._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn ext_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    _x2: lean_obj::Obj,
    _x3: lean_obj::Obj,
    _x4: lean_obj::Obj,
    _x5: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: lean_obj::Obj,
    kind: u8,
) -> TermRes<lean_obj::Obj> {
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    let kind = lean_types::lean::attributes::AttributeKind::from_repr(kind);
    crate::meta::startup::run_meta(c, |m| {
        let (k, _scope) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
            0,
            move |t, _| {
                ext_attr_add_term(t, &decl, &stx, kind)
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            },
        );
        crate::elab::term::term_elab_m::term_elab_m_run_prime(
            m,
            k.into_obj(),
            crate::meta::mk_iff::default_term_context(),
            crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone(),
        )
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// The `ext` attribute's `erase` (`initFn._lam_2`; `instInhabitedExtTheorems.default` captured):
/// the declaration erased from `extExtension`'s state, or "Cannot erase `[ext]` attribute from
/// …" when it is not an `@[ext]` theorem.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.initFn._lam_3._@.Lean.Elab.Tactic.Ext.2565641293._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn ext_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _inhabited: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> TermRes<lean_obj::Obj> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::meta::tactic::ext::{ExtTheorem, ExtTheorems};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let decl = Name::from_obj(decl);
    let ext = ScopedEnvExtension::<ExtTheorem, ExtTheorem, ExtTheorems>::from_obj(
        crate::lean_globals::lean::meta::tactic::ext::EXT_EXTENSION
            .get()
            .clone(),
    );
    let env = crate::core::rt::core_m::CoreOps::env(c);
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let s = crate::env::typed::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::ext::INST_INHABITED_EXT_THEOREMS.get(),
        &ext,
        env,
        &async_mode,
        false,
    );
    if !crate::tactic_meta::meta::tactic::ext::exports::ext_theorems_contains(&s, decl.clone()) {
        return crate::core::rt::monad_env::throw_error(
            c,
            m!(
                "Cannot erase `[ext]` attribute from `",
                crate::data::vocab::message_format::of_const_name_port(decl, false),
                "`: It does not have this attribute"
            ),
        );
    }
    let s = crate::tactic_meta::meta::tactic::ext::exports::ext_theorems_erase_core(s, decl);
    let f =
        lean_obj::closure::Closure::from_fn_with(vec![s.into_obj()], 1, |caps, _| caps[0].clone())
            .into_obj();
    crate::core::rt::core_m::CoreOps::modify_env(c, move |env| {
        crate::env::scoped_env_extension::modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            f,
        )
    });
    Ok(lean_obj::Obj::boxed(0))
}

lean_obj::import! {
    pap fn ext_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj, x5: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_Tactic_Ext_0__Lean_Elab_Tactic_Ext_initFn___lam__5_00___x40_Lean_Elab_Tactic_Ext_2565641293____hygCtx___hyg_2____boxed" / 12;
    pap fn ext_attr_erase_pap(inhabited: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_Tactic_Ext_0__Lean_Elab_Tactic_Ext_initFn___lam__3_00___x40_Lean_Elab_Tactic_Ext_2565641293____hygCtx___hyg_2____boxed" / 5;
}

/// `builtin_initialize registerBuiltinAttribute { name := `ext, descr := "Marks a theorem as an
/// extensionality theorem", add, erase }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Ext.0.Lean.Elab.Tactic.Ext.initFn._@.Lean.Elab.Tactic.Ext.2565641293._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ext_attr() -> Result<(), lean_types::init::system::io_error::Error> {
    let b = || lean_obj::Obj::boxed(0);
    crate::meta::startup::register_builtin_attribute(
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Ext"],
            &["Lean", "Elab", "Tactic", "Ext", "initFn"],
            2565641293,
            2,
        ),
        qn("ext"),
        "Marks a theorem as an extensionality theorem",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        ext_attr_add_pap(b(), b(), b(), b(), b(), b()),
        ext_attr_erase_pap(b()),
    )
    .map(drop)
}
