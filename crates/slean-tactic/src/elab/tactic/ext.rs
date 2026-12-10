//! `Lean.Elab.Tactic.Ext` (`Lean/Elab/Tactic/Ext.lean`): the `ext` machinery that applies
//! extensionality theorems (`applyExtTheoremAt`, `apply_ext_theorem`, `extCore`).
//!
//! `evalExt` (the `ext` tactic) is the tactic-meta track's. Not ported (the compiled originals
//! run): the `@[ext]` attribute on structures (generating the `ext` and `ext_iff` theorems).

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
    if lean_calls::lean::elab::tactic::ext::option_get_bool_at_ext(
        &opts,
        lean_obj::Value::as_obj(linter),
    ) && used < pats.len()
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
        lean_calls::lean::elab::tactic::ext::log_lint_at_eval_ext(
            t,
            lean_obj::Value::as_obj(linter).clone(),
            null,
            m!("`ext` did not consume the patterns ", unused),
        )?;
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
