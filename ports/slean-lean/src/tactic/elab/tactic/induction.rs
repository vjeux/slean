//! `Lean.Elab.Tactic.Induction` (`Lean/Elab/Tactic/Induction.lean`): `induction` and `cases`. The
//! alternative syntax accessors, the eliminator application (`ElimApp.mkElimApp`,
//! `ElimApp.setMotiveArg`), the alternatives' evaluation (`ElimApp.evalAlts` with its incremental
//! snapshots and info trees, `checkAltNames`, `saveAltVarsInfo`), the `with` clause expansion, the
//! eliminator choice (`getElimNameInfo`, `elabTermForElim`), the targets (`elabElimTargets`,
//! `generalizeTargets`, `checkInductionTargets`, `generalizeVars`) and the tactic entry points
//! (`evalInduction`, `evalCases`, `mkInitialTacticInfoForInduction`).

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{
    lift_meta_m_at_main, lift_meta_tactic_aux, with_main_context,
};
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::elim_info::{get_elim_expr_info, get_elim_info};
use crate::tactic::meta::tactic::util::{throw_error, throw_tactic_ex};
use crate::tactic::names;
use crate::tactic::runtime::{TacticCtxOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal};
use lean_types::lean::elab::tactic::induction::{Alt, AltApi, ElimAppResult, ElimAppResultApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::meta::tactic::elim_info::{ElimAltInfoApi, ElimInfo, ElimInfoApi};
use lean_types::lean::meta::tactic::generalize::{GeneralizeArg, GeneralizeArgApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

static KIND_HOLE: LeanStatic<Name> = LeanStatic::new();
static KIND_ELIM_TARGET: LeanStatic<Name> = LeanStatic::new();
static KIND_BINDER_IDENT: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();
static KIND_SYNTHETIC_HOLE: LeanStatic<Name> = LeanStatic::new();
static KIND_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static KIND_CASES: LeanStatic<Name> = LeanStatic::new();
static KIND_FUN_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static KIND_FUN_CASES: LeanStatic<Name> = LeanStatic::new();
static NAME_UNDERSCORE: LeanStatic<Name> = LeanStatic::new();
static NAME_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static NAME_CASES: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();
static NAME_ELAB_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static TRACE_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static OPT_CUSTOM_ELIMINATORS: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_HOLE.set(dotted(&["Lean", "Parser", "Term", "hole"]));
    KIND_ELIM_TARGET.set(dotted(&["Lean", "Parser", "Tactic", "elimTarget"]));
    KIND_BINDER_IDENT.set(dotted(&["Lean", "binderIdent"]));
    NAME_H.set(dotted(&["h"]));
    NAME_ELAB_INDUCTION.set(dotted(&["Elab", "induction"]));
    KIND_SYNTHETIC_HOLE.set(dotted(&["Lean", "Parser", "Term", "syntheticHole"]));
    KIND_INDUCTION.set(dotted(&["Lean", "Parser", "Tactic", "induction"]));
    KIND_CASES.set(dotted(&["Lean", "Parser", "Tactic", "cases"]));
    KIND_FUN_INDUCTION.set(dotted(&["Lean", "Parser", "Tactic", "funInduction"]));
    KIND_FUN_CASES.set(dotted(&["Lean", "Parser", "Tactic", "funCases"]));
    NAME_UNDERSCORE.set(names::simple("_"));
    NAME_INDUCTION.set(names::simple("induction"));
    NAME_CASES.set(names::simple("cases"));
    NAME_X.set(names::simple("x"));
    TRACE_INDUCTION.set(dotted(&["Elab", "induction"]));
    OPT_CUSTOM_ELIMINATORS.set(dotted(&["tactic", "customEliminators"]));
}

fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

// The alternative syntax (`inductionAlt`), expanded to one left-hand side.

/// `getAltLhses alt`.
pub fn get_alt_lhses(alt: &Syntax) -> Syntax {
    syntax::arg(alt, 0)
}

/// `getFirstAltLhs alt`.
pub fn get_first_alt_lhs(alt: &Syntax) -> Syntax {
    syntax::arg(&get_alt_lhses(alt), 0)
}

/// `getAltName? alt`: `_` for a hole (none when it is missing), else the identifier's name.
pub fn get_alt_name_q(alt: &Syntax) -> Option<Name> {
    let head = syntax::arg(&get_first_alt_lhs(alt), 1);
    if syntax::is_of_kind(&head, KIND_HOLE.get()) {
        if calls::syntax_is_missing(&syntax::arg(&head, 0)) {
            None
        } else {
            Some(NAME_UNDERSCORE.get().clone())
        }
    } else {
        let ident = syntax::arg(&head, 1);
        if syntax::is_ident(&ident) {
            Some(calls::erase_macro_scopes(&syntax::get_id(&ident)))
        } else {
            None
        }
    }
}

/// `isAltWildcard altStx`.
pub fn is_alt_wildcard(alt: &Syntax) -> bool {
    get_alt_name_q(alt).is_some_and(|n| calls::name_beq(&n, NAME_UNDERSCORE.get()))
}

/// `getAltNameStx alt`.
pub fn get_alt_name_stx(alt: &Syntax) -> Syntax {
    let lhs = get_first_alt_lhs(alt);
    let a1 = syntax::arg(&lhs, 1);
    if syntax::is_of_kind(&a1, KIND_HOLE.get()) {
        a1
    } else {
        syntax::arg(&a1, 1)
    }
}

/// `altHasExplicitModifier alt`: the first left-hand side has `@`.
pub fn alt_has_explicit_modifier(alt: &Syntax) -> bool {
    let lhs = get_first_alt_lhs(alt);
    let a1 = syntax::arg(&lhs, 1);
    !syntax::is_of_kind(&a1, KIND_HOLE.get()) && !syntax::is_none(&syntax::arg(&a1, 0))
}

/// `getAltVars alt`.
pub fn get_alt_vars(alt: &Syntax) -> Vec<Syntax> {
    syntax::args(&syntax::arg(&get_first_alt_lhs(alt), 2))
        .iter()
        .cloned()
        .collect()
}

/// `hasAltRHS alt`.
pub fn has_alt_rhs(alt: &Syntax) -> bool {
    syntax::num_args(&syntax::arg(alt, 1)) > 0
}

/// `getAltRHS alt`.
pub fn get_alt_rhs(alt: &Syntax) -> Syntax {
    syntax::arg(&syntax::arg(alt, 1), 1)
}

/// `getAltDArrow alt`.
pub fn get_alt_d_arrow(alt: &Syntax) -> Syntax {
    syntax::arg(&syntax::arg(alt, 1), 0)
}

/// `isHoleRHS rhs`.
pub fn is_hole_rhs(rhs: &Syntax) -> bool {
    syntax::is_of_kind(rhs, KIND_SYNTHETIC_HOLE.get()) || syntax::is_of_kind(rhs, KIND_HOLE.get())
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `ElimApp.mkElimApp elimInfo targets tag`: the eliminator applied to a motive metavariable, the
/// targets (each coerced to its expected type), fresh metavariables for the implicit arguments,
/// synthetic instances and one alternative goal per explicit minor premise.
pub fn mk_elim_app(
    t: &mut TermM<'_>,
    elim_info: &ElimInfo,
    targets: &[Expr],
    tag: &Name,
) -> MetaResult<ElimAppResult> {
    let motive_pos = small(elim_info.motive_pos());
    let targets_pos: Vec<usize> = elim_info.targets_pos().iter().map(small).collect();
    let alts_info: Vec<_> = elim_info.alts_info().iter().cloned().collect();
    // `ElimApp.State`.
    let mut arg_pos = 0;
    let mut target_pos = 0;
    let mut motive: Option<MVarId> = None;
    let mut f = elim_info.elim_expr().clone();
    let mut f_type = elim_info.elim_type().clone();
    let mut alts: Vec<Alt> = Vec::new();
    let mut insts: Vec<MVarId> = Vec::new();
    loop {
        f_type = crate::meta::meta_basic::exports::whnf_forall(t.inner_mut(), f_type)?;
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = f_type.view()
        else {
            if target_pos != targets.len() {
                let msg = m!(
                    "Unexpected number of targets for `",
                    elim_info.elim_expr().clone(),
                    "`"
                );
                return throw_error(t.inner_mut(), msg);
            }
            break;
        };
        let (binder_name, expected, body) =
            (binder_name.clone(), binder_type.clone(), body.clone());
        let arg = if motive_pos == arg_pos {
            let mv = calls::mk_fresh_expr_mvar(
                t.inner_mut(),
                expected,
                MetavarKind::SyntheticOpaque,
                names::anonymous(),
            )?;
            motive = Some(mvar_id_of(&mv));
            mv
        } else if targets_pos.contains(&arg_pos) {
            if target_pos >= targets.len() {
                let msg = m!(
                    "Insufficient number of targets for `",
                    elim_info.elim_expr().clone(),
                    "`"
                );
                return throw_error(t.inner_mut(), msg);
            }
            let target = targets[target_pos].clone();
            let target = calls::with_assignable_synthetic_opaque_term(t, |t| {
                crate::elab::term::term_elab_m::ensure_has_type(
                    t,
                    lean_types::Option::some(expected),
                    target,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                )
            })?;
            target_pos += 1;
            target
        } else {
            match binder_info {
                BinderInfo::Implicit | BinderInfo::StrictImplicit => calls::mk_fresh_expr_mvar(
                    t.inner_mut(),
                    expected,
                    MetavarKind::Natural,
                    names::anonymous(),
                )?,
                BinderInfo::InstImplicit => {
                    let mv = calls::mk_fresh_expr_mvar(
                        t.inner_mut(),
                        expected,
                        MetavarKind::Synthetic,
                        crate::tactic::meta::tactic::util::exports::append_tag(
                            tag.clone(),
                            &binder_name,
                        ),
                    )?;
                    insts.push(mvar_id_of(&mv));
                    mv
                }
                _ => {
                    let mv =
                        crate::tactic::meta::tactic::util::mk_fresh_expr_synthetic_opaque_mvar(
                            t.inner_mut(),
                            expected,
                            crate::tactic::meta::tactic::util::exports::append_tag(
                                tag.clone(),
                                &binder_name,
                            ),
                        )?;
                    let info = alts_info.get(alts.len()).cloned().unwrap_or_else(|| {
                        use lean_types::lean::meta::tactic::elim_info::ElimAltInfo;
                        ElimAltInfo::mk(
                            names::anonymous(),
                            lean_types::Option::none(),
                            Nat::small(0),
                            false,
                        )
                    });
                    alts.push(Alt::mk(binder_name.clone(), info, mvar_id_of(&mv)));
                    mv
                }
            }
        };
        // `addNewArg arg`.
        arg_pos += 1;
        f = Expr::app(f, arg.clone());
        f_type = calls::instantiate1(&body, &arg);
    }
    let mut others = Vec::new();
    for g in insts {
        let saved = t.inner_mut().save_state()?;
        let ok = lean_obj::except::try_catch(
            t,
            |t| {
                crate::elab::term::term_elab_m::synthesize_inst_mvar_core(
                    t,
                    g.clone(),
                    lean_types::Option::none(),
                    &lean_types::Option::none(),
                )
            },
            |t, _| {
                // `try … catch` in TermElabM backtracks.
                t.inner_mut().restore(&saved)?;
                Ok(false)
            },
        )?;
        if !ok {
            calls::set_mvar_kind(t.inner_mut(), &g, MetavarKind::SyntheticOpaque);
            others.push(g);
        }
    }
    let mut kept = Vec::new();
    for a in alts {
        if t.inner_mut()
            .get_expr_mvar_assignment(a.mvar_id())
            .is_none()
        {
            kept.push(a);
        }
    }
    let Some(motive) = motive else {
        return throw_error(
            t.inner_mut(),
            calls::string_to_message_data("Internal error in mkElimApp: Motive not found"),
        );
    };
    let (head, motive_args) = app_fn_args(&f_type);
    if !calls::expr_eqv(&head, &Expr::mvar(motive.clone())) {
        let msg = m!(
            "Internal error in mkElimApp: Expected application of ",
            Expr::mvar(motive.clone()),
            ":",
            indent_expr(&f_type)
        );
        return throw_error(t.inner_mut(), msg);
    }
    let n = targets.len().min(motive_args.len());
    for a in &motive_args[..n] {
        if !targets.iter().any(|x| calls::expr_eqv(x, a)) {
            let msg = m!(
                "Internal error in mkElimApp: Expected first ",
                targets.len(),
                " arguments of motive in conclusion to be one of the targets:",
                indent_expr(&f_type)
            );
            return throw_error(t.inner_mut(), msg);
        }
    }
    let complex_args: Vec<Expr> = motive_args[n..].to_vec();
    let elim_app = t.inner_mut().instantiate_mvars(f);
    let num_prefix = app_fn_args(elim_info.elim_expr()).1.len();
    let all_args = app_fn_args(&elim_app).1;
    let elim_args: Vec<Expr> = all_args
        .get(num_prefix..)
        .map(|s| s.to_vec())
        .unwrap_or_default();
    Ok(ElimAppResult::mk(
        elim_app,
        LArray::from_vec(elim_args),
        motive,
        LArray::from_vec(kept),
        LArray::from_vec(others),
        LArray::from_vec(complex_args),
    ))
}

/// `ElimApp.setMotiveArg mvarId motiveArg targets complexArgs`: the motive `fun targets rs =>
/// C[targets, rs]`, abstracting the complex arguments whose types match the motive's.
pub fn set_motive_arg(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    motive_arg: &MVarId,
    targets: &[FVarId],
    complex_args: &[Expr],
) -> MetaResult<()> {
    let ty = m.infer_type(Expr::mvar(mvar_id.clone()))?;
    let motive_type = m.infer_type(Expr::mvar(motive_arg.clone()))?;
    let target_exprs: Vec<Expr> = targets.iter().map(|f| Expr::fvar(f.clone())).collect();
    let inst = crate::meta::basic_misc::exports::instantiate_forall(
        m,
        motive_type.clone(),
        &LArray::from_vec(target_exprs.clone()),
    )?;
    let expt: Vec<Expr> =
        crate::meta::infer_type::exports::arrow_domains_n(m, Nat::small(complex_args.len()), inst)?
            .iter()
            .cloned()
            .collect();
    let mut abs_type = ty;
    for (complex_arg, expt_type) in complex_args.iter().rev().zip(expt.iter().rev()) {
        trace(m, TRACE_INDUCTION.get(), || {
            m!(
                "setMotiveArg: trying to abstract over ",
                complex_arg.clone(),
                ", expected type ",
                expt_type.clone()
            )
        })?;
        let complex_type = m.infer_type(complex_arg.clone())?;
        if m.is_def_eq(complex_type.clone(), expt_type.clone())? {
            let abs = crate::meta::kabstract::exports::kabstract(
                m,
                abs_type.clone(),
                complex_arg.clone(),
                lean_types::init::meta_types::OccurrencesApi::all(),
            )?;
            let x = calls::mk_fresh_user_name(m, NAME_X.get().clone())?;
            let abs2 = Expr::lam(x, complex_type.clone(), abs, BinderInfo::Default);
            if calls::is_type_correct(m, abs2.clone())? {
                abs_type = abs2;
            } else {
                trace(m, TRACE_INDUCTION.get(), || {
                    m!(
                        "Not abstracting goal over ",
                        complex_arg.clone(),
                        ", resulting term is not type correct:",
                        indent_expr(&abs2),
                        " }"
                    )
                })?;
                let x = calls::mk_fresh_user_name(m, NAME_X.get().clone())?;
                abs_type = Expr::lam(x, complex_type, abs_type, BinderInfo::Default);
            }
        } else {
            trace(m, TRACE_INDUCTION.get(), || {
                m!(
                    "Not abstracting goal over ",
                    complex_arg.clone(),
                    ", its type ",
                    complex_type.clone(),
                    " does not match the expected ",
                    expt_type.clone()
                )
            })?;
            let x = calls::mk_fresh_user_name(m, NAME_X.get().clone())?;
            abs_type = Expr::lam(x, expt_type.clone(), abs_type, BinderInfo::Default);
        }
    }
    let motive = calls::mk_lambda_fvars(m, &target_exprs, abs_type)?;
    let inferred = m.infer_type(motive.clone())?;
    if !calls::is_def_eq_guarded(m, inferred.clone(), motive_type.clone())? {
        let expected = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
            m,
            inferred,
            motive_type,
            lean_types::Option::none(),
            &LArray::new(),
        )?;
        let msg = m!(
            "Type mismatch when assigning motive",
            indent_expr(&motive),
            "\n",
            expected
        );
        return throw_error(m, msg);
    }
    calls::assign(m, motive_arg, motive);
    Ok(())
}

/// `ElimApp.getAltNumFields elimInfo altName`.
pub fn get_alt_num_fields(
    m: &mut MetaM<'_>,
    elim_info: &ElimInfo,
    alt_name: &Name,
) -> MetaResult<usize> {
    for a in elim_info.alts_info().iter() {
        if calls::name_beq(a.name(), alt_name) {
            return Ok(small(a.num_fields()));
        }
    }
    let msg = m!("Unknown alternative name `", alt_name.clone(), "`");
    throw_error(m, msg)
}

/// `ElimApp.getNumExplicitFields altMVarId numFields`: how many of the fields `introN` names
/// without `@` (the explicit and `let`-bound ones).
#[allow(unreachable_code)]
pub fn get_num_explicit_fields(
    m: &mut MetaM<'_>,
    alt_mvar_id: &MVarId,
    num_fields: usize,
) -> MetaResult<usize> {
    // spec 036 FR4: held on v4.33 (it differs there): Rust callers reach the compiled original.

    calls::without_modifying_state(m, |m| {
        let (fvar_ids, g) = crate::tactic::meta::tactic::intro::intro_n(
            m,
            alt_mvar_id,
            num_fields,
            List::nil(),
            false,
        )?;
        m.with_mvar_context(&g, |m| {
            let mut n = 0;
            for f in &fvar_ids {
                let d = m.get_fvar_decl(f)?;
                let explicit = match d.view() {
                    LocalDeclView::Cdecl { bi, .. } => bi == BinderInfo::Default,
                    LocalDeclView::Ldecl { .. } => true,
                    _ => unreachable!(),
                };
                if explicit {
                    n += 1;
                }
            }
            Ok(n)
        })
    })
}

/// `getAltsOfInductionAlts inductionAlts`.
pub fn get_alts_of_induction_alts(induction_alts: &Syntax) -> Vec<Syntax> {
    syntax::args(&syntax::arg(induction_alts, 2))
        .iter()
        .cloned()
        .collect()
}

/// `getOptPreTacOfOptInductionAlts optInductionAlts`.
pub fn get_opt_pre_tac_of_opt_induction_alts(opt: &Syntax) -> Syntax {
    if syntax::is_none(opt) {
        slean_init::core_data::init::prelude::mk_null_node(LArray::new())
    } else {
        syntax::arg(&syntax::arg(opt, 0), 1)
    }
}

/// `shouldExpandAlt alt`: several left-hand sides, or no right-hand side.
pub fn should_expand_alt(alt: &Syntax) -> bool {
    syntax::num_args(&syntax::arg(alt, 0)) > 1
        || (1 < syntax::num_args(alt) && syntax::num_args(&syntax::arg(alt, 1)) == 0)
}

fn set_arg(stx: Syntax, i: usize, arg: Syntax) -> Syntax {
    slean_init::core_data::init::syntax::syntax_set_arg(stx, &Nat::small(i), arg)
}

/// `expandAlt? alt`: one alternative per left-hand side, a missing right-hand side filled with
/// `=> _`.
pub fn expand_alt_q(alt: &Syntax) -> Option<Vec<Syntax>> {
    if !should_expand_alt(alt) {
        return None;
    }
    let lhses: Vec<Syntax> = syntax::args(&syntax::arg(alt, 0)).iter().cloned().collect();
    Some(
        lhses
            .into_iter()
            .map(|lhs| {
                let a = set_arg(
                    alt.clone(),
                    0,
                    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                        lhs.clone(),
                    ])),
                );
                if 1 < syntax::num_args(&a) && syntax::num_args(&syntax::arg(&a, 1)) == 0 {
                    let arrow = slean_init::core_data::init::prelude::mk_atom_from(
                        &lhs,
                        lean_obj::LString::new("=>"),
                        false,
                    );
                    let hole = slean_init::core_data::init::meta::defs::mk_hole(&lhs, false);
                    set_arg(
                        a,
                        1,
                        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                            arrow,
                            calls::tsyntax_raw(hole),
                        ])),
                    )
                } else {
                    a
                }
            })
            .collect(),
    )
}

/// `expandInductionAlts? inductionAlts`.
pub fn expand_induction_alts_q(induction_alts: &Syntax) -> Option<Syntax> {
    let alts = get_alts_of_induction_alts(induction_alts);
    if !alts.iter().any(should_expand_alt) {
        return None;
    }
    let mut new = Vec::new();
    for alt in &alts {
        match expand_alt_q(alt) {
            Some(a) => new.extend(a),
            None => new.push(alt.clone()),
        }
    }
    Some(set_arg(
        induction_alts.clone(),
        2,
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(new)),
    ))
}

/// `inductionAltsPos stx`: where the `with` clause sits in `induction`, `cases`, `fun_induction`
/// and `fun_cases`.
pub fn induction_alts_pos(stx: &Syntax) -> usize {
    let k = syntax::kind(stx);
    if calls::name_beq(&k, KIND_INDUCTION.get()) {
        4
    } else if calls::name_beq(&k, KIND_CASES.get()) || calls::name_beq(&k, KIND_FUN_INDUCTION.get())
    {
        3
    } else if calls::name_beq(&k, KIND_FUN_CASES.get()) {
        2
    } else {
        // Lean: `panic!`, whose default is 0.
        calls::lean_panic(&format!(
            "inductionAltsSyntaxPos: Unexpected syntax kind {}",
            calls::name_to_string(&k)
        ));
        0
    }
}

/// `expandInduction? induction`.
pub fn expand_induction_q(induction: &Syntax) -> Option<Syntax> {
    let pos = induction_alts_pos(induction);
    let opt = syntax::arg(induction, pos);
    if syntax::is_none(&opt) {
        return None;
    }
    let alts2 = expand_induction_alts_q(&syntax::arg(&opt, 0))?;
    Some(set_arg(
        induction.clone(),
        pos,
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![alts2])),
    ))
}

/// `checkAltsOfOptInductionAlts optInductionAlts`: at most one wildcard alternative, without
/// variable names.
pub fn check_alts_of_opt_induction_alts(t: &mut TacticM<'_>, opt: &Syntax) -> TacticResult<()> {
    if syntax::is_none(opt) {
        return Ok(());
    }
    let mut found = false;
    for alt in get_alts_of_induction_alts(&syntax::arg(opt, 0)) {
        if is_alt_wildcard(&alt) {
            if !get_alt_vars(&alt).is_empty() {
                return calls::throw_error_at(
                    meta(t),
                    &alt,
                    calls::string_to_message_data(
                        "The wildcard alternative `| _ => ...` must not specify variable names",
                    ),
                );
            }
            if found {
                return calls::throw_error_at(
                    meta(t),
                    &alt,
                    calls::string_to_message_data(
                        "More than one wildcard alternative `| _ => ...` used",
                    ),
                );
            }
            found = true;
        }
    }
    Ok(())
}

/// `getInductiveValFromMajor induction major`.
pub fn get_inductive_val_from_major(
    t: &mut TacticM<'_>,
    induction: bool,
    major: &Expr,
) -> TacticResult<InductiveVal> {
    let major = major.clone();
    lift_meta_m_at_main(t, |m, g| {
        let ty = m.infer_type(major.clone())?;
        let ty = m.whnf(ty)?;
        let (f, _) = app_fn_args(&ty);
        if let ExprView::Const { decl_name, .. } = f.view() {
            let info = crate::env::environment::find_q(m.env(), decl_name.clone(), false);
            if let Some(ConstantInfoView::InductInfo { val }) = info.get().map(|i| i.view()) {
                return Ok(val.clone());
            }
        }
        let tactic_name = if induction {
            NAME_INDUCTION.get()
        } else {
            NAME_CASES.get()
        };
        let tn = calls::name_to_string(tactic_name);
        let mut hint = m!(
            "\n\nExplanation: the `",
            tactic_name.clone(),
            "` tactic is for constructor-based reasoning as well as for applying custom ",
            tactic_name.clone(),
            " principles with a 'using' clause or a registered '@[",
            tactic_name.clone(),
            "_eliminator]' theorem. The above type neither is an inductive type nor has a registered theorem."
        );
        let _ = tn;
        if calls::expr_is_prop(&ty) {
            hint = m!(
                hint,
                "\n\nConsider using the 'by_cases' tactic, which does true/false reasoning for propositions."
            );
        } else if calls::expr_is_type(&ty) {
            hint = m!(
                hint,
                "\n\nType universes are not inductive types, and type-constructor-based reasoning is not possible. This is a strong limitation. According to Lean's underlying theory, the only provable distinguishing feature of types is their cardinalities."
            );
        }
        let msg = m!(
            "major premise type is not an inductive type",
            indent_expr(&ty),
            hint
        );
        throw_tactic_ex(m, tactic_name, &g, Some(&msg))
    })
}

/// `elabTermForElim stx`: the `using` term, its remaining metavariables abstracted (an
/// identifier resolves directly).
pub fn elab_term_for_elim(t: &mut TermM<'_>, stx: &Syntax) -> MetaResult<Expr> {
    use crate::meta::term::TermOps;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    if syntax::is_ident(stx) {
        let r = crate::elab::term::term_elab_m::resolve_id_q(
            t,
            stx.clone(),
            lean_obj::LString::new("term"),
            true,
        )?;
        if let Some(e) = r.get() {
            return Ok(e.clone());
        }
    }
    let ctx = t
        .context()
        .clone()
        .with_err_to_sorry(false)
        .with_heed_elab_as_elim(false);
    let stx = stx.clone();
    t.with_term_ctx(&ctx, |t| {
        let e = crate::elab::term::term_elab_m::elab_term(
            t,
            stx,
            lean_types::Option::none(),
            true,
            false,
        )?;
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            t,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            true,
        )?;
        let e = t.inner_mut().instantiate_mvars(e);
        let e = crate::data::vocab::expr3::eta(e);
        use crate::core::rt::views::ExprExt;
        if e.has_mvar() {
            let r = crate::meta::abstract_mvars::exports::abstract_mvars(t.inner_mut(), e, false)?;
            use lean_types::lean::meta::basic::AbstractMVarsResultApi;
            Ok(r.expr().clone())
        } else {
            Ok(e)
        }
    })
}

/// `getElimNameInfo optElimId targets induction`: the eliminator of `using`, else a custom
/// eliminator, else the recursor (`induction`) or `casesOn` (`cases`).
pub fn get_elim_name_info(
    t: &mut TacticM<'_>,
    opt_elim_id: &Syntax,
    targets: &[Expr],
    induction: bool,
) -> TacticResult<ElimInfo> {
    let get_base_name = |m: &mut MetaM<'_>, elim_name: &Name| -> Option<Name> {
        let p = crate::data::data::name::get_prefix(elim_name);
        let info = crate::env::environment::find_q(m.env(), p.clone(), false);
        matches!(
            info.get().map(|i| i.view()),
            Some(ConstantInfoView::InductInfo { .. })
        )
        .then_some(p)
    };
    if syntax::is_none(opt_elim_id) {
        let opts = calls::options(meta(t));
        if calls::options_get_bool(&opts, OPT_CUSTOM_ELIMINATORS.get(), true) {
            let r = crate::tactic::meta::tactic::elim_info::get_custom_eliminator_q(
                meta(t),
                targets,
                induction,
            )?;
            if let Some(elim_name) = r {
                let base = get_base_name(meta(t), &elim_name);
                return get_elim_info(meta(t), &elim_name, base.as_ref());
            }
        }
        if targets.len() != 1 {
            return throw_missing_eliminator(t, induction);
        }
        let ind_val = get_inductive_val_from_major(t, induction, &targets[0])?;
        let v = ind_val.view();
        let ind_name = v.to_constant_val.view().name.clone();
        let unsupported = |t: &mut TacticM<'_>, kind: &str| -> TacticResult<ElimInfo> {
            throw_unsupported_induction_type(t, &ind_name, kind)
        };
        if induction && v.all.iter().count() != 1 {
            return unsupported(t, "mutually inductive");
        }
        if induction && small(v.num_nested) > 0 {
            return unsupported(t, "a nested inductive type");
        }
        let elim_name = if induction {
            crate::data::vocab::declaration::mk_rec_name(ind_name.clone())
        } else {
            crate::core::aux_recursor::mk_cases_on_name(ind_name.clone())
        };
        get_elim_info(meta(t), &elim_name, Some(&ind_name))
    } else {
        let elim_term = syntax::arg(opt_elim_id, 1);
        let elim_expr = t.with_ref_tactic(&elim_term, |t| {
            elab_term_for_elim(t.inner_mut(), &elim_term)
        })?;
        let base = match app_fn_args(&elim_expr).0.view() {
            ExprView::Const { decl_name, .. } => get_base_name(meta(t), &decl_name.clone()),
            _ => None,
        };
        t.with_ref_tactic(&elim_term, |t| {
            get_elim_expr_info(meta(t), elim_expr, base.as_ref())
        })
    }
}

/// `shouldGeneralizeTarget e`: everything but a free variable without a value.
pub fn should_generalize_target(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    if let ExprView::Fvar { fvar_id } = e.view() {
        let d = m.get_fvar_decl(fvar_id)?;
        // `isLet` (`allowNondep := false`): a nondependent `let` (a `have`) is not one.
        Ok(matches!(
            d.view(),
            LocalDeclView::Ldecl { nondep: false, .. }
        ))
    } else {
        Ok(true)
    }
}

/// `generalizeTargets exprs`: the targets that must be generalized replaced by new variables.
pub fn generalize_targets(t: &mut TacticM<'_>, exprs: &[Expr]) -> TacticResult<Vec<Expr>> {
    with_main_context(t, |t| {
        let mut to_gen = Vec::new();
        for e in exprs {
            if should_generalize_target(meta(t), e)? {
                to_gen.push(e.clone());
            }
        }
        if to_gen.is_empty() {
            return Ok(exprs.to_vec());
        }
        let exprs = exprs.to_vec();
        lift_meta_tactic_aux(t, |m, g| {
            let args: Vec<GeneralizeArg> = to_gen
                .iter()
                .map(|e| {
                    GeneralizeArg::mk(
                        e.clone(),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                    )
                })
                .collect();
            let (new_fvars, g) = crate::tactic::meta::tactic::generalize::generalize(
                m,
                &g,
                &args,
                crate::meta::basic::TransparencyMode::Instances,
            )?;
            let mut result = Vec::new();
            let mut j = 0;
            for e in &exprs {
                if should_generalize_target(m, e)? {
                    result.push(Expr::fvar(new_fvars[j].clone()));
                    j += 1;
                } else {
                    result.push(e.clone());
                }
            }
            Ok((result, List::cons(g, List::nil())))
        })
    })
}

/// `checkInductionTargets targets`: distinct free variables.
pub fn check_induction_targets(m: &mut MetaM<'_>, targets: &[Expr]) -> MetaResult<()> {
    let mut found = std::collections::HashSet::new();
    for target in targets {
        let ExprView::Fvar { fvar_id } = target.view() else {
            let msg = m!(
                "Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)",
                indent_expr(target)
            );
            return throw_error(m, msg);
        };
        if !found.insert(fvar_id.clone()) {
            let msg = m!(
                "Invalid target: Target (or one of its indices) occurs more than once",
                indent_expr(target)
            );
            return throw_error(m, msg);
        }
    }
    Ok(())
}

/// `mkTargetView target`: `h : e`, `_ : e` (a fresh hygienic `h`) or `e`.
pub fn mk_target_view(
    t: &mut TacticM<'_>,
    target: &Syntax,
) -> TacticResult<lean_types::lean::elab::tactic::induction::ElimTargetView> {
    use lean_types::init::prelude::{SyntaxView, TSyntax};
    use lean_types::lean::elab::tactic::induction::{ElimTargetView, ElimTargetViewApi};
    let missing = || ElimTargetView::mk(lean_types::Option::none(), Syntax::missing());
    if !syntax::is_node_of(target, KIND_ELIM_TARGET.get(), 2) {
        return Ok(missing());
    }
    let opt = syntax::arg(target, 0);
    let term = syntax::arg(target, 1);
    if !syntax::is_node_of(
        &opt,
        crate::tactic::syntax::null_kind(),
        syntax::num_args(&opt),
    ) {
        return Ok(missing());
    }
    match syntax::num_args(&opt) {
        0 => Ok(ElimTargetView::mk(lean_types::Option::none(), term)),
        2 => {
            let b = syntax::arg(&opt, 0);
            if !syntax::is_node_of(&b, KIND_BINDER_IDENT.get(), 1) {
                return Ok(missing());
            }
            let inner = syntax::arg(&b, 0);
            if matches!(inner.view(), SyntaxView::Ident { .. }) {
                let h = TSyntax::from_obj(inner.into_obj());
                Ok(ElimTargetView::mk(lean_types::Option::some(h), term))
            } else if syntax::is_node_of(&inner, KIND_HOLE.get(), 1) {
                let h = crate::tactic::meta::tactic::intro::mk_fresh_binder_name_for_tactic(
                    meta(t),
                    NAME_H.get().clone(),
                )?;
                let id = slean_init::core_data::init::meta::defs::mk_ident_from(&inner, h, true);
                Ok(ElimTargetView::mk(lean_types::Option::some(id), term))
            } else {
                Ok(missing())
            }
        }
        _ => Ok(missing()),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `elabElimTargets targets`: the targets elaborated; those named (`h : e`) or not plain
/// variables generalized, with the `h` hypotheses to tag.
pub fn elab_elim_targets(
    t: &mut TacticM<'_>,
    targets: &[Syntax],
) -> TacticResult<(Vec<Expr>, Vec<(lean_types::init::prelude::TSyntax, FVarId)>)> {
    use lean_types::lean::elab::tactic::induction::ElimTargetViewApi;
    with_main_context(t, |t| {
        struct Info {
            h_ident: Option<lean_types::init::prelude::TSyntax>,
            expr: Expr,
            arg: Option<GeneralizeArg>,
        }
        let mut infos = Vec::new();
        for target in targets {
            let view = mk_target_view(t, target)?;
            let expr = crate::tactic::elab::tactic::elab_term::exports::elab_term(
                t,
                view.term().clone(),
                lean_types::Option::none(),
                false,
            )?;
            let h_ident = view.h_ident_q().get().cloned();
            let arg = if let Some(h) = &h_ident {
                let h_name =
                    syntax::get_id(&Syntax::from_obj(lean_obj::Value::into_obj(h.clone())));
                Some(GeneralizeArg::mk(
                    expr.clone(),
                    lean_types::Option::none(),
                    lean_types::Option::some(h_name),
                ))
            } else if should_generalize_target(t.inner_mut().inner_mut(), &expr)? {
                Some(GeneralizeArg::mk(
                    expr.clone(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                ))
            } else {
                None
            };
            infos.push(Info { h_ident, expr, arg });
        }
        if infos.iter().all(|i| i.arg.is_none()) {
            return Ok((infos.into_iter().map(|i| i.expr).collect(), Vec::new()));
        }
        lift_meta_tactic_aux(t, |m, g| {
            let args: Vec<GeneralizeArg> = infos.iter().filter_map(|i| i.arg.clone()).collect();
            let (fvar_ids_new, g) = crate::tactic::meta::tactic::generalize::generalize(
                m,
                &g,
                &args,
                crate::meta::basic::TransparencyMode::Instances,
            )?;
            let mut result = Vec::new();
            let mut j = 0;
            for info in &infos {
                if info.arg.is_some() {
                    result.push(Expr::fvar(fvar_ids_new[j].clone()));
                    j += 1;
                } else {
                    result.push(info.expr.clone());
                }
            }
            let h_idents: Vec<_> = infos.iter().filter_map(|i| i.h_ident.clone()).collect();
            let rest = fvar_ids_new
                .get(j..)
                .map(<[FVarId]>::to_vec)
                .unwrap_or_default();
            let tags: Vec<_> = h_idents.into_iter().zip(rest).collect();
            Ok(((result, tags), List::cons(g, List::nil())))
        })
    })
}

/// The alternatives part shared by `evalInductionCore` and `evalCasesCore`: under
/// `Term.withNarrowedArgTacticReuse` at the alternatives, the eliminator assigned and
/// `ElimApp.evalAlts` run on the `with` clause.
#[allow(clippy::too_many_arguments)]
fn eval_alts_with_reuse(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    tactic_kind: &'static str,
    mvar_id: MVarId,
    elim_info: ElimInfo,
    result: ElimAppResult,
    mk_init_info: lean_obj::Obj,
    num_eqs: usize,
    generalized: Vec<FVarId>,
    to_clear: Vec<FVarId>,
    to_tag: Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
    append_others: bool,
) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::monad::TacticFamily;
    let tac_stx = syntax::arg(stx, 0);
    let act = Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, mut args| {
        let opt = Syntax::from_obj(args.pop().expect("one argument"));
        let r: TacticResult<()> = (|| {
            check_for_induction_with_no_alts(t, tactic_kind, &opt)?;
            let opt_pre_tac = if syntax::is_none(&opt) {
                lean_types::init::prelude::Syntax::node(
                    lean_types::init::prelude::SourceInfo::none(),
                    syntax::null_kind().clone(),
                    LArray::new(),
                )
            } else {
                syntax::arg(&syntax::arg(&opt, 0), 1)
            };
            let (mvar_id, elim_info, result, mk_init_info, tac_stx) = (
                mvar_id.clone(),
                elim_info.clone(),
                result.clone(),
                mk_init_info.clone(),
                tac_stx.clone(),
            );
            let (generalized, to_clear, to_tag) =
                (generalized.clone(), to_clear.clone(), to_tag.clone());
            let cont = Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, mut args| {
                let alts_q: lean_types::Option<LArray<Syntax>> =
                    lean_types::Option::from_obj(args.pop().expect("one argument"));
                let r: TacticResult<()> = (|| {
                    calls::assign(
                        t.inner_mut().inner_mut(),
                        &mvar_id,
                        result.elim_app().clone(),
                    );
                    let to_tag: Vec<_> = to_tag
                        .iter()
                        .map(|(h, f)| lean_types::Prod::new(h.clone(), f.clone()))
                        .collect();
                    let to_tag: Vec<(Syntax, FVarId)> = to_tag
                        .iter()
                        .map(|p| {
                            (
                                Syntax::from_obj(p.fst().clone().into_obj()),
                                p.snd().clone(),
                            )
                        })
                        .collect();
                    eval_alts(
                        t,
                        &elim_info,
                        result.alts().iter().cloned().collect(),
                        &opt_pre_tac,
                        alts_q.get().map(|a| a.iter().cloned().collect()),
                        mk_init_info.clone(),
                        &tac_stx,
                        num_eqs,
                        &generalized,
                        &to_clear,
                        &to_tag,
                    )?;
                    if append_others {
                        crate::tactic::elab::tactic::basic::append_goals(
                            t,
                            List::from_vec(result.others().iter().cloned().collect()),
                        );
                    }
                    Ok(())
                })();
                r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
            });
            with_alts_of_opt_induction_alts(t, &opt, cont.into_obj())?;
            Ok(())
        })();
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse(
        t,
        induction_alts_pos(stx),
        act.into_obj(),
        stx,
    )?;
    Ok(())
}

/// `evalInductionCore stx elimInfo targets toTag mkInitInfo?`.
pub fn eval_induction_core(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    elim_info: &ElimInfo,
    targets: &[Expr],
    to_tag: Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
    mk_init_info_q: Option<lean_obj::Obj>,
) -> TacticResult<()> {
    use crate::core::rt::views::ExprExt;
    use crate::tactic::runtime::TacticOps;
    let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let mk_init_info =
        mk_init_info_q.unwrap_or_else(|| mk_initial_tactic_info_for_induction(t, stx));
    let tag = crate::tactic::meta::tactic::util::get_tag(t.inner_mut().inner_mut(), &mvar_id)?;
    t.with_mvar_context_tactic(&mvar_id, |t| {
        check_induction_targets(t.inner_mut().inner_mut(), targets)?;
        let target_fvar_ids: Vec<FVarId> = targets.iter().map(|e| e.fvar_id().clone()).collect();
        let (generalized, mvar_id) =
            generalize_vars(t, &mvar_id, stx, targets, elim_info.elim_expr())?;
        t.with_mvar_context_tactic(&mvar_id, |t| {
            let target_ref = syntax::arg(stx, 1);
            let result = t.with_ref_tactic(&target_ref, |t| {
                mk_elim_app(t.inner_mut(), elim_info, targets, &tag)
            })?;
            trace(
                t.inner_mut().inner_mut(),
                &NAME_ELAB_INDUCTION.get().clone(),
                || m!("elimApp: ", result.elim_app().clone()),
            )?;
            let complex: Vec<Expr> = result.complex_args().iter().cloned().collect();
            set_motive_arg(
                t.inner_mut().inner_mut(),
                &mvar_id,
                result.motive(),
                &target_fvar_ids,
                &complex,
            )?;
            eval_alts_with_reuse(
                t,
                stx,
                "induction",
                mvar_id.clone(),
                elim_info.clone(),
                result,
                mk_init_info,
                0,
                generalized,
                target_fvar_ids,
                to_tag,
                true,
            )
        })
    })
}

/// `evalCasesCore stx elimInfo targets toTag mkInitInfo?`.
pub fn eval_cases_core(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    elim_info: &ElimInfo,
    targets: &[Expr],
    to_tag: Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
    mk_init_info_q: Option<lean_obj::Obj>,
) -> TacticResult<()> {
    use crate::core::rt::views::ExprExt;
    use crate::tactic::runtime::TacticOps;
    let target_ref = syntax::arg(stx, 1);
    let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let mk_init_info =
        mk_init_info_q.unwrap_or_else(|| mk_initial_tactic_info_for_induction(t, stx));
    let tag = crate::tactic::meta::tactic::util::get_tag(t.inner_mut().inner_mut(), &mvar_id)?;
    t.with_mvar_context_tactic(&mvar_id, |t| {
        let result = t.with_ref_tactic(&target_ref, |t| {
            mk_elim_app(t.inner_mut(), elim_info, targets, &tag)
        })?;
        let elim_args: Vec<Expr> = result.elim_args().iter().cloned().collect();
        let m = t.inner_mut().inner_mut();
        let mut new_targets = Vec::new();
        for i in elim_info.targets_pos().iter() {
            let e = elim_args
                .get(small(i))
                .cloned()
                .unwrap_or_else(calls::default_expr);
            new_targets.push(m.instantiate_mvars(e));
        }
        let motive_pos = small(elim_info.motive_pos());
        let motive = elim_args
            .get(motive_pos)
            .cloned()
            .unwrap_or_else(calls::default_expr);
        let motive_type = m.infer_type(motive.clone())?;
        let mvar_id = crate::tactic::meta::tactic::cases::generalize_targets_eq(
            m,
            &mvar_id,
            motive_type,
            &new_targets,
        )?;
        let (targets_new, mvar_id) = crate::tactic::meta::tactic::intro::intro_n(
            m,
            &mvar_id,
            new_targets.len(),
            List::nil(),
            false,
        )?;
        t.with_mvar_context_tactic(&mvar_id, |t| {
            let complex: Vec<Expr> = result.complex_args().iter().cloned().collect();
            set_motive_arg(
                t.inner_mut().inner_mut(),
                &mvar_id,
                motive.mvar_id(),
                &targets_new,
                &complex,
            )?;
            eval_alts_with_reuse(
                t,
                stx,
                "case analysis",
                mvar_id.clone(),
                elim_info.clone(),
                result,
                mk_init_info,
                new_targets.len(),
                Vec::new(),
                targets_new.clone(),
                to_tag,
                false,
            )
        })
    })
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkTargetView", boxed, red_arg(x0, x5 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_target_view(
        t: &mut TacticM<'_>,
        target: Syntax,
    ) -> TacticResult<lean_types::lean::elab::tactic::induction::ElimTargetView> {
        crate::tactic::init_ports();
        super::mk_target_view(t, &target)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabElimTargets", boxed)]
    pub fn elab_elim_targets(
        t: &mut TacticM<'_>,
        targets: LArray<Syntax>,
    ) -> TacticResult<
        lean_types::Prod<
            LArray<Expr>,
            LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
        >,
    > {
        crate::tactic::init_ports();
        let targets: Vec<Syntax> = targets.iter().cloned().collect();
        let (es, tags) = super::elab_elim_targets(t, &targets)?;
        let tags: Vec<_> = tags
            .into_iter()
            .map(|(h, f)| lean_types::Prod::new(h, f))
            .collect();
        Ok(lean_types::Prod::new(
            LArray::from_vec(es),
            LArray::from_vec(tags),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInductionCore",
        boxed
    )]
    pub fn eval_induction_core(
        t: &mut TacticM<'_>,
        stx: Syntax,
        elim_info: ElimInfo,
        targets: LArray<Expr>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
        mk_init_info_q: lean_types::Option<lean_obj::Obj>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        let to_tag: Vec<_> = to_tag
            .iter()
            .map(|p| (p.fst().clone(), p.snd().clone()))
            .collect();
        super::eval_induction_core(
            t,
            &stx,
            &elim_info,
            &targets,
            to_tag,
            mk_init_info_q.get().cloned(),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCasesCore",
        boxed
    )]
    pub fn eval_cases_core(
        t: &mut TacticM<'_>,
        stx: Syntax,
        elim_info: ElimInfo,
        targets: LArray<Expr>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
        mk_init_info_q: lean_types::Option<lean_obj::Obj>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        let to_tag: Vec<_> = to_tag
            .iter()
            .map(|p| (p.fst().clone(), p.snd().clone()))
            .collect();
        super::eval_cases_core(
            t,
            &stx,
            &elim_info,
            &targets,
            to_tag,
            mk_init_info_q.get().cloned(),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.ElimApp.mkElimApp", boxed)]
    pub fn mk_elim_app(
        t: &mut TermM<'_>,
        elim_info: ElimInfo,
        targets: LArray<Expr>,
        tag: Name,
    ) -> MetaResult<ElimAppResult> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        super::mk_elim_app(t, &elim_info, &targets, &tag)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.ElimApp.setMotiveArg", boxed)]
    pub fn set_motive_arg(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        motive_arg: MVarId,
        targets: LArray<FVarId>,
        complex_args: LArray<Expr>,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        let targets: Vec<FVarId> = targets.iter().cloned().collect();
        let complex: Vec<Expr> = complex_args.iter().cloned().collect();
        super::set_motive_arg(m, &mvar_id, &motive_arg, &targets, &complex)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.expandInduction?"
    )]
    pub fn expand_induction_q(stx: Syntax) -> lean_types::Option<Syntax> {
        crate::tactic::init_ports();
        match super::expand_induction_q(&stx) {
            Some(s) => lean_types::Option::some(s),
            None => lean_types::Option::none(),
        }
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.checkInductionTargets", boxed)]
    pub fn check_induction_targets(m: &mut MetaM<'_>, targets: &LArray<Expr>) -> MetaResult<()> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        super::check_induction_targets(m, &targets)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.generalizeTargets",
        boxed
    )]
    pub fn generalize_targets(
        t: &mut TacticM<'_>,
        exprs: LArray<Expr>,
    ) -> TacticResult<LArray<Expr>> {
        crate::tactic::init_ports();
        let exprs: Vec<Expr> = exprs.iter().cloned().collect();
        Ok(LArray::from_vec(super::generalize_targets(t, &exprs)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getElimNameInfo",
        boxed
    )]
    pub fn get_elim_name_info(
        t: &mut TacticM<'_>,
        opt_elim_id: &Syntax,
        targets: &LArray<Expr>,
        induction: bool,
    ) -> TacticResult<ElimInfo> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        super::get_elim_name_info(t, opt_elim_id, &targets, induction)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.elabTermForElim",
        boxed
    )]
    pub fn elab_term_for_elim(t: &mut TermM<'_>, stx: Syntax) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::elab_term_for_elim(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getInductiveValFromMajor",
        boxed
    )]
    pub fn get_inductive_val_from_major(
        t: &mut TacticM<'_>,
        induction: bool,
        major: Expr,
    ) -> TacticResult<InductiveVal> {
        crate::tactic::init_ports();
        super::get_inductive_val_from_major(t, induction, &major)
    }
}

/// `withTacticInfoContext stx x` with a Rust `x`.
fn with_tactic_info_context_rs(
    t: &mut TacticM<'_>,
    stx: Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()> + 'static,
) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    let x = std::cell::RefCell::new(Some(x));
    let act = Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(0, move |t, _| {
        let x = x.borrow_mut().take().expect("run once");
        x(t).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::basic::exports::with_tactic_info_context(t, stx, act.into_obj())
        .map(drop)
}

fn null_node(args: Vec<Syntax>) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    Syntax::node(
        SourceInfo::none(),
        syntax::null_kind().clone(),
        LArray::from_vec(args),
    )
}

/// `evalAlt mvarId alt addInfo`: the alternative's right-hand side on its goal (a hole or `?_`
/// elaborated as a term with holes, a tactic block run to completion), the other goals put back
/// after.
pub fn eval_alt(
    t: &mut TacticM<'_>,
    mvar_id: &MVarId,
    alt: &Syntax,
    add_info: lean_obj::Obj,
) -> TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    if !has_alt_rhs(alt) {
        let msg = calls::string_to_message_data("(internal error) RHS was not expanded");
        return calls::throw_error_at(t.inner_mut().inner_mut(), alt, msg);
    }
    let rhs = get_alt_rhs(alt);
    // `withCaseRef (getAltDArrow alt) rhs`.
    let case_ref = null_node(vec![get_alt_d_arrow(alt), rhs.clone()]);
    let (mvar_id, alt) = (mvar_id.clone(), alt.clone());
    t.with_ref_tactic(&case_ref, move |t| {
        let goals = t.get_goals();
        let body = (|| -> TacticResult<()> {
            t.set_goals(List::cons(mvar_id.clone(), List::nil()));
            let info_stx = null_node(vec![get_alt_lhses(&alt), get_alt_d_arrow(&alt)]);
            if is_hole_rhs(&rhs) {
                let (mvar_id, rhs, add_info) = (mvar_id.clone(), rhs.clone(), add_info.clone());
                with_tactic_info_context_rs(t, info_stx, move |t| {
                    Closure::from_obj(add_info)
                        .call(t.inner_mut(), vec![])
                        .map_err(lean_types::lean::exception::Exception::from_obj)?;
                    let mv = mvar_id.clone();
                    t.with_mvar_context_tactic(&mv, |t| {
                        let decl = t.inner_mut().inner_mut().get_mvar_decl(&mvar_id)?;
                        let (val, gs) =
                            crate::tactic::elab::tactic::elab_term::elab_term_with_holes(
                                t,
                                &rhs,
                                Some(
                                    lean_types::lean::metavar_context::MetavarDeclApi::r#type(
                                        &decl,
                                    )
                                    .clone(),
                                ),
                                NAME_INDUCTION.get(),
                                true,
                                Some(
                                    lean_types::lean::metavar_context::MetavarDeclApi::user_name(
                                        &decl,
                                    )
                                    .clone(),
                                ),
                            )?;
                        calls::assign(t.inner_mut().inner_mut(), &mvar_id, val);
                        t.set_goals(gs);
                        Ok(())
                    })
                })
            } else {
                let (rhs, add_info) = (rhs.clone(), add_info.clone());
                let tac = Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(
                    0,
                    move |t, _| {
                        let (rhs, add_info) = (rhs.clone(), add_info.clone());
                        with_tactic_info_context_rs(t, info_stx.clone(), move |t| {
                            Closure::from_obj(add_info)
                                .call(t.inner_mut(), vec![])
                                .map_err(lean_types::lean::exception::Exception::from_obj)?;
                            crate::tactic::elab::tactic::basic::eval_tactic(t, rhs)
                        })
                        .map(|()| Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    },
                );
                crate::tactic::elab::tactic::basic::exports::close_using_or_admit(t, tac.into_obj())
                    .map(drop)
            }
        })();
        crate::tactic::elab::tactic::basic::push_goals(t, &goals);
        body
    })
}

/// `ElimApp.checkAltNames alts altsSyntax`: the wildcard last, no duplicate names, and every name
/// one of the eliminator's alternatives.
pub fn check_alt_names(
    t: &mut TacticM<'_>,
    alts: &[Alt],
    alts_syntax: &[Syntax],
) -> TacticResult<()> {
    let mut seen: Vec<Name> = Vec::new();
    let mut invalid: Vec<(Syntax, Name)> = Vec::new();
    for (i, alt_stx) in alts_syntax.iter().enumerate() {
        if is_alt_wildcard(alt_stx) && i != alts_syntax.len() - 1 {
            let msg = calls::string_to_message_data(
                "Invalid occurrence of the wildcard alternative `| _ => ...`: It must be the last alternative",
            );
            return calls::throw_error_at(t.inner_mut().inner_mut(), alt_stx, msg);
        }
        match get_alt_name_q(alt_stx) {
            Some(alt_name) => {
                if !calls::name_beq(&alt_name, NAME_UNDERSCORE.get()) {
                    if seen.iter().any(|n| calls::name_beq(n, &alt_name)) {
                        let msg = m!("Duplicate alternative name `", alt_name.clone(), "`");
                        crate::tactic::elab::tactic::basic::exports::throw_or_log_error_at(
                            t, alt_stx, msg,
                        )?;
                    } else {
                        seen.push(alt_name.clone());
                        if !alts.iter().any(|a| calls::name_beq(a.name(), &alt_name)) {
                            invalid.push((alt_stx.clone(), alt_name));
                        }
                    }
                }
            }
            None => invalid.push((alt_stx.clone(), names::anonymous())),
        }
    }
    if invalid.is_empty() {
        return Ok(());
    }
    let unhandled: Vec<lean_types::lean::message::MessageData> = alts
        .iter()
        .filter(|a| !seen.iter().any(|n| calls::name_beq(n, a.name())))
        .map(|a| m!("`", a.name().clone(), "`"))
        .collect();
    let msg = if unhandled.is_empty() {
        calls::string_to_message_data("There are no unhandled alternatives")
    } else {
        m!(
            "Expected ",
            crate::data::vocab::message::message_or_list(List::from_vec(unhandled))
        )
    };
    for (alt_stx, alt_name) in invalid {
        let m2 = if calls::name_beq(&alt_name, &names::anonymous()) {
            m!("Missing alternative name: ", msg.clone())
        } else {
            m!("Invalid alternative name `", alt_name, "`: ", msg.clone())
        };
        crate::tactic::elab::tactic::basic::exports::throw_or_log_error_at(t, &alt_stx, m2)?;
    }
    Ok(())
}

/// `getUserGeneralizingFVarIds stx`: the variables of `generalizing x y`.
pub fn get_user_generalizing_fvar_ids(
    t: &mut TacticM<'_>,
    stx: &Syntax,
) -> TacticResult<Vec<FVarId>> {
    t.with_ref_tactic(stx, |t| {
        let k = syntax::kind(stx);
        let gen_stx = if calls::name_beq(&k, KIND_INDUCTION.get()) {
            syntax::arg(stx, 3)
        } else if calls::name_beq(&k, KIND_FUN_INDUCTION.get()) {
            syntax::arg(stx, 2)
        } else {
            panic!("getUserGeneralizingFVarIds: Unexpected syntax kind {k:?}");
        };
        if syntax::is_none(&gen_stx) {
            return Ok(Vec::new());
        }
        let g2 = gen_stx.clone();
        trace(t.inner_mut().inner_mut(), TRACE_INDUCTION.get(), || {
            crate::data::vocab::message_format::of_syntax(g2)
        })?;
        let vars: Vec<Syntax> = syntax::args(&syntax::arg(&gen_stx, 1))
            .iter()
            .cloned()
            .collect();
        crate::tactic::elab::tactic::elab_term::get_fvar_ids(t, &vars)
    })
}

static OPT_FUN_INDUCTION_UNFOLDING: LeanStatic<Name> = LeanStatic::new();
static TRACE_CASES: LeanStatic<Name> = LeanStatic::new();

/// The closed terms of the induction tactics' entry points.
pub fn init_entry_points() {
    OPT_FUN_INDUCTION_UNFOLDING.set(dotted(&["tactic", "fun_induction", "unfolding"]));
    TRACE_CASES.set(dotted(&["Elab", "cases"]));
}

fn fun_induction_unfolding(t: &mut TacticM<'_>) -> bool {
    let opts = calls::options(meta(t));
    calls::options_get_bool(&opts, OPT_FUN_INDUCTION_UNFOLDING.get(), true)
}

/// `match expandInduction? stx with | some stxNew => withMacroExpansion stx stxNew (evalTactic
/// stxNew) | none => focus x`.
fn expand_or_focus(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()>,
) -> TacticResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    if let Some(stx_new) = expand_induction_q(stx) {
        let s2 = stx_new.clone();
        let act =
            Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(0, move |t, _| {
                crate::tactic::elab::tactic::basic::eval_tactic(t, s2.clone())
                    .map(|()| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            });
        return crate::tactic::elab::tactic::basic::exports::with_macro_expansion(
            t,
            stx.clone(),
            stx_new,
            act.into_obj(),
        )
        .map(drop);
    }
    crate::tactic::elab::tactic::basic::focus(t, x)
}

// =========================================================================
// Lean v4.38 `Induction.Reparametrize` (`Lean/Elab/Tactic/Induction.lean`)
// =========================================================================

mod reparametrize {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    use lean_types::lean::local_context::{LocalDecl, LocalDeclKind, LocalDeclView};
    use lean_types::lean::meta::tactic::one_field_structure::{
        Bijection, BijectionApi as _, BijectionWrappedFVar, BijectionWrappedFVarApi as _,
    };

    fn is_nil(l: &List<Bijection>) -> bool {
        l.iter().next().is_none()
    }

    struct ReparamResult {
        mvar_id: MVarId,
        new_fvar_id: FVarId,
        x_fvar: Expr,
        x_in_terms_of_y: Expr,
        simplify_fn: Obj,
        old_fvars: LArray<Expr>,
        new_fvars: LArray<Expr>,
    }

    impl ReparamResult {
        fn transport(&self, m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
            let e = m.instantiate_mvars(e.clone());
            let subst_x = Closure::from_fn_with(
                vec![
                    self.x_fvar.clone().into_obj(),
                    self.x_in_terms_of_y.clone().into_obj(),
                ],
                1,
                |caps, args| {
                    let cur = Expr::cast_ref(&args[0]);
                    if crate::meta::meta_tactic::calls::expr_eqv(
                        &crate::data::vocab::expr::consume_mdata(cur),
                        Expr::cast_ref(&caps[0]),
                    ) {
                        lean_types::Option::some(Expr::cast_ref(&caps[1]).clone()).into_obj()
                    } else {
                        lean_types::Option::<Expr>::none().into_obj()
                    }
                },
            )
            .into_obj();
            let e = crate::data::util::replace_expr::expr_replace(&subst_x, &e);
            let e = crate::data::util::replace_expr::expr_replace(&self.simplify_fn, &e);
            Ok(crate::data::vocab::expr2::replace_fvars(
                &e,
                &self.old_fvars,
                &self.new_fvars,
            ))
        }
    }

    fn decl_fvar(d: &LocalDecl) -> FVarId {
        match d.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                fvar_id.clone()
            }
            _ => unreachable!(),
        }
    }

    fn decl_is_let(d: &LocalDecl) -> bool {
        crate::data::vocab::local_context::is_let(d, false)
    }

    fn decl_is_aux(d: &LocalDecl) -> bool {
        match d.view() {
            LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => {
                kind == LocalDeclKind::AuxDecl
            }
            _ => false,
        }
    }

    fn decl_is_impl_detail(d: &LocalDecl) -> bool {
        match d.view() {
            LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => {
                kind != LocalDeclKind::Default
            }
            _ => false,
        }
    }

    fn decl_depends_on_pred(
        m: &mut MetaM<'_>,
        d: &LocalDecl,
        pred: &dyn Fn(&FVarId) -> bool,
    ) -> bool {
        match d.view() {
            LocalDeclView::Cdecl { r#type, .. } => {
                crate::meta::depends_on::find_expr_depends_on(m, r#type, pred)
            }
            LocalDeclView::Ldecl { r#type, value, .. } => {
                crate::meta::depends_on::find_expr_depends_on(m, r#type, pred)
                    || crate::meta::depends_on::find_expr_depends_on(m, value, pred)
            }
            _ => false,
        }
    }

    fn reparametrize(
        m: &mut MetaM<'_>,
        mvar_id: &MVarId,
        x: &FVarId,
        y: &FVarId,
        x_in_terms_of_y: &Expr,
        y_in_terms_of_x: &Expr,
        simplify_fn: Obj,
    ) -> MetaResult<Option<ReparamResult>> {
        crate::tactic::meta::tactic::util::check_not_assigned(
            m,
            mvar_id,
            &crate::core::rt::names::name(&["reparametrize"]),
        )?;
        let mvar_decl = m.get_mvar_decl(mvar_id)?;
        let deps = crate::meta::meta_tactic::calls::collect_forward_deps(
            m,
            &[Expr::fvar(x.clone())],
            false,
        )?;
        let mut aux_decls = Vec::new();
        let mut to_revert = Vec::new();
        for d in &deps {
            if let ExprView::Fvar { fvar_id } = d.view() {
                let ld = m.get_fvar_decl(fvar_id)?;
                if decl_is_aux(&ld) {
                    aux_decls.push(ld);
                } else {
                    to_revert.push(ld);
                }
            }
        }
        let dependents: Vec<LocalDecl> = to_revert
            .iter()
            .filter(|d| decl_fvar(d).name() != x.name())
            .cloned()
            .collect();
        let x_decl = m.get_fvar_decl(x)?;
        let keep_x = decl_is_let(&x_decl)
            || aux_decls
                .iter()
                .any(|d| crate::meta::depends_on::local_decl_depends_on(m, d, x, false));
        let to_erase: Vec<LocalDecl> = if keep_x {
            dependents.clone()
        } else {
            to_revert
        };
        let is_erased = |id: &FVarId| to_erase.iter().any(|d| decl_fvar(d).name() == id.name());

        let mut aux_to_clear = Vec::new();
        for d in &aux_decls {
            if decl_depends_on_pred(m, d, &is_erased) {
                aux_to_clear.push(d.clone());
            }
        }
        if crate::meta::depends_on::find_expr_depends_on(m, x_in_terms_of_y, &is_erased) {
            return Ok(None);
        }
        let y_ty = crate::meta::basic::MetaOps::infer_type(m, Expr::fvar(y.clone()))?;
        if crate::meta::depends_on::find_expr_depends_on(m, &y_ty, &is_erased) {
            return Ok(None);
        }

        let dep_exprs: Vec<Expr> = dependents
            .iter()
            .map(|d| Expr::fvar(decl_fvar(d)))
            .collect();
        let mvar_ty = {
            use lean_types::lean::metavar_context::MetavarDeclApi as _;
            m.instantiate_mvars(mvar_decl.r#type().clone())
        };
        let body = crate::meta::binding::mk_forall_fvars(
            m,
            &LArray::from_vec(dep_exprs.clone()),
            mvar_ty,
            false,
            false, // usedLetOnly := false
            true,  // generalizeNondepLet := true (Lean default)
            BinderInfo::Default,
        )?;
        let body = crate::meta::binding::elim_mvar_deps(
            m,
            &LArray::from_vec(vec![Expr::fvar(x.clone())]),
            body,
            false,
        )?;

        let subst_x = Closure::from_fn_with(
            vec![
                Expr::fvar(x.clone()).into_obj(),
                x_in_terms_of_y.clone().into_obj(),
            ],
            1,
            |caps, args| {
                let cur = Expr::cast_ref(&args[0]);
                if crate::meta::meta_tactic::calls::expr_eqv(
                    &crate::data::vocab::expr::consume_mdata(cur),
                    Expr::cast_ref(&caps[0]),
                ) {
                    lean_types::Option::some(Expr::cast_ref(&caps[1]).clone()).into_obj()
                } else {
                    lean_types::Option::<Expr>::none().into_obj()
                }
            },
        )
        .into_obj();
        let transported_body = crate::data::util::replace_expr::expr_replace(&subst_x, &body);
        let transported_body =
            crate::data::util::replace_expr::expr_replace(&simplify_fn, &transported_body);
        let new_type = crate::meta::binding::mk_forall_fvars(
            m,
            &LArray::from_vec(vec![Expr::fvar(y.clone())]),
            transported_body,
            false,
            true,
            false,
            BinderInfo::Default,
        )?;

        let (mut lctx, orig_insts) = {
            use lean_types::lean::metavar_context::MetavarDeclApi as _;
            (
                mvar_decl.lctx().clone(),
                mvar_decl.local_instances().clone(),
            )
        };
        let mut erased_all: Vec<FVarId> = to_erase.iter().map(decl_fvar).collect();
        erased_all.extend(aux_to_clear.iter().map(decl_fvar));
        for fid in &erased_all {
            lctx = crate::data::vocab::local_context::erase(lctx, fid);
        }
        let filtered_insts: Vec<_> = orig_insts
            .iter()
            .filter(|inst| {
                use lean_types::lean::metavar_context::LocalInstanceApi as _;
                match inst.fvar().view() {
                    ExprView::Fvar { fvar_id } => {
                        !erased_all.iter().any(|e| e.name() == fvar_id.name())
                    }
                    _ => true,
                }
            })
            .cloned()
            .collect();
        let local_insts = LArray::from_vec(filtered_insts);

        let ok = m.with_local_context(lctx.clone(), local_insts.clone(), |m| {
            crate::meta::check::is_type_correct(m, &new_type)
        })?;
        if !ok {
            return Ok(None);
        }

        let tag = crate::tactic::meta::tactic::util::get_tag(m, mvar_id)?;
        let gen_goal = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
            m,
            lctx,
            local_insts,
            new_type,
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque as u8,
            tag,
            Nat::small(0),
        );
        let gen_id = crate::data::vocab::expr::mvar_id_bang(&gen_goal);
        let non_let_deps: Vec<Expr> = dependents
            .iter()
            .filter(|d| !decl_is_let(d))
            .map(|d| Expr::fvar(decl_fvar(d)))
            .collect();
        let app = Expr::app(gen_goal, y_in_terms_of_x.clone());
        let app = crate::data::vocab::expr::mk_app_n(app, &LArray::from_vec(non_let_deps));
        crate::tactic::calls::assign(m, mvar_id, app);

        let (fvar_ids, new_goal_id) =
            crate::meta::meta_tactic::intro::intro_np(m, &gen_id, 1 + dependents.len())?;
        let mut old_fvars = vec![Expr::fvar(y.clone())];
        old_fvars.extend(dep_exprs);
        let new_fvars: Vec<Expr> = fvar_ids.iter().cloned().map(Expr::fvar).collect();

        Ok(Some(ReparamResult {
            mvar_id: new_goal_id,
            new_fvar_id: fvar_ids[0].clone(),
            x_fvar: Expr::fvar(x.clone()),
            x_in_terms_of_y: x_in_terms_of_y.clone(),
            simplify_fn,
            old_fvars: LArray::from_vec(old_fvars),
            new_fvars: LArray::from_vec(new_fvars),
        }))
    }

    #[derive(Clone)]
    struct IndexState {
        mvar_id: MVarId,
        targets: Vec<Expr>,
        elim_info: ElimInfo,
        to_tag: Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
    }

    impl IndexState {
        fn apply(&self, m: &mut MetaM<'_>, r: &ReparamResult) -> MetaResult<IndexState> {
            let mut targets = Vec::with_capacity(self.targets.len());
            for tgt in &self.targets {
                targets.push(r.transport(m, tgt)?);
            }
            let elim_expr = r.transport(m, self.elim_info.elim_expr())?;
            let elim_type = r.transport(m, self.elim_info.elim_type())?;
            let elim_info = self
                .elim_info
                .clone()
                .with_elim_expr(elim_expr)
                .with_elim_type(elim_type);
            let mut to_tag = Vec::with_capacity(self.to_tag.len());
            for (id, x) in &self.to_tag {
                let nx = r.transport(m, &Expr::fvar(x.clone()))?;
                let fid = match nx.view() {
                    ExprView::Fvar { fvar_id } => fvar_id.clone(),
                    _ => x.clone(),
                };
                to_tag.push((id.clone(), fid));
            }
            Ok(IndexState {
                mvar_id: r.mvar_id.clone(),
                targets,
                elim_info,
                to_tag,
            })
        }
    }

    fn invert_bijection(
        m: &mut MetaM<'_>,
        b: &Bijection,
        mvar_id: &MVarId,
        x: &FVarId,
    ) -> MetaResult<Option<ReparamResult>> {
        let y_in_terms_of_x = crate::meta::one_field_structure::bijection_mk_app(
            m.core_mut(),
            b.clone(),
            Expr::fvar(x.clone()),
        )?;
        let y_ty = crate::meta::basic::MetaOps::infer_type(m, y_in_terms_of_x.clone())?;
        let x_name = {
            let xd = m.get_fvar_decl(x)?;
            crate::data::vocab::local_context::user_name(&xd)
        };
        m.with_local_decl(x_name, BinderInfo::Default, y_ty, |m, y| {
            let y_fvar = match y.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => unreachable!(),
            };
            let b_inv = crate::meta::one_field_structure::bijection_inv(b.clone());
            let x_in_terms_of_y =
                crate::meta::one_field_structure::bijection_mk_app(m.core_mut(), b_inv, y.clone())?;
            let redex = crate::meta::one_field_structure::bijection_mk_app(
                m.core_mut(),
                b.clone(),
                x_in_terms_of_y.clone(),
            )?;
            let proj_redex = if !b.is_ctor() {
                use lean_types::lean::declaration::ConstructorValApi as _;
                Expr::proj(
                    b.ctor_val().induct().clone(),
                    Nat::small(0),
                    x_in_terms_of_y.clone(),
                )
            } else {
                redex.clone()
            };
            let check_proj = !b.is_ctor();
            let simplify_fn = Closure::from_fn_with(
                vec![
                    redex.into_obj(),
                    proj_redex.into_obj(),
                    y.into_obj(),
                    Obj::boxed(check_proj as usize),
                ],
                1,
                |caps, args| {
                    let e = crate::data::vocab::expr::consume_mdata(Expr::cast_ref(&args[0]));
                    if crate::meta::meta_tactic::calls::expr_eqv(&e, Expr::cast_ref(&caps[0]))
                        || (caps[3].unbox() == Some(1)
                            && crate::meta::meta_tactic::calls::expr_eqv(
                                &e,
                                Expr::cast_ref(&caps[1]),
                            ))
                    {
                        lean_types::Option::some(Expr::cast_ref(&caps[2]).clone()).into_obj()
                    } else {
                        lean_types::Option::<Expr>::none().into_obj()
                    }
                },
            )
            .into_obj();
            reparametrize(
                m,
                mvar_id,
                x,
                &y_fvar,
                &x_in_terms_of_y,
                &y_in_terms_of_x,
                simplify_fn,
            )
        })
    }

    fn transport_wrapped_fvar(
        m: &mut MetaM<'_>,
        w: &BijectionWrappedFVar,
        x: &FVarId,
        r: &ReparamResult,
    ) -> MetaResult<BijectionWrappedFVar> {
        let fvar_id = if w.fvar_id().name() == x.name() {
            r.new_fvar_id.clone()
        } else {
            let e = r.transport(m, &Expr::fvar(w.fvar_id().clone()))?;
            match e.view() {
                ExprView::Fvar { fvar_id } => fvar_id.clone(),
                _ => w.fvar_id().clone(),
            }
        };
        let mut bs = Vec::new();
        for b in w.bijections_inside_out().iter() {
            let mut params = Vec::new();
            for p in b.params().iter() {
                params.push(r.transport(m, p)?);
            }
            bs.push(Bijection::mk(
                b.is_ctor(),
                b.ctor_val().clone(),
                b.us().clone(),
                LArray::from_vec(params),
            ));
        }
        Ok(BijectionWrappedFVar::mk(fvar_id, List::from_vec(bs)))
    }

    fn bijection_wrapped_fvar_for_induction_q(
        m: &mut MetaM<'_>,
        e: &Expr,
    ) -> MetaResult<Option<BijectionWrappedFVar>> {
        let Some(w) =
            crate::meta::one_field_structure::bijection_wrapped_fvar_q(m, e.clone(), List::nil())?
                .get()
                .cloned()
        else {
            return Ok(None);
        };
        let is_empty = is_nil(w.bijections_inside_out());
        let decl = m.get_fvar_decl(w.fvar_id())?;
        if is_empty || !decl_is_impl_detail(&decl) {
            Ok(Some(w))
        } else {
            Ok(None)
        }
    }

    pub fn make_targets_fvars(
        t: &mut TacticM<'_>,
        elim_info: &ElimInfo,
        targets: &[Expr],
        to_tag: Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
    ) -> TacticResult<(
        Vec<Expr>,
        Vec<(lean_types::init::prelude::TSyntax, FVarId)>,
        ElimInfo,
    )> {
        let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let all_targets = with_main_context(t, |t| {
            crate::tactic::meta::tactic::elim_info::add_implicit_targets(
                meta(t),
                elim_info,
                targets,
            )
        })?;
        let mut s = IndexState {
            mvar_id: mvar_id.clone(),
            targets: all_targets.clone(),
            elim_info: elim_info.clone(),
            to_tag,
        };
        let mut wrapped_fvars: Vec<Option<BijectionWrappedFVar>> =
            Vec::with_capacity(all_targets.len());
        for target in &all_targets {
            let Some(w) = meta(t).with_mvar_context(&mvar_id, |m| {
                bijection_wrapped_fvar_for_induction_q(m, target)
            })?
            else {
                wrapped_fvars.push(None);
                continue;
            };
            if let Some(j) = wrapped_fvars.iter().position(|prev| {
                prev.as_ref()
                    .is_some_and(|p| p.fvar_id().name() == w.fvar_id().name())
            }) {
                let both_empty = is_nil(w.bijections_inside_out())
                    && wrapped_fvars[j]
                        .as_ref()
                        .is_some_and(|p| is_nil(p.bijections_inside_out()));
                if !both_empty {
                    let msg = m!(
                        "Invalid target: The variable `",
                        Expr::fvar(w.fvar_id().clone()),
                        "` occurs in more than one target (or index), consider using the `cases` tactic instead",
                        indent_expr(&all_targets[j]),
                        indent_expr(target)
                    );
                    return meta(t).with_mvar_context(&mvar_id, |m| throw_error(m, msg));
                }
            }
            wrapped_fvars.push(Some(w));
        }
        for i in 0..wrapped_fvars.len() {
            let Some(w0) = wrapped_fvars[i].clone() else {
                continue;
            };
            let n_steps = w0.bijections_inside_out().iter().count();
            if n_steps == 0 {
                continue;
            }
            let saved_s = s.clone();
            let saved_wrapped = wrapped_fvars.clone();
            let saved_mctx = meta(t).mctx();
            let mut x = w0.fvar_id().clone();
            for k in 0..n_steps {
                let Some(bij) = wrapped_fvars[i]
                    .as_ref()
                    .and_then(|w| w.bijections_inside_out().iter().nth(k).cloned())
                else {
                    break;
                };
                let step = {
                    let m = meta(t);
                    let r_opt = m.with_mvar_context(&s.mvar_id, |m| {
                        invert_bijection(m, &bij, &s.mvar_id, &x)
                    })?;
                    if let Some(r) = r_opt {
                        let s2 = s.apply(m, &r)?;
                        let ok = m.with_mvar_context(&s2.mvar_id, |m| {
                            crate::meta::check::is_type_correct(m, s2.elim_info.elim_expr())
                        })?;
                        if ok { Some((r, s2)) } else { None }
                    } else {
                        None
                    }
                };
                let Some((r, s2)) = step else {
                    s = saved_s;
                    wrapped_fvars = saved_wrapped;
                    meta(t).set_mctx(saved_mctx);
                    break;
                };
                s = s2;
                let mut next_wrapped = Vec::with_capacity(wrapped_fvars.len());
                for item in &wrapped_fvars {
                    next_wrapped.push(match item {
                        Some(w) => Some(transport_wrapped_fvar(meta(t), w, &x, &r)?),
                        None => None,
                    });
                }
                wrapped_fvars = next_wrapped;
                x = r.new_fvar_id;
            }
        }
        crate::tactic::elab::tactic::basic::replace_main_goal(
            t,
            &List::cons(s.mvar_id, List::nil()),
        )?;
        Ok((s.targets, s.to_tag, s.elim_info))
    }
}

/// `evalInduction`.
pub fn eval_induction(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    expand_or_focus(t, stx, |t| {
        let mk_init_info = mk_initial_tactic_info_for_induction(t, stx);
        let (targets, to_tag, elim_info) =
            crate::tactic::elab::tactic::elab_term::without_tactic_incrementality(t, true, |t| {
                let target_stxs = syntax::sep_args(&syntax::arg(stx, 1));
                let (targets, to_tag) = elab_elim_targets(t, &target_stxs)?;
                let elim_info = with_main_context(t, |t| {
                    get_elim_name_info(t, &syntax::arg(stx, 2), &targets, true)
                })?;
                reparametrize::make_targets_fvars(t, &elim_info, &targets, to_tag)
            })?;
        eval_induction_core(t, stx, &elim_info, &targets, to_tag, Some(mk_init_info))
    })
}

/// `evalCases`.
pub fn eval_cases(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    expand_or_focus(t, stx, |t| {
        let mk_init_info = mk_initial_tactic_info_for_induction(t, stx);
        let (targets, to_tag, elim_info) =
            crate::tactic::elab::tactic::elab_term::without_tactic_incrementality(t, true, |t| {
                let target_stxs = syntax::sep_args(&syntax::arg(stx, 1));
                let (targets, to_tag) = elab_elim_targets(t, &target_stxs)?;
                let elim_info = with_main_context(t, |t| {
                    get_elim_name_info(t, &syntax::arg(stx, 2), &targets, false)
                })?;
                let targets = with_main_context(t, |t| {
                    Ok(
                        crate::tactic::meta::tactic::elim_info::add_implicit_targets(
                            meta(t),
                            &elim_info,
                            &targets,
                        )?,
                    )
                })?;
                Ok((targets, to_tag, elim_info))
            })?;
        eval_cases_core(t, stx, &elim_info, &targets, to_tag, Some(mk_init_info))
    })
}

fn no_fun_ind_theorem<T>(t: &mut TacticM<'_>, cases: bool, fn_name: &Name) -> TacticResult<T> {
    let kind = if cases { "cases" } else { "induction" };
    let msg = m!(
        "No functional ",
        calls::string_to_message_data(kind),
        " theorem for `",
        crate::data::vocab::message_format::of_const_name_port(fn_name.clone(), false),
        "`, or the function is mutually recursive"
    );
    throw_error(meta(t), msg)
}

/// `elabFunTargetCall cases stx`: the call `f` stands for when it is unique in the goal, else the
/// elaborated term.
pub fn elab_fun_target_call(t: &mut TacticM<'_>, cases: bool, stx: &Syntax) -> TacticResult<Expr> {
    if !syntax::is_ident(stx) {
        // The call is one that is already in the goal, so deprecated constants are not reported.
        return crate::tactic::elab::tactic::basic::without_check_deprecated(t, |t| {
            crate::tactic::elab::tactic::elab_term::elab_term(t, stx, None, false)
        });
    }
    let fn_name = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        meta(t).inner_mut(),
        stx.clone(),
        lean_types::Option::none(),
    )?;
    let unfolding = fun_induction_unfolding(t);
    let Some(info) = crate::tactic::meta::tactic::fun_ind_info::get_fun_ind_info_q(
        meta(t).inner_mut(),
        cases,
        unfolding,
        &fn_name,
    )?
    else {
        return no_fun_ind_theorem(t, cases, &fn_name);
    };
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let candidates = crate::tactic::meta::tactic::fun_ind_collect::collect(meta(t), &info, &g)?;
    if candidates.is_empty() {
        let msg = m!(
            "Could not find suitable call of `",
            crate::data::vocab::message_format::of_const_name_port(fn_name.clone(), false),
            "` in the goal"
        );
        return throw_error(meta(t), msg);
    }
    if candidates.len() > 1 {
        let msg = m!(
            "Found more than one suitable call of `",
            crate::data::vocab::message_format::of_const_name_port(fn_name.clone(), false),
            "` in the goal. Please include the desired arguments."
        );
        return throw_error(meta(t), msg);
    }
    Ok(candidates[0].clone())
}

/// `elabFunTarget cases stx`: the functional induction (or cases) principle of the call, with the
/// targets among its arguments.
pub fn elab_fun_target(
    t: &mut TacticM<'_>,
    cases: bool,
    stx: &Syntax,
) -> TacticResult<(ElimInfo, Vec<Expr>)> {
    use lean_types::lean::meta::tactic::fun_ind_info::FunIndInfoApi;
    t.with_ref_tactic(stx, |t| {
        with_main_context(t, |t| {
            let fun_call = elab_fun_target_call(t, cases, stx)?;
            let (f, fun_args) = app_fn_args(&fun_call);
            let ExprView::Const {
                decl_name: fn_name,
                us: fn_us,
            } = f.view()
            else {
                let msg = calls::string_to_message_data(
                    "Expected application headed by a function constant",
                );
                return throw_error(meta(t), msg);
            };
            let (fn_name, fn_us) = (fn_name.clone(), fn_us.clone());
            let unfolding = fun_induction_unfolding(t);
            let Some(info) = crate::tactic::meta::tactic::fun_ind_info::get_fun_ind_info_q(
                meta(t).inner_mut(),
                cases,
                unfolding,
                &fn_name,
            )?
            else {
                return no_fun_ind_theorem(t, cases, &fn_name);
            };
            let n_params = info.params().iter().count();
            if fun_args.len() != n_params {
                let msg = m!(
                    "Expected fully applied application of `",
                    crate::data::vocab::message_format::of_const_name_port(fn_name.clone(), false),
                    "` with ",
                    calls::string_to_message_data(&n_params.to_string()),
                    " arguments, but found ",
                    calls::string_to_message_data(&fun_args.len().to_string()),
                    " arguments"
                );
                return throw_error(meta(t), msg);
            }
            let mut us = Vec::new();
            for (u, b) in fn_us.iter().zip(info.level_mask().iter()) {
                if lean_types::BoxedApi::get(b) {
                    us.push(u.clone());
                }
            }
            let (mut params, mut targets) = (Vec::new(), Vec::new());
            for (a, kind) in fun_args.iter().zip(info.params().iter()) {
                match lean_types::BoxedApi::get(kind) as u8 {
                    0 => {}
                    1 => params.push(a.clone()),
                    _ => targets.push(a.clone()),
                }
            }
            let cls = if cases {
                TRACE_CASES.get()
            } else {
                TRACE_INDUCTION.get()
            };
            let (us2, p2, t2) = (us.clone(), params.clone(), targets.clone());
            trace(meta(t), cls, || {
                let lv: Vec<lean_types::lean::message::MessageData> = us2
                    .iter()
                    .map(|u| crate::data::vocab::message_format::of_level(u.clone()))
                    .collect();
                let pv: Vec<lean_types::lean::message::MessageData> =
                    p2.iter().map(|e| m!(e.clone())).collect();
                let tv: Vec<lean_types::lean::message::MessageData> =
                    t2.iter().map(|e| m!(e.clone())).collect();
                m!(
                    "us: ",
                    crate::core::rt::message::of_list(List::from_vec(lv)),
                    "\nparams: ",
                    crate::core::rt::message::of_list(List::from_vec(pv)),
                    "\ntargets: ",
                    crate::core::rt::message::of_list(List::from_vec(tv))
                )
            })?;
            let elim_expr = crate::tactic::expr_util::mk_app_n(
                Expr::r#const(info.fun_ind_name().clone(), List::from_vec(us)),
                params,
            );
            let elim_info = get_elim_expr_info(meta(t), elim_expr, None)?;
            let n_targets_pos = elim_info.targets_pos().iter().count();
            if targets.len() != n_targets_pos {
                let tac = if cases { "fun_cases" } else { "fun_induction" };
                let msg = m!(
                    calls::string_to_message_data(tac),
                    " got confused trying to use `",
                    crate::data::vocab::message_format::of_const_name_port(
                        info.fun_ind_name().clone(),
                        false
                    ),
                    "`. Does it take ",
                    calls::string_to_message_data(&targets.len().to_string()),
                    " or ",
                    calls::string_to_message_data(&n_targets_pos.to_string()),
                    " targets?"
                );
                return throw_error(meta(t), msg);
            }
            Ok((elim_info, targets))
        })
    })
}

/// `evalFunInduction`.
pub fn eval_fun_induction(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    expand_or_focus(t, stx, |t| {
        let (elim_info, targets) =
            crate::tactic::elab::tactic::elab_term::without_tactic_incrementality(t, true, |t| {
                let (elim_info, targets) = elab_fun_target(t, false, &syntax::arg(stx, 1))?;
                let targets = generalize_targets(t, &targets)?;
                Ok((elim_info, targets))
            })?;
        eval_induction_core(t, stx, &elim_info, &targets, Vec::new(), None)
    })
}

/// `evalFunCases`.
pub fn eval_fun_cases(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    expand_or_focus(t, stx, |t| {
        let (elim_info, targets) =
            crate::tactic::elab::tactic::elab_term::without_tactic_incrementality(t, true, |t| {
                let (elim_info, targets) = elab_fun_target(t, true, &syntax::arg(stx, 1))?;
                let targets = generalize_targets(t, &targets)?;
                Ok((elim_info, targets))
            })?;
        eval_cases_core(t, stx, &elim_info, &targets, Vec::new(), None)
    })
}

fn null_node_none(args: Vec<Syntax>) -> Syntax {
    lean_types::init::prelude::Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        syntax::null_kind().clone(),
        LArray::from_vec(args),
    )
}

/// `mkInitialTacticInfoForInduction stx`: the initial tactic info over the tactic up to its
/// `with` keyword (the action building the info, run once the goals are known).
pub fn mk_initial_tactic_info_for_induction(t: &mut TacticM<'_>, stx: &Syntax) -> lean_obj::Obj {
    let alts_pos = induction_alts_pos(stx);
    let mut args: Vec<Syntax> = syntax::args(stx).iter().take(alts_pos).cloned().collect();
    args.push(syntax::arg(&syntax::arg(&syntax::arg(stx, alts_pos), 0), 0));
    crate::tactic::elab::tactic::basic::mk_initial_tactic_info(t, &null_node_none(args))
}

/// `checkForInductionWithNoAlts tacticKind optInductionAlts`: `induction h with n n_ih` (a
/// Natural-Numbers-Game style proof) is the named error `lean.inductionWithNoAlts`.
pub fn check_for_induction_with_no_alts(
    t: &mut TacticM<'_>,
    tactic_kind: &str,
    opt_induction_alts: &Syntax,
) -> TacticResult<()> {
    use lean_types::init::prelude::SyntaxView as V;
    let node = |s: &Syntax, k: &Name| -> Option<Vec<Syntax>> {
        match s.view() {
            V::Node { kind, args, .. } if calls::name_beq(kind, k) => {
                Some(args.iter().cloned().collect())
            }
            _ => None,
        }
    };
    let var = (|| {
        let a = node(opt_induction_alts, syntax::null_kind())?;
        let [alts] = a.as_slice() else { return None };
        let b = node(
            alts,
            &dotted(&["Lean", "Parser", "Tactic", "inductionAlts"]),
        )?;
        let [with, rest] = b.as_slice() else {
            return None;
        };
        match with.view() {
            V::Atom { val, .. } if val.as_str() == "with" => {}
            _ => return None,
        }
        let c = node(rest, syntax::null_kind())?;
        let [unknown] = c.as_slice() else { return None };
        let d = node(unknown, &dotted(&["Lean", "Parser", "Tactic", "unknown"]))?;
        let [var, missing] = d.as_slice() else {
            return None;
        };
        if !matches!(missing.view(), V::Missing) {
            return None;
        }
        Some(var.clone())
    })();
    let Some(var) = var else {
        return Ok(());
    };
    let msg = m!(
        "Invalid syntax for ",
        tactic_kind,
        " tactic: The `with` keyword must be followed by a tactic or by an alternative (e.g. `| zero =>`), but here it is followed by the identifier `",
        crate::data::vocab::message_format::of_syntax(var),
        "`."
    );
    // `throwNamedErrorAt ref name msg`: `withRef ref <| throwError (msg.tagWithErrorName name)`.
    let msg = crate::data::vocab::message::tag_with_error_name(
        msg,
        dotted(&["lean", "inductionWithNoAlts"]),
    );
    calls::throw_error_at(meta(t), opt_induction_alts, msg)
}

/// `getElimNameInfo.throwMissingEliminator`.
pub fn throw_missing_eliminator<T>(t: &mut TacticM<'_>, induction: bool) -> TacticResult<T> {
    let tac_name = if induction { "induction" } else { "cases" };
    let hint = crate::data::vocab::message::message_hint_prime(m!(
        "Write `using <eliminator-name>` to specify an eliminator, or register a default eliminator with the attribute `[",
        tac_name,
        "_eliminator]`"
    ));
    let msg = calls::message_append(
        m!(
            "Missing eliminator: An eliminator must be provided when multiple induction targets are specified and no default eliminator has been registered"
        ),
        hint,
    );
    throw_error(meta(t), msg)
}

/// `getElimNameInfo.throwUnsupportedInductionType name kind`.
pub fn throw_unsupported_induction_type<T>(
    t: &mut TacticM<'_>,
    name: &Name,
    kind: &str,
) -> TacticResult<T> {
    let hint = crate::data::vocab::message::message_hint_prime(calls::string_to_message_data(
        "Consider using the `cases` tactic instead",
    ));
    let msg = calls::message_append(
        m!(
            "The `induction` tactic does not support the type `",
            name.clone(),
            "` because it is ",
            kind
        ),
        hint,
    );
    throw_error(meta(t), msg)
}

/// `generalizeVars mvarId stx targets elimExpr`: the variables to generalize (those the targets
/// depend on and the `generalizing` ones) reverted, with the new goal.
pub fn generalize_vars(
    t: &mut TacticM<'_>,
    mvar_id: &MVarId,
    stx: &Syntax,
    targets: &[Expr],
    elim_expr: &Expr,
) -> TacticResult<(Vec<FVarId>, MVarId)> {
    use crate::tactic::runtime::TacticOps;
    use slean_rt::containers::tree_set::TreeSetExt;
    type FVarIdSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;
    let cmp = |a: &FVarId, b: &FVarId| {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    };
    t.with_mvar_context_tactic(mvar_id, |t| {
        let user_fvar_ids = get_user_generalizing_fvar_ids(t, stx)?;
        let forbidden1 = crate::meta::generalize_vars::mk_generalization_forbidden_set(
            meta(t),
            targets,
            FVarIdSet::empty(),
        )?;
        let forbidden2 = crate::meta::generalize_vars::mk_generalization_forbidden_set(
            meta(t),
            std::slice::from_ref(elim_expr),
            FVarIdSet::empty(),
        )?;
        let union = forbidden2.foldl(forbidden1.clone(), |acc, k| acc.insert(cmp, k.clone()));
        let mut s = crate::meta::generalize_vars::get_fvar_set_to_generalize(
            meta(t),
            targets,
            &union,
            false,
        )?;
        for user_fvar_id in &user_fvar_ids {
            if forbidden1.contains(cmp, user_fvar_id) {
                let msg = m!(
                    "Variable `",
                    Expr::fvar(user_fvar_id.clone()),
                    "` cannot be generalized because the induction target depends on it"
                );
                return throw_error(meta(t), msg);
            }
            if forbidden2.contains(cmp, user_fvar_id) {
                let msg = m!(
                    "Variable `",
                    Expr::fvar(user_fvar_id.clone()),
                    "` cannot be generalized because the induction principle depends on it"
                );
                return throw_error(meta(t), msg);
            }
            if s.contains(cmp, user_fvar_id) {
                let msg = m!(
                    "Unnecessary `generalizing` argument: Variable `",
                    Expr::fvar(user_fvar_id.clone()),
                    "` is generalized automatically"
                );
                crate::tactic::elab::tactic::basic::throw_or_log_error(t, msg)?;
            }
            s = s.insert(cmp, user_fvar_id.clone());
        }
        let all: Vec<FVarId> = s.foldl(Vec::new(), |mut v, k| {
            v.push(k.clone());
            v
        });
        let fvar_ids = calls::sort_fvar_ids(meta(t), &all)?;
        let (fvar_ids, g) =
            crate::tactic::meta::tactic::revert::revert(meta(t), mvar_id, &fvar_ids, false, true)?;
        Ok((fvar_ids, g))
    })
}

/// `withAltsOfOptInductionAlts`' split: the `with` keyword and pre-tactic as the outer syntax,
/// the alternatives (or the `with` keyword when there are none) as the inner one.
pub fn with_alts_of_opt_induction_alts_split(opt: &Syntax) -> (Syntax, Syntax) {
    if syntax::is_none(opt) {
        return (null_node_none(vec![]), null_node_none(vec![]));
    }
    let a0 = syntax::arg(opt, 0);
    let alt_stxs = syntax::arg(&a0, 2);
    let inner = if syntax::num_args(&alt_stxs) > 0 {
        alt_stxs
    } else {
        syntax::arg(&a0, 0)
    };
    let outer: Vec<Syntax> = syntax::args(&a0).iter().take(2).cloned().collect();
    (null_node_none(outer), inner)
}

/// `ElimApp.getAltNumFields elimInfo altName` at `TermElabM`.
pub fn get_alt_num_fields_term(
    t: &mut lean_types::monad::TermM<'_>,
    elim_info: &ElimInfo,
    alt_name: &Name,
) -> TacticResult<usize> {
    for a in elim_info.alts_info().iter() {
        if calls::name_beq(a.name(), alt_name) {
            return Ok(small(a.num_fields()));
        }
    }
    let msg = m!("Unknown alternative name `", alt_name.clone(), "`");
    crate::core::rt::monad_env::throw_error(t, msg)
}

/// `altMVarId.withContext x` at `TermElabM`.
fn term_with_mvar_context<R>(
    t: &mut lean_types::monad::TermM<'_>,
    id: &MVarId,
    f: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let meta = t.inner_mut();
    let d = meta.get_mvar_decl(id)?;
    let ctx = meta
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    t.with_inner(|m| m.rebind(&ctx), f)
}

/// `ElimApp.saveAltVarsInfo altMVarId altStx fvarIds`: the alternative's variable names given
/// term info (only the explicit fields' unless `@`).
pub fn save_alt_vars_info(
    t: &mut lean_types::monad::TermM<'_>,
    alt_mvar_id: &MVarId,
    alt_stx: &Syntax,
    fvar_ids: &[FVarId],
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_save_info_context_term(t, |t| {
        term_with_mvar_context(t, alt_mvar_id, |t| {
            let use_names_for_explicit_only = !alt_has_explicit_modifier(alt_stx);
            let alt_vars = get_alt_vars(alt_stx);
            let mut i = 0;
            for fvar_id in fvar_ids {
                let explicit = {
                    let d = t.inner_mut().get_fvar_decl(fvar_id)?;
                    match d.view() {
                        LocalDeclView::Cdecl { bi, .. } => bi == BinderInfo::Default,
                        LocalDeclView::Ldecl { .. } => true,
                        _ => unreachable!(),
                    }
                };
                if (!use_names_for_explicit_only || explicit) && i < alt_vars.len() {
                    calls::add_local_var_info(t, alt_vars[i].clone(), Expr::fvar(fvar_id.clone()))?;
                    i += 1;
                }
            }
            Ok(())
        })
    })
}

/// `withAltsOfOptInductionAlts optInductionAlts cont`: `cont` on the alternatives (`none` without
/// a `with` clause), under incremental reuse narrowed to them.
pub fn with_alts_of_opt_induction_alts(
    t: &mut TacticM<'_>,
    opt_induction_alts: &Syntax,
    cont: lean_obj::Obj,
) -> TacticResult<lean_obj::Obj> {
    use lean_obj::Value;
    // `Term.withNarrowedTacticReuse (stx := optInductionAlts) split (fun alts? => …)`.
    let none = syntax::is_none(opt_induction_alts);
    crate::tactic::elab::tactic::builtin_tactic::with_narrowed_tactic_reuse(
        t,
        with_alts_of_opt_induction_alts_split,
        move |t, alts| {
            let arg: lean_types::Option<lean_obj::LArray<Syntax>> = if none {
                lean_types::Option::none()
            } else if syntax::is_of_kind(alts, syntax::null_kind()) {
                lean_types::Option::some(syntax::args(alts))
            } else {
                lean_types::Option::some(lean_obj::LArray::from_vec(Vec::new()))
            };
            lean_obj::closure::Closure::cast_ref(&cont)
                .call(t, vec![arg.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        },
        opt_induction_alts,
    )
}

// ---- ElimApp.evalAlts (Lean/Elab/Tactic/Induction.lean) ----

/// The parameters `ElimApp.evalAlts`' local functions share.
struct EvalAltsEnv<'e> {
    elim_info: &'e ElimInfo,
    opt_pre_tac: &'e Syntax,
    alt_stxs_q: &'e Option<Vec<Syntax>>,
    tac_stx: &'e Syntax,
    num_eqs: usize,
    generalized: &'e [FVarId],
    to_clear: &'e [FVarId],
    to_tag: &'e [(Syntax, FVarId)],
}

/// `decl_name%` of the snapshot structure instances in `evalAlts.goWithInfo`.
fn go_with_info_snapshot() -> lean_types::lean::language::basic::Snapshot {
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let n = [
        "Lean",
        "Elab",
        "Tactic",
        "ElimApp",
        "evalAlts",
        "goWithInfo",
    ]
    .iter()
    .fold(
        Name::num(
            dotted(&["_private", "Lean", "Elab", "Tactic", "Induction"]),
            Nat::small(0),
        ),
        |n, s| Name::str(n, lean_obj::LString::new(s)),
    );
    Snapshot::mk(
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true),
        crate::lean_globals::lean::language::basic::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
        TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    )
}

lean_obj::import! {
    fn ea_task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    fn ea_promise_result_opt(p: &lean_obj::Obj) -> lean_obj::Obj = "lean_io_promise_result_opt";
    fn ea_snapshot_task_get(t: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_get___redArg";
}

/// `promise.resultD default` (`IO.Promise.resultD`: the result task mapped with `getD`,
/// synchronously).
fn promise_result_d_obj(promise: lean_obj::Obj, dflt: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value;
    // The mapping runs as a task, possibly on another thread: `dflt` is the closure's capture.
    let f = lean_obj::closure::Closure::from_fn_with(vec![dflt], 1, |caps, mut args| {
        let o = lean_types::Option::<lean_obj::Obj>::from_obj(args.remove(0));
        match o.get() {
            Some(v) => v.clone(),
            None => caps[0].clone(),
        }
    });
    let t = ea_promise_result_opt(&promise);
    ea_task_map_core(f.into_obj(), t, 0, 1, 0)
}

/// `ElimApp.evalAlts elimInfo alts optPreTac altStxs? mkInfo tacStx numEqs generalized toClear
/// toTag`: each alternative's goal introduced, unified and solved by its syntax (or the
/// pre-tactic), the unhandled ones admitted when there is a `with` clause.
#[allow(clippy::too_many_arguments)]
pub fn eval_alts(
    t: &mut TacticM<'_>,
    elim_info: &ElimInfo,
    alts: Vec<Alt>,
    opt_pre_tac: &Syntax,
    alt_stxs_q: Option<Vec<Syntax>>,
    mk_info: lean_obj::Obj,
    tac_stx: &Syntax,
    num_eqs: usize,
    generalized: &[FVarId],
    to_clear: &[FVarId],
    to_tag: &[(Syntax, FVarId)],
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{Info, InfoStateApi, InfoTree, InfoTreeApi};
    let env = EvalAltsEnv {
        elim_info,
        opt_pre_tac,
        alt_stxs_q: &alt_stxs_q,
        tac_stx,
        num_eqs,
        generalized,
        to_clear,
        to_tag,
    };
    let has_alts = alt_stxs_q.is_some();
    let to_admit = if has_alts {
        // The info trees made so far nested inside this node too (it may share the tactic's span).
        let trees_saved = meta(t)
            .inner_mut()
            .with_state(|s| s.info_state().trees().clone());
        meta(t).inner_mut().state().update(|s| {
            let i = s.info_state().clone().with_trees(::lean_obj::retype(
                crate::data::data::persistent_array::empty(),
            ));
            s.with_info_state(i)
        });
        crate::tactic::elab::tactic::basic::with_info_tree_context(
            t,
            |t| {
                meta(t).inner_mut().state().update(|s| {
                    let i = s.info_state().clone().with_trees(trees_saved);
                    s.with_info_state(i)
                });
                eval_alts_go_with_info(t, &env, alts)
            },
            |t, trees| {
                let info = lean_obj::closure::Closure::from_obj(mk_info)
                    .call(t, vec![])
                    .map_err(lean_types::lean::exception::Exception::from_obj)?;
                Ok(InfoTree::node(Info::from_obj(info), trees))
            },
        )?
    } else {
        eval_alts_go_with_info(t, &env, alts)?
    };
    for g in &to_admit {
        crate::tactic::elab::tactic::basic::admit_goal(meta(t), g, true)?;
    }
    Ok(())
}

/// `evalAlts.goWithInfo`: with alternatives and a tactic snapshot, one snapshot promise per
/// alternative (resolved by `applyAltStx`) and the finished one resolved at the end.
fn eval_alts_go_with_info(
    t: &mut TacticM<'_>,
    env: &EvalAltsEnv<'_>,
    alts: Vec<Alt>,
) -> TacticResult<Vec<MVarId>> {
    use lean_obj::Value;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::elab::term::term_elab_m::{
        ContextApi, TacticFinishedSnapshot, TacticFinishedSnapshotApi, TacticParsedSnapshot,
        TacticParsedSnapshotApi, TacticParsedSnapshotInner, TacticParsedSnapshotInnerApi,
    };
    use lean_types::lean::language::basic::{
        ReportingRange, ReportingRangeApi, SnapshotBundle, SnapshotBundleApi, SnapshotTask,
        SnapshotTaskApi, SyntaxGuarded, SyntaxGuardedApi, TransformedSnap, TransformedSnapApi,
    };
    if let Some(alt_stxs) = env.alt_stxs_q {
        let tac_snap = t.inner().ctx().tac_snap_q().get().cloned();
        if let Some(tac_snap) = tac_snap {
            let finished =
                lean_types::externs::init::system::promise::new::<TacticFinishedSnapshot>();
            let alt_promises: Vec<
                lean_types::init::system::promise::Promise<TacticParsedSnapshot>,
            > = alt_stxs
                .iter()
                .map(|_| lean_types::externs::init::system::promise::new())
                .collect();
            let cancel_tk_q = meta(t).inner().ctx().to_cold().cancel_tk_q().clone();
            let null_alts = null_node_none(alt_stxs.clone());
            // `Inhabited` is a one-field structure: the instance object is its `default`.
            let finished_dflt =
                crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_FINISHED_SNAPSHOT
                    .get()
                    .clone();
            let parsed_dflt = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
                .get()
                .clone();
            let finished_task = SnapshotTask::<TacticFinishedSnapshot>::mk(
                lean_types::Option::some(null_alts.clone()),
                ReportingRange::skip(),
                cancel_tk_q.clone(),
                lean_types::Task::from_obj(promise_result_d_obj(
                    finished.clone().into_obj(),
                    finished_dflt.into_obj(),
                )),
            );
            let raw = TacticParsedSnapshotInner::<TacticParsedSnapshot>::mk(
                go_with_info_snapshot(),
                null_alts,
                lean_types::Option::none(),
                finished_task,
            );
            let next: Vec<SnapshotTask<TacticParsedSnapshot>> = alt_stxs
                .iter()
                .zip(alt_promises.iter())
                .map(|(stx, prom)| {
                    let stx_q = lean_types::Option::some(stx.clone());
                    SnapshotTask::mk(
                        stx_q.clone(),
                        crate::elab::language::basic::default_reporting_range(&stx_q),
                        cancel_tk_q.clone(),
                        lean_types::Task::from_obj(promise_result_d_obj(
                            prom.clone().into_obj(),
                            parsed_dflt.clone().into_obj(),
                        )),
                    )
                })
                .collect();
            let transform = lean_types::lean::language::basic::SnapshotTreeTransform::from_obj(
                crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_TRANSFORM_DEFAULT
                    .get()
                    .clone()
                    .into_obj(),
            );
            let _ = lean_types::externs::init::system::promise::resolve(
                TacticParsedSnapshot::mk(
                    TransformedSnap::mk(raw, transform),
                    LArray::from_vec(next),
                ),
                tac_snap.new(),
            );
            let tac_snaps: Vec<SnapshotBundle<TacticParsedSnapshot>> = alt_promises
                .into_iter()
                .enumerate()
                .map(|(i, prom)| {
                    let old_q = tac_snap.old_q().get().and_then(|old| {
                        // waiting is fine: the old version of the snapshot resolved above
                        let v = TacticParsedSnapshot::from_obj(ea_snapshot_task_get(
                            old.val().clone().into_obj(),
                        ));
                        let old_parsed_stx = v.transformed().raw().stx().clone();
                        let next_i = v.next().iter().nth(i)?.clone();
                        Some(SyntaxGuarded::mk(old_parsed_stx, next_i))
                    });
                    SnapshotBundle::mk(lean_types::Option::from_option(old_q), prom)
                })
                .collect();
            let to_admit = eval_alts_go_with_incremental(t, env, alts, tac_snaps)?;
            let state = {
                use crate::tactic::runtime::TacticOps;
                t.save_state()?
            };
            let more_snaps =
                crate::env::core_m_ops::get_and_empty_snapshot_tasks(meta(t).inner_mut())?;
            let _ = lean_types::externs::init::system::promise::resolve(
                TacticFinishedSnapshot::mk(
                    go_with_info_snapshot(),
                    lean_types::Option::some(state),
                    lean_types::Option::none(),
                    more_snaps,
                ),
                &finished,
            );
            return Ok(to_admit);
        }
    }
    eval_alts_go_with_incremental(t, env, alts, Vec::new())
}

/// `pushInfoLeaf (.ofFVarAliasInfo ...)` for each variable `unifyEqs?` substituted by another one.
fn push_subst_aliases(
    t: &mut TacticM<'_>,
    alt_mvar_id: &MVarId,
    subst: &lean_types::lean::meta::tactic::f_var_subst::FVarSubst,
) -> TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    t.with_mvar_context_tactic(alt_mvar_id, |t| {
        for x in crate::tactic::meta::tactic::fvar_subst::domain(subst).iter() {
            if let ExprView::Fvar { fvar_id: y } =
                crate::tactic::meta::tactic::fvar_subst::get(subst, x).view()
            {
                let decl =
                    crate::data::vocab::local_context::find_q(meta(t).lctx().clone(), x.clone());
                if let Some(decl) = decl.get() {
                    calls::push_fvar_alias_info(
                        meta(t),
                        y,
                        x,
                        crate::data::vocab::local_context::user_name(decl),
                    );
                }
            }
        }
        Ok(())
    })
}

/// The common tail of an alternative's goal (`applyAltStx` and the remaining alternatives): the
/// generalized variables reintroduced (when the alternative proves the motive), `toClear` cleared
/// and `toTag` given term info.
fn eval_alts_finish_alt(
    t: &mut TacticM<'_>,
    env: &EvalAltsEnv<'_>,
    info: &lean_types::lean::meta::tactic::elim_info::ElimAltInfo,
    alt_mvar_id2: MVarId,
    subst: &lean_types::lean::meta::tactic::f_var_subst::FVarSubst,
) -> TacticResult<MVarId> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::meta::tactic::elim_info::ElimAltInfoApi;
    let mut alt_mvar_id = if info.proves_motive() {
        let (generalized2, g) = crate::tactic::meta::tactic::intro::intro_np(
            meta(t),
            &alt_mvar_id2,
            env.generalized.len(),
        )?;
        t.with_mvar_context_tactic(&g, |t| {
            for (x, y) in env.generalized.iter().zip(generalized2.iter()) {
                let user_name =
                    crate::data::vocab::local_context::user_name(&meta(t).get_fvar_decl(y)?);
                calls::push_fvar_alias_info(meta(t), y, x, user_name);
            }
            Ok(())
        })?;
        g
    } else {
        alt_mvar_id2
    };
    for fvar_id in env.to_clear {
        alt_mvar_id =
            crate::tactic::meta::tactic::clear::try_clear(meta(t), &alt_mvar_id, fvar_id)?;
    }
    t.with_mvar_context_tactic(&alt_mvar_id, |t| {
        for (stx, fvar) in env.to_tag {
            let e = crate::tactic::meta::tactic::fvar_subst::get(subst, fvar);
            calls::add_local_var_info(t.inner_mut(), stx.clone(), e)?;
        }
        Ok(())
    })?;
    Ok(alt_mvar_id)
}

/// `evalAlts.goWithIncremental tacSnaps`: the alternatives' syntax in order (named ones, then the
/// wildcard), then the remaining goals (unreachable ones dropped, the others flagged when there is
/// a `with` clause); the goals to admit.
fn eval_alts_go_with_incremental(
    t: &mut TacticM<'_>,
    env: &EvalAltsEnv<'_>,
    alts: Vec<Alt>,
    tac_snaps: Vec<
        lean_types::lean::language::basic::SnapshotBundle<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
) -> TacticResult<Vec<MVarId>> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::tactic::induction::AltApi;
    t.with_ref_tactic(env.tac_stx, |t| {
        let has_alts = env.alt_stxs_q.is_some();
        let alt_stxs: Vec<Syntax> = env.alt_stxs_q.clone().unwrap_or_default();
        check_alt_names(t, &alts, &alt_stxs)?;
        let has_errors = meta(t)
            .inner_mut()
            .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
        let tac_snaps = if has_errors { Vec::new() } else { tac_snaps };
        crate::tactic::elab::tactic::basic::without_tactic_incrementality(t, has_errors, |t| {
            let mut alts = alts;
            let mut to_admit: Vec<MVarId> = Vec::new();
            for (alt_stx_idx, alt_stx) in alt_stxs.iter().enumerate() {
                let Some(alt_name) = get_alt_name_q(alt_stx) else {
                    continue;
                };
                if let Some(i) = alts
                    .iter()
                    .position(|a| calls::name_beq(a.name(), &alt_name))
                {
                    let alt = alts[i].clone();
                    eval_alts_apply_alt_stx(
                        t,
                        env,
                        &tac_snaps,
                        &alt_stxs,
                        alt_stx_idx,
                        alt_stx,
                        &alt,
                    )?;
                    alts.remove(i);
                } else if is_alt_wildcard(alt_stx) {
                    if alts.is_empty() {
                        crate::tactic::elab::tactic::basic::throw_or_log_error_at(
                            t,
                            alt_stx,
                            m!("Wildcard alternative is not needed"),
                        )?;
                    } else {
                        for alt in alts.clone() {
                            eval_alts_apply_alt_stx(
                                t,
                                env,
                                &tac_snaps,
                                &alt_stxs,
                                alt_stx_idx,
                                alt_stx,
                                &alt,
                            )?;
                        }
                        alts.clear();
                    }
                }
            }
            for alt in alts {
                let alt_name = alt.name().clone();
                let info = alt.info().clone();
                let num_fields = get_alt_num_fields_term(t.inner_mut(), env.elim_info, &alt_name)?;
                let (_, alt_mvar_id) = crate::tactic::meta::tactic::intro::intro_n(
                    meta(t),
                    alt.mvar_id(),
                    num_fields,
                    List::nil(),
                    false,
                )?;
                let Some((alt_mvar_id2, subst)) =
                    crate::tactic::meta::tactic::cases::unify_eqs_q_with(
                        meta(t),
                        env.num_eqs,
                        &alt_mvar_id,
                        crate::tactic::meta::tactic::fvar_subst::empty(),
                        None,
                        true,
                    )?
                else {
                    continue;
                };
                push_subst_aliases(t, &alt_mvar_id, &subst)?;
                let alt_mvar_id = eval_alts_finish_alt(t, env, &info, alt_mvar_id2, &subst)?;
                let Some(alt_mvar_ids) = eval_alts_apply_pre_tac(t, env, &alt_mvar_id)? else {
                    continue;
                };
                crate::tactic::elab::tactic::basic::append_goals(
                    t,
                    List::from_vec(alt_mvar_ids.clone()),
                );
                if has_alts && !alt_mvar_ids.is_empty() {
                    crate::tactic::elab::tactic::basic::throw_or_log_error_at(
                        t,
                        env.tac_stx,
                        m!("Alternative `", alt_name.clone(), "` has not been provided"),
                    )?;
                    let mut v = alt_mvar_ids;
                    v.extend(to_admit);
                    to_admit = v;
                }
            }
            Ok(to_admit)
        })
    })
}

/// `evalAlts.applyAltStx tacSnaps altStxs altStxIdx altStx alt`: the alternative's syntax applied
/// to its goal (fields introduced and named, equations unified, the pre-tactic, then `evalAlt` on
/// each resulting goal under the alternative's snapshot).
#[allow(clippy::too_many_arguments)]
fn eval_alts_apply_alt_stx(
    t: &mut TacticM<'_>,
    env: &EvalAltsEnv<'_>,
    tac_snaps: &[lean_types::lean::language::basic::SnapshotBundle<
        lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
    >],
    alt_stxs: &[Syntax],
    alt_stx_idx: usize,
    alt_stx: &Syntax,
    alt: &Alt,
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    use lean_types::lean::elab::tactic::induction::AltApi;
    use lean_types::lean::meta::tactic::elim_info::ElimAltInfoApi;
    use lean_types::monad::{TacticFamily, TermFamily};
    t.with_ref_tactic(alt_stx, |t| {
        let alt_name = alt.name().clone();
        let info = alt.info().clone();
        let num_fields = get_alt_num_fields_term(t.inner_mut(), env.elim_info, &alt_name)?;
        let alt_vars = get_alt_vars(alt_stx);
        let explicit_modifier = alt_has_explicit_modifier(alt_stx);
        let num_fields_to_name = if explicit_modifier {
            num_fields
        } else {
            get_num_explicit_fields(meta(t), alt.mvar_id(), num_fields)?
        };
        if alt_vars.len() > num_fields_to_name {
            let msg = m!(
                "Too many variable names provided at alternative `",
                alt_name.clone(),
                "`: ",
                alt_vars.len(),
                " provided, but ",
                num_fields_to_name,
                " expected"
            );
            crate::tactic::elab::tactic::basic::throw_or_log_error(t, msg)?;
        }
        let names = List::from_vec(
            alt_vars
                .iter()
                .map(crate::tactic::elab::tactic::basic::get_name_of_ident_prime)
                .collect(),
        );
        let (fvar_ids, alt_mvar_id) = crate::tactic::meta::tactic::intro::intro_n(
            meta(t),
            alt.mvar_id(),
            num_fields,
            names,
            !explicit_modifier,
        )?;
        // `addInfo`, run later inside the alternative's tactic info (`evalAlt`).
        let add_info = {
            let (decl_name_q, alt_stx, g, fvars) = (
                info.decl_name_q().get().cloned(),
                alt_stx.clone(),
                alt_mvar_id.clone(),
                fvar_ids.clone(),
            );
            Closure::from_monadic_fn_local::<TermFamily>(0, move |t, _| {
                (|| -> TacticResult<()> {
                    let enabled = t
                        .inner_mut()
                        .inner_mut()
                        .with_state(|s| s.info_state().enabled());
                    if enabled {
                        if let Some(decl_name) = &decl_name_q {
                            crate::elab::info_tree::main::add_const_info(
                                t.inner_mut().inner_mut(),
                                &get_alt_name_stx(&alt_stx),
                                decl_name,
                                None,
                            )?;
                        }
                        save_alt_vars_info(t, &g, &alt_stx, &fvars)?;
                    }
                    Ok(())
                })()
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
            })
            .into_obj()
        };
        let unused_alt = |t: &mut TacticM<'_>| -> TacticResult<()> {
            Closure::from_obj(add_info.clone())
                .call(t.inner_mut(), vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            if !is_alt_wildcard(alt_stx) {
                let msg = m!("Alternative `", alt_name.clone(), "` is not needed");
                crate::tactic::elab::tactic::basic::throw_or_log_error(t, msg)?;
            }
            Ok(())
        };
        let Some((alt_mvar_id2, subst)) = crate::tactic::meta::tactic::cases::unify_eqs_q_with(
            meta(t),
            env.num_eqs,
            &alt_mvar_id,
            crate::tactic::meta::tactic::fvar_subst::empty(),
            None,
            true,
        )?
        else {
            return unused_alt(t);
        };
        push_subst_aliases(t, &alt_mvar_id, &subst)?;
        let alt_mvar_id = eval_alts_finish_alt(t, env, &info, alt_mvar_id2, &subst)?;
        let Some(alt_mvar_ids) = eval_alts_apply_pre_tac(t, env, &alt_mvar_id)? else {
            return Ok(());
        };
        if alt_mvar_ids.is_empty() {
            return unused_alt(t);
        }
        // The alternative's snapshot bundle (`none` without incrementality).
        let snap = lean_types::Option::from_option(tac_snaps.get(alt_stx_idx).cloned());
        let null_alts = null_node_none(alt_stxs.to_vec());
        crate::tactic::elab::tactic::basic::with_term_ctx(
            t,
            |ctx| {
                use lean_types::lean::elab::term::term_elab_m::ContextApi;
                ctx.with_tac_snap_q(snap)
            },
            |t| {
                // All previous alternatives, then everything up to the right-hand side, unchanged
                // for reuse; reuse disabled when the right-hand side runs several times.
                let (gs, add_info) = (alt_mvar_ids.clone(), add_info.clone());
                let act3 = move |alt_stx2: Syntax| {
                    let (gs, add_info) = (gs.clone(), add_info.clone());
                    Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, _| {
                        let (gs, add_info, alt_stx2) =
                            (gs.clone(), add_info.clone(), alt_stx2.clone());
                        (|| -> TacticResult<()> {
                            let cond = gs.len() != 1 || is_alt_wildcard(&alt_stx2);
                            crate::tactic::elab::tactic::basic::without_tactic_incrementality(
                                t,
                                cond,
                                |t| {
                                    for g in &gs {
                                        eval_alt(t, g, &alt_stx2, add_info.clone())?;
                                    }
                                    Ok(())
                                },
                            )
                        })()
                        .map(|()| lean_obj::Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    })
                };
                let act2 = move |alt_stx2: Syntax| {
                    let act3 = act3.clone();
                    Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, mut args| {
                        let rhs_q = Syntax::from_obj(args.pop().expect("one argument"));
                        crate::tactic::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse(
                            t,
                            1,
                            act3(alt_stx2.clone()).into_obj(),
                            &rhs_q,
                        )
                        .map(|()| lean_obj::Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    })
                };
                let act1 = Closure::from_monadic_fn_local::<TacticFamily>(1, move |t, mut args| {
                    let alt_stx2 = Syntax::from_obj(args.pop().expect("one argument"));
                    crate::tactic::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse(
                        t,
                        1,
                        act2(alt_stx2.clone()).into_obj(),
                        &alt_stx2,
                    )
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
                });
                crate::tactic::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse(
                    t,
                    alt_stx_idx,
                    act1.into_obj(),
                    &null_alts,
                )
            },
        )
    })
}

/// `evalAlts.applyPreTac mvarId`: `induction .. with $preTac | ..`'s pre-tactic on an alternative
/// goal (`none` when it failed under recovery: the error logged, the goal admitted).
fn eval_alts_apply_pre_tac(
    t: &mut TacticM<'_>,
    env: &EvalAltsEnv<'_>,
    mvar_id: &MVarId,
) -> TacticResult<Option<Vec<MVarId>>> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::core_m::StateApi as _;
    if syntax::is_none(env.opt_pre_tac) {
        return Ok(Some(vec![mvar_id.clone()]));
    }
    let tac = syntax::arg(env.opt_pre_tac, 0);
    crate::tactic::elab::tactic::basic::without_tactic_incrementality(t, true, |t| {
        let go = |t: &mut TacticM<'_>| -> TacticResult<Option<Vec<MVarId>>> {
            let gs = crate::tactic::elab::tactic::basic::eval_tactic_at(
                t,
                tac.clone(),
                mvar_id.clone(),
            )?;
            Ok(Some(gs.iter().cloned().collect()))
        };
        if t.recover() {
            let saved = t.save_state()?;
            t.try_catch_restore(go, |t, ex| {
                crate::tactic::elab::tactic::basic::log_exception_tactic(t, ex)?;
                let msg_log = meta(t).inner_mut().with_state(|s| s.messages().clone());
                t.restore(&saved, false)?;
                meta(t)
                    .inner_mut()
                    .state()
                    .update(|s| s.with_messages(msg_log));
                crate::tactic::elab::tactic::basic::admit_goal(meta(t), mvar_id, true)?;
                Ok(None)
            })
        } else {
            go(t)
        }
    })
}

/// Entries for `ElimApp.evalAlts` and its local functions (`ports.txt`).
pub mod eval_alts_exports {
    use super::*;

    fn tags(
        to_tag: &LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
    ) -> Vec<(Syntax, FVarId)> {
        to_tag
            .iter()
            .map(|p| {
                (
                    Syntax::from_obj(p.fst().clone().into_obj()),
                    p.snd().clone(),
                )
            })
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.evalAlts",
        boxed
    )]
    pub fn eval_alts(
        t: &mut TacticM<'_>,
        elim_info: ElimInfo,
        alts: LArray<Alt>,
        opt_pre_tac: Syntax,
        alt_stxs_q: lean_types::Option<LArray<Syntax>>,
        mk_info: lean_obj::Obj,
        tac_stx: Syntax,
        num_eqs: Nat,
        generalized: LArray<FVarId>,
        to_clear: LArray<FVarId>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let alt_stxs_q = alt_stxs_q.get().map(|a| a.iter().cloned().collect());
        let generalized: Vec<FVarId> = generalized.iter().cloned().collect();
        let to_clear: Vec<FVarId> = to_clear.iter().cloned().collect();
        super::eval_alts(
            t,
            &elim_info,
            alts.iter().cloned().collect(),
            &opt_pre_tac,
            alt_stxs_q,
            mk_info,
            &tac_stx,
            small(&num_eqs),
            &generalized,
            &to_clear,
            &tags(&to_tag),
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.evalAlts.goWithInfo",
        boxed
    )]
    pub fn go_with_info(
        t: &mut TacticM<'_>,
        elim_info: ElimInfo,
        alts: LArray<Alt>,
        opt_pre_tac: Syntax,
        alt_stxs_q: lean_types::Option<LArray<Syntax>>,
        tac_stx: Syntax,
        num_eqs: Nat,
        generalized: LArray<FVarId>,
        to_clear: LArray<FVarId>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
    ) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        let alt_stxs_q: Option<Vec<Syntax>> = alt_stxs_q.get().map(|a| a.iter().cloned().collect());
        let generalized: Vec<FVarId> = generalized.iter().cloned().collect();
        let to_clear: Vec<FVarId> = to_clear.iter().cloned().collect();
        let to_tag = tags(&to_tag);
        let env = EvalAltsEnv {
            elim_info: &elim_info,
            opt_pre_tac: &opt_pre_tac,
            alt_stxs_q: &alt_stxs_q,
            tac_stx: &tac_stx,
            num_eqs: small(&num_eqs),
            generalized: &generalized,
            to_clear: &to_clear,
            to_tag: &to_tag,
        };
        eval_alts_go_with_info(t, &env, alts.iter().cloned().collect()).map(List::from_vec)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.evalAlts.goWithIncremental",
        boxed
    )]
    pub fn go_with_incremental(
        t: &mut TacticM<'_>,
        elim_info: ElimInfo,
        alts: LArray<Alt>,
        opt_pre_tac: Syntax,
        alt_stxs_q: lean_types::Option<LArray<Syntax>>,
        tac_stx: Syntax,
        num_eqs: Nat,
        generalized: LArray<FVarId>,
        to_clear: LArray<FVarId>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
        tac_snaps: LArray<
            lean_types::lean::language::basic::SnapshotBundle<
                lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
            >,
        >,
    ) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        let alt_stxs_q: Option<Vec<Syntax>> = alt_stxs_q.get().map(|a| a.iter().cloned().collect());
        let generalized: Vec<FVarId> = generalized.iter().cloned().collect();
        let to_clear: Vec<FVarId> = to_clear.iter().cloned().collect();
        let to_tag = tags(&to_tag);
        let env = EvalAltsEnv {
            elim_info: &elim_info,
            opt_pre_tac: &opt_pre_tac,
            alt_stxs_q: &alt_stxs_q,
            tac_stx: &tac_stx,
            num_eqs: small(&num_eqs),
            generalized: &generalized,
            to_clear: &to_clear,
            to_tag: &to_tag,
        };
        eval_alts_go_with_incremental(
            t,
            &env,
            alts.iter().cloned().collect(),
            tac_snaps.iter().cloned().collect(),
        )
        .map(List::from_vec)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.evalAlts.applyAltStx",
        boxed
    )]
    pub fn apply_alt_stx(
        t: &mut TacticM<'_>,
        elim_info: &ElimInfo,
        opt_pre_tac: &Syntax,
        num_eqs: Nat,
        generalized: LArray<FVarId>,
        to_clear: &LArray<FVarId>,
        to_tag: LArray<lean_types::Prod<lean_types::init::prelude::TSyntax, FVarId>>,
        tac_snaps: &LArray<
            lean_types::lean::language::basic::SnapshotBundle<
                lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
            >,
        >,
        alt_stxs: LArray<Syntax>,
        alt_stx_idx: Nat,
        alt_stx: Syntax,
        alt: Alt,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let generalized: Vec<FVarId> = generalized.iter().cloned().collect();
        let to_clear: Vec<FVarId> = to_clear.iter().cloned().collect();
        let to_tag = tags(&to_tag);
        // `applyAltStx` reads neither `altStxs?` nor `tacStx`.
        let (no_alts, no_stx) = (None, Syntax::missing());
        let env = EvalAltsEnv {
            elim_info,
            opt_pre_tac,
            alt_stxs_q: &no_alts,
            tac_stx: &no_stx,
            num_eqs: small(&num_eqs),
            generalized: &generalized,
            to_clear: &to_clear,
            to_tag: &to_tag,
        };
        let tac_snaps: Vec<_> = tac_snaps.iter().cloned().collect();
        let alt_stxs: Vec<Syntax> = alt_stxs.iter().cloned().collect();
        eval_alts_apply_alt_stx(
            t,
            &env,
            &tac_snaps,
            &alt_stxs,
            small(&alt_stx_idx),
            &alt_stx,
            &alt,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.evalAlts.applyPreTac",
        boxed
    )]
    pub fn apply_pre_tac(
        t: &mut TacticM<'_>,
        opt_pre_tac: &Syntax,
        mvar_id: MVarId,
    ) -> TacticResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        let (no_alts, no_stx) = (None, Syntax::missing());
        let env = EvalAltsEnv {
            elim_info: &crate::lean_globals::lean::meta::tactic::elim_info::INST_INHABITED_ELIM_INFO_DEFAULT
                .get()
                .clone(),
            opt_pre_tac,
            alt_stxs_q: &no_alts,
            tac_stx: &no_stx,
            num_eqs: 0,
            generalized: &[],
            to_clear: &[],
            to_tag: &[],
        };
        Ok(lean_types::Option::from_option(
            eval_alts_apply_pre_tac(t, &env, &mvar_id)?.map(List::from_vec),
        ))
    }
}

/// Entries for the alternative-syntax helpers and the other pure helpers (`ports.txt`).
pub mod helper_exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltLhses",
        boxed
    )]
    pub fn get_alt_lhses(alt: &Syntax) -> Syntax {
        super::get_alt_lhses(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getFirstAltLhs",
        boxed
    )]
    pub fn get_first_alt_lhs(alt: &Syntax) -> Syntax {
        super::get_first_alt_lhs(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltName?",
        boxed
    )]
    pub fn get_alt_name_q(alt: &Syntax) -> lean_types::Option<Name> {
        lean_types::Option::from_option(super::get_alt_name_q(alt))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.isAltWildcard",
        boxed
    )]
    pub fn is_alt_wildcard(alt: &Syntax) -> bool {
        super::is_alt_wildcard(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltNameStx",
        boxed
    )]
    pub fn get_alt_name_stx(alt: &Syntax) -> Syntax {
        super::get_alt_name_stx(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.altHasExplicitModifier",
        boxed
    )]
    pub fn alt_has_explicit_modifier(alt: &Syntax) -> bool {
        super::alt_has_explicit_modifier(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltVars",
        boxed
    )]
    pub fn get_alt_vars(alt: &Syntax) -> LArray<Syntax> {
        LArray::from_vec(super::get_alt_vars(alt))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.hasAltRHS",
        boxed
    )]
    pub fn has_alt_rhs(alt: &Syntax) -> bool {
        super::has_alt_rhs(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltRHS",
        boxed
    )]
    pub fn get_alt_rhs(alt: &Syntax) -> Syntax {
        super::get_alt_rhs(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltDArrow",
        boxed
    )]
    pub fn get_alt_d_arrow(alt: &Syntax) -> Syntax {
        super::get_alt_d_arrow(alt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.isHoleRHS",
        boxed
    )]
    pub fn is_hole_rhs(rhs: Syntax) -> bool {
        super::is_hole_rhs(&rhs)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getAltsOfInductionAlts",
        boxed
    )]
    pub fn get_alts_of_induction_alts(induction_alts: &Syntax) -> LArray<Syntax> {
        LArray::from_vec(super::get_alts_of_induction_alts(induction_alts))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getOptPreTacOfOptInductionAlts",
        boxed
    )]
    pub fn get_opt_pre_tac_of_opt_induction_alts(opt: &Syntax) -> Syntax {
        super::get_opt_pre_tac_of_opt_induction_alts(opt)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.shouldExpandAlt",
        boxed
    )]
    pub fn should_expand_alt(alt: &Syntax) -> bool {
        super::should_expand_alt(alt)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.expandAlt?")]
    pub fn expand_alt_q(alt: Syntax) -> lean_types::Option<LArray<Syntax>> {
        lean_types::Option::from_option(super::expand_alt_q(&alt).map(LArray::from_vec))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.expandInductionAlts?"
    )]
    pub fn expand_induction_alts_q(induction_alts: Syntax) -> lean_types::Option<Syntax> {
        lean_types::Option::from_option(super::expand_induction_alts_q(&induction_alts))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.inductionAltsPos"
    )]
    pub fn induction_alts_pos(stx: Syntax) -> Nat {
        Nat::from_u64(super::induction_alts_pos(&stx) as u64)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.checkAltsOfOptInductionAlts",
        boxed
    )]
    pub fn check_alts_of_opt_induction_alts(t: &mut TacticM<'_>, opt: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::check_alts_of_opt_induction_alts(t, opt)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.shouldGeneralizeTarget", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn should_generalize_target(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::should_generalize_target(m, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.mkInitialTacticInfoForInduction",
        boxed
    )]
    pub fn mk_initial_tactic_info_for_induction(
        t: &mut TacticM<'_>,
        stx: Syntax,
    ) -> TacticResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        Ok(super::mk_initial_tactic_info_for_induction(t, &stx))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.checkForInductionWithNoAlts",
        boxed
    )]
    pub fn check_for_induction_with_no_alts(
        t: &mut TacticM<'_>,
        tactic_kind: lean_obj::LString,
        opt: &Syntax,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::check_for_induction_with_no_alts(t, tactic_kind.as_str(), opt)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getElimNameInfo.throwMissingEliminator", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_missing_eliminator(t: &mut TacticM<'_>, induction: bool) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::throw_missing_eliminator(t, induction)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getElimNameInfo.throwUnsupportedInductionType", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn throw_unsupported_induction_type(
        t: &mut TacticM<'_>,
        name: Name,
        kind: lean_obj::LString,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::throw_unsupported_induction_type(t, &name, kind.as_str())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.generalizeVars",
        boxed
    )]
    pub fn generalize_vars(
        t: &mut TacticM<'_>,
        mvar_id: MVarId,
        stx: Syntax,
        targets: LArray<Expr>,
        elim_expr: Expr,
    ) -> TacticResult<lean_types::Prod<LArray<FVarId>, MVarId>> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        let (fvars, g) = super::generalize_vars(t, &mvar_id, &stx, &targets, &elim_expr)?;
        Ok(lean_types::Prod::new(LArray::from_vec(fvars), g))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.getAltNumFields",
        boxed
    )]
    pub fn get_alt_num_fields(
        t: &mut lean_types::monad::TermM<'_>,
        elim_info: &ElimInfo,
        alt_name: Name,
    ) -> TacticResult<Nat> {
        crate::tactic::init_ports();
        super::get_alt_num_fields_term(t, elim_info, &alt_name).map(|n| Nat::from_u64(n as u64))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.saveAltVarsInfo",
        boxed
    )]
    pub fn save_alt_vars_info(
        t: &mut lean_types::monad::TermM<'_>,
        alt_mvar_id: MVarId,
        alt_stx: &Syntax,
        fvar_ids: LArray<FVarId>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let fvars: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        super::save_alt_vars_info(t, &alt_mvar_id, alt_stx, &fvars)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.withAltsOfOptInductionAlts", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_alts_of_opt_induction_alts(
        t: &mut TacticM<'_>,
        opt: Syntax,
        cont: lean_obj::Obj,
    ) -> TacticResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        super::with_alts_of_opt_induction_alts(t, &opt, cont)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.withAltsOfOptInductionAlts._redArg._lam_0",
        boxed
    )]
    pub fn with_alts_of_opt_induction_alts_split(opt: &lean_obj::Obj) -> lean_obj::Obj {
        let (a, b) = super::with_alts_of_opt_induction_alts_split(&Syntax::from_obj(opt.clone()));
        lean_types::Prod::new(a, b).into_obj()
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.getNumExplicitFields",
        boxed
    )]
    pub fn get_num_explicit_fields(
        m: &mut MetaM<'_>,
        alt_mvar_id: MVarId,
        num_fields: Nat,
    ) -> MetaResult<Nat> {
        crate::tactic::init_ports();
        let n = num_fields.to_small().unwrap_or(usize::MAX);
        super::get_num_explicit_fields(m, &alt_mvar_id, n).map(|k| Nat::from_u64(k as u64))
    }
}

/// Entries for the generated exports of the entry points (`ports.txt`).
pub mod entry_exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalAlt",
        boxed
    )]
    pub fn eval_alt(
        t: &mut TacticM<'_>,
        mvar_id: MVarId,
        alt: Syntax,
        add_info: lean_obj::Obj,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_alt(t, &mvar_id, &alt, add_info)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.ElimApp.checkAltNames",
        boxed
    )]
    pub fn check_alt_names(
        t: &mut TacticM<'_>,
        alts: &LArray<Alt>,
        alts_syntax: &LArray<Syntax>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let a: Vec<Alt> = alts.iter().cloned().collect();
        let s: Vec<Syntax> = alts_syntax.iter().cloned().collect();
        super::check_alt_names(t, &a, &s)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.getUserGeneralizingFVarIds",
        boxed
    )]
    pub fn get_user_generalizing_fvar_ids(
        t: &mut TacticM<'_>,
        stx: Syntax,
    ) -> TacticResult<LArray<FVarId>> {
        crate::tactic::init_ports();
        super::get_user_generalizing_fvar_ids(t, &stx).map(LArray::from_vec)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.elabFunTargetCall",
        boxed
    )]
    pub fn elab_fun_target_call(
        t: &mut TacticM<'_>,
        cases: bool,
        stx: Syntax,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::elab_fun_target_call(t, cases, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.elabFunTarget",
        boxed
    )]
    pub fn elab_fun_target(
        t: &mut TacticM<'_>,
        cases: bool,
        stx: Syntax,
    ) -> TacticResult<lean_types::Prod<ElimInfo, LArray<Expr>>> {
        crate::tactic::init_ports();
        super::elab_fun_target(t, cases, &stx)
            .map(|(e, ts)| lean_types::Prod::new(e, LArray::from_vec(ts)))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.induction",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInduction",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1005"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInduction",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInduction",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1005",
        ordinal = "1"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalInduction",
        boxed
    )]
    pub fn eval_induction(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_induction(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.cases",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCases",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1133"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCases",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCases",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1133",
        ordinal = "1"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalCases",
        boxed
    )]
    pub fn eval_cases(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_cases(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.funInduction",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunInduction",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1091"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunInduction",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunInduction",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1091",
        ordinal = "1"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunInduction",
        boxed
    )]
    pub fn eval_fun_induction(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_fun_induction(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.funCases",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunCases",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1146"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunCases",
        decl = "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunCases",
        lean_src = "Lean/Elab/Tactic/Induction.lean:1146",
        ordinal = "1"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalFunCases",
        boxed
    )]
    pub fn eval_fun_cases(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_fun_cases(t, &stx)
    }
}
