//! `Lean.Meta.Tactic.AC.Main` (`Lean/Meta/Tactic/AC/Main.lean`): `ac_rfl` and `ac_nf`, which
//! normalize associative (and commutative, idempotent) operator trees with a reflection proof
//! (`Lean.Data.AC.Context.eq_of_norm`).

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, lift_meta_tactic1, with_main_context};
use crate::tactic::elab::tactic::elab_term::{get_fvar_ids, throw_unsupported_syntax};
use crate::tactic::elab::tactic::location::expand_location;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::data::ac::{Expr as AcExpr, ExprApi as AcExprApi, ExprView as AcExprView};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::{LocationApi, LocationView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::meta::tactic::ac::main::{PreContext, PreContextApi};
use lean_types::lean::meta::tactic::simp::types::{
    ContextApi as SimpContextApi, Result as SimpResult, ResultApi, Step, StepApi,
};
use lean_types::monad::{MetaM, MetaSimpFamily, MetaSimpM, TacticM};
use lean_types::prelude::*;

static NAME_ASSOCIATIVE: LeanStatic<Name> = LeanStatic::new();
static NAME_COMMUTATIVE: LeanStatic<Name> = LeanStatic::new();
static NAME_IDEMPOTENT_OP: LeanStatic<Name> = LeanStatic::new();
static NAME_LAWFUL_IDENTITY: LeanStatic<Name> = LeanStatic::new();
static NAME_CONTEXT_MK: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_OF_NORM: LeanStatic<Name> = LeanStatic::new();
static NAME_EXPR_OP: LeanStatic<Name> = LeanStatic::new();
static NAME_EXPR_VAR: LeanStatic<Name> = LeanStatic::new();
static NAME_VARIABLE: LeanStatic<Name> = LeanStatic::new();
static NAME_VARIABLE_MK: LeanStatic<Name> = LeanStatic::new();
static NAME_PLIFT: LeanStatic<Name> = LeanStatic::new();
static NAME_PLIFT_UP: LeanStatic<Name> = LeanStatic::new();
static NAME_OPTION_NONE: LeanStatic<Name> = LeanStatic::new();
static NAME_OPTION_SOME: LeanStatic<Name> = LeanStatic::new();
static NAME_BOOL_TRUE: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();
static NAME_INST: LeanStatic<Name> = LeanStatic::new();
static KIND_AC_NF0: LeanStatic<Name> = LeanStatic::new();
static TRACE_AC: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_ASSOCIATIVE.set(dotted(&["Std", "Associative"]));
    NAME_COMMUTATIVE.set(dotted(&["Std", "Commutative"]));
    NAME_IDEMPOTENT_OP.set(dotted(&["Std", "IdempotentOp"]));
    NAME_LAWFUL_IDENTITY.set(dotted(&["Std", "LawfulIdentity"]));
    NAME_CONTEXT_MK.set(dotted(&["Lean", "Data", "AC", "Context", "mk"]));
    NAME_EQ_OF_NORM.set(dotted(&["Lean", "Data", "AC", "Context", "eq_of_norm"]));
    NAME_EXPR_OP.set(dotted(&["Lean", "Data", "AC", "Expr", "op"]));
    NAME_EXPR_VAR.set(dotted(&["Lean", "Data", "AC", "Expr", "var"]));
    NAME_VARIABLE.set(dotted(&["Lean", "Data", "AC", "Variable"]));
    NAME_VARIABLE_MK.set(dotted(&["Lean", "Data", "AC", "Variable", "mk"]));
    NAME_PLIFT.set(names::simple("PLift"));
    NAME_PLIFT_UP.set(dotted(&["PLift", "up"]));
    NAME_OPTION_NONE.set(dotted(&["Option", "none"]));
    NAME_OPTION_SOME.set(dotted(&["Option", "some"]));
    NAME_BOOL_TRUE.set(dotted(&["Bool", "true"]));
    NAME_X.set(names::simple("x"));
    NAME_INST.set(names::simple("inst"));
    KIND_AC_NF0.set(dotted(&["Lean", "Parser", "Tactic", "acNf0"]));
    TRACE_AC.set(dotted(&["Meta", "AC"]));
}

fn konst(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(us))
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn opt(o: Option<Expr>) -> lean_types::Option<Expr> {
    match o {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    }
}

/// `getInstance cls exprs`: the instance of `cls exprs`, if synthesis succeeds.
pub fn get_instance(m: &mut MetaM<'_>, cls: &Name, exprs: &[Expr]) -> MetaResult<Option<Expr>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            let app = calls::mk_app_m(m, cls, exprs)?;
            trace(m, TRACE_AC.get(), || m!("trying: ", indent_expr(&app)))?;
            let inst = calls::synth_instance(m, app)?;
            trace(m, TRACE_AC.get(), || m!("got instance"))?;
            Ok(Some(inst))
        },
        |_, _| Ok(None),
    )
}

/// `preContext expr`: the operator's structure, when it is associative.
pub fn pre_context(m: &mut MetaM<'_>, expr: &Expr) -> MetaResult<Option<PreContext>> {
    let Some(assoc) = get_instance(m, NAME_ASSOCIATIVE.get(), std::slice::from_ref(expr))? else {
        return Ok(None);
    };
    let comm = get_instance(m, NAME_COMMUTATIVE.get(), std::slice::from_ref(expr))?;
    let idem = get_instance(m, NAME_IDEMPOTENT_OP.get(), std::slice::from_ref(expr))?;
    Ok(Some(PreContext::mk(
        Nat::from_u64(0),
        expr.clone(),
        assoc,
        opt(comm),
        opt(idem),
    )))
}

/// `PreExpr`.
enum PreExpr {
    Op(Box<PreExpr>, Box<PreExpr>),
    Var(Expr),
}

/// `bin op l r`: `op l r` as an application of two arguments.
fn as_bin(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let ExprView::App { r#fn: f, arg: r } = e.view() else {
        return None;
    };
    let ExprView::App { r#fn: op, arg: l } = f.view() else {
        return None;
    };
    Some((op.clone(), l.clone(), r.clone()))
}

/// `toACExpr op l r`: the atoms (sorted by `Expr.lt`) and the `Lean.Data.AC.Expr` of `op l r`.
pub fn to_ac_expr(
    m: &mut MetaM<'_>,
    op: &Expr,
    l: &Expr,
    r: &Expr,
) -> MetaResult<(Vec<Expr>, AcExpr)> {
    fn insert(vars: &mut Vec<Expr>, e: &Expr) {
        if !vars.iter().any(|v| calls::expr_eqv(v, e)) {
            vars.push(e.clone());
        }
    }
    fn to_pre_expr(
        m: &mut MetaM<'_>,
        op: &Expr,
        e: &Expr,
        vars: &mut Vec<Expr>,
    ) -> MetaResult<PreExpr> {
        if let Some((op2, l, r)) = as_bin(e) {
            if m.is_def_eq(op.clone(), op2)? {
                let pl = to_pre_expr(m, op, &l, vars)?;
                let pr = to_pre_expr(m, op, &r, vars)?;
                return Ok(PreExpr::Op(Box::new(pl), Box::new(pr)));
            }
        }
        insert(vars, e);
        Ok(PreExpr::Var(e.clone()))
    }
    fn convert(vars: &[Expr], p: &PreExpr) -> AcExpr {
        match p {
            PreExpr::Op(l, r) => AcExpr::op(convert(vars, l), convert(vars, r)),
            PreExpr::Var(x) => {
                let i = vars
                    .iter()
                    .position(|v| calls::expr_eqv(v, x))
                    .expect("atom in the variable map");
                AcExpr::var(Nat::from_u64(i as u64))
            }
        }
    }
    let mut vars = Vec::new();
    let root = Expr::app(Expr::app(op.clone(), l.clone()), r.clone());
    let pre = to_pre_expr(m, op, &root, &mut vars)?;
    // `insertionSort Expr.lt`: stable.
    vars.sort_by(|a, b| {
        if slean_leanobj::expr_lt::lt(a, b) {
            std::cmp::Ordering::Less
        } else if slean_leanobj::expr_lt::lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let ac = convert(&vars, &pre);
    Ok((vars, ac))
}

/// `abstractAtoms preContext atoms k`: the proof `k` builds, abstracted over the atoms (and the
/// `LawfulIdentity` instances of the neutral ones), applied to them.
fn abstract_atoms(
    m: &mut MetaM<'_>,
    pc: &PreContext,
    atoms: &[Expr],
    k: &mut dyn FnMut(&mut MetaM<'_>, &[(Expr, Option<Expr>)]) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    let alpha = m.infer_type(atoms[0].clone())?;
    let u = calls::get_level(m, alpha.clone())?;
    #[allow(clippy::too_many_arguments)]
    fn go(
        m: &mut MetaM<'_>,
        pc: &PreContext,
        atoms: &[Expr],
        alpha: &Expr,
        u: &Level,
        i: usize,
        acc: Vec<(Expr, Option<Expr>)>,
        vars: Vec<Expr>,
        args: Vec<Expr>,
        k: &mut dyn FnMut(&mut MetaM<'_>, &[(Expr, Option<Expr>)]) -> MetaResult<Expr>,
    ) -> MetaResult<Expr> {
        if i < atoms.len() {
            return m.with_local_decl(
                NAME_X.get().clone(),
                BinderInfo::Default,
                alpha.clone(),
                |m, v| match get_instance(
                    m,
                    NAME_LAWFUL_IDENTITY.get(),
                    &[pc.op().clone(), atoms[i].clone()],
                )? {
                    None => {
                        let (mut acc, mut vars, mut args) = (acc, vars, args);
                        acc.push((v.clone(), None));
                        vars.push(v);
                        args.push(atoms[i].clone());
                        go(m, pc, atoms, alpha, u, i + 1, acc, vars, args, k)
                    }
                    Some(inst) => {
                        let ty = app_n(
                            konst(NAME_LAWFUL_IDENTITY.get(), vec![u.clone()]),
                            &[alpha.clone(), pc.op().clone(), v.clone()],
                        );
                        m.with_local_decl(
                            NAME_INST.get().clone(),
                            BinderInfo::Default,
                            ty,
                            |m, iv| {
                                let (mut acc, mut vars, mut args) = (acc, vars, args);
                                acc.push((v.clone(), Some(iv.clone())));
                                vars.push(v.clone());
                                vars.push(iv);
                                args.push(atoms[i].clone());
                                args.push(inst);
                                go(m, pc, atoms, alpha, u, i + 1, acc, vars, args, k)
                            },
                        )
                    }
                },
            );
        }
        let proof = k(m, &acc)?;
        let proof = calls::mk_lambda_fvars(m, &vars, proof)?;
        Ok(app_n(proof, &args))
    }
    go(
        m,
        pc,
        atoms,
        &alpha,
        &u,
        0,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        k,
    )
}

/// `buildNormProof.mkContext α u vars`: the `Lean.Data.AC.Context` term.
fn mk_context(
    m: &mut MetaM<'_>,
    pc: &PreContext,
    alpha: &Expr,
    u: &Level,
    vars: &[(Expr, Option<Expr>)],
) -> MetaResult<Expr> {
    let arbitrary = vars[0].0.clone();
    let zero = Level::zero();
    let plift = |tp: &Expr| Expr::app(konst(NAME_PLIFT.get(), vec![zero.clone()]), tp.clone());
    let plift_up = |tp: &Expr, v: &Expr| {
        app_n(
            konst(NAME_PLIFT_UP.get(), vec![zero.clone()]),
            &[tp.clone(), v.clone()],
        )
    };
    let none_e =
        |tp: &Expr| Expr::app(konst(NAME_OPTION_NONE.get(), vec![zero.clone()]), plift(tp));
    let some_e = |tp: &Expr, v: &Expr| {
        app_n(
            konst(NAME_OPTION_SOME.get(), vec![zero.clone()]),
            &[plift(tp), plift_up(tp, v)],
        )
    };
    let mut var_terms = Vec::new();
    for (x, inst) in vars {
        let class = app_n(
            konst(NAME_LAWFUL_IDENTITY.get(), vec![u.clone()]),
            &[alpha.clone(), pc.op().clone(), x.clone()],
        );
        let is_neutral = match inst {
            None => none_e(&class),
            Some(i) => some_e(&class, i),
        };
        var_terms.push(app_n(
            konst(NAME_VARIABLE_MK.get(), vec![u.clone()]),
            &[alpha.clone(), pc.op().clone(), x.clone(), is_neutral],
        ));
    }
    let var_ty = app_n(
        konst(NAME_VARIABLE.get(), vec![u.clone()]),
        &[alpha.clone(), pc.op().clone()],
    );
    let vars_lit =
        crate::meta::app_builder::exports::mk_list_lit(m, var_ty, List::from_vec(var_terms))?;
    let comm_class = app_n(
        konst(NAME_COMMUTATIVE.get(), vec![u.clone()]),
        &[alpha.clone(), pc.op().clone()],
    );
    let comm = match pc.comm().get() {
        None => none_e(&comm_class),
        Some(c) => some_e(&comm_class, c),
    };
    let idem_class = app_n(
        konst(NAME_IDEMPOTENT_OP.get(), vec![u.clone()]),
        &[alpha.clone(), pc.op().clone()],
    );
    let idem = match pc.idem().get() {
        None => none_e(&idem_class),
        Some(i) => some_e(&idem_class, i),
    };
    Ok(app_n(
        konst(NAME_CONTEXT_MK.get(), vec![u.clone()]),
        &[
            alpha.clone(),
            pc.op().clone(),
            pc.assoc().clone(),
            comm,
            idem,
            vars_lit,
            arbitrary,
        ],
    ))
}

/// `buildNormProof.convert`.
fn convert(e: &AcExpr) -> Expr {
    match e.view() {
        AcExprView::Op { lhs, rhs } => app_n(
            konst(NAME_EXPR_OP.get(), vec![]),
            &[convert(lhs), convert(rhs)],
        ),
        AcExprView::Var { x } => Expr::app(
            konst(NAME_EXPR_VAR.get(), vec![]),
            crate::data::vocab::expr::mk_nat_lit(x.clone()),
        ),
        _ => unreachable!(),
    }
}

/// `buildNormProof.convertTarget vars`.
fn convert_target(pc: &PreContext, vars: &[Expr], e: &AcExpr) -> Expr {
    match e.view() {
        AcExprView::Op { lhs, rhs } => app_n(
            pc.op().clone(),
            &[convert_target(pc, vars, lhs), convert_target(pc, vars, rhs)],
        ),
        AcExprView::Var { x } => vars
            .get(calls::nat_to_usize(x))
            .cloned()
            .unwrap_or_else(calls::default_expr),
        _ => unreachable!(),
    }
}

/// `buildNormProof preContext l r`: a proof of `op l r = normalized`, with the normal form.
pub fn build_norm_proof(
    m: &mut MetaM<'_>,
    pc: &PreContext,
    l: &Expr,
    r: &Expr,
) -> MetaResult<(Expr, Expr)> {
    let (atoms, ac_expr) = to_ac_expr(m, pc.op(), l, r)?;
    let atoms2 = atoms.clone();
    let pc2 = pc.clone();
    let mut k = move |m: &mut MetaM<'_>, vars_data: &[(Expr, Option<Expr>)]| -> MetaResult<Expr> {
        let alpha = m.infer_type(atoms2[0].clone())?;
        let u = calls::get_level(m, alpha.clone())?;
        let context = mk_context(m, &pc2, &alpha, &u, vars_data)?;
        let is_neutrals: Vec<lean_types::Boxed<bool>> = vars_data
            .iter()
            .map(|(_, i)| <lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new(i.is_some()))
            .collect();
        let vars: Vec<Expr> = vars_data.iter().map(|(v, _)| v.clone()).collect();
        let info_ctx = lean_types::Prod::new(pc2.clone(), LArray::from_vec(is_neutrals));
        let normed_list = slean_init::tactics::init::data::ac::norm(
            AC_CONTEXT_INFORMATION.get().clone(),
            info_ctx,
            &ac_expr,
        );
        let normed: AcExpr = slean_init::tactics::init::data::ac::eval_list(
            AC_EVAL_INFORMATION.get().clone(),
            pc2.clone(),
            normed_list,
        );
        let lhs = convert(&ac_expr);
        let rhs = convert(&normed);
        let refl = calls::mk_eq_refl(m, konst(NAME_BOOL_TRUE.get(), vec![]))?;
        let proof = app_n(
            konst(NAME_EQ_OF_NORM.get(), vec![u.clone()]),
            &[alpha, context, lhs, rhs, refl],
        );
        let a = convert_target(&pc2, &vars, &ac_expr);
        let b = convert_target(&pc2, &vars, &normed);
        let proof_type = calls::mk_eq(m, a, b)?;
        Ok(calls::mk_expected_prop_hint(proof, proof_type))
    };
    let proof = abstract_atoms(m, pc, &atoms, &mut k)?;
    let ty = m.infer_type(proof.clone())?;
    let args = ty.get_app_args();
    let is_eq = args.len() == 3
        && matches!(ty.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, &names::simple("Eq")));
    if !is_eq {
        panic!("unexpected proof type");
    }
    Ok((proof, args[2].clone()))
}

fn done(e: Expr, proof: Option<Expr>) -> Step {
    Step::done(SimpResult::mk(e, opt(proof), true))
}

/// `post e` (the `Simproc` normalizing maximal operator trees).
pub fn post(sm: &mut MetaSimpM<'_>, e: &Expr) -> MetaResult<Step> {
    let parent = sm.inner().ctx().parent_q().get().cloned();
    let m = sm.inner_mut().inner_mut();
    let Some((op, l, r)) = as_bin(e) else {
        return Ok(done(e.clone(), None));
    };
    if let Some((op2, _, _)) = parent.as_ref().and_then(as_bin) {
        if m.is_def_eq(op.clone(), op2)? {
            return Ok(done(e.clone(), None));
        }
    }
    match pre_context(m, &op)? {
        Some(pc) => {
            let (proof, new_tgt) = build_norm_proof(m, &pc, &l, &r)?;
            Ok(done(new_tgt, Some(proof)))
        }
        None => Ok(done(e.clone(), None)),
    }
}

/// The simp context of `ac_nf` (`Simp.neutralConfig`, no lemmas, the congruence theorems) and
/// `Simp.main` with `post` on `e`.
fn simp_post(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SimpResult> {
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let ctx = crate::simp::types::exports::mk_context(
        m,
        slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
            .get()
            .clone(),
        LArray::new(),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )?;
    let post_closure = Closure::from_monadic_fn::<MetaSimpFamily>(1, |sm, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        post(sm, &e)
            .map(|s| s.into_obj())
            .map_err(|e: Exception| e.into_obj())
    });
    let methods = calls::simp_methods(None, Some(post_closure.into_obj()));
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let r = crate::simp::main::exports::main(m, e, ctx, stats, methods)?;
    Ok(r.fst().clone())
}

/// `rewriteUnnormalized mvarId`: the goal with its target normalized.
pub fn rewrite_unnormalized(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
    let tgt = m.instantiate_mvars(ty);
    let res = simp_post(m, tgt.clone())?;
    crate::simp::main::exports::apply_simp_result_to_target(m, mvar_id.clone(), &tgt, res)
}

/// `rewriteUnnormalizedRefl goal`.
pub fn rewrite_unnormalized_refl(m: &mut MetaM<'_>, goal: &MVarId) -> MetaResult<()> {
    let g = rewrite_unnormalized(m, goal)?;
    crate::tactic::meta::tactic::refl::refl(m, &g, true)
}

/// `acRflTactic`.
pub fn ac_rfl_tactic(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let goal = get_main_goal(t)?;
    let m = t.inner_mut().inner_mut();
    m.with_mvar_context(&goal, |m| rewrite_unnormalized_refl(m, &goal))
}

/// `acNfHypMeta goal fvarId`.
pub fn ac_nf_hyp_meta(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<Option<MVarId>> {
    m.with_mvar_context(goal, |m| {
        let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
        let tgt = m.instantiate_mvars(ty);
        let res = simp_post(m, tgt)?;
        let r = crate::simp::main::exports::apply_simp_result_to_local_decl(
            m,
            goal.clone(),
            fvar_id.clone(),
            res,
            false,
        )?;
        Ok(r.get().map(|p| p.snd().clone()))
    })
}

/// `acNfTargetTactic`.
pub fn ac_nf_target_tactic(t: &mut TacticM<'_>) -> TacticResult<()> {
    lift_meta_tactic1(t, |m, g| rewrite_unnormalized(m, &g).map(Some))
}

/// `acNfHypTactic fvarId`.
pub fn ac_nf_hyp_tactic(t: &mut TacticM<'_>, fvar_id: &FVarId) -> TacticResult<()> {
    lift_meta_tactic1(t, |m, g| ac_nf_hyp_meta(m, &g, fvar_id))
}

/// `evalNf0`: `ac_nf0 (location)?`.
pub fn eval_nf0(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_AC_NF0.get(), 2) {
        return throw_unsupported_syntax();
    }
    let loc = match syntax::get_optional(&syntax::arg(stx, 1)) {
        Some(l) => expand_location(&l),
        None => lean_types::lean::elab::tactic::location::Location::targets(LArray::new(), true),
    };
    with_main_context(t, |t| match loc.view() {
        LocationView::Targets { hypotheses, r#type } => {
            if r#type {
                ac_nf_target_tactic(t)?;
            }
            let hyps: Vec<Syntax> = hypotheses.iter().cloned().collect();
            for fv in get_fvar_ids(t, &hyps)? {
                ac_nf_hyp_tactic(t, &fv)?;
            }
            Ok(())
        }
        LocationView::Wildcard => {
            ac_nf_target_tactic(t)?;
            let g = get_main_goal(t)?;
            let hyps = crate::tactic::meta::tactic::util::get_nondep_prop_hyps(
                t.inner_mut().inner_mut(),
                &g,
            )?;
            for fv in hyps {
                ac_nf_hyp_tactic(t, &fv)?;
            }
            Ok(())
        }
        _ => unreachable!(),
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.AC.bin")]
    pub fn bin(op: Expr, l: Expr, r: Expr) -> Expr {
        crate::tactic::init_ports();
        Expr::app(Expr::app(op, l), r)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.toACExpr", boxed)]
    pub fn to_ac_expr(
        m: &mut MetaM<'_>,
        op: Expr,
        l: Expr,
        r: Expr,
    ) -> MetaResult<lean_types::Prod<LArray<Expr>, AcExpr>> {
        crate::tactic::init_ports();
        let (vars, e) = super::to_ac_expr(m, &op, &l, &r)?;
        Ok(lean_types::Prod::new(LArray::from_vec(vars), e))
    }

    #[lean_obj::lean_export("Lean.Meta.AC.abstractAtoms", boxed)]
    pub fn abstract_atoms(
        m: &mut MetaM<'_>,
        pc: PreContext,
        atoms: LArray<Expr>,
        k: lean_obj::Obj,
    ) -> MetaResult<Expr> {
        use lean_obj::Value;
        crate::tactic::init_ports();
        let k = lean_obj::closure::Closure::from_obj(k);
        let atoms: Vec<Expr> = atoms.iter().cloned().collect();
        super::abstract_atoms(m, &pc, &atoms, &mut |m, pairs| {
            let arr: Vec<lean_types::Prod<Expr, lean_types::Option<Expr>>> = pairs
                .iter()
                .map(|(a, b)| {
                    lean_types::Prod::new(a.clone(), lean_types::Option::from_option(b.clone()))
                })
                .collect();
            k.call(m, vec![LArray::from_vec(arr).into_obj()])
                .map(Expr::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Meta.AC.getInstance", boxed)]
    pub fn get_instance(
        m: &mut MetaM<'_>,
        cls: Name,
        exprs: LArray<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        let xs: Vec<Expr> = exprs.iter().cloned().collect();
        super::get_instance(m, &cls, &xs).map(opt)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.preContext", boxed)]
    pub fn pre_context(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<PreContext>> {
        crate::tactic::init_ports();
        Ok(match super::pre_context(m, &e)? {
            Some(pc) => lean_types::Option::some(pc),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.Meta.AC.buildNormProof", boxed)]
    pub fn build_norm_proof(
        m: &mut MetaM<'_>,
        pc: PreContext,
        l: Expr,
        r: Expr,
    ) -> MetaResult<lean_types::Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        super::build_norm_proof(m, &pc, &l, &r).map(|(a, b)| lean_types::Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Meta.AC.post", boxed, red_arg(x0, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn post(sm: &mut MetaSimpM<'_>, e: Expr) -> MetaResult<Step> {
        crate::tactic::init_ports();
        super::post(sm, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.rewriteUnnormalized", boxed)]
    pub fn rewrite_unnormalized(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::rewrite_unnormalized(m, &g)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.rewriteUnnormalizedRefl", boxed, types(ret = "()"))]
    pub fn rewrite_unnormalized_refl(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        super::rewrite_unnormalized_refl(m, &g).map(|()| Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.acRfl",
        decl = "Lean.Meta.AC.acRflTactic",
        lean_src = "Lean/Meta/Tactic/AC/Main.lean:174",
        range = "174:24-176:46",
        selection = "174:28-174:39"
    )]
    #[lean_obj::lean_export("Lean.Meta.AC.acRflTactic", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn ac_rfl_tactic(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::ac_rfl_tactic(t, stx)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.acNfHypMeta", boxed)]
    pub fn ac_nf_hyp_meta(
        m: &mut MetaM<'_>,
        g: MVarId,
        fv: FVarId,
    ) -> MetaResult<lean_types::Option<MVarId>> {
        crate::tactic::init_ports();
        Ok(match super::ac_nf_hyp_meta(m, &g, &fv)? {
            Some(g) => lean_types::Option::some(g),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.Meta.AC.acNfTargetTactic", boxed)]
    pub fn ac_nf_target_tactic(t: &mut TacticM<'_>) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::ac_nf_target_tactic(t)
    }

    #[lean_obj::lean_export("Lean.Meta.AC.acNfHypTactic", boxed)]
    pub fn ac_nf_hyp_tactic(t: &mut TacticM<'_>, fv: FVarId) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::ac_nf_hyp_tactic(t, &fv)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.acNf0",
        decl = "Lean.Meta.AC.evalNf0",
        lean_src = "Lean/Meta/Tactic/AC/Main.lean:228"
    )]
    #[lean_obj::lean_export("Lean.Meta.AC.evalNf0", boxed)]
    pub fn eval_nf0(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_nf0(t, &stx)
    }
}

// ---- The module's instances, built in Rust (spec 002 FR16): each field the ported lambda ----

lean_obj::import! {
    pub pap fn ctx_is_comm_pap() -> Closure = "l_Lean_Meta_AC_instContextInformationProdPreContextArrayBool___lam__0___boxed" / 1;
    pub pap fn ctx_is_idem_pap() -> Closure = "l_Lean_Meta_AC_instContextInformationProdPreContextArrayBool___lam__1___boxed" / 1;
    pub pap fn ctx_is_neutral_pap(inst: Obj) -> Closure = "l_Lean_Meta_AC_instContextInformationProdPreContextArrayBool___lam__2___boxed" / 3;
    pub pap fn eval_arbitrary_pap() -> Closure = "l_Lean_Meta_AC_instEvalInformationPreContextACExpr___lam__0___boxed" / 1;
    pub pap fn eval_op_pap() -> Closure = "l_Lean_Meta_AC_instEvalInformationPreContextACExpr___lam__1___boxed" / 3;
    pub pap fn eval_var_pap() -> Closure = "l_Lean_Meta_AC_instEvalInformationPreContextACExpr___lam__2___boxed" / 2;
}

/// `instContextInformationProdPreContextArrayBool`: `isNeutral ctx x := ctx.2[x]!` (over
/// `Inhabited Bool`), `isComm ctx := ctx.1.comm.isSome`, `isIdem ctx := ctx.1.idem.isSome`.
#[lean_obj::lean_export(
    "Lean.Meta.AC.instContextInformationProdPreContextArrayBool",
    module = "Lean.Meta.Tactic.AC.Main"
)]
pub fn inst_context_information() -> CtxInfo {
    use lean_types::init::data::ac::ContextInformationApi;
    CtxInfo::mk(
        ctx_is_neutral_pap(Obj::boxed(0)).into_obj(),
        ctx_is_comm_pap().into_obj(),
        ctx_is_idem_pap().into_obj(),
    )
}

/// `instEvalInformationPreContextACExpr`: `arbitrary _ := .var 0`, `evalOp _ := .op`,
/// `evalVar _ x := .var x`.
#[lean_obj::lean_export(
    "Lean.Meta.AC.instEvalInformationPreContextACExpr",
    module = "Lean.Meta.Tactic.AC.Main"
)]
pub fn inst_eval_information() -> EvalInfo {
    use lean_types::init::data::ac::EvalInformationApi;
    EvalInfo::mk(
        eval_arbitrary_pap().into_obj(),
        eval_op_pap().into_obj(),
        eval_var_pap().into_obj(),
    )
}

static AC_VAR_0: lean_obj::LeanLazy<lean_types::init::data::ac::Expr> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::data::ac::ExprApi;
        lean_types::init::data::ac::Expr::var(Nat::small(0))
    });

/// The instances' lambdas.
pub mod inst_exports {
    use super::*;
    use lean_types::lean::meta::tactic::ac::main::{PreContext, PreContextApi};

    fn pre_context_of(ctx: &Obj) -> PreContext {
        let p =
            lean_types::Prod::<PreContext, LArray<lean_types::Boxed<bool>>>::from_obj(ctx.clone());
        p.fst().clone()
    }

    #[lean_obj::lean_export(
        "Lean.Meta.AC.instContextInformationProdPreContextArrayBool._lam_0",
        boxed
    )]
    pub fn is_comm(ctx: &Obj) -> u8 {
        crate::tactic::init_ports();
        pre_context_of(ctx).comm().get().is_some() as u8
    }

    #[lean_obj::lean_export(
        "Lean.Meta.AC.instContextInformationProdPreContextArrayBool._lam_1",
        boxed
    )]
    pub fn is_idem(ctx: &Obj) -> u8 {
        crate::tactic::init_ports();
        pre_context_of(ctx).idem().get().is_some() as u8
    }

    #[lean_obj::lean_export(
        "Lean.Meta.AC.instContextInformationProdPreContextArrayBool._lam_2",
        boxed
    )]
    pub fn is_neutral(inst: u8, ctx: &Obj, x: &Obj) -> u8 {
        crate::tactic::init_ports();
        let p =
            lean_types::Prod::<PreContext, LArray<lean_types::Boxed<bool>>>::from_obj(ctx.clone());
        let i = Nat::from_obj(x.clone());
        match i.to_small().and_then(|i| p.snd().iter().nth(i).cloned()) {
            Some(b) => {
                use lean_types::BoxedApi;
                b.get() as u8
            }
            None => {
                crate::tactic::calls::lean_panic("index out of bounds");
                inst
            }
        }
    }

    #[lean_obj::lean_export("Lean.Meta.AC.instEvalInformationPreContextACExpr._lam_0", boxed)]
    pub fn arbitrary(_ctx: &Obj) -> Obj {
        crate::tactic::init_ports();
        AC_VAR_0.get().clone().into_obj()
    }

    #[lean_obj::lean_export("Lean.Meta.AC.instEvalInformationPreContextACExpr._lam_1", boxed)]
    pub fn eval_op(_ctx: &Obj, a: Obj, b: Obj) -> Obj {
        use lean_types::init::data::ac::ExprApi;
        crate::tactic::init_ports();
        lean_types::init::data::ac::Expr::op(
            lean_types::init::data::ac::Expr::from_obj(a),
            lean_types::init::data::ac::Expr::from_obj(b),
        )
        .into_obj()
    }

    #[lean_obj::lean_export("Lean.Meta.AC.instEvalInformationPreContextACExpr._lam_2", boxed)]
    pub fn eval_var(_ctx: &Obj, x: Obj) -> Obj {
        use lean_types::init::data::ac::ExprApi;
        crate::tactic::init_ports();
        lean_types::init::data::ac::Expr::var(Nat::from_obj(x)).into_obj()
    }
}

static AC_CONTEXT_INFORMATION: lean_obj::LeanLazy<CtxInfo> =
    lean_obj::LeanLazy::new(inst_context_information);
static AC_EVAL_INFORMATION: lean_obj::LeanLazy<EvalInfo> =
    lean_obj::LeanLazy::new(inst_eval_information);

type CtxInfo = lean_types::init::data::ac::ContextInformation<
    lean_types::Prod<
        lean_types::lean::meta::tactic::ac::main::PreContext,
        LArray<lean_types::Boxed<bool>>,
    >,
>;
type EvalInfo = lean_types::init::data::ac::EvalInformation<
    lean_types::lean::meta::tactic::ac::main::PreContext,
    lean_types::init::data::ac::Expr,
>;
