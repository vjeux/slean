//! Port of Lean v4.36.0's `src/Lean/Meta/MkIffOfInductiveProp.lean` (Copyright Lean FRO and
//! Mathlib contributors, Apache 2.0) on SAFETY.md's safe API: the `mk_iff` construction, which
//! proves an inductive predicate equivalent to a disjunction of existentials
//! (`mkIffOfInductivePropImpl`, `mkSumOfProducts`) and its helpers. `MVarId.existsi` and
//! `splitThenConstructor` build the syntax of their tactic quotations (`refine ⟨?_,?_⟩`,
//! `constructor!`) and run it with `Tactic.run` in `TermElabM.run` on `Term.Context {}`.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi as _, ApplyNewGoals};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _,
    DefinitionSafety, DefinitionVal, DefinitionValApi as _, InductiveVal, InductiveValApi as _,
    ReducibilityHints, ReducibilityHintsApi as _, TheoremVal, TheoremValApi as _,
};
use lean_types::lean::meta::mk_iff_of_inductive_prop::{Shape as LShape, ShapeApi as _};
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi as _;
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi as _;
use lean_types::lean::metavar_context::MetavarKind;

type R<T> = MetaResult<T>;

crate::static_name! {
    C_MK_IFF = "Meta.MkIffOfInductiveProp";
    N_LEFT = "left";
    N_RIGHT = "right";
    N_EXISTS = "Exists";
    N_AND = "And";
    N_OR = "Or";
    N_TRUE = "True";
    N_FALSE = "False";
    N_EQ = "Eq";
    N_HEQ = "HEq";
    N_IFF = "Iff";
    N_IFF_INTRO = "Iff.intro";
    N_EXISTENTIAL = "existential";
    N_EXISTENTIAL_EQUIV = "existential_equiv";
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn trace(m: &mut MetaM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing_enabled_for(m.inner(), C_MK_IFF.get()) {
        add_trace(m, C_MK_IFF.get(), msg())?;
    }
    Ok(())
}

fn konst(n: &Name, us: List<Level>) -> Expr {
    Expr::r#const(n.clone(), us)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

/// `Expr.sortLevel!`.
fn sort_level(e: &Expr) -> Level {
    match e.view() {
        ExprView::Sort { u } => u.clone(),
        _ => crate::data::vocab::expr::sort_level_bang(e),
    }
}

fn forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

fn lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], b: Expr) -> R<Expr> {
    if xs.is_empty() {
        return Ok(b);
    }
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        b,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `getConstInfo n`.
fn get_const_info(m: &mut MetaM<'_>, n: &Name) -> R<lean_types::lean::declaration::ConstantInfo> {
    match crate::meta::imports::environment_find_q(&m.env(), n) {
        Some(c) => Ok(c),
        None => crate::meta::imports::throw_unknown_constant(m, n.clone()),
    }
}

/// `MVarId.nthConstructor name idx expected? goal`.
pub fn nth_constructor(
    m: &mut MetaM<'_>,
    name: &Name,
    idx: usize,
    expected: Option<usize>,
    goal: &MVarId,
) -> R<Vec<MVarId>> {
    m.with_mvar_context(goal, |m| {
        crate::meta::tactic_util::exports::check_not_assigned(m, goal.clone(), name.clone())?;
        let ty = crate::meta::tactic_util::exports::get_type_prime(m, goal.clone())?;
        let f = ty.get_app_fn().clone();
        let ival = match f.view() {
            ExprView::Const { decl_name, us } => {
                match crate::meta::imports::environment_find_q(&m.env(), decl_name)
                    .as_ref()
                    .map(|c| c.view())
                {
                    Some(ConstantInfoView::InductInfo { val }) => Some((val.clone(), us.clone())),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some((ival, us)) = ival else {
            let msg = m!("target is not an inductive datatype");
            return crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                name.clone(),
                goal.clone(),
                lean_types::Option::some(msg),
            )
            .map(|_| Vec::new());
        };
        let ctors: Vec<Name> = ival.ctors().iter().cloned().collect();
        if let Some(e) = expected {
            if ctors.len() != e {
                let s = format!(
                    "{} tactic works for inductive types with exactly {e} constructors",
                    name_to_string(name)
                );
                return crate::meta::tactic_util::exports::throw_tactic_ex(
                    m,
                    name.clone(),
                    goal.clone(),
                    lean_types::Option::some(m!(s)),
                )
                .map(|_| Vec::new());
            }
        }
        if idx < ctors.len() {
            let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true);
            let gs = crate::meta::meta_tactic::apply::exports::apply(
                m,
                goal.clone(),
                konst(&ctors[idx], us),
                cfg,
                lean_types::Option::none(),
            )?;
            Ok(gs.iter().cloned().collect())
        } else {
            let s = format!(
                "index {idx} out of bounds, only {} constructors",
                ctors.len()
            );
            crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                name.clone(),
                goal.clone(),
                lean_types::Option::some(m!(s)),
            )
            .map(|_| Vec::new())
        }
    })
}

fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `select m n goal`.
pub fn select(m: &mut MetaM<'_>, i: usize, n: usize, goal: &MVarId) -> R<MVarId> {
    match (i, n) {
        (0, 0) => Ok(goal.clone()),
        (0, _) => {
            let gs = nth_constructor(m, N_LEFT.get(), 0, Some(2), goal)?;
            let [g] = gs.as_slice() else {
                return throw(m, m!("expected only one new goal"));
            };
            Ok(g.clone())
        }
        (_, 0) => throw(m, m!("failed")),
        (i, n) => {
            let gs = nth_constructor(m, N_RIGHT.get(), 1, Some(2), goal)?;
            let [g] = gs.as_slice() else {
                return throw(m, m!("expected only one new goal"));
            };
            select(m, i - 1, n - 1, &g.clone())
        }
    }
}

/// `compactRelation bs as_ps`: the kept variables, the remaining equations and the substitution
/// (a composition of `replaceFVar`s, as the list of its replacements, applied in order).
pub fn compact_relation(
    bs: Vec<Expr>,
    as_ps: Vec<(Expr, Expr)>,
) -> (Vec<Option<Expr>>, Vec<(Expr, Expr)>, Vec<(Expr, Expr)>) {
    let Some((b, rest)) = bs.split_first() else {
        return (Vec::new(), as_ps, Vec::new());
    };
    let b = b.clone();
    match as_ps
        .iter()
        .position(|(_, p)| slean_leanobj::expr_eq::expr_eqv(p, &b))
    {
        None => {
            let (mut bs2, as_ps2, subst) = compact_relation(rest.to_vec(), as_ps);
            bs2.insert(0, Some(b));
            (bs2, as_ps2, subst)
        }
        Some(j) => {
            let a = as_ps[j].0.clone();
            let i = |e: &Expr| crate::data::vocab::expr2::replace_fvar(e, b.clone(), &a);
            let rest2: Vec<Expr> = rest.iter().map(i).collect();
            let as_ps2: Vec<(Expr, Expr)> = as_ps
                .iter()
                .enumerate()
                .filter(|(k, _)| *k != j)
                .map(|(_, (a2, p))| (a2.clone(), i(p)))
                .collect();
            let (mut bs3, as_ps3, mut subst) = compact_relation(rest2, as_ps2);
            bs3.insert(0, None);
            // `i ∘ subst`: `subst` first, then `i`.
            subst.push((b.clone(), a));
            (bs3, as_ps3, subst)
        }
    }
}

/// Applies a substitution of `compactRelation` (its replacements in order).
fn apply_subst(subst: &[(Expr, Expr)], e: &Expr) -> Expr {
    subst.iter().fold(e.clone(), |e, (b, a)| {
        crate::data::vocab::expr2::replace_fvar(&e, b.clone(), a)
    })
}

/// `updateLambdaBinderInfoD! e`.
pub fn update_lambda_binder_info_d(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } => Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            BinderInfo::Default,
        ),
        _ => crate::meta::mk_iff::exports::update_lambda_binder_info_d_bang(e.clone()),
    }
}

/// `mkExistsList args inner`.
pub fn mk_exists_list(m: &mut MetaM<'_>, args: &[Expr], inner: &Expr) -> R<Expr> {
    let mut i = inner.clone();
    for arg in args.iter().rev() {
        let t = m.infer_type(arg.clone())?;
        let tt = m.infer_type(t.clone())?;
        let l = sort_level(&tt);
        if crate::data::util::find_expr::occurs(arg.clone(), &i) || l != Level::zero() {
            let lam = lambda_fvars(m, &[arg.clone()], i.clone())?;
            i = app_n(
                konst(N_EXISTS.get(), List::cons(l, List::nil())),
                &[t, update_lambda_binder_info_d(&lam)],
            );
        } else {
            i = app_n(konst(N_AND.get(), List::nil()), &[t, i]);
        }
    }
    Ok(i)
}

/// `mkOpList op empty es`.
pub fn mk_op_list(op: &Expr, empty: &Expr, es: &[Expr]) -> Expr {
    match es {
        [] => empty.clone(),
        [e] => e.clone(),
        [e, rest @ ..] => app_n(op.clone(), &[e.clone(), mk_op_list(op, empty, rest)]),
    }
}

pub fn mk_and_list(es: &[Expr]) -> Expr {
    mk_op_list(
        &konst(N_AND.get(), List::nil()),
        &konst(N_TRUE.get(), List::nil()),
        es,
    )
}

pub fn mk_or_list(es: &[Expr]) -> Expr {
    mk_op_list(
        &konst(N_OR.get(), List::nil()),
        &konst(N_FALSE.get(), List::nil()),
        es,
    )
}

/// `List.init l`: all but the last element.
fn init<T: Clone>(l: &[T]) -> Vec<T> {
    if l.is_empty() {
        Vec::new()
    } else {
        l[..l.len() - 1].to_vec()
    }
}

#[derive(Clone)]
pub struct Shape {
    pub variables_kept: Vec<bool>,
    pub neqs: Option<usize>,
}

/// `constrToProp univs params idxs c`.
pub fn constr_to_prop(
    m: &mut MetaM<'_>,
    univs: &List<Level>,
    params: &[Expr],
    idxs: &[Expr],
    c: &Name,
) -> R<(Shape, Expr)> {
    let info = get_const_info(m, c)?;
    let ty = crate::env::environment::instantiate_type_level_params(&info, univs.clone());
    let np = params.len();
    let params_arr = LArray::from_vec(params.to_vec());
    let ty2 = m.forall_telescope_reducing_aux(ty, Some(np), false, false, |_, fvars, body| {
        Ok(crate::data::vocab::expr2::replace_fvars(
            &body,
            &LArray::from_vec(fvars.to_vec()),
            &params_arr,
        ))
    })?;
    m.forall_telescope(ty2, false, |m, fvars, body| {
        let idxs_inst: Vec<Expr> = body.get_app_args().into_iter().skip(np).collect();
        let zipped: Vec<(Expr, Expr)> = idxs.iter().cloned().zip(idxs_inst).collect();
        let (bs, eqs, subst) = compact_relation(fvars.to_vec(), zipped);
        let mut eq_exprs = Vec::with_capacity(eqs.len());
        for (idx, inst) in &eqs {
            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id_of(idx))?;
            let inst_ty = m.infer_type(inst.clone())?;
            let tt = m.infer_type(ty.clone())?;
            let u = sort_level(&tt);
            if m.is_def_eq(ty.clone(), inst_ty.clone())? {
                eq_exprs.push(app_n(
                    konst(N_EQ.get(), List::cons(u, List::nil())),
                    &[ty, idx.clone(), inst.clone()],
                ));
            } else {
                eq_exprs.push(app_n(
                    konst(N_HEQ.get(), List::cons(u, List::nil())),
                    &[ty, idx.clone(), inst_ty, inst.clone()],
                ));
            }
        }
        let kept: Vec<Expr> = bs.iter().filter_map(|b| b.clone()).collect();
        let (n, r) = match (kept.is_empty(), eq_exprs.is_empty()) {
            (true, true) => (Some(0), konst(N_TRUE.get(), List::nil())),
            (false, true) => {
                let last = kept.last().expect("not empty");
                let t = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id_of(last))?;
                let tt = m.infer_type(t.clone())?;
                if sort_level(&tt) == Level::zero() {
                    let r = mk_exists_list(m, &init(&kept), &t)?;
                    (None, apply_subst(&subst, &r))
                } else {
                    let r = mk_exists_list(m, &kept, &konst(N_TRUE.get(), List::nil()))?;
                    (Some(0), apply_subst(&subst, &r))
                }
            }
            _ => {
                let r = mk_exists_list(m, &kept, &mk_and_list(&eq_exprs))?;
                (Some(eq_exprs.len()), apply_subst(&subst, &r))
            }
        };
        Ok((
            Shape {
                variables_kept: bs.iter().map(Option::is_some).collect(),
                neqs: n,
            },
            r,
        ))
    })
}

fn shape_to_lean(s: &Shape) -> LShape {
    LShape::mk(
        List::from_vec(
            s.variables_kept
                .iter()
                .map(|b| lean_types::Boxed::new(*b))
                .collect(),
        ),
        lean_types::Option::from_option(s.neqs.map(Nat::small)),
    )
}

fn shape_of_lean(s: &LShape) -> Shape {
    Shape {
        variables_kept: s.variables_kept().iter().map(|b| b.get()).collect(),
        neqs: s.neqs().get().map(usize_of),
    }
}

/// `toCases mvar shape`.
pub fn to_cases(m: &mut MetaM<'_>, mvar: &MVarId, shape: &[Shape]) -> R<()> {
    let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar.clone())?;
    let (h, mvar2) = (r.fst().clone(), r.snd().clone());
    let subgoals = crate::tactic::meta::tactic::cases::exports::mvar_cases(
        m,
        mvar2,
        h,
        LArray::new(),
        false,
        lean_types::Option::none(),
    )?;
    let subgoals: Vec<_> = subgoals.iter().cloned().collect();
    let total = subgoals.len();
    for (p, (sh, subgoal)) in shape.iter().zip(subgoals.iter()).enumerate() {
        let vars: Vec<Expr> = subgoal
            .to_induction_subgoal()
            .fields()
            .iter()
            .cloned()
            .collect();
        let si: Vec<Expr> = sh
            .variables_kept
            .iter()
            .zip(vars.iter())
            .filter_map(|(c, v)| c.then(|| v.clone()))
            .collect();
        let mvar3 = select(
            m,
            p,
            total.saturating_sub(1),
            subgoal.to_induction_subgoal().mvar_id(),
        )?;
        match sh.neqs {
            None => {
                let v = vars
                    .get(sh.variables_kept.len().saturating_sub(1))
                    .cloned()
                    .unwrap_or_else(|| crate::data::vocab::expr::mk_bvar(Nat::small(0)));
                let mv = existsi(m, mvar3, &init(&si))?;
                crate::meta::imports::mvar_id_assign(m, mv, v)?;
            }
            Some(n) => {
                let mv = existsi(m, mvar3, &si)?;
                split_then_constructor(m, mv, n.saturating_sub(1))?;
            }
        }
    }
    Ok(())
}

/// `nCasesSum n mvar h`.
pub fn n_cases_sum(
    m: &mut MetaM<'_>,
    n: usize,
    mvar: &MVarId,
    h: &FVarId,
) -> R<Vec<(FVarId, MVarId)>> {
    if n == 0 {
        return Ok(vec![(h.clone(), mvar.clone())]);
    }
    let sgs = crate::tactic::meta::tactic::cases::exports::mvar_cases(
        m,
        mvar.clone(),
        h.clone(),
        LArray::new(),
        false,
        lean_types::Option::none(),
    )?;
    let sgs: Vec<_> = sgs.iter().cloned().collect();
    let [sg1, sg2] = sgs.as_slice() else {
        return throw(m, m!("expected two case subgoals"));
    };
    let f1: Vec<Expr> = sg1
        .to_induction_subgoal()
        .fields()
        .iter()
        .cloned()
        .collect();
    let [e1] = f1.as_slice() else {
        return throw(m, m!("expected fvar"));
    };
    let ExprView::Fvar { fvar_id: fvar1 } = e1.view() else {
        return throw(m, m!("expected fvar"));
    };
    let f2: Vec<Expr> = sg2
        .to_induction_subgoal()
        .fields()
        .iter()
        .cloned()
        .collect();
    let [e2] = f2.as_slice() else {
        return throw(m, m!("expected fvar"));
    };
    let ExprView::Fvar { fvar_id: fvar2 } = e2.view() else {
        return throw(m, m!("expected fvar"));
    };
    let (fvar1, fvar2) = (fvar1.clone(), fvar2.clone());
    let mut rest = n_cases_sum(
        m,
        n - 1,
        &sg2.to_induction_subgoal().mvar_id().clone(),
        &fvar2,
    )?;
    rest.insert(0, (fvar1, sg1.to_induction_subgoal().mvar_id().clone()));
    Ok(rest)
}

/// `nCasesProd n mvar h`.
pub fn n_cases_prod(
    m: &mut MetaM<'_>,
    n: usize,
    mvar: &MVarId,
    h: &FVarId,
) -> R<(MVarId, Vec<FVarId>)> {
    if n == 0 {
        return Ok((mvar.clone(), vec![h.clone()]));
    }
    let sgs = crate::tactic::meta::tactic::cases::exports::mvar_cases(
        m,
        mvar.clone(),
        h.clone(),
        LArray::new(),
        false,
        lean_types::Option::none(),
    )?;
    let sgs: Vec<_> = sgs.iter().cloned().collect();
    let [sg] = sgs.as_slice() else {
        return throw(m, m!("expected one case subgoals"));
    };
    let fs: Vec<Expr> = sg.to_induction_subgoal().fields().iter().cloned().collect();
    let [e1, e2] = fs.as_slice() else {
        return throw(m, m!("expected fvar"));
    };
    let (ExprView::Fvar { fvar_id: fvar1 }, ExprView::Fvar { fvar_id: fvar2 }) =
        (e1.view(), e2.view())
    else {
        return throw(m, m!("expected fvar"));
    };
    let (fvar1, fvar2) = (fvar1.clone(), fvar2.clone());
    let (mv, mut rest) = n_cases_prod(
        m,
        n - 1,
        &sg.to_induction_subgoal().mvar_id().clone(),
        &fvar2,
    )?;
    rest.insert(0, fvar1);
    Ok((mv, rest))
}

/// `listBoolMerge bs ys`.
fn list_bool_merge<T: Clone>(bs: &[bool], ys: &[T]) -> Vec<Option<T>> {
    let mut out = Vec::new();
    let mut ys = ys.iter();
    for b in bs {
        if *b {
            match ys.next() {
                Some(y) => out.push(Some(y.clone())),
                None => break,
            }
        } else {
            out.push(None);
        }
    }
    out
}

/// `toInductive mvar cs gs s h`.
pub fn to_inductive(
    m: &mut MetaM<'_>,
    mvar: &MVarId,
    cs: &[Name],
    gs: &[Expr],
    s: &[Shape],
    h: &FVarId,
) -> R<()> {
    if s.is_empty() {
        crate::tactic::meta::tactic::cases::exports::mvar_cases(
            m,
            mvar.clone(),
            h.clone(),
            LArray::new(),
            false,
            lean_types::Option::none(),
        )?;
        return Ok(());
    }
    let subgoals = n_cases_sum(m, s.len() - 1, mvar, h)?;
    for (constr_name, ((h, mv), sh)) in cs.iter().zip(subgoals.iter().zip(s.iter())) {
        let bs = &sh.variables_kept;
        let n = bs.iter().filter(|b| **b).count();
        let (mvar2, fvars) = match sh.neqs {
            None => n_cases_prod(m, n.saturating_sub(1), mv, h)?,
            Some(0) => {
                let (mv2, fvars) = n_cases_prod(m, n, mv, h)?;
                let last = fvars.last().cloned().unwrap_or_else(|| {
                    crate::data::vocab::expr::fvar_id_bang(&crate::data::vocab::expr::mk_bvar(
                        Nat::small(0),
                    ))
                });
                let mv3 = crate::meta::meta_tactic::clear::exports::try_clear(m, mv2, last)?;
                (mv3, fvars)
            }
            Some(e) => {
                let (mv2, fvars) = n_cases_prod(m, n, mv, h)?;
                let last = fvars.last().cloned().unwrap_or_else(|| {
                    crate::data::vocab::expr::fvar_id_bang(&crate::data::vocab::expr::mk_bvar(
                        Nat::small(0),
                    ))
                });
                let (mv3, fvars2) = n_cases_prod(m, e - 1, &mv2, &last)?;
                let r = crate::meta::meta_tactic::revert::exports::revert(
                    m,
                    mv3,
                    LArray::from_vec(fvars2.clone()),
                    false,
                    false,
                )?;
                let mut mv4 = r.snd().clone();
                for _ in &fvars2 {
                    let r = crate::meta::meta_tactic::intro::exports::intro1(m, mv4)?;
                    let (fv, mv5) = (r.fst().clone(), r.snd().clone());
                    let sgs = crate::tactic::meta::tactic::cases::exports::mvar_cases(
                        m,
                        mv5,
                        fv,
                        LArray::new(),
                        false,
                        lean_types::Option::none(),
                    )?;
                    let sgs: Vec<_> = sgs.iter().cloned().collect();
                    let [res] = sgs.as_slice() else {
                        return throw(m, m!("expected one case subgoal"));
                    };
                    mv4 = res.to_induction_subgoal().mvar_id().clone();
                }
                (mv4, fvars)
            }
        };
        let gs_len = gs.len();
        m.with_mvar_context(&mvar2, |m| {
            let fvar_ids: Vec<FVarId> = crate::meta::expr_def_eq::local_decls(&m.lctx())
                .iter()
                .map(|d| crate::data::vocab::local_context::fvar_id(d))
                .collect();
            let gs2: Vec<FVarId> = fvar_ids.into_iter().take(gs_len).collect();
            let mut args = Vec::new();
            let merged: Vec<Option<FVarId>> = gs2
                .into_iter()
                .map(Some)
                .chain(list_bool_merge(bs, &fvars))
                .collect();
            for a in merged {
                match a {
                    Some(v) => args.push(Expr::fvar(v)),
                    None => args.push(crate::meta::imports::mk_fresh_expr_mvar(
                        m,
                        None,
                        MetavarKind::Natural,
                        Name::anonymous(),
                    )?),
                }
            }
            let c = crate::meta::diagnostics::mk_const_with_level_params(m, constr_name)?;
            let e = app_n(c, &args);
            let t = m.infer_type(e.clone())?;
            let mt = crate::meta::tactic_util::exports::get_type(m, mvar2.clone())?;
            m.is_def_eq(t, mt)?;
            crate::meta::imports::mvar_id_assign(m, mvar2.clone(), e)
        })?;
    }
    Ok(())
}

/// `mkThmOrUnsafeDef thm`.
fn mk_thm_or_unsafe_def(m: &mut MetaM<'_>, thm: TheoremVal) -> Declaration {
    let env = m.env();
    let cv = thm.to_constant_val().clone();
    if crate::env::environment::has_unsafe(env.clone(), cv.r#type())
        || crate::env::environment::has_unsafe(env, thm.value())
    {
        Declaration::defn_decl(DefinitionVal::mk(
            cv,
            thm.value().clone(),
            ReducibilityHints::opaque(),
            DefinitionSafety::Unsafe,
            thm.all().clone(),
        ))
    } else {
        Declaration::thm_decl(thm)
    }
}

/// `mkIffOfInductivePropImpl inductVal rel`.
pub fn mk_iff_of_inductive_prop_impl(
    m: &mut MetaM<'_>,
    induct_val: &InductiveVal,
    rel: &Name,
) -> R<()> {
    let constrs: Vec<Name> = induct_val.ctors().iter().cloned().collect();
    let params = usize_of(induct_val.num_params());
    let cv = induct_val.to_constant_val();
    let ty = cv.r#type().clone();
    let univ_names = cv.level_params().clone();
    let univs = List::from_vec(univ_names.iter().map(|n| Level::param(n.clone())).collect());
    let ind_name = cv.name().clone();
    let (thm_ty, shape, existential) = m.forall_telescope_reducing(
        ty,
        false,
        false,
        |m, fvars, body| -> R<(Expr, Vec<Shape>, Expr)> {
            if !crate::data::vocab::expr::is_prop(&body) {
                return throw(m, m!("mk_iff only applies to prop-valued declarations"));
            }
            let lhs = app_n(konst(&ind_name, univs.clone()), fvars);
            let ps: Vec<Expr> = fvars.iter().take(params).cloned().collect();
            let is: Vec<Expr> = fvars.iter().skip(params).cloned().collect();
            let mut shapes = Vec::new();
            let mut rhss = Vec::new();
            for c in &constrs {
                let (s, r) = constr_to_prop(m, &univs, &ps, &is, c)?;
                shapes.push(s);
                rhss.push(r);
            }
            let ex = mk_or_list(&rhss);
            let ex = lambda_fvars(m, fvars, ex)?;
            let iff = app_n(konst(N_IFF.get(), List::nil()), &[lhs, mk_or_list(&rhss)]);
            let t = forall_fvars(m, fvars, iff)?;
            Ok((t, shapes, ex))
        },
    )?;
    trace(m, || m!("Existential form is: ", existential.clone()))?;
    trace(m, || {
        m!("The type of proof of equivalence: ", thm_ty.clone())
    })?;
    let mvar = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(thm_ty.clone()),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let mvar_id = mvar_id_of(&mvar);
    let r = crate::meta::meta_tactic::intro::exports::intros(m, mvar_id)?;
    let (fvars, mvar_id2) = (r.fst().clone(), r.snd().clone());
    let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true);
    let gs = crate::meta::meta_tactic::apply::exports::apply(
        m,
        mvar_id2,
        konst(N_IFF_INTRO.get(), List::nil()),
        cfg,
        lean_types::Option::none(),
    )?;
    let gs: Vec<MVarId> = gs.iter().cloned().collect();
    let [mp, mpr] = gs.as_slice() else {
        return throw(m, m!("failed to split goal"));
    };
    let (mp, mpr) = (mp.clone(), mpr.clone());
    to_cases(m, &mp, &shape)?;
    let r = crate::meta::meta_tactic::intro::exports::intro1(m, mpr)?;
    let (mpr_fvar, mpr2) = (r.fst().clone(), r.snd().clone());
    let gs: Vec<Expr> = fvars
        .iter()
        .take(params)
        .map(|f| Expr::fvar(f.clone()))
        .collect();
    to_inductive(m, &mpr2, &constrs, &gs, &shape, &mpr_fvar)?;
    let proof = m.instantiate_mvars(mvar);
    let thm = TheoremVal::mk(
        ConstantVal::mk(rel.clone(), univ_names.clone(), thm_ty),
        proof,
        List::cons(rel.clone(), List::nil()),
    );
    let decl = mk_thm_or_unsafe_def(m, thm);
    crate::env::add_decl::add_decl(m.core_mut(), decl, false)?;
    let ex_name =
        slean_init::core_data::init::prelude::name_append(ind_name, N_EXISTENTIAL.get().clone());
    let ex_ty = m.infer_type(existential.clone())?;
    let env = m.env();
    let safety = if crate::env::environment::has_unsafe(env.clone(), &ex_ty)
        || crate::env::environment::has_unsafe(env, &existential)
    {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    let defn = DefinitionVal::mk(
        ConstantVal::mk(ex_name.clone(), univ_names, ex_ty),
        existential,
        ReducibilityHints::opaque(),
        safety,
        List::cons(ex_name, List::nil()),
    );
    crate::env::add_decl::add_decl(m.core_mut(), Declaration::defn_decl(defn), false)?;
    Ok(())
}

/// `mkSumOfProducts declName`.
pub fn mk_sum_of_products(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    trace(m, || {
        m!(
            "Generating existential form of ",
            crate::core::rt::message::of_name(decl_name)
        )
    })?;
    let info = get_const_info(m, decl_name)?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return throw(m, m!("Needs to be a definition"));
    };
    let val = val.clone();
    let rel = slean_init::core_data::init::prelude::name_append(
        decl_name.clone(),
        N_EXISTENTIAL_EQUIV.get().clone(),
    );
    mk_iff_of_inductive_prop_impl(m, &val, &rel)
}

// ---------------------------------------------------------------------------------------------
// The tactic quotations

fn dotted(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

fn stx_atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

fn stx_node(info: &SourceInfo, kind: &str, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), dotted(kind), LArray::from_vec(args))
}

/// `` `(tactic| refine ⟨?_,?_⟩) ``, every node and atom at `info` (`SourceInfo.fromRef ref`).
fn refine_pair_stx(info: SourceInfo) -> Syntax {
    let hole = || {
        stx_node(
            &info,
            "Lean.Parser.Term.syntheticHole",
            vec![stx_atom(&info, "?"), stx_atom(&info, "_")],
        )
    };
    let elems = stx_node(&info, "null", vec![hole(), stx_atom(&info, ","), hole()]);
    let ctor = stx_node(
        &info,
        "Lean.Parser.Term.anonymousCtor",
        vec![stx_atom(&info, "⟨"), elems, stx_atom(&info, "⟩")],
    );
    stx_node(
        &info,
        "Lean.Parser.Tactic.refine",
        vec![stx_atom(&info, "refine"), ctor],
    )
}

/// `` `(tactic| constructor!) ``.
fn constructor_bang_stx(info: SourceInfo) -> Syntax {
    let cfg = stx_node(
        &info,
        "Lean.Parser.Tactic.optConfig",
        vec![stx_node(&info, "null", vec![])],
    );
    stx_node(
        &info,
        "Lean.Parser.Tactic.constructorBang",
        vec![stx_atom(&info, "constructor!"), cfg],
    )
}

/// `Term.Context {}` (the default `TermElabM.run` uses).
pub fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    lean_types::lean::elab::term::term_elab_m::Context::mk(
        lean_types::Option::none(),
        List::nil(),
        true,
        true,
        lean_types::Option::none(), // `autoBoundImplicitForbidden := fun _ => false`
        Closure::from_fn(1, |_| lean_obj::Obj::boxed(0)).into_obj(),
        TreeMap::<Name, Name>::empty().into_obj(),
        TreeMap::<Name, Expr>::empty().into_obj(),
        true,
        true,
        false,
        false,
        false,
        false,
        lean_types::Option::none(),
        true,
        false,
        true,
        LArray::new(),
    )
}

/// `(← Term.TermElabM.run <| Tactic.run mvar do Tactic.evalTactic (← stx)).1`, where `stx` is
/// the quotation `mk_stx` builds at the tactic's reference.
fn run_tactic(
    m: &mut MetaM<'_>,
    mvar: &MVarId,
    mk_stx: fn(SourceInfo) -> Syntax,
) -> R<Vec<MVarId>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::monad::{TacticFamily, TermFamily};
    let tac = Closure::from_monadic_fn::<TacticFamily>(0, move |t, _| {
        let r#ref = t.inner_mut().inner_mut().inner().ref_();
        let stx = mk_stx(slean_init::core_data::init::prelude::source_info_from_ref(
            &r#ref, false,
        ));
        crate::tactic::elab::tactic::basic::exports::eval_tactic_export(t, stx)
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    // The goal and the tactic are the closure's captures (spec 003 FR13).
    let x = Closure::from_monadic_fn_with::<TermFamily>(
        vec![mvar.clone().into_obj(), tac.into_obj()],
        0,
        |t, caps, _| {
            crate::tactic::elab::tactic::basic::exports::tactic_run(
                t,
                MVarId::cast_ref(&caps[0]).clone(),
                caps[1].clone(),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    let st = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let r: lean_types::Prod<List<MVarId>, lean_types::lean::elab::term::term_elab_m::TermState> =
        ::lean_obj::retype(crate::elab::term::term_elab_m::term_elab_m_run(
            m,
            x.into_obj(),
            default_term_context(),
            st,
        )?);
    Ok(r.fst().iter().cloned().collect())
}

/// `mvar.existsi es`.
pub fn existsi(m: &mut MetaM<'_>, mvar: MVarId, es: &[Expr]) -> R<MVarId> {
    let mut mv = mvar;
    for e in es {
        let subgoals = run_tactic(m, &mv, refine_pair_stx)?;
        let [sg1, sg2] = &subgoals[..] else {
            return crate::meta::imports::throw_error_meta(m, crate::m!("expected two subgoals"));
        };
        crate::meta::imports::mvar_id_assign(m, sg1.clone(), e.clone())?;
        mv = sg2.clone();
    }
    Ok(mv)
}

/// `splitThenConstructor mvar n`.
pub fn split_then_constructor(m: &mut MetaM<'_>, mvar: MVarId, n: usize) -> R<()> {
    let (mut mvar, mut n) = (mvar, n);
    loop {
        if n == 0 {
            let subgoals = run_tactic(m, &mvar, constructor_bang_stx)?;
            if !subgoals.is_empty() {
                return crate::meta::imports::throw_error_meta(
                    m,
                    crate::m!("expected no subgoals"),
                );
            }
            return Ok(());
        }
        let subgoals = run_tactic(m, &mvar, refine_pair_stx)?;
        let [sg1, sg2] = &subgoals[..] else {
            return crate::meta::imports::throw_error_meta(m, crate::m!("expected two subgoals"));
        };
        let (sg1, sg2) = (sg1.clone(), sg2.clone());
        let subgoals2 = run_tactic(m, &sg1, constructor_bang_stx)?;
        if !subgoals2.is_empty() {
            return crate::meta::imports::throw_error_meta(m, crate::m!("expected no subgoals"));
        }
        mvar = sg2;
        n -= 1;
    }
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.MVarId.existsi",
        boxed
    )]
    pub fn existsi(m: &mut MetaM<'_>, mvar: MVarId, es: List<Expr>) -> R<MVarId> {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::existsi(m, mvar, &es)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.splitThenConstructor",
        boxed
    )]
    pub fn split_then_constructor(m: &mut MetaM<'_>, mvar: MVarId, n: Nat) -> R<()> {
        super::split_then_constructor(m, mvar, n.to_u64().unwrap_or(u64::MAX) as usize)
    }
    use super::*;
    use lean_types::Prod;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.MVarId.nthConstructor",
        boxed
    )]
    pub fn nth_constructor(
        m: &mut MetaM<'_>,
        name: Name,
        idx: Nat,
        expected: lean_types::Option<Nat>,
        goal: MVarId,
    ) -> R<List<MVarId>> {
        let gs = super::nth_constructor(
            m,
            &name,
            usize_of(&idx),
            expected.get().map(usize_of),
            &goal,
        )?;
        Ok(List::from_vec(gs))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.select", boxed)]
    pub fn select(m: &mut MetaM<'_>, i: Nat, n: Nat, goal: MVarId) -> R<MVarId> {
        super::select(m, usize_of(&i), usize_of(&n), &goal)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.compactRelation")]
    pub fn compact_relation(
        bs: List<Expr>,
        as_ps: List<Prod<Expr, Expr>>,
    ) -> Prod<List<lean_types::Option<Expr>>, Prod<List<Prod<Expr, Expr>>, Obj>> {
        let (bs2, as_ps2, subst) = super::compact_relation(
            bs.iter().cloned().collect(),
            as_ps
                .iter()
                .map(|p| (p.fst().clone(), p.snd().clone()))
                .collect(),
        );
        // The substitution is the closure's capture (spec 003 FR13).
        let subst = LArray::from_vec(subst.into_iter().map(|(b, a)| Prod::new(b, a)).collect());
        let f = Closure::from_fn_with(vec![subst.into_obj()], 1, |caps, args: Vec<Obj>| {
            let subst: Vec<(Expr, Expr)> = LArray::<Prod<Expr, Expr>>::cast_ref(&caps[0])
                .iter()
                .map(|p| (p.fst().clone(), p.snd().clone()))
                .collect();
            let e = Expr::from_obj(args[0].clone());
            apply_subst(&subst, &e).into_obj()
        });
        Prod::new(
            List::from_vec(
                bs2.into_iter()
                    .map(lean_types::Option::from_option)
                    .collect(),
            ),
            Prod::new(
                List::from_vec(as_ps2.into_iter().map(|(a, b)| Prod::new(a, b)).collect()),
                f.into_obj(),
            ),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.updateLambdaBinderInfoD!"
    )]
    pub fn update_lambda_binder_info_d_bang(e: Expr) -> Expr {
        super::update_lambda_binder_info_d(&e)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.mkExistsList",
        boxed
    )]
    pub fn mk_exists_list(m: &mut MetaM<'_>, args: List<Expr>, inner: Expr) -> R<Expr> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        super::mk_exists_list(m, &args, &inner)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.mkOpList", boxed)]
    pub fn mk_op_list(op: Expr, empty: &Expr, es: List<Expr>) -> Expr {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::mk_op_list(&op, empty, &es)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.mkAndList")]
    pub fn mk_and_list(es: List<Expr>) -> Expr {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::mk_and_list(&es)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.mkOrList")]
    pub fn mk_or_list(es: List<Expr>) -> Expr {
        let es: Vec<Expr> = es.iter().cloned().collect();
        super::mk_or_list(&es)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.List.init", erased = [0], red_arg(x1))]
    pub fn init(l: List<Obj>) -> List<Obj> {
        let v: Vec<Obj> = l.iter().cloned().collect();
        List::from_vec(super::init(&v))
    }
    /// `univs` is borrowed in v4.37's compiled signature and owned before.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.constrToProp",
        boxed,
        types(x0 = "lean_types::List<lean_types::lean::level::Level>")
    )]
    pub fn constr_to_prop(
        m: &mut MetaM<'_>,
        univs: impl std::borrow::Borrow<List<Level>>,
        params: List<Expr>,
        idxs: List<Expr>,
        c: Name,
    ) -> R<Prod<LShape, Expr>> {
        let ps: Vec<Expr> = params.iter().cloned().collect();
        let is: Vec<Expr> = idxs.iter().cloned().collect();
        let (s, e) = super::constr_to_prop(m, univs.borrow(), &ps, &is, &c)?;
        Ok(Prod::new(shape_to_lean(&s), e))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.toCases",
        boxed,
        types(ret = "()")
    )]
    pub fn to_cases(m: &mut MetaM<'_>, mvar: MVarId, shape: List<LShape>) -> R<Obj> {
        let s: Vec<Shape> = shape.iter().map(shape_of_lean).collect();
        super::to_cases(m, &mvar, &s)?;
        Ok(Obj::boxed(0))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.nCasesSum", boxed)]
    pub fn n_cases_sum(
        m: &mut MetaM<'_>,
        n: &Nat,
        mvar: MVarId,
        h: FVarId,
    ) -> R<List<Prod<FVarId, MVarId>>> {
        let r = super::n_cases_sum(m, usize_of(n), &mvar, &h)?;
        Ok(List::from_vec(
            r.into_iter().map(|(a, b)| Prod::new(a, b)).collect(),
        ))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.nCasesProd",
        boxed
    )]
    pub fn n_cases_prod(
        m: &mut MetaM<'_>,
        n: &Nat,
        mvar: MVarId,
        h: FVarId,
    ) -> R<Prod<MVarId, List<FVarId>>> {
        let (mv, fs) = super::n_cases_prod(m, usize_of(n), &mvar, &h)?;
        Ok(Prod::new(mv, List::from_vec(fs)))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.listBoolMerge", erased = [0], red_arg(x1, x2))]
    pub fn list_bool_merge(
        bs: List<lean_types::Boxed<bool>>,
        ys: List<Obj>,
    ) -> List<lean_types::Option<Obj>> {
        let bs: Vec<bool> = bs.iter().map(|b| b.get()).collect();
        let ys: Vec<Obj> = ys.iter().cloned().collect();
        List::from_vec(
            super::list_bool_merge(&bs, &ys)
                .into_iter()
                .map(lean_types::Option::from_option)
                .collect(),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.toInductive",
        boxed,
        types(ret = "()")
    )]
    pub fn to_inductive(
        m: &mut MetaM<'_>,
        mvar: MVarId,
        cs: List<Name>,
        gs: List<Expr>,
        s: List<LShape>,
        h: FVarId,
    ) -> R<Obj> {
        let cs: Vec<Name> = cs.iter().cloned().collect();
        let gs: Vec<Expr> = gs.iter().cloned().collect();
        let s: Vec<Shape> = s.iter().map(shape_of_lean).collect();
        super::to_inductive(m, &mvar, &cs, &gs, &s, &h)?;
        Ok(Obj::boxed(0))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.mkIffOfInductivePropImpl",
        boxed,
        types(ret = "()")
    )]
    pub fn mk_iff_of_inductive_prop_impl(
        m: &mut MetaM<'_>,
        induct_val: InductiveVal,
        rel: Name,
    ) -> R<Obj> {
        super::mk_iff_of_inductive_prop_impl(m, &induct_val, &rel)?;
        Ok(Obj::boxed(0))
    }
    #[lean_obj::lean_export("Lean.Meta.mkSumOfProducts", boxed, types(ret = "()"))]
    pub fn mk_sum_of_products(m: &mut MetaM<'_>, decl_name: Name) -> R<Obj> {
        super::mk_sum_of_products(m, &decl_name)?;
        Ok(Obj::boxed(0))
    }
}
