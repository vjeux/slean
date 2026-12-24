//! `Lean.Meta.IndPredBelow` (`Lean/Meta/IndPredBelow.lean`): the `below` inductive predicates and
//! `brecOn` theorems of inductive predicates, for structural recursion over them.

use crate::core::rt::message::of_name;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::data::panic::elem;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::constructions::{add_decl, get_const_info_induct, get_const_info_rec};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi, ConstructorVal, ConstructorValApi, Declaration, InductiveType,
    InductiveTypeApi, InductiveValApi, RecursorValApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
use lean_types::prelude::*;
use slean_rt::containers::name::fvar_cmp;
use std::collections::HashMap;

names! {
    IND_PRED_BELOW = "Meta.IndPredBelow";
    pub(crate) IH = "ih";
    F = "F";
    REC = "rec";
    BELOW = "below";
    BREC_ON = "brecOn";
    IND_PRED_BELOW_MATCH = "Meta.IndPredBelow.match";
    pub(crate) H = "h";
    MATCH = "match";
    UNIT_UNIT = "Unit.unit";
}

/// `IndPredBelow.Context`.
pub struct Ctx {
    level_params: List<Name>,
    large_elim: bool,
    params: Vec<Expr>,
    motives: Vec<Expr>,
    motive_to_idx: HashMap<FVarId, usize>,
    minors: Vec<Expr>,
    rec_names: Vec<Name>,
    below_names: Vec<Name>,
    brec_on_names: Vec<Name>,
}

impl Ctx {
    fn level_args(&self) -> List<Level> {
        list(
            vec_of(&self.level_params)
                .into_iter()
                .map(Level::param)
                .collect(),
        )
    }
}

impl Ctx {
    /// `ctx.motiveToIdx.get! f`.
    fn motive_idx(&self, f: &FVarId) -> usize {
        let i = self.motive_to_idx.get(f).copied();
        i.unwrap_or_else(|| crate::compiler_ir::tree_map_get_bang_missing(0))
    }

    /// `ctx.belowNames[i]!`.
    fn below_name(&self, i: usize) -> Name {
        elem(&self.below_names, i, Name::anonymous)
    }
}

fn get_forall_body(e: &Expr) -> &Expr {
    let mut e = e;
    while let ExprView::ForallE { body, .. } = e.view() {
        e = body;
    }
    e
}

/// `isIH type ctx`.
fn is_ih(ty: &Expr, cx: &Ctx) -> Option<usize> {
    match get_app_fn(get_forall_body(ty)).view() {
        ExprView::Fvar { fvar_id } => cx.motive_to_idx.get(fvar_id).copied(),
        _ => None,
    }
}

/// `mkBelowAppOfIdx i ctx`.
fn mk_below_app_of_idx(i: usize, cx: &Ctx) -> Expr {
    let c = Expr::r#const(
        cx.below_names
            .get(i)
            .cloned()
            .unwrap_or_else(crate::meta_match::names::anonymous),
        cx.level_args(),
    );
    mk_app_n(mk_app_n(c, &cx.params), &cx.motives)
}

/// `ihTypeToBelowType e ctx`.
fn ih_type_to_below_type(e: &Expr, cx: &Ctx) -> Expr {
    match e.view() {
        ExprView::Fvar { fvar_id } => mk_below_app_of_idx(cx.motive_idx(fvar_id), cx),
        ExprView::App { r#fn, arg } => Expr::app(ih_type_to_below_type(r#fn, cx), arg.clone()),
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            binder_type.clone(),
            ih_type_to_below_type(body, cx),
            binder_info.clone(),
        ),
        _ => crate::data::panic::unreachable_at(
            default_expr(),
            "Lean.Meta.IndPredBelow",
            "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.ihTypeToBelowType",
            75,
            10,
        ),
    }
}

/// `toImplicit e`: every binder but the last made implicit.
fn to_implicit(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } if matches!(body.view(), ExprView::ForallE { .. }) => {
            crate::data::vocab::expr_odb::more_entries::update_forall_bang_impl(
                e.clone(),
                BinderInfo::Implicit,
                binder_type.clone(),
                to_implicit(body),
            )
        }
        _ => e.clone(),
    }
}

fn fvar_user_name(m: &mut MetaM<'_>, x: &Expr) -> R<Name> {
    let d = m.get_fvar_local_decl(x)?;
    Ok(local_decl_user_name(&d))
}

fn fresh_user_name(m: &mut MetaM<'_>, n: &Name) -> R<Name> {
    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), n.clone())
}

/// `mkBelowInductive.go minorArgs body i vars`.
fn mk_below_inductive_go(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    minor_args: &[Expr],
    body: &Expr,
    i: usize,
    vars: Vec<Expr>,
) -> R<Expr> {
    if let Some(a) = minor_args.get(i) {
        let ty = infer_type(m, a)?;
        if is_ih(&ty, cx).is_some() {
            let n = fresh_user_name(m, IH.get())?;
            with_local_decl_d(m, n, ih_type_to_below_type(&ty, cx), |m, below| {
                let mut vars = vars;
                vars.push(below);
                vars.push(a.clone());
                mk_below_inductive_go(m, cx, minor_args, body, i + 1, vars)
            })
        } else {
            let mut vars = vars;
            vars.push(a.clone());
            mk_below_inductive_go(m, cx, minor_args, body, i + 1, vars)
        }
    } else {
        mk_forall_fvars(m, &vars, ih_type_to_below_type(body, cx))
    }
}

/// `mkBelowInductive motiveIdx minorIdx ctx`.
fn mk_below_inductive(
    m: &mut MetaM<'_>,
    motive_idx: usize,
    minor_idx: usize,
    cx: &Ctx,
) -> R<(usize, InductiveType)> {
    let motive = elem(&cx.motives, motive_idx, default_expr);
    let motive_type = infer_type(m, &motive)?;
    let name = cx.below_name(motive_idx);
    let mut params_and_motives = cx.params.clone();
    params_and_motives.extend(cx.motives.iter().cloned());
    let ty = mk_forall_fvars(m, &params_and_motives, to_implicit(&motive_type))?;
    let mut minor_idx = minor_idx;
    let mut ctors = Vec::new();
    while minor_idx < cx.minors.len() {
        let minor = cx.minors[minor_idx].clone();
        let minor_name = fvar_user_name(m, &minor)?;
        let minor_type = infer_type(m, &minor)?;
        if *get_app_fn(get_forall_body(&minor_type)) != motive {
            break;
        }
        let ctor_name = name_append(&name, &minor_name);
        let ctor_type = m.forall_telescope(minor_type, false, |m, minor_args, body| {
            mk_below_inductive_go(m, cx, minor_args, &body, 0, params_and_motives.clone())
        })?;
        ctors.push(lean_types::lean::declaration::Constructor::mk(
            ctor_name, ctor_type,
        ));
        minor_idx += 1;
    }
    Ok((minor_idx, InductiveType::mk(name, ty, list(ctors))))
}

/// `mkBelowInductives ctx`.
fn mk_below_inductives(m: &mut MetaM<'_>, cx: &Ctx) -> R<()> {
    let mut minor_idx = 0;
    let mut inducts = Vec::new();
    for i in 0..cx.motives.len() {
        let (new_idx, ind) = mk_below_inductive(m, i, minor_idx, cx)?;
        inducts.push(ind);
        minor_idx = new_idx;
    }
    let nparams = cx.params.len() + cx.motives.len();
    add_decl(
        m,
        Declaration::induct_decl(cx.level_params.clone(), nat(nparams), list(inducts), false),
    )?;
    for b in &cx.below_names {
        crate::meta_match::constructions::cases_on::mk_cases_on(m, b)?;
    }
    Ok(())
}

/// `withBRecOnArgs.go.go2 j vars args`.
#[allow(clippy::too_many_arguments)]
fn with_b_rec_on_args_go2(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    new_minors: &[Expr],
    below_ctor_name: &Name,
    minor_args: &[Expr],
    j: usize,
    vars: Vec<Expr>,
    args: Vec<Expr>,
) -> R<Expr> {
    if let Some(a) = minor_args.get(j) {
        let ty = infer_type(m, a)?;
        if let Some(i2) = is_ih(&ty, cx) {
            let n = fresh_user_name(m, IH.get())?;
            return with_local_decl_d(m, n, ih_type_to_below_type(&ty, cx), |m, new_ih| {
                let proof = m.forall_telescope(ty.clone(), false, |m, args, body| {
                    let minor = elem(new_minors, i2, default_expr);
                    let f = crate::data::vocab::expr3::update_fn(body.clone(), &minor);
                    let proof = Expr::app(f, mk_app_n(new_ih.clone(), args));
                    mk_lambda_fvars(m, args, proof)
                })?;
                let mut vars = vars;
                vars.push(new_ih.clone());
                let mut args = args;
                args.push(new_ih);
                args.push(proof);
                with_b_rec_on_args_go2(
                    m,
                    cx,
                    new_minors,
                    below_ctor_name,
                    minor_args,
                    j + 1,
                    vars,
                    args,
                )
            });
        }
        let mut vars = vars;
        vars.push(a.clone());
        let mut args = args;
        args.push(a.clone());
        with_b_rec_on_args_go2(
            m,
            cx,
            new_minors,
            below_ctor_name,
            minor_args,
            j + 1,
            vars,
            args,
        )
    } else {
        let below_ctor = Expr::r#const(below_ctor_name.clone(), cx.level_args());
        let proof = mk_app_n(
            mk_app_n(mk_app_n(below_ctor, &cx.params), &cx.motives),
            &args,
        );
        mk_lambda_fvars(m, &vars, proof)
    }
}

/// `withBRecOnArgs.go i newMinors`.
fn with_b_rec_on_args_go(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    i: usize,
    new_minors: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<()>,
) -> R<()> {
    if let Some(motive) = cx.motives.get(i) {
        let motive_type = infer_type(m, motive)?;
        let ty = m.forall_telescope(motive_type, false, |m, majors, _| {
            let t = mk_arrow(
                m,
                mk_app_n(mk_below_app_of_idx(i, cx), majors),
                mk_app_n(motive.clone(), majors),
            )?;
            mk_forall_fvars(m, majors, t)
        })?;
        return with_local_decl_d(m, append_index_after(F.get(), i + 1), ty, |m, minor| {
            let mut nm = new_minors;
            nm.push(minor);
            with_b_rec_on_args_go(m, cx, i + 1, nm, k)
        });
    }
    let rec_motives: Vec<Expr> = (0..cx.motives.len())
        .map(|i| mk_below_app_of_idx(i, cx))
        .collect();
    let mut rec_minors = Vec::new();
    for minor in &cx.minors {
        let minor_type = infer_type(m, minor)?;
        let i = cx.motive_idx(&fvar_id_of(get_app_fn(get_forall_body(&minor_type))));
        let name = fvar_user_name(m, minor)?;
        let below_ctor_name = name_append(&cx.below_name(i), &name);
        let expr = m.forall_telescope(minor_type, false, |m, minor_args, _| {
            with_b_rec_on_args_go2(
                m,
                cx,
                &new_minors,
                &below_ctor_name,
                minor_args,
                0,
                Vec::new(),
                Vec::new(),
            )
        })?;
        rec_minors.push(expr);
    }
    let mut proof_args = cx.params.clone();
    proof_args.extend(rec_motives);
    proof_args.extend(rec_minors);
    k(m, new_minors, proof_args)
}

/// `withBRecOnArgs k ctx`: the `F_i` hypotheses, and the arguments of the recursors proving the
/// `below`s.
fn with_b_rec_on_args(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<()>,
) -> R<()> {
    with_b_rec_on_args_go(m, cx, 0, Vec::new(), k)
}

/// `mkBRecOn ctx`: the `brecOn` theorems.
fn mk_b_rec_on(m: &mut MetaM<'_>, cx: &Ctx) -> R<()> {
    with_b_rec_on_args(m, cx, &mut |m, new_minors, proof_args| {
        let mut lparams: Vec<Level> = vec_of(&cx.level_params)
            .into_iter()
            .map(Level::param)
            .collect();
        if cx.large_elim {
            lparams.insert(0, Level::zero());
        }
        let lparams = list(lparams);
        for i in 0..cx.motives.len() {
            let motive = cx.motives[i].clone();
            let motive_type = infer_type(m, &motive)?;
            m.forall_telescope(motive_type, false, |m, majors, _| {
                let ctx = m.context().clone();
                let mut lctx = ctx.lctx().clone();
                for var in &majors[..majors.len().saturating_sub(1)] {
                    lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                        lctx,
                        fvar_id_of(var),
                        BinderInfo::Implicit,
                    );
                }
                m.with_meta_ctx(&ctx.with_lctx(lctx), |m| {
                    let rec_app = mk_app_n(
                        mk_app_n(
                            Expr::r#const(elem(&cx.rec_names, i, Name::anonymous), lparams.clone()),
                            &proof_args,
                        ),
                        majors,
                    );
                    let proof = Expr::app(
                        mk_app_n(elem(&new_minors, i, default_expr), majors),
                        rec_app,
                    );
                    let ty = mk_app_n(motive.clone(), majors);
                    let mut vars = cx.params.clone();
                    vars.extend(cx.motives.iter().cloned());
                    vars.extend(majors.iter().cloned());
                    vars.extend(new_minors.iter().cloned());
                    let proof = mk_lambda_fvars(m, &vars, proof)?;
                    let ty = mk_forall_fvars(m, &vars, ty)?;
                    let name = elem(&cx.brec_on_names, i, Name::anonymous);
                    add_decl(
                        m,
                        Declaration::thm_decl(TheoremVal::mk(
                            ConstantVal::mk(name.clone(), cx.level_params.clone(), ty),
                            proof,
                            List::cons(name, List::nil()),
                        )),
                    )
                })
            })?;
        }
        Ok(())
    })
}

fn suffixed(all: &[Name], num_nested: usize, suffix: &Name) -> Vec<Name> {
    let mut v: Vec<Name> = all.iter().map(|n| name_append(n, suffix)).collect();
    let head = name_append(&all[0], suffix);
    for i in 1..=num_nested {
        v.push(append_index_after(&head, i));
    }
    v
}

/// `mkBelow indName`: the `below` predicates and `brecOn` theorems of an inductive predicate.
pub fn mk_below(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    let msg_name = ind_name.clone();
    with_trace_node(
        m,
        IND_PRED_BELOW.get(),
        default_trace_result,
        move |_, _| Ok(m!(of_name(&msg_name))),
        |m| {
            if !crate::meta::basic_misc::exports::is_inductive_predicate(m, ind_name.clone())? {
                return Ok(());
            }
            let ind_val = get_const_info_induct(m, ind_name)?;
            if ind_val.is_unsafe() || !ind_val.is_rec() {
                return Ok(());
            }
            let level_params = ind_val.to_constant_val().level_params().clone();
            let rec_val = get_const_info_rec(m, &name_append(ind_name, REC.get()))?;
            let large_elim = rec_val.to_constant_val().level_params().len() > level_params.len();
            let t = if large_elim {
                let c = rec_val.to_constant_val();
                crate::meta::level_params::exports::instantiate_level_params(
                    c.r#type(),
                    c.level_params().clone(),
                    List::cons(Level::zero(), List::nil()),
                )
            } else {
                rec_val.to_constant_val().r#type().clone()
            };
            let np = small(rec_val.num_params());
            let nmot = small(rec_val.num_motives());
            let n = np + nmot + small(rec_val.num_minors());
            m.forall_telescope_reducing_aux(t, Some(n), false, false, |m, as_, _| {
                let params = as_[..np.min(as_.len())].to_vec();
                let motives = as_[np.min(as_.len())..(np + nmot).min(as_.len())].to_vec();
                let minors = as_[(np + nmot).min(as_.len())..].to_vec();
                let motive_to_idx: HashMap<FVarId, usize> = motives
                    .iter()
                    .enumerate()
                    .map(|(i, e)| (fvar_id_of(e), i))
                    .collect();
                let all = vec_of(ind_val.all());
                let nn = small(ind_val.num_nested());
                let cx = Ctx {
                    level_params: level_params.clone(),
                    large_elim,
                    params,
                    motives,
                    motive_to_idx,
                    minors,
                    rec_names: suffixed(&all, nn, REC.get()),
                    below_names: suffixed(&all, nn, BELOW.get()),
                    brec_on_names: suffixed(&all, nn, BREC_ON.get()),
                };
                mk_below_inductives(m, &cx)?;
                mk_b_rec_on(m, &cx)
            })
        },
        true,
        "",
    )
}

/// `belowRecIndices val paramCount`: for each inductive-hypothesis field of a `below`
/// constructor, the motive index and the index of the field it is about.
pub fn below_rec_indices(
    m: &mut MetaM<'_>,
    val: &ConstructorVal,
    param_count: usize,
) -> R<Vec<(usize, usize)>> {
    let np = small(val.num_params());
    m.forall_telescope(
        val.to_constant_val().r#type().clone(),
        false,
        |m, vars, _| {
            let motives = vars[param_count.min(vars.len())..np.min(vars.len())].to_vec();
            let mut out = Vec::new();
            for e in &vars[np.min(vars.len())..] {
                let ty = infer_type(m, e)?;
                let ExprView::App { r#fn: f, arg: a } = get_forall_body(&ty).view() else {
                    continue;
                };
                let a = get_app_fn(a);
                if !is_fvar(a) {
                    continue;
                }
                let f = get_app_fn(f);
                if !is_fvar(f) {
                    continue;
                }
                let Some(motive_idx) = motives.iter().position(|x| x == f) else {
                    continue;
                };
                let a_idx = vars.iter().position(|x| x == a).unwrap_or(vars.len());
                out.push((motive_idx, a_idx.saturating_sub(np)));
            }
            Ok(out)
        },
    )
}

/// `NewDecl`: a local declaration a `below` pattern introduces.
enum NewDecl {
    Below(
        lean_types::lean::local_context::LocalDecl,
        Name,
        Vec<FVarId>,
    ),
    Motive(
        lean_types::lean::local_context::LocalDecl,
        usize,
        Vec<FVarId>,
    ),
}

impl NewDecl {
    fn get_decl(&self) -> &lean_types::lean::local_context::LocalDecl {
        match self {
            NewDecl::Below(d, _, _) | NewDecl::Motive(d, _, _) => d,
        }
    }

    /// `instToMessageDataNewDecl`.
    fn to_message_data(&self) -> lean_types::lean::message::MessageData {
        let vars = |vs: &[FVarId]| of_expr_list(&vs.iter().map(mk_fvar).collect::<Vec<_>>());
        match self {
            NewDecl::Below(d, n, vs) => {
                m!("Below: ", local_decl_to_expr(d), ", ", n, ", ", vars(vs))
            }
            NewDecl::Motive(d, i, vs) => {
                m!("Motive: ", local_decl_to_expr(d), ", ", *i, ", ", vars(vs))
            }
        }
    }
}

/// `collectDirectVarsInPattern p`.
fn collect_direct_vars_in_pattern(
    p: &lean_types::lean::meta::r#match::basic::Pattern,
) -> Vec<FVarId> {
    use lean_types::lean::meta::r#match::basic::PatternView;
    let mut a = Vec::new();
    let mut p = p.clone();
    loop {
        match p.view() {
            PatternView::Var { fvar_id } => {
                a.push(fvar_id.clone());
                return a;
            }
            PatternView::As { var_id, p: p2, .. } => {
                a.push(var_id.clone());
                let p2 = p2.clone();
                p = p2;
            }
            _ => return a,
        }
    }
}

struct BelowMatcherCx<'c> {
    below_params: &'c [Expr],
    nreal_params: usize,
}

/// `mkBelowMatcher.toBelowType belowIndName h`.
fn to_below_type(
    m: &mut MetaM<'_>,
    bx: &BelowMatcherCx<'_>,
    below_ind_name: &Name,
    h: &Expr,
) -> R<Expr> {
    let ty = infer_type(m, h)?;
    m.forall_telescope_reducing(ty.clone(), false, true, |m, more_vars, body| {
        let f = get_app_fn(&body).clone();
        let args = get_app_args(&body);
        let ExprView::Const { decl_name: nm, us } = f.view() else {
            return throw_error(m, m!("expected constant application at ", ty));
        };
        let (nm, us) = (nm.clone(), us.clone());
        let ind = get_const_info_induct(m, &nm)?;
        let tgt = mk_app_n(Expr::r#const(below_ind_name.clone(), us), bx.below_params);
        let tgt = mk_app_n(tgt, &args[small(ind.num_params()).min(args.len())..]);
        let tgt = Expr::app(tgt, mk_app_n(h.clone(), more_vars));
        mk_forall_fvars(m, more_vars, tgt)
    })
}

type Pattern = lean_types::lean::meta::r#match::basic::Pattern;

/// `mkBelowMatcher.convertToBelow belowIndName originalPattern var?`.
fn convert_to_below(
    m: &mut MetaM<'_>,
    bx: &BelowMatcherCx<'_>,
    decls: &mut Vec<NewDecl>,
    below_ind_name: &Name,
    original_pattern: &Pattern,
    var_q: Option<&Expr>,
) -> R<(Pattern, Pattern)> {
    use crate::meta_match::match_::basic::pattern_to_expr;
    use lean_types::lean::meta::r#match::basic::{PatternApi, PatternView};
    match original_pattern.view() {
        PatternView::Ctor {
            ctor_name,
            us,
            fields,
            ..
        } => {
            let (ctor_name, us, fields) = (ctor_name.clone(), us.clone(), vec_of(fields));
            let op = original_pattern.clone();
            let bn = below_ind_name.clone();
            with_trace_node(
                m,
                IND_PRED_BELOW_MATCH.get(),
                default_trace_result,
                move |m, _| {
                    let e = pattern_to_expr(m, &op, false)?;
                    Ok(m!("pattern ", e, " to ", bn))
                },
                |m| {
                    let ctor_info =
                        crate::meta_match::constructions::get_const_info_ctor(m, &ctor_name)?;
                    let short_ctor_name =
                        slean_init::core_data::init::meta::defs::name_replace_prefix(
                            ctor_name.clone(),
                            ctor_info.induct(),
                            &crate::meta_match::names::anonymous(),
                        );
                    let below_ctor = crate::meta_match::constructions::get_const_info_ctor(
                        m,
                        &name_append(below_ind_name, &short_ctor_name),
                    )?;
                    let bc = below_ctor.to_constant_val().clone();
                    let ty = crate::meta::level_params::exports::instantiate_level_params(
                        bc.r#type(),
                        bc.level_params().clone(),
                        us.clone(),
                    );
                    let mut field_exprs = Vec::new();
                    for f in &fields {
                        field_exprs.push(pattern_to_expr(m, f, false)?);
                    }
                    trace(m, IND_PRED_BELOW_MATCH.get(), || {
                        m!(
                            "instantiate ",
                            ty,
                            " with ",
                            of_expr_list(bx.below_params),
                            " ",
                            of_expr_list(&field_exprs),
                            "}"
                        )
                    })?;
                    let ty = crate::meta::basic_misc::exports::instantiate_forall(
                        m,
                        ty,
                        &larray(bx.below_params),
                    )?;
                    let ty = crate::meta::basic_misc::exports::instantiate_forall(
                        m,
                        ty,
                        &larray(&field_exprs),
                    )?;
                    let rec_idxs = below_rec_indices(m, &below_ctor, bx.nreal_params)?;
                    trace(m, IND_PRED_BELOW_MATCH.get(), || {
                        let l: Vec<lean_types::lean::message::MessageData> = rec_idxs
                            .iter()
                            .map(|(a, b)| {
                                use crate::core::rt::views::Format;
                                let line = crate::core::rt::message::of_format(Format::line());
                                crate::data::vocab::message::message_paren(m!(*a, ",", line, *b))
                            })
                            .collect();
                        m!("rec indices ", of_const_name(bc.name()), " ", of_list(l))
                    })?;
                    m.forall_telescope(ty, false, |m, vars, _| {
                        let mut below_fields = fields.clone();
                        let mut i = 0;
                        while i < vars.len() {
                            let var = &vars[i];
                            let var_type = infer_type(m, var)?;
                            let body = get_forall_body(&var_type);
                            let below_ind = const_name(get_app_fn(body))
                                .cloned()
                                .unwrap_or_else(crate::meta_match::names::anonymous);
                            let (motive_idx, real_idx) =
                                rec_idxs.get(i / 2).copied().unwrap_or((0, 0));
                            trace_m(m, IND_PRED_BELOW_MATCH.get(), |m| {
                                let fm = crate::meta_match::match_::basic::pattern_to_message_data(
                                    &below_fields[real_idx],
                                );
                                let _ = m;
                                Ok(m!("transform ", var, " to ", real_idx, ", ", fm))
                            })?;
                            let field = below_fields.get(real_idx).cloned().expect("field");
                            let (pred_pattern, below_pattern) =
                                convert_to_below(m, bx, decls, &below_ind, &field, Some(var))?;
                            below_fields[real_idx] = pred_pattern.clone();
                            let local_decl = m.get_fvar_local_decl(&vars[i + 1])?;
                            decls.push(NewDecl::Motive(
                                local_decl,
                                motive_idx,
                                collect_direct_vars_in_pattern(&pred_pattern),
                            ));
                            below_fields.push(below_pattern);
                            below_fields.push(Pattern::var(fvar_id_of(&vars[i + 1])));
                            i += 2;
                        }
                        let ctor = Pattern::ctor(
                            bc.name().clone(),
                            us.clone(),
                            list(bx.below_params.to_vec()),
                            list(below_fields),
                        );
                        let ctor_expr = pattern_to_expr(m, original_pattern, false)?;
                        Ok((Pattern::inaccessible(ctor_expr), ctor))
                    })
                },
                true,
                "",
            )
        }
        PatternView::As { var_id, p, h_id } => {
            let (var_id, p, h_id) = (var_id.clone(), p.clone(), h_id.clone());
            let (pred_pattern, below_pattern) =
                convert_to_below(m, bx, decls, below_ind_name, &p, var_q)?;
            Ok((Pattern::r#as(var_id, pred_pattern, h_id), below_pattern))
        }
        _ => {
            let old_h = pattern_to_expr(m, original_pattern, false)?;
            if let Some(var) = var_q {
                let local_decl = m.get_fvar_local_decl(var)?;
                decls.push(NewDecl::Below(
                    local_decl,
                    below_ind_name.clone(),
                    collect_direct_vars_in_pattern(original_pattern),
                ));
                return Ok((original_pattern.clone(), Pattern::var(fvar_id_of(var))));
            }
            let tgt_type = to_below_type(m, bx, below_ind_name, &old_h)?;
            let n = fresh_user_name(m, H.get())?;
            with_local_decl_d(m, n, tgt_type, |m, new_h| {
                let local_decl = m.get_fvar_local_decl(&new_h)?;
                decls.push(NewDecl::Below(
                    local_decl,
                    below_ind_name.clone(),
                    collect_direct_vars_in_pattern(original_pattern),
                ));
                Ok((original_pattern.clone(), Pattern::var(fvar_id_of(&new_h))))
            })
        }
    }
}

/// `mkBelowMatcher.addBelowPattern indName idx lhs`.
fn add_below_pattern(
    m: &mut MetaM<'_>,
    bx: &BelowMatcherCx<'_>,
    ind_name: &Name,
    idx: usize,
    lhs: &lean_types::lean::meta::r#match::basic::AltLHS,
) -> R<(lean_types::lean::meta::r#match::basic::AltLHS, Vec<NewDecl>)> {
    use lean_types::lean::meta::r#match::basic::AltLHSApi;
    let fdecls = vec_of(lhs.fvar_decls());
    m.with_existing_local_decls(&fdecls, |m| {
        let pats = vec_of(lhs.patterns());
        let prev_patterns = pats[..idx.min(pats.len())].to_vec();
        let Some((original_pattern, more_patterns)) = pats.get(idx..).and_then(|s| s.split_first())
        else {
            return throw_error(m, m!("invalid amount of patterns"));
        };
        let mut decls = Vec::new();
        let (pred_pattern, below_pattern) =
            convert_to_below(m, bx, &mut decls, ind_name, original_pattern, None)?;
        let local_decls: Vec<_> = decls.iter().map(|d| d.get_decl().clone()).collect();
        // `withExistingLocalDecls localDecls do`: the new declarations are in scope (and their
        // local instances checked, which can take fresh names) for the rest.
        m.with_existing_local_decls(&local_decls, |_| {
            let mut patterns = prev_patterns;
            patterns.push(pred_pattern);
            patterns.push(below_pattern);
            patterns.extend(more_patterns.iter().cloned());
            let mut all_decls = fdecls.clone();
            all_decls.extend(local_decls.iter().cloned());
            Ok((
                lhs.clone()
                    .with_patterns(list(patterns))
                    .with_fvar_decls(list(all_decls)),
                decls,
            ))
        })
    })
}

fn rc_insert_below(
    rc: lean_types::lean::meta::ind_pred_below::RecursionContext,
    v: &FVarId,
    n: &Name,
    e: &Expr,
) -> lean_types::lean::meta::ind_pred_below::RecursionContext {
    use lean_types::lean::meta::ind_pred_below::RecursionContextApi;
    use slean_rt::containers::TreeMapExt;
    type M =
        lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, lean_types::Prod<Name, Expr>>;
    let mp: M = lean_obj::Value::from_obj(rc.belows().clone());
    let mp = mp.insert(fvar_cmp, v.clone(), pair(n.clone(), e.clone()));
    rc.with_belows(lean_obj::Value::into_obj(mp))
}

fn rc_insert_motive(
    rc: lean_types::lean::meta::ind_pred_below::RecursionContext,
    v: &FVarId,
    i: usize,
    e: &Expr,
) -> lean_types::lean::meta::ind_pred_below::RecursionContext {
    use lean_types::lean::meta::ind_pred_below::RecursionContextApi;
    use slean_rt::containers::TreeMapExt;
    type M =
        lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, lean_types::Prod<Nat, Expr>>;
    let mp: M = lean_obj::Value::from_obj(rc.motives().clone());
    let mp = mp.insert(fvar_cmp, v.clone(), pair(nat(i), e.clone()));
    rc.with_motives(lean_obj::Value::into_obj(mp))
}

fn rc_get_below(
    rc: &lean_types::lean::meta::ind_pred_below::RecursionContext,
    v: &FVarId,
) -> Option<(Name, Expr)> {
    use lean_types::lean::meta::ind_pred_below::RecursionContextApi;
    use slean_rt::containers::TreeMapExt;
    type M =
        lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, lean_types::Prod<Name, Expr>>;
    let mp: M = lean_obj::Value::from_obj(rc.belows().clone());
    mp.get(fvar_cmp, v)
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

/// `mkBelowMatcher.addVars j vars k`.
fn add_vars(
    m: &mut MetaM<'_>,
    bx: &BelowMatcherCx<'_>,
    adds: &[(usize, Name)],
    j: usize,
    vars: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<Expr>,
) -> R<Expr> {
    if let Some((i, below_ind_name)) = adds.get(j) {
        let ty = to_below_type(
            m,
            bx,
            below_ind_name,
            &vars.get(*i).cloned().unwrap_or_else(default_expr),
        )?;
        with_local_decl_d(m, BELOW.get().clone(), ty, |m, var| {
            let mut vars = vars;
            vars.insert((i + 1).min(vars.len()), var);
            add_vars(m, bx, adds, j + 1, vars, k)
        })
    } else {
        k(m, vars)
    }
}

/// `mkBelowMatcher matcherApp belowParams nrealParams ctx transformAlt`: the matcher application
/// with each discriminant that has a `below` hypothesis matched against it too.
#[allow(clippy::type_complexity)]
pub fn mk_below_matcher(
    m: &mut MetaM<'_>,
    ma: &lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
    below_params: &[Expr],
    nreal_params: usize,
    ctx: &lean_types::lean::meta::ind_pred_below::RecursionContext,
    transform_alt: &mut dyn FnMut(
        &mut MetaM<'_>,
        lean_types::lean::meta::ind_pred_below::RecursionContext,
        Expr,
    ) -> R<Expr>,
) -> R<Option<(Expr, lean_obj::Obj)>> {
    use lean_types::lean::meta::r#match::basic::{AltLHSApi, MatcherResultApi};
    use lean_types::lean::meta::r#match::r#match::MkMatcherInputApi;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    use lean_types::lean::meta::r#match::matcher_info::DiscrInfoApi;
    let msg_ma = ma.clone();
    let msg_bp = below_params.to_vec();
    with_trace_node(
        m,
        IND_PRED_BELOW_MATCH.get(),
        default_trace_result,
        move |_, _| {
            Ok(m!(
                crate::meta_match::match_::matcher_app::basic::to_expr(&msg_ma),
                " and ",
                of_expr_list(&msg_bp)
            ))
        },
        |m| {
            let bx = BelowMatcherCx {
                below_params,
                nreal_params,
            };
            let mut input =
                crate::meta_match::match_::match_::get_mk_matcher_input_in_context(m, ma, false)?;
            let mut discrs = vec_of_array(ma.discrs());
            let mut match_type_add: Vec<(usize, Name)> = Vec::new();
            let mut i = discrs.len();
            let old_var_counts: Vec<usize> =
                input.lhss().iter().map(|l| l.fvar_decls().len()).collect();
            let mut new_decls: Vec<Vec<NewDecl>> =
                old_var_counts.iter().map(|_| Vec::new()).collect();
            while i > 0 {
                i -= 1;
                let discr = crate::meta::whnf::exports::whnf_core(m, discrs[i].clone())?;
                let ExprView::Fvar { fvar_id: var } = get_app_fn(&discr).view() else {
                    continue;
                };
                let Some((below_name, below)) = rc_get_below(ctx, var) else {
                    continue;
                };
                let _val = get_const_info_induct(m, &below_name)?;
                discrs.insert(i + 1, mk_app_n(below, &get_app_args(&discr)));
                let mut new_lhss = Vec::new();
                for (j, lhs) in vec_of(input.lhss()).iter().enumerate() {
                    let (new_lhs, add) = add_below_pattern(m, &bx, &below_name, i, lhs)?;
                    new_lhss.push(new_lhs);
                    new_decls[j].extend(add);
                }
                let mut infos = vec_of_array(input.discr_infos());
                infos.insert(
                    (i + 1).min(infos.len()),
                    lean_types::lean::meta::r#match::matcher_info::DiscrInfo::mk(
                        lean_types::Option::none(),
                    ),
                );
                input = input
                    .with_discr_infos(LArray::from_vec(infos))
                    .with_lhss(list(new_lhss));
                match_type_add.push((i, below_name));
            }
            if match_type_add.is_empty() {
                return Ok(None);
            }
            let mt = input.match_type().clone();
            let match_type = m.forall_telescope(mt, false, |m, vars, body| {
                add_vars(m, &bx, &match_type_add, 0, vars.to_vec(), &mut |m, vs| {
                    mk_forall_fvars(m, &vs, body.clone())
                })
            })?;
            input = input.with_match_type(match_type);
            let motive0 = ma.motive().clone();
            let motive = crate::meta::imports::lambda_telescope_imp(
                m,
                motive0,
                true,
                false,
                true,
                false,
                None,
                false,
                |m, vars, body| {
                    add_vars(m, &bx, &match_type_add, 0, vars.to_vec(), &mut |m, vs| {
                        mk_lambda_fvars(m, &vs, body.clone())
                    })
                },
            )?;
            let matcher_name = mk_aux_decl_name(m, MATCH.get())?;
            let res = crate::meta_match::match_::match_::mk_matcher(
                m,
                &input.clone().with_matcher_name(matcher_name),
            )?;
            lean_obj::closure::Closure::from_obj(res.add_matcher().clone())
                .into_call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            crate::meta::check::exports::check(
                m,
                res.matcher().clone(),
                lean_types::init::meta_types::TransparencyMode::from_repr(0),
            )?;
            let has_eqns = input
                .discr_infos()
                .iter()
                .any(|d| d.h_name_q().get().is_some());
            let mut alts = Vec::new();
            let lhss = vec_of(input.lhss());
            for (idx, alt) in vec_of_array(ma.alts()).iter().enumerate() {
                let lhs = lhss[idx].clone();
                let old_count = old_var_counts[idx];
                let nd = &new_decls[idx];
                let fdecls = vec_of(lhs.fvar_decls());
                let new_alt = m.with_existing_local_decls(&fdecls, |m| {
                    trace(m, IND_PRED_BELOW_MATCH.get(), || {
                        m!(
                            "new decls:\n",
                            of_list(nd.iter().map(|d| d.to_message_data()).collect())
                        )
                    })?;
                    let fvars: Vec<Expr> = fdecls.iter().map(local_decl_to_expr).collect();
                    let old_vars = fvars[..old_count.min(fvars.len())].to_vec();
                    let t = crate::data::vocab::expr2::beta(alt.clone(), larray(&old_vars));
                    let t = if old_count == 0 && !has_eqns && !fvars.is_empty() {
                        crate::data::vocab::expr2::beta_rev(
                            t,
                            &larray(&[mk_const0(UNIT_UNIT.get())]),
                            false,
                            false,
                        )
                    } else {
                        t
                    };
                    trace(m, IND_PRED_BELOW_MATCH.get(), || {
                        m!("oldCount = ", old_count, "; fvars = ", of_expr_list(&fvars))
                    })?;
                    let mut ctx2 = ctx.clone();
                    for d in nd {
                        match d {
                            NewDecl::Below(decl, ind_name, vars) => {
                                for v in vars {
                                    ctx2 = rc_insert_below(
                                        ctx2,
                                        v,
                                        ind_name,
                                        &local_decl_to_expr(decl),
                                    );
                                }
                            }
                            NewDecl::Motive(decl, motive_idx, vars) => {
                                for v in vars {
                                    ctx2 = rc_insert_motive(
                                        ctx2,
                                        v,
                                        *motive_idx,
                                        &local_decl_to_expr(decl),
                                    );
                                }
                            }
                        }
                    }
                    let e2 = transform_alt(m, ctx2, t)?;
                    let new_alt = mk_lambda_fvars(m, &fvars, e2)?;
                    trace(m, IND_PRED_BELOW_MATCH.get(), || {
                        m!("alt ", idx, ":\n", alt, " ↦ ", new_alt)
                    })?;
                    Ok(new_alt)
                })?;
                alts.push(new_alt);
            }
            let new_app = Expr::app(res.matcher().clone(), motive);
            let new_app = mk_app_n(new_app, &discrs);
            let new_app = mk_app_n(new_app, &alts);
            Ok(Some((new_app, res.add_matcher().clone())))
        },
        true,
        "",
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.IndPredBelow.mkBelow", boxed)]
    pub fn mk_below(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_below(m, &ind_name)
    }

    #[lean_obj::lean_export("Lean.Meta.IndPredBelow.mkBelowMatcher", boxed)]
    pub fn mk_below_matcher(
        m: &mut MetaM<'_>,
        ma: lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
        below_params: LArray<Expr>,
        nreal_params: Nat,
        ctx: lean_types::lean::meta::ind_pred_below::RecursionContext,
        transform_alt: lean_obj::Obj,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, lean_obj::Obj>>> {
        let k = lean_obj::closure::Closure::from_obj(transform_alt);
        let r = super::mk_below_matcher(
            m,
            &ma,
            &vec_of_array(&below_params),
            small(&nreal_params),
            &ctx,
            &mut |m, rc, e| {
                k.clone()
                    .into_call(
                        m,
                        vec![lean_obj::Value::into_obj(rc), lean_obj::Value::into_obj(e)],
                    )
                    .map(lean_obj::Value::from_obj)
                    .map_err(lean_obj::Value::from_obj)
            },
        )?;
        Ok(lean_types::Option::from_option(r.map(|(e, a)| pair(e, a))))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.belowRecIndices",
        boxed
    )]
    pub fn below_rec_indices(
        m: &mut MetaM<'_>,
        val: ConstructorVal,
        param_count: Nat,
    ) -> R<LArray<lean_types::Prod<Nat, Nat>>> {
        let v = super::below_rec_indices(m, &val, small(&param_count))?;
        Ok(LArray::from_vec(
            v.into_iter().map(|(a, b)| pair(nat(a), nat(b))).collect(),
        ))
    }
}

/// `mkAuxDeclName kind` (`Lean/CoreM.lean`), run at `CoreM`'s instances (`MetaM`'s lift them).
pub fn mk_aux_decl_name(m: &mut MetaM<'_>, kind: &Name) -> R<Name> {
    let act = crate::env::core_m_ops::mk_aux_decl_name(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_DECL_NAME_GENERATOR_CORE_M
            .get()
            .clone(),
        kind.clone(),
    );
    lean_obj::closure::Closure::from_obj(act)
        .into_call(m.inner_mut(), Vec::new())
        .map(lean_obj::Value::from_obj)
        .map_err(lean_obj::Value::from_obj)
}

impl Ctx {
    /// The Rust context of a compiled `IndPredBelow.Context`.
    pub(crate) fn from_lean(c: &lean_types::lean::meta::ind_pred_below::Context) -> Ctx {
        use lean_types::lean::meta::ind_pred_below::ContextApi;
        use slean_rt::containers::TreeMapExt;
        type Idx = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, lean_obj::Nat>;
        let idx = Idx::cast_ref(c.motive_to_idx());
        let motive_to_idx: HashMap<FVarId, usize> = idx.foldl(HashMap::new(), |mut acc, k, v| {
            acc.insert(k.clone(), v.to_u64().map_or(usize::MAX, |v| v as usize));
            acc
        });
        Ctx {
            level_params: c.level_params().clone(),
            large_elim: c.large_elim(),
            params: c.params().iter().cloned().collect(),
            motives: c.motives().iter().cloned().collect(),
            motive_to_idx,
            minors: c.minors().iter().cloned().collect(),
            rec_names: c.rec_names().iter().cloned().collect(),
            below_names: c.below_names().iter().cloned().collect(),
            brec_on_names: c.brec_on_names().iter().cloned().collect(),
        }
    }
}

/// The private helpers' compiled entries (Lean/Meta/IndPredBelow.lean), over the compiled
/// `Context`.
pub mod private_entries {
    use super::*;
    use lean_obj::{LArray, Nat, Obj, Value};
    use lean_types::lean::meta::ind_pred_below::Context;

    fn usize_of(n: &Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }

    /// `isIH e`.
    #[lean_obj::lean_export("_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.isIH", boxed)]
    pub fn is_ih_e(e: &Expr, c: &Context) -> lean_types::Option<Nat> {
        use lean_types::lean::meta::ind_pred_below::ContextApi;
        use slean_rt::containers::TreeMapExt;
        type Idx = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, Nat>;
        let ExprView::Fvar { fvar_id } = get_app_fn(get_forall_body(e)).view() else {
            return lean_types::Option::none();
        };
        // (The index as the map has it, of whatever size.)
        let index = Idx::cast_ref(c.motive_to_idx()).get(
            |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
            fvar_id,
        );
        lean_types::Option::from_option(index.cloned())
    }
    /// `mkBelowAppOfIdx i`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowAppOfIdx",
        boxed
    )]
    pub fn mk_below_app_of_idx_e(i: &Nat, c: Context) -> Expr {
        super::mk_below_app_of_idx(usize_of(i), &Ctx::from_lean(&c))
    }
    /// `ihTypeToBelowType e`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.ihTypeToBelowType"
    )]
    pub fn ih_type_to_below_type_e(e: Expr, c: Context) -> Expr {
        super::ih_type_to_below_type(&e, &Ctx::from_lean(&c))
    }
    /// `toImplicit e`.
    #[lean_obj::lean_export("_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.toImplicit")]
    pub fn to_implicit_e(e: Expr) -> Expr {
        super::to_implicit(&e)
    }
    /// `NewDecl.getDecl d`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.NewDecl.getDecl",
        boxed
    )]
    pub fn new_decl_get_decl_e(
        d: &lean_types::lean::meta::ind_pred_below::NewDecl,
    ) -> lean_types::lean::local_context::LocalDecl {
        use lean_types::lean::meta::ind_pred_below::NewDeclView;
        match d.view() {
            NewDeclView::Below { decl, .. } | NewDeclView::Motive { decl, .. } => decl.clone(),
        }
    }
    /// `mkBelowMatcher.addVars belowParams matchTypeAdd j vars k`: `k`, the compiled
    /// `Array Expr → MetaM Expr`, applied in the current context.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowMatcher.addVars",
        boxed
    )]
    pub fn add_vars_e(
        m: &mut MetaM<'_>,
        below_params: LArray<Expr>,
        adds: LArray<lean_types::Prod<Nat, Name>>,
        j: Nat,
        vars: LArray<Expr>,
        k: Obj,
    ) -> R<Expr> {
        use lean_types::ProdApi;
        let below_params: Vec<Expr> = below_params.iter().cloned().collect();
        // `addVars` reads only `belowParams` (through `toBelowType`).
        let bx = BelowMatcherCx {
            below_params: &below_params,
            nreal_params: 0,
        };
        let adds: Vec<(usize, Name)> = adds
            .iter()
            .map(|p| (usize_of(p.fst()), p.snd().clone()))
            .collect();
        super::add_vars(
            m,
            &bx,
            &adds,
            usize_of(&j),
            vars.iter().cloned().collect(),
            &mut |m, vs| {
                lean_obj::closure::Closure::cast_ref(&k)
                    .call(m, vec![LArray::from_vec(vs).into_obj()])
                    .map(Expr::from_obj)
                    .map_err(Value::from_obj)
            },
        )
    }
    /// `NewDecl` as the compiled code keeps it.
    fn new_decl_to_lean(d: &NewDecl) -> lean_types::lean::meta::ind_pred_below::NewDecl {
        use lean_types::lean::meta::ind_pred_below::{NewDecl as L, NewDeclApi};
        match d {
            NewDecl::Below(decl, n, vars) => {
                L::below(decl.clone(), n.clone(), LArray::from_vec(vars.clone()))
            }
            NewDecl::Motive(decl, i, vars) => L::motive(
                decl.clone(),
                Nat::from_u64(*i as u64),
                LArray::from_vec(vars.clone()),
            ),
        }
    }
    /// The compiled `NewDecl` as the Rust steps keep it.
    fn new_decl_from_lean(d: &lean_types::lean::meta::ind_pred_below::NewDecl) -> NewDecl {
        use lean_types::lean::meta::ind_pred_below::NewDeclView;
        match d.view() {
            NewDeclView::Below {
                decl,
                ind_name,
                vars,
            } => NewDecl::Below(
                decl.clone(),
                ind_name.clone(),
                vars.iter().cloned().collect(),
            ),
            NewDeclView::Motive {
                decl,
                motive_idx,
                vars,
            } => NewDecl::Motive(
                decl.clone(),
                usize_of(motive_idx),
                vars.iter().cloned().collect(),
            ),
            _ => unreachable!(),
        }
    }
    /// `mkBelowMatcher.convertToBelow belowParams nrealParams belowIndName originalPattern var?` in
    /// `StateRefT (Array NewDecl) MetaM` (spec 016's `BelowDeclsM`): the declarations read
    /// from the handle's state, and written back after (also when it throws).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowMatcher.convertToBelow",
        boxed
    )]
    pub fn convert_to_below_e(
        m: &mut lean_types::monad::BelowDeclsM<'_>,
        below_params: LArray<Expr>,
        nreal_params: Nat,
        below_ind_name: Name,
        original_pattern: lean_types::lean::meta::r#match::basic::Pattern,
        var_q: lean_types::Option<Expr>,
    ) -> R<
        lean_types::Prod<
            lean_types::lean::meta::r#match::basic::Pattern,
            lean_types::lean::meta::r#match::basic::Pattern,
        >,
    > {
        let below_params: Vec<Expr> = below_params.iter().cloned().collect();
        let bx = BelowMatcherCx {
            below_params: &below_params,
            nreal_params: usize_of(&nreal_params),
        };
        let mut decls: Vec<NewDecl> = m.get_state().iter().map(new_decl_from_lean).collect();
        let r = super::convert_to_below(
            m.inner_mut(),
            &bx,
            &mut decls,
            &below_ind_name,
            &original_pattern,
            var_q.get(),
        );
        m.state().set(LArray::from_vec(
            decls.iter().map(new_decl_to_lean).collect(),
        ));
        r.map(|(a, b)| lean_types::Prod::new(a, b))
    }
    /// `mkBelowMatcher.toBelowType belowParams belowIndName h`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowMatcher.toBelowType",
        boxed
    )]
    pub fn to_below_type_e(
        m: &mut MetaM<'_>,
        below_params: LArray<Expr>,
        below_ind_name: Name,
        h: Expr,
    ) -> R<Expr> {
        let below_params: Vec<Expr> = below_params.iter().cloned().collect();
        // `toBelowType` reads only `belowParams`.
        let bx = BelowMatcherCx {
            below_params: &below_params,
            nreal_params: 0,
        };
        super::to_below_type(m, &bx, &below_ind_name, &h)
    }
    /// `mkBelowMatcher.addBelowPattern belowParams nrealParams indName idx lhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowMatcher.addBelowPattern",
        boxed
    )]
    pub fn add_below_pattern_e(
        m: &mut MetaM<'_>,
        below_params: LArray<Expr>,
        nreal_params: Nat,
        ind_name: Name,
        idx: Nat,
        lhs: lean_types::lean::meta::r#match::basic::AltLHS,
    ) -> R<
        lean_types::Prod<
            lean_types::lean::meta::r#match::basic::AltLHS,
            LArray<lean_types::lean::meta::ind_pred_below::NewDecl>,
        >,
    > {
        use lean_types::lean::meta::ind_pred_below::{NewDecl as L, NewDeclApi};
        let below_params: Vec<Expr> = below_params.iter().cloned().collect();
        let bx = BelowMatcherCx {
            below_params: &below_params,
            nreal_params: usize_of(&nreal_params),
        };
        let (lhs, decls) = super::add_below_pattern(m, &bx, &ind_name, usize_of(&idx), &lhs)?;
        let decls: Vec<L> = decls
            .into_iter()
            .map(|d| match d {
                NewDecl::Below(decl, n, vars) => L::below(decl, n, LArray::from_vec(vars)),
                NewDecl::Motive(decl, i, vars) => {
                    L::motive(decl, Nat::from_u64(i as u64), LArray::from_vec(vars))
                }
            })
            .collect();
        Ok(lean_types::Prod::new(lhs, LArray::from_vec(decls)))
    }
    /// `mkBelowInductive.go minorArgs body i vars`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowInductive.go",
        boxed
    )]
    pub fn mk_below_inductive_go_e(
        m: &mut MetaM<'_>,
        c: Context,
        minor_args: LArray<Expr>,
        body: Expr,
        i: Nat,
        vars: LArray<Expr>,
    ) -> R<Expr> {
        let minor_args: Vec<Expr> = minor_args.iter().cloned().collect();
        super::mk_below_inductive_go(
            m,
            &Ctx::from_lean(&c),
            &minor_args,
            &body,
            usize_of(&i),
            vars.iter().cloned().collect(),
        )
    }
    /// The Lean continuation of `withBRecOnArgs` (`newMinors → proofArgs → MetaM Unit`), applied
    /// in the current context.
    fn b_rec_on_args_k(k: Obj) -> impl FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<()> {
        move |m, new_minors, proof_args| {
            lean_obj::closure::Closure::cast_ref(&k)
                .call(
                    m,
                    vec![
                        LArray::from_vec(new_minors).into_obj(),
                        LArray::from_vec(proof_args).into_obj(),
                    ],
                )
                .map(drop)
                .map_err(Value::from_obj)
        }
    }
    /// `withBRecOnArgs k ctx`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.withBRecOnArgs",
        boxed
    )]
    pub fn with_b_rec_on_args_e(m: &mut MetaM<'_>, k: Obj, c: Context) -> R<()> {
        let mut k = b_rec_on_args_k(k);
        super::with_b_rec_on_args(m, &Ctx::from_lean(&c), &mut k)
    }
    /// `withBRecOnArgs.go k ctx i newMinors`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.withBRecOnArgs.go",
        boxed
    )]
    pub fn with_b_rec_on_args_go_e(
        m: &mut MetaM<'_>,
        k: Obj,
        c: Context,
        i: Nat,
        new_minors: LArray<Expr>,
    ) -> R<()> {
        let mut k = b_rec_on_args_k(k);
        super::with_b_rec_on_args_go(
            m,
            &Ctx::from_lean(&c),
            usize_of(&i),
            new_minors.iter().cloned().collect(),
            &mut k,
        )
    }
    /// `withBRecOnArgs.go.go2 ctx newMinors belowCtorName minorArgs j vars args`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.withBRecOnArgs.go.go2",
        boxed
    )]
    pub fn with_b_rec_on_args_go_go2_e(
        m: &mut MetaM<'_>,
        c: Context,
        new_minors: LArray<Expr>,
        below_ctor_name: Name,
        minor_args: LArray<Expr>,
        j: Nat,
        vars: LArray<Expr>,
        args: LArray<Expr>,
    ) -> R<Expr> {
        let new_minors: Vec<Expr> = new_minors.iter().cloned().collect();
        let minor_args: Vec<Expr> = minor_args.iter().cloned().collect();
        super::with_b_rec_on_args_go2(
            m,
            &Ctx::from_lean(&c),
            &new_minors,
            &below_ctor_name,
            &minor_args,
            usize_of(&j),
            vars.iter().cloned().collect(),
            args.iter().cloned().collect(),
        )
    }
    /// `mkBelowInductive motiveIdx minorIdx`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowInductive",
        boxed
    )]
    pub fn mk_below_inductive_e(
        m: &mut MetaM<'_>,
        motive_idx: &Nat,
        minor_idx: Nat,
        c: Context,
    ) -> R<lean_types::Prod<Nat, InductiveType>> {
        use lean_types::ProdApi;
        let (n, t) = super::mk_below_inductive(
            m,
            usize_of(motive_idx),
            usize_of(&minor_idx),
            &Ctx::from_lean(&c),
        )?;
        Ok(lean_types::Prod::new(Nat::from_u64(n as u64), t))
    }
    /// `mkBelowInductives`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBelowInductives",
        boxed
    )]
    pub fn mk_below_inductives_e(m: &mut MetaM<'_>, c: Context) -> R<()> {
        super::mk_below_inductives(m, &Ctx::from_lean(&c))
    }
    /// `mkBRecOn`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.mkBRecOn",
        boxed
    )]
    pub fn mk_b_rec_on_e(m: &mut MetaM<'_>, c: Context) -> R<()> {
        super::mk_b_rec_on(m, &Ctx::from_lean(&c))
    }
    /// `collectDirectVarsInPattern p`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.collectDirectVarsInPattern"
    )]
    pub fn collect_direct_vars_in_pattern_e(
        p: lean_types::lean::meta::r#match::basic::Pattern,
    ) -> LArray<FVarId> {
        LArray::from_vec(super::collect_direct_vars_in_pattern(&p))
    }
    /// `collectDirectVarsInPattern.go p a`: `a` with the pattern's direct variables pushed.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.collectDirectVarsInPattern.go"
    )]
    pub fn collect_direct_vars_in_pattern_go_e(
        p: lean_types::lean::meta::r#match::basic::Pattern,
        a: LArray<FVarId>,
    ) -> LArray<FVarId> {
        let mut v: Vec<FVarId> = a.iter().cloned().collect();
        v.extend(super::collect_direct_vars_in_pattern(&p));
        LArray::from_vec(v)
    }
}
