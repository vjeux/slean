//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Structural/FindRecArg.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): the parameter pretty-printers, the index/parameter
//! dependency checks, `nonIndicesFirst`, `inductiveGroups` and `allCombinations`. `getRecArgInfo`
//! (with its assertion and panics), `getRecArgInfos`, `argsInGroup`, `findRecArgCandidates` and
//! `tryCandidates` stay compiled for now.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInst;
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod};

type MetaResult<T> = Result<T, Exception>;

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn idx(n: &Nat) -> usize {
    n.to_u64()
        .and_then(|k| usize::try_from(k).ok())
        .unwrap_or(usize::MAX)
}

/// `e.fvarId!` on the telescope's free variables.
fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("fvarId!: not a free variable"),
    }
}

fn expr_eq(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

/// `prettyParam xs i`: the `i`th parameter, or `#i+1` when its name is inaccessible.
#[lean_obj::lean_export("Lean.Elab.Structural.prettyParam", boxed)]
pub fn pretty_param(m: &mut MetaM<'_>, xs: &LArray<Expr>, i: &Nat) -> MetaResult<MessageData> {
    let x = xs
        .get(idx(i))
        .cloned()
        .expect("prettyParam: index out of bounds");
    let n = crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id(&x))?;
    let msg = if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
        let k = i
            .to_u64()
            .map_or_else(|| "#?".to_string(), |k| format!("#{}", k + 1));
        text(&k)
    } else {
        crate::data::vocab::message_format::of_expr_port(x)
    };
    crate::core::rt::trace::TraceM::add_message_context(m, msg)
}

/// `prettyRecArg xs value recArgInfo`: the recursive argument of `value`'s function.
#[lean_obj::lean_export("Lean.Elab.Structural.prettyRecArg", boxed)]
pub fn pretty_rec_arg(
    m: &mut MetaM<'_>,
    xs: LArray<Expr>,
    value: Expr,
    rec_arg_info: RecArgInfo,
) -> MetaResult<MessageData> {
    lambda_telescope(m, value, |m, ys| {
        let all = crate::meta::fixed_params::perm_build_args_as::<Expr>(
            rec_arg_info.fixed_param_perm().clone(),
            &xs,
            ys,
        );
        pretty_param(m, &all, rec_arg_info.rec_arg_pos())
    })
}

/// `prettyParameterSet fnNames xs values recArgInfos`.
#[lean_obj::lean_export("Lean.Elab.Structural.prettyParameterSet", boxed)]
pub fn pretty_parameter_set(
    m: &mut MetaM<'_>,
    fn_names: &LArray<Name>,
    xs: LArray<Expr>,
    values: LArray<Expr>,
    rec_arg_infos: LArray<RecArgInfo>,
) -> MetaResult<MessageData> {
    if fn_names.len() == 1 {
        let v = values
            .get(0)
            .cloned()
            .expect("prettyParameterSet: no value");
        let r = rec_arg_infos
            .get(0)
            .cloned()
            .expect("prettyParameterSet: no argument");
        Ok(MessageData::compose(
            text("parameter "),
            pretty_rec_arg(m, xs, v, r)?,
        ))
    } else {
        let mut l = Vec::new();
        for ((fn_name, value), rec_arg_info) in
            fn_names.iter().zip(values.iter()).zip(rec_arg_infos.iter())
        {
            let p = pretty_rec_arg(m, xs.clone(), value.clone(), rec_arg_info.clone())?;
            l.push(MessageData::compose(
                MessageData::compose(p, text(" of ")),
                crate::data::vocab::message::message_of_name(fn_name.clone()),
            ));
        }
        Ok(MessageData::compose(
            text("parameters "),
            crate::data::vocab::message::message_and_list(lean_types::List::from_vec(l)),
        ))
    }
}

/// `getIndexMinPos xs indices`: the first position of an index among `xs`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.FindRecArg.0.Lean.Elab.Structural.getIndexMinPos",
    boxed
)]
pub fn get_index_min_pos(xs: &LArray<Expr>, indices: &LArray<Expr>) -> Nat {
    let mut min_pos = xs.len();
    for index in indices.iter() {
        if let Some(pos) = xs.iter().position(|x| expr_eq(x, index)) {
            if pos < min_pos {
                min_pos = pos;
            }
        }
    }
    Nat::from_u64(min_pos as u64)
}

/// `hasBadIndexDep? ys indices`: an index whose type depends on a non-index.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.FindRecArg.0.Lean.Elab.Structural.hasBadIndexDep?",
    boxed
)]
pub fn has_bad_index_dep_q(
    m: &mut MetaM<'_>,
    ys: &LArray<Expr>,
    indices: &LArray<Expr>,
) -> MetaResult<LOption<Prod<Expr, Expr>>> {
    for index in indices.iter() {
        let index_type = crate::meta::infer_type::exports::infer_type_imp(m, index.clone())?;
        for y in ys.iter() {
            if !indices.iter().any(|i| expr_eq(i, y))
                && crate::meta::expr_def_eq::expr_depends_on(m, &index_type, &fvar_id(y))?
            {
                return Ok(LOption::some(Prod::new(index.clone(), y.clone())));
            }
        }
    }
    Ok(LOption::none())
}

/// `hasBadParamDep? ys indParams`: a datatype parameter that depends on a function parameter.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.FindRecArg.0.Lean.Elab.Structural.hasBadParamDep?",
    boxed
)]
pub fn has_bad_param_dep_q(
    m: &mut MetaM<'_>,
    ys: &LArray<Expr>,
    ind_params: &LArray<Expr>,
) -> MetaResult<LOption<Prod<Expr, Expr>>> {
    for p in ind_params.iter() {
        for y in ys.iter() {
            if crate::meta::expr_def_eq::expr_depends_on(m, p, &fvar_id(y))? {
                return Ok(LOption::some(Prod::new(p.clone(), y.clone())));
            }
        }
    }
    Ok(LOption::none())
}

/// `nonIndicesFirst recArgInfos`: the arguments that are indices of others last.
#[lean_obj::lean_export("Lean.Elab.Structural.nonIndicesFirst", boxed)]
pub fn non_indices_first(rec_arg_infos: &LArray<RecArgInfo>) -> LArray<RecArgInfo> {
    let mut indices_pos: Vec<Nat> = Vec::new();
    for r in rec_arg_infos.iter() {
        for pos in r.indices_pos().iter() {
            if !indices_pos.contains(pos) {
                indices_pos.push(pos.clone());
            }
        }
    }
    let (indices, non_indices): (Vec<RecArgInfo>, Vec<RecArgInfo>) = rec_arg_infos
        .iter()
        .cloned()
        .partition(|r| indices_pos.contains(r.rec_arg_pos()));
    let mut out = non_indices;
    out.extend(indices);
    LArray::from_vec(out)
}

/// `inductiveGroups recArgInfos`: the arguments' inductive groups, up to definitional equality.
/// `dedup eq xs`: the elements not `eq` to an earlier kept one (`ret.anyM (eq · x)`).
fn dedup<T: Clone>(
    m: &mut MetaM<'_>,
    xs: impl IntoIterator<Item = T>,
    mut eq: impl FnMut(&mut MetaM<'_>, &T, &T) -> MetaResult<bool>,
) -> MetaResult<Vec<T>> {
    let mut ret: Vec<T> = Vec::new();
    for x in xs {
        let mut any = false;
        for y in &ret {
            if eq(m, y, &x)? {
                any = true;
                break;
            }
        }
        if !any {
            ret.push(x);
        }
    }
    Ok(ret)
}

#[lean_obj::lean_export("Lean.Elab.Structural.inductiveGroups", boxed)]
pub fn inductive_groups(
    m: &mut MetaM<'_>,
    rec_arg_infos: LArray<RecArgInfo>,
) -> MetaResult<LArray<IndGroupInst>> {
    let groups = rec_arg_infos.iter().map(|r| r.ind_group_inst().clone());
    let ret = dedup(m, groups, |m, y, x| {
        crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_is_def_eq(
            m,
            y.clone(),
            x.clone(),
        )
    })?;
    Ok(LArray::from_vec(ret))
}

/// `maxCombinationSize`.
const MAX_COMBINATION_SIZE: u128 = 10;

/// `allCombinations xss`: every choice of one element per array, unless there are too many.
#[lean_obj::lean_export("Lean.Elab.Structural.allCombinations", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn all_combinations(xss: &LArray<LArray<Obj>>) -> LOption<LArray<LArray<Obj>>> {
    let total = xss
        .iter()
        .fold(1u128, |n, xs| n.saturating_mul(xs.len() as u128));
    if total > MAX_COMBINATION_SIZE {
        LOption::none()
    } else {
        LOption::some(all_combinations_go(xss, &Nat::from_u64(0), LArray::new()))
    }
}

/// `allCombinations.go xss i acc`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Structural.FindRecArg.0.Lean.Elab.Structural.allCombinations.go", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3), red_arg_boxed)]
pub fn all_combinations_go(
    xss: &LArray<LArray<Obj>>,
    i: &Nat,
    acc: LArray<Obj>,
) -> LArray<LArray<Obj>> {
    let v: Vec<LArray<Obj>> = xss.iter().cloned().collect();
    let mut out = Vec::new();
    go(&v, idx(i), acc.iter().cloned().collect(), &mut out);
    LArray::from_vec(out)
}

fn go(xss: &[LArray<Obj>], i: usize, acc: Vec<Obj>, out: &mut Vec<LArray<Obj>>) {
    if i < xss.len() {
        for x in xss[i].iter() {
            let mut acc2 = acc.clone();
            acc2.push(x.clone());
            go(xss, i + 1, acc2, out);
        }
    } else {
        out.push(LArray::from_vec(acc));
    }
}

static ELAB_DEFINITION_STRUCTURAL: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Elab", "definition", "structural"])
});

fn uncatchable(e: &Exception) -> bool {
    crate::env::exception::is_interrupt(e) || crate::env::core_m::is_runtime(e.clone())
}

/// `getRecArgInfos fnName fixedParamPerm xs value termMeasure?`: the candidate recursive arguments
/// of one function, and why the others were not considered (only the measure's argument, when
/// one is given).
#[lean_obj::lean_export("Lean.Elab.Structural.getRecArgInfos", boxed)]
pub fn get_rec_arg_infos(
    m: &mut MetaM<'_>,
    fn_name: Name,
    fixed_param_perm: LArray<LOption<Nat>>,
    xs: LArray<Expr>,
    value: Expr,
    term_measure_q: LOption<
        lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure,
    >,
) -> MetaResult<Prod<LArray<RecArgInfo>, MessageData>> {
    lambda_telescope(m, value, |m, ys| {
        get_rec_arg_infos_body(m, &fn_name, &fixed_param_perm, &xs, ys, &term_measure_q)
    })
}

fn get_rec_arg_infos_body(
    m: &mut MetaM<'_>,
    fn_name: &Name,
    fixed_param_perm: &LArray<LOption<Nat>>,
    xs: &LArray<Expr>,
    ys: LArray<Expr>,
    term_measure_q: &LOption<
        lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure,
    >,
) -> MetaResult<Prod<LArray<RecArgInfo>, MessageData>> {
    use crate::meta::fixed_params::perm_build_args_as as build_args;
    use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasureApi;
    if let Some(term_measure) = term_measure_q.get().cloned() {
        let r = term_measure.r#ref().clone();
        let (fpp, xs, fn_name) = (fixed_param_perm.clone(), xs.clone(), fn_name.clone());
        let rec_arg_info = crate::elab::util::meta_with_ref(m, &r, move |m| {
            let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<MetaFamily>(
                0,
                move |m, _| {
                    (|| -> MetaResult<Obj> {
                    let args = crate::elab::pre_definition::fixed_params::perm_build_args(fpp.clone(), ::lean_obj::retype_ref(&xs), ::lean_obj::retype(ys.clone()));
                    let i = crate::sym::elab::pre_definition::termination_measure::entry_structural_arg(
                        m,
                        term_measure.clone(),
                    )?;
                    Ok(crate::elab::pre_definition::structural::find_rec_arg::get_rec_arg_info(m, fn_name.clone(), fpp.clone(), ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(&args)), i)?.into_obj())
                })()
                .map_err(|e| e.into_obj())
                },
            );
            // `prependError msg x`: `m!"{msg}{indentD e}"`.
            let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, |args| {
                let e = MessageData::from_obj(args[0].clone());
                MessageData::compose(
                    text("cannot use specified measure for structural recursion:"),
                    crate::data::vocab::message::indent_d(e),
                )
                .into_obj()
            });
            crate::meta::scoped::exports::map_error_imp(m, x.into_obj(), f.into_obj())
                .map(RecArgInfo::from_obj)
        })?;
        return Ok(Prod::new(LArray::from_vec(vec![rec_arg_info]), text("")));
    }
    let args = build_args::<Expr>(fixed_param_perm.clone(), xs, ys);
    let mut rec_arg_infos = Vec::new();
    let mut report = text("");
    for idx in 0..args.len() {
        let i = Nat::from_u64(idx as u64);
        match crate::elab::pre_definition::structural::find_rec_arg::get_rec_arg_info(
            m,
            fn_name.clone(),
            fixed_param_perm.clone(),
            ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(&args)),
            i.clone(),
        ) {
            Ok(r) => rec_arg_infos.push(r),
            Err(e) if uncatchable(&e) => return Err(e),
            Err(e) => {
                let p = pretty_param(m, &args, &i)?;
                let line = MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(text("Not considering parameter "), p),
                            text(" of "),
                        ),
                        crate::data::vocab::message::message_of_name(fn_name.clone()),
                    ),
                    text(":"),
                );
                let line = MessageData::compose(
                    line,
                    crate::data::vocab::message::indent_d(crate::env::exception::to_message_data(
                        e,
                    )),
                );
                report = MessageData::compose(MessageData::compose(report, line), text("\n"));
            }
        }
    }
    let r2 = report.clone();
    crate::core::rt::trace::trace(m, ELAB_DEFINITION_STRUCTURAL.get(), move || {
        MessageData::compose(text("getRecArgInfos report: "), r2)
    })?;
    Ok(Prod::new(LArray::from_vec(rec_arg_infos), report))
}

/// `argsInGroup group xs value recArgInfos`: the arguments whose type is in the inductive group
/// `group`, including arguments of a nested type of the group (with their `RecArgInfo` updated).
#[lean_obj::lean_export("Lean.Elab.Structural.argsInGroup", boxed)]
pub fn args_in_group(
    m: &mut MetaM<'_>,
    group: IndGroupInst,
    xs: LArray<Expr>,
    value: Expr,
    rec_arg_infos: &LArray<RecArgInfo>,
) -> MetaResult<LArray<RecArgInfo>> {
    let nested_type_formers =
        crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_nested_type_formers(
            m,
            group.clone(),
        )?;
    let mut out = Vec::new();
    for rec_arg_info in rec_arg_infos.iter() {
        if crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_is_def_eq(
            m,
            group.clone(),
            rec_arg_info.ind_group_inst().clone(),
        )? {
            out.push(rec_arg_info.clone());
            continue;
        }
        if nested_type_formers.is_empty() {
            continue;
        }
        let (g, xs2, ntf, rai) = (
            group.clone(),
            xs.clone(),
            nested_type_formers.clone(),
            rec_arg_info.clone(),
        );
        let r: LOption<RecArgInfo> = lambda_telescope(m, value.clone(), |m, ys| {
            args_in_group_body(m, &g, &xs2, ys, &ntf, &rai)
        })?;
        if let Some(r) = r.get() {
            out.push(r.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

fn args_in_group_body(
    m: &mut MetaM<'_>,
    group: &IndGroupInst,
    xs: &LArray<Expr>,
    ys: LArray<Expr>,
    nested_type_formers: &LArray<Expr>,
    rec_arg_info: &RecArgInfo,
) -> MetaResult<LOption<RecArgInfo>> {
    use crate::meta::fixed_params::perm_build_args_as as build_args;
    use lean_types::lean::elab::pre_definition::structural::ind_group_info::{
        IndGroupInfoApi, IndGroupInstApi,
    };
    let args = build_args::<Expr>(rec_arg_info.fixed_param_perm().clone(), xs, ys.clone());
    let x = args
        .get(idx(rec_arg_info.rec_arg_pos()))
        .cloned()
        .expect("argsInGroup: index out of bounds");
    let info = group.to_ind_group_info();
    let start = info.all().len();
    let end = idx(&crate::elab::pre_definition::structural::ind_group_info::num_motives(info));
    for (nested_type_former, ind_idx) in nested_type_formers.iter().zip(start..end.max(start)) {
        let x_type = crate::meta::infer_type::exports::infer_type_imp(
            m,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(x.clone())),
        )?;
        let x_type = crate::meta::meta_basic::exports::whnf_d(m, x_type)?;
        let t = crate::meta::meta_telescope::exports::forall_meta_telescope(
            m,
            nested_type_former.clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let ind_indices = t.fst().clone();
        let r#type = t.snd().snd().clone();
        if !crate::meta::basic_misc::exports::is_def_eq_guarded(m, r#type, x_type)? {
            continue;
        }
        let mut indices = Vec::new();
        for i in ind_indices.iter() {
            indices.push({
                use crate::meta::basic::MetaOps;
                m.instantiate_mvars(i.clone())
            });
        }
        if !indices
            .iter()
            .all(|i| matches!(i.view(), ExprView::Fvar { .. }))
        {
            continue;
        }
        let all_diff = indices
            .iter()
            .enumerate()
            .all(|(j, a)| indices[..j].iter().all(|b| !expr_eq(a, b)));
        if !all_diff {
            continue;
        }
        let ind_indices = LArray::from_vec(indices);
        if has_bad_index_dep_q(m, &ys, &ind_indices)?.get().is_some() {
            continue;
        }
        let indices_pos: Vec<Nat> = ind_indices
            .iter()
            .map(|index| {
                let pos = args
                    .iter()
                    .position(|a| expr_eq(a, index))
                    .expect("argsInGroup: unreachable");
                Nat::from_u64(pos as u64)
            })
            .collect();
        return Ok(LOption::some(RecArgInfo::mk(
            rec_arg_info.fn_name().clone(),
            rec_arg_info.fixed_param_perm().clone(),
            rec_arg_info.rec_arg_pos().clone(),
            LArray::from_vec(indices_pos),
            group.clone(),
            Nat::from_u64(ind_idx as u64),
        )));
    }
    Ok(LOption::none())
}

// ----- slean-meta's `getRecArgInfo`, `findRecArgCandidates` and `tryCandidates` (one
// implementation, which slean-sym's structural recursion also calls)

/// `getRecArgInfo fnName fixedParamPerm xs i`.
#[lean_obj::lean_export("Lean.Elab.Structural.getRecArgInfo", boxed)]
pub fn get_rec_arg_info(
    m: &mut MetaM<'_>,
    fn_name: Name,
    fixed_param_perm: LArray<LOption<Nat>>,
    xs: &LArray<Expr>,
    i: Nat,
) -> Result<RecArgInfo, Exception> {
    let v: Vec<Expr> = xs.iter().cloned().collect();
    crate::meta::structural_find_rec_arg::get_rec_arg_info(m, &fn_name, &fixed_param_perm, &v, &i)
}

/// `findRecArgCandidates fnNames fixedParamPerms xs values termMeasure?s`.
#[lean_obj::lean_export("Lean.Elab.Structural.findRecArgCandidates", boxed)]
pub fn find_rec_arg_candidates(
    m: &mut MetaM<'_>,
    fn_names: &LArray<Name>,
    fixed_param_perms: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    xs: LArray<Expr>,
    values: LArray<Expr>,
    term_measure_qs: LArray<
        LOption<lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure>,
    >,
) -> Result<
    lean_types::lean::elab::pre_definition::structural::find_rec_arg::RecArgCandidates,
    Exception,
> {
    let f: Vec<Name> = fn_names.iter().cloned().collect();
    let x: Vec<Expr> = xs.iter().cloned().collect();
    let v: Vec<Expr> = values.iter().cloned().collect();
    let t: Vec<_> = term_measure_qs.iter().cloned().collect();
    crate::meta::structural_find_rec_arg::find_rec_arg_candidates(
        m,
        &f,
        &fixed_param_perms,
        &x,
        &v,
        &t,
    )
}

/// `tryCandidates fnNames xs values candidates k`, `k` a Lean continuation.
#[lean_obj::lean_export("Lean.Elab.Structural.tryCandidates", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn try_candidates(
    m: &mut MetaM<'_>,
    fn_names: &LArray<Name>,
    xs: LArray<Expr>,
    values: LArray<Expr>,
    candidates: lean_types::lean::elab::pre_definition::structural::find_rec_arg::RecArgCandidates,
    k: Obj,
) -> Result<Obj, Exception> {
    let f: Vec<Name> = fn_names.iter().cloned().collect();
    let x: Vec<Expr> = xs.iter().cloned().collect();
    let v: Vec<Expr> = values.iter().cloned().collect();
    let k = lean_obj::closure::Closure::from_obj(k);
    crate::meta::structural_find_rec_arg::try_candidates(m, &f, &x, &v, &candidates, |m, comb| {
        k.call(m, vec![LArray::from_vec(comb.to_vec()).into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `lambdaTelescope value k` at `MetaM` (slean-meta's `lambdaTelescopeImp`; `k` gets the
/// variables).
fn lambda_telescope<T>(
    m: &mut MetaM<'_>,
    value: Expr,
    k: impl FnOnce(&mut MetaM<'_>, LArray<Expr>) -> MetaResult<T>,
) -> MetaResult<T> {
    crate::meta::imports::lambda_telescope_imp(
        m,
        value,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, ys, _body| k(m, LArray::from_vec(ys.to_vec())),
    )
}

/// `def maxCombinationSize : Nat := 10` (Structural/FindRecArg.lean:226): a module constant,
/// given its Rust value so the module's initializer runs without the compiled original (spec 016
/// FR37).
#[lean_obj::lean_export(
    "Lean.Elab.Structural.maxCombinationSize",
    module = "Lean.Elab.PreDefinition.Structural.FindRecArg"
)]
pub fn max_combination_size() -> lean_obj::Nat {
    lean_obj::Nat::small(10)
}
