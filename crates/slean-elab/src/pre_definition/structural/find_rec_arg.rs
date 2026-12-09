//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/FindRecArg.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): the parameter pretty-printers, the index/parameter
//! dependency checks, `nonIndicesFirst`, `inductiveGroups` and `allCombinations`. `getRecArgInfo`
//! (with its assertion and panics), `getRecArgInfos`, `argsInGroup`, `findRecArgCandidates` and
//! `tryCandidates` stay compiled for now.

use lean_calls::lean::elab::pre_definition::structural::find_rec_arg as aux;
use lean_calls::lean::message::{and_list, of_expr, of_name, string_to_message_data};
use lean_obj::closure::Closure;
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
    string_to_message_data(LString::new(s))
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
    lean_calls::lean::expr::eqv(a, b)
}

/// `prettyParam xs i`: the `i`th parameter, or `#i+1` when its name is inaccessible.
pub fn pretty_param(m: &mut MetaM<'_>, xs: &LArray<Expr>, i: &Nat) -> MetaResult<MessageData> {
    let x = xs
        .get(idx(i))
        .cloned()
        .expect("prettyParam: index out of bounds");
    let n = lean_calls::lean::meta::basic::get_user_name(m, fvar_id(&x))?;
    let msg = if lean_calls::init::prelude::has_macro_scopes(&n) {
        let k = i
            .to_u64()
            .map_or_else(|| "#?".to_string(), |k| format!("#{}", k + 1));
        text(&k)
    } else {
        of_expr(x)
    };
    aux::add_message_context_full_at_pretty_param(m, msg)
}

/// `prettyRecArg xs value recArgInfo`: the recursive argument of `value`'s function.
pub fn pretty_rec_arg(
    m: &mut MetaM<'_>,
    xs: LArray<Expr>,
    value: Expr,
    rec_arg_info: RecArgInfo,
) -> MetaResult<MessageData> {
    let k = Closure::from_monadic_fn::<MetaFamily>(2, move |m, args| {
        let ys = LArray::<Expr>::cast_ref(&args[0]).clone();
        let all = lean_calls::lean::elab::pre_definition::fixed_params::build_args::<Expr>(
            rec_arg_info.fixed_param_perm().clone(),
            &xs,
            ys,
        );
        pretty_param(m, &all, rec_arg_info.rec_arg_pos())
            .map(|v| v.into_obj())
            .map_err(|e| e.into_obj())
    });
    aux::lambda_telescope_at_pretty_rec_arg(m, value, k.into_obj(), false)
        .map(MessageData::from_obj)
}

/// `prettyParameterSet fnNames xs values recArgInfos`.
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
                of_name(fn_name.clone()),
            ));
        }
        Ok(MessageData::compose(
            text("parameters "),
            and_list(lean_types::List::from_vec(l)),
        ))
    }
}

/// `getIndexMinPos xs indices`: the first position of an index among `xs`.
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
pub fn has_bad_index_dep_q(
    m: &mut MetaM<'_>,
    ys: &LArray<Expr>,
    indices: &LArray<Expr>,
) -> MetaResult<LOption<Prod<Expr, Expr>>> {
    for index in indices.iter() {
        let index_type = lean_calls::lean::meta::basic::infer_type(m, index.clone())?;
        for y in ys.iter() {
            if !indices.iter().any(|i| expr_eq(i, y))
                && aux::expr_depends_on_at_has_bad_index_dep(m, index_type.clone(), fvar_id(y))?
            {
                return Ok(LOption::some(Prod::new(index.clone(), y.clone())));
            }
        }
    }
    Ok(LOption::none())
}

/// `hasBadParamDep? ys indParams`: a datatype parameter that depends on a function parameter.
pub fn has_bad_param_dep_q(
    m: &mut MetaM<'_>,
    ys: &LArray<Expr>,
    ind_params: &LArray<Expr>,
) -> MetaResult<LOption<Prod<Expr, Expr>>> {
    for p in ind_params.iter() {
        for y in ys.iter() {
            if aux::expr_depends_on_at_has_bad_index_dep(m, p.clone(), fvar_id(y))? {
                return Ok(LOption::some(Prod::new(p.clone(), y.clone())));
            }
        }
    }
    Ok(LOption::none())
}

/// `nonIndicesFirst recArgInfos`: the arguments that are indices of others last.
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
pub fn inductive_groups(
    m: &mut MetaM<'_>,
    rec_arg_infos: LArray<RecArgInfo>,
) -> MetaResult<LArray<IndGroupInst>> {
    let mut ret: Vec<IndGroupInst> = Vec::new();
    for r in rec_arg_infos.iter() {
        let x = r.ind_group_inst().clone();
        let mut any = false;
        for y in &ret {
            if lean_calls::lean::elab::pre_definition::structural::ind_group_info::is_def_eq(
                m,
                y.clone(),
                x.clone(),
            )? {
                any = true;
                break;
            }
        }
        if !any {
            ret.push(x);
        }
    }
    Ok(LArray::from_vec(ret))
}

/// `maxCombinationSize`.
const MAX_COMBINATION_SIZE: u128 = 10;

/// `allCombinations xss`: every choice of one element per array, unless there are too many.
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
