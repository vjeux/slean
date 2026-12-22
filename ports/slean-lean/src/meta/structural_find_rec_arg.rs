//! Port of `getRecArgInfo`, `findRecArgCandidates` and `tryCandidates` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/Structural/FindRecArg.lean` (Copyright (c) 2021 Microsoft
//! Corporation, Apache 2.0): the candidate recursive arguments of a structurally recursive
//! group, and the search over them. One implementation for both callers: slean-sym's
//! structural recursion calls it directly and slean-elab's FindRecArg exports wrap it (the
//! rest of the module is slean-elab's). Moved from slean-sym (elab-decl, agreed with
//! kernel-perf and the coordinator, Dec 10).

use crate::core::rt::message::{MessageData, indent_d, indent_expr, of_str};
use crate::core::rt::trace::trace;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::elab::pre_definition::structural::find_rec_arg::{
    RecArgCandidate, RecArgCandidateApi, RecArgCandidates, RecArgCandidatesApi,
};
use lean_types::lean::elab::pre_definition::structural::ind_group_info::{
    IndGroupInst, IndGroupInstApi,
};
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

static ELAB_DEFINITION_STRUCTURAL: lean_obj::statics::LeanLazy<Name> =
    lean_obj::statics::LeanLazy::new(|| {
        let anonymous = Name::from_obj(lean_obj::Obj::boxed(0));
        ["Elab", "definition", "structural"]
            .iter()
            .fold(anonymous, |n, c| Name::str(n, lean_obj::LString::new(c)))
    });

trait NatExt {
    fn to_usize(&self) -> Option<usize>;
}

impl NatExt for Nat {
    fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|v| usize::try_from(v).ok())
    }
}

/// `toMessageData n` for a natural number.
fn nat_msg(n: &Nat) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `x.fvarId!.getDecl`.
fn get_fvar_local_decl(m: &mut MetaM<'_>, x: &Expr) -> Res<LocalDecl> {
    let id = crate::data::vocab::expr::fvar_id_bang(x);
    crate::meta::imports::fvar_id_get_decl(m, id)
}

/// `e.getAppFn` and `e.getAppArgs`.
fn get_app(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let next = r#fn.clone();
        f = next;
    }
    args.reverse();
    (f, args)
}

/// `FixedParamPerm.isFixed perm i`.
fn perm_is_fixed(perm: &LArray<lean_types::Option<Nat>>, i: usize) -> bool {
    matches!(perm.get(i).map(|o| o.get().is_some()), Some(true))
}

/// Whether a `try … catch` handler sees `ex` (`Core.tryCatch` rethrows interrupts and runtime
/// exceptions).
fn caught(ex: &Exception) -> bool {
    use lean_obj::except::LeanException;
    !(ex.is_interrupt() || ex.is_runtime())
}

/// `throwError msg` in `MetaM`.
fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> Res<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `panic! msg`'s message (the caller then takes the type's `default`).
fn lean_panic(msg: &str) {
    let none = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(&none, lean_obj::LString::new(msg));
}
fn c(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

fn of_name(n: &Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n.clone())
}

fn of_nat(n: usize) -> MessageData {
    nat_msg(&Nat::from_u64(n as u64))
}

fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn group_msg(g: &IndGroupInst) -> MessageData {
    crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_to_message_data(
        g.clone(),
    )
}

/// `getRecArgInfo fnName fixedParamPerm xs i`: the recursive argument information for the
/// `i`-th parameter, or the reason it cannot be one.
pub fn get_rec_arg_info(
    m: &mut MetaM<'_>,
    fn_name: &Name,
    fixed_param_perm: &LArray<lean_types::Option<Nat>>,
    xs: &[Expr],
    i: &Nat,
) -> Res<RecArgInfo> {
    if fixed_param_perm.len() != xs.len() {
        return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(
            "PANIC at Lean.Elab.Structural.getRecArgInfo Lean.Elab.PreDefinition.Structural.FindRecArg:53:2: assertion violation: fixedParamPerm.size = xs.size\n  ",
        ));
    }
    let Some(iu) = i.to_usize().filter(|&iu| iu < xs.len()) else {
        let msg = c(
            c(
                c(
                    c(of_str("the index #"), nat_msg(&i.add(&Nat::small(1)))),
                    of_str(" exceeds "),
                ),
                of_nat(xs.len()),
            ),
            of_str(", the number of parameters"),
        );
        return throw(m, msg);
    };
    if perm_is_fixed(fixed_param_perm, iu) {
        return throw(m, of_str("it is unchanged in the recursive calls"));
    }
    let x = &xs[iu];
    let local_decl = get_fvar_local_decl(m, x)?;
    let (is_let, ty) = match local_decl.view() {
        LocalDeclView::Cdecl { r#type, .. } => (false, r#type.clone()),
        LocalDeclView::Ldecl { r#type, nondep, .. } => (!nondep, r#type.clone()),
        LocalDeclView::_Phantom(..) => unreachable!(),
    };
    if is_let {
        return throw(m, of_str("it is a let-binding"));
    }
    let x_type = m.whnf_d(ty)?;
    let (head, ind_args) = get_app(&x_type);
    // `matchConstInduct xType.getAppFn failK k`.
    let ind = match head.view() {
        ExprView::Const { decl_name, us } => {
            use crate::core::rt::core_m::CoreOps;
            let env = m.inner().env();
            match crate::env::environment::find_q(env, decl_name.clone(), false)
                .get()
                .map(|ci| ci.view())
            {
                Some(ConstantInfoView::InductInfo { val }) => Some((val.clone(), us.clone())),
                _ => None,
            }
        }
        _ => None,
    };
    let Some((ind_info, us)) = ind else {
        return throw(m, of_str("its type is not an inductive"));
    };
    let num_params = ind_info
        .num_params()
        .to_usize()
        .unwrap_or(usize::MAX)
        .min(ind_args.len());
    let ind_params: Vec<Expr> = ind_args[..num_params].to_vec();
    let ind_indices: Vec<Expr> = ind_args[num_params..].to_vec();
    let ind_name = ind_info.to_constant_val().name().clone();
    if !ind_indices
        .iter()
        .all(|e| matches!(e.view(), ExprView::Fvar { .. }))
    {
        let msg = c(
            c(
                c(of_str("its type "), of_name(&ind_name)),
                of_str(" is an inductive family and indices are not variables"),
            ),
            indent_expr(&x_type),
        );
        return throw(m, msg);
    }
    let all_diff = (0..ind_indices.len())
        .all(|a| (a + 1..ind_indices.len()).all(|b| !eqv(&ind_indices[a], &ind_indices[b])));
    if !all_diff {
        let msg = c(
            c(
                c(of_str("its type "), of_name(&ind_name)),
                of_str(" is an inductive family and indices are not pairwise distinct"),
            ),
            indent_expr(&x_type),
        );
        return throw(m, msg);
    }
    let ys = crate::meta::fixed_params::perm_pick_varying_as::<Expr>(
        fixed_param_perm,
        &LArray::from_vec(xs.to_vec()),
    );
    let indices_arr = LArray::from_vec(ind_indices.clone());
    if let Some(p) = crate::elab::pre_definition::structural::find_rec_arg::has_bad_index_dep_q(
        m,
        &ys,
        &indices_arr,
    )?
    .get()
    {
        let (index, y) = (p.fst().clone(), p.snd().clone());
        let msg = c(
            c(
                c(
                    c(
                        c(
                            c(
                                c(of_str("its type "), of_name(&ind_name)),
                                of_str(" is an inductive family"),
                            ),
                            indent_expr(&x_type),
                        ),
                        of_str("\nand index"),
                    ),
                    indent_expr(&index),
                ),
                of_str("\ndepends on the non index"),
            ),
            indent_expr(&y),
        );
        return throw(m, msg);
    }
    let params_arr = LArray::from_vec(ind_params.clone());
    if let Some(p) = crate::elab::pre_definition::structural::find_rec_arg::has_bad_param_dep_q(
        m,
        &ys,
        &params_arr,
    )?
    .get()
    {
        let (ind_param, y) = (p.fst().clone(), p.snd().clone());
        let msg = c(
            c(
                c(
                    c(
                        c(
                            c(
                                of_str("its type is an inductive datatype"),
                                indent_expr(&x_type),
                            ),
                            of_str("\nand the datatype parameter"),
                        ),
                        indent_expr(&ind_param),
                    ),
                    of_str("\ndepends on the function parameter"),
                ),
                indent_expr(&y),
            ),
            of_str("\nwhich is not fixed."),
        );
        return throw(m, msg);
    }
    let ind_all: Vec<Name> = ind_info.all().iter().cloned().collect();
    let ind_idx = match ind_all
        .iter()
        .position(|n| lean_types::externs::init::prelude::name_beq(n, &ind_name))
    {
        Some(i) => i,
        None => {
            // A plain string literal: `panic!` does not interpolate it.
            return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(
                "PANIC at Lean.Elab.Structural.getRecArgInfo Lean.Elab.PreDefinition.Structural.FindRecArg:96:59: {indInfo.name} not in {indInfo.all}",
            ));
            0
        }
    };
    let mut indices_pos = Vec::with_capacity(ind_indices.len());
    for index in &ind_indices {
        match xs.iter().position(|x| eqv(x, index)) {
            Some(i) => indices_pos.push(Nat::from_u64(i as u64)),
            None => {
                lean_panic(
                    "PANIC at Lean.Elab.Structural.getRecArgInfo Lean.Elab.PreDefinition.Structural.FindRecArg:97:107: unreachable code has been reached",
                );
                indices_pos.push(Nat::small(0));
            }
        }
    }
    let group_info =
        crate::elab::pre_definition::structural::ind_group_info::of_inductive_val(ind_info.clone());
    let ind_group_inst = IndGroupInst::mk(group_info, us, LArray::from_vec(ind_params));
    Ok(RecArgInfo::mk(
        fn_name.clone(),
        fixed_param_perm.clone(),
        i.clone(),
        LArray::from_vec(indices_pos),
        ind_group_inst,
        Nat::from_u64(ind_idx as u64),
    ))
}

/// `findRecArgCandidates fnNames fixedParamPerms xs values termMeasure?s`: the combinations of
/// recursive arguments to try, grouped by inductive group, and the report on the others.
pub fn find_rec_arg_candidates(
    m: &mut MetaM<'_>,
    fn_names: &[Name],
    fixed_param_perms: &FixedParamPerms,
    xs: &[Expr],
    values: &[Expr],
    term_measure_qs: &[lean_types::Option<TerminationMeasure>],
) -> Res<RecArgCandidates> {
    let mut report = of_str("");
    let mut candidates: Vec<RecArgCandidate> = Vec::new();
    let mut rec_arg_infoss: Vec<LArray<RecArgInfo>> = Vec::new();
    let xs_arr = LArray::from_vec(xs.to_vec());
    let perms: Vec<_> = fixed_param_perms.perms().iter().cloned().collect();
    let n = fn_names
        .len()
        .min(values.len())
        .min(term_measure_qs.len())
        .min(perms.len());
    for i in 0..n {
        let p = crate::elab::pre_definition::structural::find_rec_arg::get_rec_arg_infos(
            m,
            fn_names[i].clone(),
            perms[i].clone(),
            xs_arr.clone(),
            values[i].clone(),
            term_measure_qs[i].clone(),
        )?;
        report = c(report, p.snd().clone());
        rec_arg_infoss.push(p.fst().clone());
    }
    let rec_arg_infoss: Vec<LArray<RecArgInfo>> = rec_arg_infoss
        .iter()
        .map(crate::elab::pre_definition::structural::find_rec_arg::non_indices_first)
        .collect();
    let flat: Vec<RecArgInfo> = rec_arg_infoss
        .iter()
        .flat_map(|a| a.iter().cloned())
        .collect();
    {
        let flat2 = flat.clone();
        trace(m, ELAB_DEFINITION_STRUCTURAL.get(), || {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let mut it = flat2.iter().map(|r| {
                ::lean_types::lean::elab::pre_definition::structural::rec_arg_info::lean_elab_structural_inst_repr_rec_arg_info_repr::<crate::data::derive_rt::Rt>(
                    r.clone(),
                    &Nat::small(0),
                )
            });
            // `.joinSep (… map (repr ·)) Format.line`.
            let joined = match it.next() {
                None => Format::nil(),
                Some(first) => it.fold(first, |acc, f| {
                    Format::append(Format::append(acc, Format::line()), f)
                }),
            };
            c(
                of_str("recArgInfos:"),
                indent_d(crate::data::vocab::message::message_of_format(joined)),
            )
        })?;
    }
    let groups: Vec<IndGroupInst> =
        crate::elab::pre_definition::structural::find_rec_arg::inductive_groups(
            m,
            LArray::from_vec(flat),
        )?
        .iter()
        .cloned()
        .collect();
    {
        let g2 = groups.clone();
        trace(m, ELAB_DEFINITION_STRUCTURAL.get(), || {
            let list = g2.iter().rev().fold(lean_types::List::nil(), |l, g| {
                lean_types::List::cons(group_msg(g), l)
            });
            c(
                of_str("inductive groups: "),
                crate::data::vocab::message::message_of_list(list),
            )
        })?;
    }
    if groups.is_empty() {
        report = c(
            report,
            of_str("no parameters suitable for structural recursion"),
        );
    }
    for group in &groups {
        let mut rec_arg_infoss2: Vec<LArray<RecArgInfo>> = Vec::new();
        for (value, infos) in values.iter().zip(rec_arg_infoss.iter()) {
            rec_arg_infoss2.push(
                crate::elab::pre_definition::structural::find_rec_arg::args_in_group(
                    m,
                    group.clone(),
                    xs_arr.clone(),
                    value.clone(),
                    infos,
                )?,
            );
        }
        if let Some(idx) = rec_arg_infoss2.iter().position(|a| a.is_empty()) {
            let fname = match fn_names.get(idx) {
                Some(n) => n.clone(),
                None => {
                    lean_panic("Error: index out of bounds");
                    Name::anonymous()
                }
            };
            report = c(
                report,
                c(
                    c(
                        c(
                            c(of_str("Skipping arguments of type "), group_msg(group)),
                            of_str(", as "),
                        ),
                        of_name(&fname),
                    ),
                    of_str(" has no compatible argument.\n"),
                ),
            );
            continue;
        }
        let arr = LArray::from_vec(rec_arg_infoss2);
        match ::lean_obj::retype::<_, lean_types::Option<LArray<LArray<RecArgInfo>>>>(
            crate::elab::pre_definition::structural::find_rec_arg::all_combinations(
                ::lean_obj::retype_ref(&arr),
            ),
        )
        .get()
        {
            Some(combs) => {
                for comb in combs.iter() {
                    candidates.push(RecArgCandidate::mk(group.clone(), comb.clone()));
                }
            }
            None => {
                let m1 = c(
                    c(
                        of_str("Too many possible combinations of parameters of type "),
                        group_msg(group),
                    ),
                    of_str(" (or "),
                );
                let m2 = of_str(
                    "please indicate the recursive argument explicitly using `termination_by structural`).\n",
                );
                report = c(report, c(m1, m2));
            }
        }
    }
    Ok(RecArgCandidates::mk(LArray::from_vec(candidates), report))
}

/// `tryCandidates fnNames xs values candidates k`: `k` on the first candidate whose group has a
/// `.brecOn` and for which it succeeds (`commitIfNoEx`: a failed attempt's state rolled back);
/// otherwise the report of every failure.
pub fn try_candidates<R>(
    m: &mut MetaM<'_>,
    fn_names: &[Name],
    xs: &[Expr],
    values: &[Expr],
    candidates: &RecArgCandidates,
    mut k: impl FnMut(&mut MetaM<'_>, &[RecArgInfo]) -> Res<R>,
) -> Res<R> {
    let mut report = candidates.report().clone();
    for candidate in candidates.candidates().iter() {
        let saved = m.save_state()?;
        let attempt = (|| -> Res<R> {
            let group = candidate.group();
            let brec = crate::elab::pre_definition::structural::ind_group_info::brec_on_name(
                group.to_ind_group_info(),
                &Nat::small(0),
            );
            use crate::core::rt::core_m::CoreOps;
            let env = m.inner().env();
            if !crate::env::environment::contains(env, brec, true) {
                return throw(
                    m,
                    c(
                        c(of_str("the type "), group_msg(group)),
                        of_str(" does not have a `.brecOn` recursor"),
                    ),
                );
            }
            let comb: Vec<RecArgInfo> = candidate.comb().iter().cloned().collect();
            k(m, &comb)
        })();
        match attempt {
            Ok(r) => return Ok(r),
            Err(ex) => {
                // `commitIfNoEx` and the `catch` around it (`Core.tryCatch`): interrupts and
                // runtime exceptions pass through both untouched.
                if !caught(&ex) {
                    return Err(ex);
                }
                m.restore(&saved)?;
                let pm =
                    crate::elab::pre_definition::structural::find_rec_arg::pretty_parameter_set(
                        m,
                        &LArray::from_vec(fn_names.to_vec()),
                        LArray::from_vec(xs.to_vec()),
                        LArray::from_vec(values.to_vec()),
                        candidate.comb().clone(),
                    )?;
                let em = crate::env::exception::to_message_data(ex);
                report = c(
                    report,
                    c(
                        c(c(c(of_str("Cannot use "), pm), of_str(":")), indent_d(em)),
                        of_str("\n"),
                    ),
                );
            }
        }
    }
    let report = c(of_str("failed to infer structural recursion:\n"), report);
    {
        let r2 = report.clone();
        trace(m, ELAB_DEFINITION_STRUCTURAL.get(), || {
            c(of_str("tryCandidates:\n"), r2.clone())
        })?;
    }
    throw(m, report)
}
