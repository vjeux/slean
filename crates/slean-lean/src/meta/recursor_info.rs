//! Port of Lean v4.36.0's `src/Lean/Meta/RecursorInfo.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `mkRecursorInfo`, the analysis of a (user-defined)
//! recursor's parameters, indices, major premise, motive universe and minor premises; the
//! `RecursorInfo` accessors, `getMajorPos?` and the `recursor` attribute's parameter parser. The
//! attribute's registration is startup code (compiler-ir's).

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::Nat;
use lean_types::lean::declaration::{ConstantInfoView, RecursorValApi as _};
use lean_types::lean::meta::recursor_info::{
    RecursorInfo, RecursorInfoApi as _, RecursorUnivLevelPos, RecursorUnivLevelPosApi as _,
};
use slean_leanobj::fx::FxHashSet;

type R<T> = MetaResult<T>;

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn cname(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn list<T: lean_obj::Value>(v: Vec<T>) -> List<T> {
    v.into_iter()
        .rev()
        .fold(List::nil(), |l, x| List::cons(x, l))
}

/// `getConstInfoRec n`.
fn get_const_info_rec(
    m: &mut MetaM<'_>,
    n: &Name,
) -> R<lean_types::lean::declaration::RecursorVal> {
    let Some(c) = crate::meta::imports::environment_find_q(&m.env(), n) else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, n.clone())
            .map(|_| unreachable!("a throw returned"));
    };
    match c.view() {
        ConstantInfoView::RecInfo { val } => Ok(val.clone()),
        _ => throw(m, m!("`", cname(n), "` is not a recursor")),
    }
}

/// `getMajorPosIfAuxRecursor? declName majorPos?`.
fn get_major_pos_if_aux_recursor_q(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    major_pos: Option<usize>,
) -> R<Option<usize>> {
    if major_pos.is_some() {
        return Ok(major_pos);
    }
    if !crate::core::aux_recursor::is_aux_recursor(m.env(), decl_name.clone()) {
        return Ok(None);
    }
    let NameView::Str { pre: p, str: s } = decl_name.view() else {
        return Ok(None);
    };
    let s = s.as_str();
    let rec_on = crate::lean_globals::lean::aux_recursor::REC_ON_SUFFIX
        .get()
        .as_str()
        .to_string();
    let cases_on = crate::lean_globals::lean::aux_recursor::CASES_ON_SUFFIX
        .get()
        .as_str()
        .to_string();
    let brec_on = crate::lean_globals::lean::aux_recursor::BREC_ON_SUFFIX
        .get()
        .as_str()
        .to_string();
    if s != rec_on && s != cases_on && s != brec_on {
        return Ok(None);
    }
    let rec_name = Name::str(p.clone(), lean_obj::LString::new("rec"));
    let val = get_const_info_rec(m, &rec_name)?;
    let extra = if s == cases_on {
        1
    } else {
        usize_of(val.num_motives())
    };
    Ok(Some(
        usize_of(val.num_params()) + usize_of(val.num_indices()) + extra,
    ))
}

/// `checkMotive declName motive motiveArgs`.
fn check_motive(m: &mut MetaM<'_>, decl_name: &Name, motive: &Expr, motive_args: &[Expr]) -> R<()> {
    if !(motive.is_fvar() && motive_args.iter().all(|a| a.is_fvar())) {
        return throw(
            m,
            m!(
                "invalid user defined recursor `",
                cname(decl_name),
                "`, result type must be of the form `C t`, where `C` is a bound variable, and t is a (possibly empty) sequence of bound variables"
            ),
        );
    }
    Ok(())
}

/// `getNumParams xs motive 0`.
fn get_num_params(xs: &[Expr], motive: &Expr) -> usize {
    xs.iter().position(|x| motive == x).unwrap_or(xs.len())
}

/// `getMajorPosDepElim declName majorPos? xs motiveArgs`.
fn get_major_pos_dep_elim(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    major_pos: Option<usize>,
    xs: &[Expr],
    motive_args: &[Expr],
) -> R<(Expr, usize, bool)> {
    match major_pos {
        Some(p) => {
            if p < xs.len() {
                let major = xs[p].clone();
                let dep_elim = motive_args.contains(&major);
                Ok((major, p, dep_elim))
            } else {
                throw(
                    m,
                    m!(
                        "invalid major premise position for user defined recursor, recursor has only ",
                        xs.len().to_string(),
                        " arguments"
                    ),
                )
            }
        }
        None => {
            let Some(major) = motive_args.last().cloned() else {
                return throw(
                    m,
                    m!(
                        "invalid user defined recursor, `",
                        cname(decl_name),
                        "` does not support dependent elimination, and position of the major premise was not specified (solution: set attribute `[recursor <pos>]`, where `<pos>` is the position of the major premise)"
                    ),
                );
            };
            match xs.iter().position(|x| *x == major) {
                Some(p) => Ok((major, p, true)),
                None => throw(m, m!("ill-formed recursor `", cname(decl_name), "`")),
            }
        }
    }
}

/// `Iargs.findIdxM? fun Iarg => isDefEq Iarg x`.
fn find_def_eq(m: &mut MetaM<'_>, iargs: &[Expr], x: &Expr) -> R<Option<usize>> {
    for (j, a) in iargs.iter().enumerate() {
        if m.is_def_eq(a.clone(), x.clone())? {
            return Ok(Some(j));
        }
    }
    Ok(None)
}

/// `getParamsPos declName xs numParams Iargs`.
fn get_params_pos(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    xs: &[Expr],
    num_params: usize,
    iargs: &[Expr],
) -> R<Vec<Option<usize>>> {
    let mut out = Vec::new();
    for x in xs.iter().take(num_params) {
        match find_def_eq(m, iargs, x)? {
            Some(j) => out.push(Some(j)),
            None => {
                let decl = m.get_fvar_local_decl(x)?;
                if (crate::data::vocab::local_context::binder_info(&decl) as u8)
                    == BinderInfo::InstImplicit as u8
                {
                    out.push(None);
                } else {
                    return throw(
                        m,
                        m!(
                            "invalid user defined recursor `",
                            cname(decl_name),
                            "`, type of the major premise does not contain the recursor parameter"
                        ),
                    );
                }
            }
        }
    }
    Ok(out)
}

/// `getIndicesPos declName xs majorPos numIndices Iargs`.
fn get_indices_pos(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    xs: &[Expr],
    major_pos: usize,
    num_indices: usize,
    iargs: &[Expr],
) -> R<Vec<usize>> {
    let mut out = Vec::new();
    for i in 0..num_indices {
        let i = major_pos - num_indices + i;
        let x = xs[i].clone();
        match find_def_eq(m, iargs, &x)? {
            Some(j) => out.push(j),
            None => {
                return throw(
                    m,
                    m!(
                        "invalid user defined recursor `",
                        cname(decl_name),
                        "`, type of the major premise does not contain the recursor index"
                    ),
                );
            }
        }
    }
    Ok(out)
}

/// `getMotiveLevel declName motiveResultType`.
fn get_motive_level(m: &mut MetaM<'_>, decl_name: &Name, ty: &Expr) -> R<Level> {
    if let ExprView::Sort { u } = ty.view() {
        if matches!(
            u.view(),
            lean_types::lean::level::LevelView::Zero
                | lean_types::lean::level::LevelView::Param { .. }
        ) {
            return Ok(u.clone());
        }
    }
    throw(
        m,
        m!(
            "invalid user defined recursor `",
            cname(decl_name),
            "`, motive result sort must be Prop or `Sort u` where u is a universe level parameter"
        ),
    )
}

/// `getUnivLevelPos declName lparams motiveLvl Ilevels`.
fn get_univ_level_pos(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    lparams: &[Name],
    motive_lvl: &Level,
    ilevels: &[Level],
) -> R<Vec<RecursorUnivLevelPos>> {
    let mut out = Vec::new();
    for p in lparams {
        let lp = Level::param(p.clone());
        if *motive_lvl == lp {
            out.push(RecursorUnivLevelPos::motive());
        } else {
            match ilevels.iter().position(|u| *u == lp) {
                Some(i) => out.push(RecursorUnivLevelPos::major_type(Nat::small(i))),
                None => {
                    return throw(
                        m,
                        m!(
                            "invalid user defined recursor `",
                            cname(decl_name),
                            "`, major premise type does not contain universe level parameter `",
                            crate::data::vocab::message::message_of_name(p.clone()),
                            "`"
                        ),
                    );
                }
            }
        }
    }
    Ok(out)
}

/// `(e.find? fun e => e == motive).isSome`.
fn contains_expr(e: &Expr, target: &Expr) -> bool {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo = vec![e.clone()];
    while let Some(s) = todo.pop() {
        if !seen.insert(s.as_obj().addr()) {
            continue;
        }
        if s == *target {
            return true;
        }
        match s.view() {
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// `getProduceMotiveAndRecursive xs numParams numIndices majorPos motive`.
fn get_produce_motive_and_recursive(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    num_params: usize,
    num_indices: usize,
    major_pos: usize,
    motive: &Expr,
) -> R<(Vec<bool>, bool)> {
    let mut produce_motive = Vec::new();
    let mut recursor = false;
    for (i, x) in xs.iter().enumerate() {
        if i < num_params + 1 {
            continue;
        }
        if major_pos.saturating_sub(num_indices) <= i && i <= major_pos {
            continue;
        }
        let x_type = m.infer_type(x.clone())?;
        let rec0 = recursor;
        let (pm, rec) = m.forall_telescope_reducing(
            x_type,
            false,
            false,
            |m, minor_args, minor_result_type| {
                let res = minor_result_type.get_app_fn().clone();
                let pm = res == *motive;
                let rec = if rec0 {
                    rec0
                } else {
                    let mut any = false;
                    for a in minor_args {
                        let t = m.infer_type(a.clone())?;
                        if contains_expr(&t, motive) {
                            any = true;
                            break;
                        }
                    }
                    any
                };
                Ok((pm, rec))
            },
        )?;
        produce_motive.push(pm);
        recursor = rec;
    }
    Ok((produce_motive, recursor))
}

/// `checkMotiveResultType declName motiveArgs motiveResultType motiveTypeParams`.
fn check_motive_result_type(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    motive_args: &[Expr],
    ty: &Expr,
    params: &[Expr],
) -> R<()> {
    if !matches!(ty.view(), ExprView::Sort { .. }) || motive_args.len() != params.len() {
        return throw(
            m,
            m!(
                "invalid user defined recursor `",
                cname(decl_name),
                "`, motive must have a type of the form (C : Pi (i : B A), I A i -> Type), where A is a (possibly empty) sequence of variables (aka parameters), (i : B A) is a (possibly empty) telescope (aka indices), and I is a constant"
            ),
        );
    }
    Ok(())
}

/// `mkRecursorInfoCore declName majorPos?`.
pub fn mk_recursor_info_core(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    major_pos: Option<usize>,
) -> R<RecursorInfo> {
    let Some(cinfo) = crate::meta::imports::environment_find_q(&m.env(), decl_name) else {
        return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(m, decl_name.clone())
            .map(|_| unreachable!("a throw returned"));
    };
    let major_pos = get_major_pos_if_aux_recursor_q(m, decl_name, major_pos)?;
    let cty = crate::data::vocab::declaration::ci_type(&cinfo);
    let lparams: Vec<Name> = crate::data::vocab::declaration::level_params(&cinfo)
        .iter()
        .cloned()
        .collect();
    m.forall_telescope_reducing(cty, false, false, |m, xs, ty| {
        let motive = ty.get_app_fn().clone();
        let motive_args = ty.get_app_args();
        check_motive(m, decl_name, &motive, &motive_args)?;
        let num_params = get_num_params(xs, &motive);
        let (major, major_pos, dep_elim) = get_major_pos_dep_elim(m, decl_name, major_pos, xs, &motive_args)?;
        let num_indices = if dep_elim { motive_args.len().saturating_sub(1) } else { motive_args.len() };
        if major_pos < num_indices {
            return throw(m, m!(
                "invalid user defined recursor `",
                cname(decl_name),
                "`, indices must occur before major premise"
            ));
        }
        let major_type = m.infer_type(major)?;
        let i_fn = major_type.get_app_fn().clone();
        let iargs = major_type.get_app_args();
        let ExprView::Const { decl_name: iname, us: ilevels } = i_fn.view() else {
            return throw(m, m!(
                "invalid user defined recursor `",
                cname(decl_name),
                "`, type of the major premise must be of the form (I ...), where I is a constant"
            ));
        };
        let (iname, ilevels): (Name, Vec<Level>) = (iname.clone(), ilevels.iter().cloned().collect());
        let params_pos = get_params_pos(m, decl_name, xs, num_params, &iargs)?;
        let indices_pos = get_indices_pos(m, decl_name, xs, major_pos, num_indices, &iargs)?;
        let motive_type = m.infer_type(motive.clone())?;
        let n_args = xs.len();
        let xs = xs.to_vec();
        m.forall_telescope_reducing(motive_type, false, false, |m, motive_type_params, motive_result_type| {
            check_motive_result_type(m, decl_name, &motive_args, &motive_result_type, motive_type_params)?;
            let motive_lvl = get_motive_level(m, decl_name, &motive_result_type)?;
            let univ_level_pos = get_univ_level_pos(m, decl_name, &lparams, &motive_lvl, &ilevels)?;
            let (produce_motive, recursive) =
                get_produce_motive_and_recursive(m, &xs, num_params, num_indices, major_pos, &motive)?;
            Ok(RecursorInfo::mk(
                decl_name.clone(),
                iname.clone(),
                list(univ_level_pos),
                dep_elim,
                recursive,
                Nat::small(n_args),
                Nat::small(major_pos),
                list(params_pos.iter().map(|p| lean_types::Option::from_option(p.map(Nat::small))).collect()),
                list(indices_pos.iter().map(|&j| Nat::small(j)).collect()),
                list(produce_motive.into_iter().map(lean_types::Boxed::new).collect()),
            ))
        })
    })
}

/// `mkRecursorInfo declName majorPos?`.
pub fn mk_recursor_info(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    major_pos: Option<usize>,
) -> R<RecursorInfo> {
    let major_pos = match major_pos {
        Some(p) => Some(p),
        None => crate::meta::recursor_info::exports::get_major_pos_q(m.env(), decl_name.clone())
            .get()
            .map(usize_of),
    };
    mk_recursor_info_core(m, decl_name, major_pos)
}

// -------------------------------------------------------------------------------------------------
// RecursorInfo's accessors (Nat subtraction truncates, as in Lean)

/// `info.numParams`: `info.paramsPos.length`.
pub fn num_params(info: &RecursorInfo) -> Nat {
    use lean_types::lean::meta::recursor_info::RecursorInfoApi as _;
    Nat::small(info.params_pos().len())
}

/// `info.numIndices`: `info.indicesPos.length`.
pub fn num_indices(info: &RecursorInfo) -> Nat {
    use lean_types::lean::meta::recursor_info::RecursorInfoApi as _;
    Nat::small(info.indices_pos().len())
}

/// `info.motivePos`: `info.numParams`.
pub fn motive_pos(info: &RecursorInfo) -> Nat {
    num_params(info)
}

/// `info.firstIndexPos`: `info.majorPos - info.numIndices`.
pub fn first_index_pos(info: &RecursorInfo) -> Nat {
    use lean_types::lean::meta::recursor_info::RecursorInfoApi as _;
    info.major_pos().sub(&num_indices(info))
}

/// `info.isMinor pos`: neither a parameter, the motive, an index nor the major premise.
pub fn is_minor(info: &RecursorInfo, pos: &Nat) -> bool {
    use lean_types::lean::meta::recursor_info::RecursorInfoApi as _;
    if *pos <= motive_pos(info) {
        false
    } else {
        !(first_index_pos(info) <= *pos && *pos <= *info.major_pos())
    }
}

/// `info.numMinors`: `numArgs - motivePos - 1 - (majorPos + 1 - firstIndexPos)`.
pub fn num_minors(info: &RecursorInfo) -> Nat {
    use lean_types::lean::meta::recursor_info::RecursorInfoApi as _;
    let r = info.num_args().sub(&motive_pos(info)).sub(&Nat::small(1));
    r.sub(
        &info
            .major_pos()
            .add(&Nat::small(1))
            .sub(&first_index_pos(info)),
    )
}

/// `getMajorPos? env declName`: the `[recursor n]` attribute's parameter.
pub fn get_major_pos_q(env: Environment, decl_name: Name) -> Option<Nat> {
    crate::env::attributes::get_param_q(
        lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        crate::lean_globals::lean::meta::recursor_info::RECURSOR_ATTRIBUTE.get(),
        env,
        decl_name,
    )
    .get()
    .cloned()
}

crate::static_name! {
    K_ATTR_RECURSOR = "Lean.Parser.Attr.recursor";
}

/// `Attribute.Recursor.getMajorPos stx` in `AttrM`: the `[recursor n]` argument, 1-based in the
/// syntax, as a 0-based position.
pub fn attribute_recursor_get_major_pos(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    stx: &Syntax,
) -> Result<Nat, lean_types::lean::exception::Exception> {
    fn throw_at<T>(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        stx: &Syntax,
        msg: MessageData,
    ) -> Result<T, lean_types::lean::exception::Exception> {
        use crate::core::rt::core_m::CoreOps as _;
        use crate::core::rt::trace::TraceM as _;
        m.with_ref(stx.clone(), |m| {
            let r = m.ref_();
            let msg = m.add_message_context(msg)?;
            Err(lean_types::lean::exception::Exception::error(r, msg))
        })
    }
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()) == *K_ATTR_RECURSOR.get()
    {
        let arg = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
        let pos = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&arg)
            .get()
            .cloned()
            .unwrap_or_else(|| Nat::small(0));
        if pos.is_zero() {
            return throw_at(
                m,
                stx,
                m!("major premise position must be greater than zero"),
            );
        }
        Ok(pos.sub(&Nat::small(1)))
    } else {
        throw_at(
            m,
            stx,
            m!("unexpected attribute argument, numeral expected"),
        )
    }
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.numParams", boxed)]
    pub fn num_params(info: &RecursorInfo) -> Nat {
        super::num_params(info)
    }
    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.numIndices", boxed)]
    pub fn num_indices(info: &RecursorInfo) -> Nat {
        super::num_indices(info)
    }
    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.motivePos", boxed)]
    pub fn motive_pos(info: &RecursorInfo) -> Nat {
        super::motive_pos(info)
    }
    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.firstIndexPos", boxed)]
    pub fn first_index_pos(info: &RecursorInfo) -> Nat {
        super::first_index_pos(info)
    }
    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.isMinor", boxed)]
    pub fn is_minor(info: &RecursorInfo, pos: &Nat) -> bool {
        super::is_minor(info, pos)
    }
    #[lean_obj::lean_export("Lean.Meta.RecursorInfo.numMinors", boxed)]
    pub fn num_minors(info: &RecursorInfo) -> Nat {
        super::num_minors(info)
    }
    #[lean_obj::lean_export("Lean.Meta.getMajorPos?")]
    pub fn get_major_pos_q(env: Environment, decl_name: Name) -> lean_types::Option<Nat> {
        lean_types::Option::from_option(super::get_major_pos_q(env, decl_name))
    }
    #[lean_obj::lean_export("Lean.Meta.Attribute.Recursor.getMajorPos", boxed)]
    pub fn attribute_recursor_get_major_pos(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        stx: Syntax,
    ) -> Result<Nat, lean_types::lean::exception::Exception> {
        super::attribute_recursor_get_major_pos(m, &stx)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.mkRecursorInfo", boxed)]
    pub fn mk_recursor_info(
        m: &mut MetaM<'_>,
        decl_name: Name,
        major_pos: lean_types::Option<Nat>,
    ) -> R<RecursorInfo> {
        super::mk_recursor_info(m, &decl_name, major_pos.get().map(usize_of))
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insttostringbool_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringBool___lam__0___boxed" / 1;
        pap fn p_l_insttostringoption_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instToStringOption___redArg___lam__0" / 2;
        pap fn p_l_lean_meta_insttostringrecursorunivlevelpos_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instToStringRecursorUnivLevelPos___lam__0" / 1;
        pap fn p_l_lean_meta_recursorinfo_insttostring_lam_0_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_RecursorInfo_instToString___lam__0" / 5;
        pap fn p_l_nat_reprfast_0() -> lean_obj::closure::Closure = "l_Nat_reprFast" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.RecursorInfo.instToString", module = "Lean.Meta.RecursorInfo")] pub c_l_lean_meta_recursorinfo_insttostring "Lean.Meta.RecursorInfo.instToString" = {
        let v1052_x_1 = obj(p_l_lean_meta_insttostringrecursorunivlevelpos_lam_0_0());
        let v1052_x_2 = obj(p_l_insttostringbool_lam_0_boxed_0());
        let v1052_x_3 = c_l_lean_meta_recursorinfo_insttostring_closed_1();
        let v1051_x_1 = c_l_lean_meta_recursorinfo_insttostring_closed_1();
        let v1052_x_4 = obj(p_l_insttostringoption_redarg_lam_0_1(v1051_x_1.clone()));
        obj(p_l_lean_meta_recursorinfo_insttostring_lam_0_4(v1052_x_4.clone(), v1052_x_3.clone(), v1052_x_2.clone(), v1052_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_recursorinfo_insttostring_closed_1 "Lean.Meta.RecursorInfo.instToString._closed_1" = { obj(p_l_nat_reprfast_0()) } }
}
