//! `Lean.Meta.SizeOf` (`Lean/Meta/SizeOf.lean`): the `SizeOf` instances of inductive types and
//! their specification theorems.

use crate::core::rt::message::{indent_expr, of_name};
use crate::core::rt::options::get_bool;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta_match::constructions::{
    add_decl, get_const_info_induct, get_const_info_rec, has_const,
};
use crate::meta_match::util::*;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantVal, ConstantValApi, ConstructorValApi, Declaration,
    DefinitionSafety, DefinitionVal, DefinitionValApi, InductiveVal, InductiveValApi,
    RecursorValApi, ReducibilityHints, TheoremVal, TheoremValApi,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::meta::basic::ContextApi;
use lean_types::prelude::*;
use std::collections::HashMap;

crate::meta_match_name! {
    SIZE_OF = "SizeOf",
    SIZE_OF_SIZE_OF = "SizeOf.sizeOf",
    SIZE_OF_MK = "SizeOf.mk",
    NAT = "Nat",
    NAT_ADD = "Nat.add",
    UNIT = "Unit",
    UNIT_UNIT = "Unit.unit",
    INST = "inst",
    X = "x",
    MM = "m",
    SIZE_OF_SPEC = "sizeOf_spec",
    SIZE_OF_INST = "_sizeOf_inst",
    NULL_KIND = "null",
    ATTR_GRIND = "Lean.Parser.Attr.grind",
    ATTR_GRIND_MOD = "Lean.Parser.Attr.grindMod",
    ATTR_GRIND_EQ = "Lean.Parser.Attr.grindEq",
    SIMP = "simp",
    GRIND = "grind",
    SIZE_OF_BASE = "_sizeOf",
    TR = "Meta.sizeOf",
    TR_MINOR = "Meta.sizeOf.minor",
    TR_MINOR_STEP = "Meta.sizeOf.minor.step",
    TR_AUX = "Meta.sizeOf.aux",
    TR_LOOP = "Meta.sizeOf.loop",
}

fn infer(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    infer_type(m, e)
}

/// `mkLocalInstances params k`: a `SizeOf` instance hypothesis for each parameter that has one.
fn mk_local_instances<T>(
    m: &mut MetaM<'_>,
    params: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    mk_local_instances_loop(m, params, 0, Vec::new(), Box::new(k))
}

/// `mkLocalInstances.loop params k i insts`.
fn mk_local_instances_loop<T>(
    m: &mut MetaM<'_>,
    params: &[Expr],
    i: usize,
    insts: Vec<Expr>,
    k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T> + '_>,
) -> R<T> {
    let Some(param) = params.get(i) else {
        return k(m, insts);
    };
    let param_type = infer(m, param)?;
    let inst_type = m.forall_telescope_reducing(param_type, false, false, |m, xs, _| {
        let ty = mk_app_n(param.clone(), xs);
        lean_obj::except::try_catch(
            m,
            |m| {
                let size_of = mk_app_m(m, SIZE_OF.get(), &[ty.clone()])?;
                Ok(Some(mk_forall_fvars(m, xs, size_of)?))
            },
            |_, _| Ok(None),
        )
    })?;
    match inst_type {
        None => mk_local_instances_loop(m, params, i + 1, insts, k),
        Some(inst_type) => {
            let inst_name =
                crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), INST.get().clone())?;
            m.with_local_decl(inst_name, BinderInfo::InstImplicit, inst_type, |m, inst| {
                let mut insts = insts;
                insts.push(inst);
                mk_local_instances_loop(m, params, i + 1, insts, k)
            })
        }
    }
}

/// `isInductiveHypothesis? motiveFVars fvar`.
fn is_inductive_hypothesis_q(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    fvar: &Expr,
) -> R<Option<Expr>> {
    let t = infer(m, fvar)?;
    m.forall_telescope_reducing(t, false, false, |_, _, ty| {
        if is_app(&ty) && motive_fvars.contains(get_app_fn(&ty)) {
            Ok(Some(app_arg(&ty)))
        } else {
            Ok(None)
        }
    })
}

fn is_inductive_hypothesis(m: &mut MetaM<'_>, motive_fvars: &[Expr], fvar: &Expr) -> R<bool> {
    Ok(is_inductive_hypothesis_q(m, motive_fvars, fvar)?.is_some())
}

/// `isRecField? motiveFVars minorFVars fvar`.
fn is_rec_field_q(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    minor_fvars: &[Expr],
    fvar: &Expr,
) -> R<Option<usize>> {
    for (idx, minor_fvar) in minor_fvars.iter().enumerate() {
        if let Some(fvar2) = is_inductive_hypothesis_q(m, motive_fvars, minor_fvar)?
            && *fvar == *get_app_fn(&fvar2)
        {
            return Ok(Some(idx));
        }
    }
    Ok(None)
}

/// `mkSizeOfMotives motiveFVars k`.
fn mk_size_of_motives<T>(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    mk_size_of_motives_loop(m, motive_fvars, 0, Vec::new(), k)
}

/// `mkSizeOfMotives.loop motiveFVars k i motives`.
fn mk_size_of_motives_loop<T>(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    i: usize,
    motives: Vec<Expr>,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let mut motives = motives;
    for mf in motive_fvars.iter().skip(i) {
        let ty = infer(m, mf)?;
        let motive = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            mk_lambda_fvars(m, xs, mk_const0(NAT.get()))
        })?;
        trace(m, TR.get(), || m!("motive: ", motive))?;
        motives.push(motive);
    }
    k(m, motives)
}

/// `ignoreFieldType type`: higher-order fields (other than `Unit →` thunks) are ignored.
fn ignore_field_type(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    let mut ty = whnf(m, ty)?;
    loop {
        let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        else {
            return Ok(false);
        };
        if crate::data::vocab::expr::is_arrow(&ty) && is_const_of(binder_type, UNIT.get()) {
            let b = body.clone();
            ty = whnf(m, &b)?;
        } else {
            return Ok(true);
        }
    }
}

fn ignore_field(m: &mut MetaM<'_>, x: &Expr) -> R<bool> {
    let ty = infer(m, x)?;
    ignore_field_type(m, &ty)
}

/// `mkSizeOfRecFieldFormIH ih`.
fn mk_size_of_rec_field_form_ih(m: &mut MetaM<'_>, ih: Expr) -> R<Expr> {
    let mut ih = ih;
    loop {
        let t = infer(m, &ih)?;
        if matches!(whnf(m, &t)?.view(), ExprView::ForallE { .. }) {
            ih = Expr::app(ih, mk_const0(UNIT_UNIT.get()));
        } else {
            return Ok(ih);
        }
    }
}

/// `mkSizeOfMinors motiveFVars minorFVars minorFVars' k`.
fn mk_size_of_minors<T>(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    minor_fvars: &[Expr],
    minor_fvars2: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    mk_size_of_minors_loop(
        m,
        motive_fvars,
        minor_fvars,
        minor_fvars2,
        0,
        Vec::new(),
        Box::new(k),
    )
}

/// `mkSizeOfMinors.loop motiveFVars minorFVars minorFVars' k i minors`. As in the source, the next
/// minor (and finally `k`) runs inside this minor's two telescopes, so their free variables and
/// local instances stay in scope: type class queries of later minors are keyed by those local
/// instances (a constructor field whose type is a class), as the original's.
fn mk_size_of_minors_loop<'k, T>(
    m: &mut MetaM<'_>,
    motive_fvars: &[Expr],
    minor_fvars: &[Expr],
    minor_fvars2: &[Expr],
    i: usize,
    minors: Vec<Expr>,
    k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T> + 'k>,
) -> R<T> {
    if i >= minor_fvars.len() {
        return k(m, minors);
    }
    let t = infer(m, &minor_fvars[i])?;
    m.forall_telescope_reducing(t, false, false, |m, xs, _| {
        let xs = xs.to_vec();
        let t2 = infer(m, &minor_fvars2[i])?;
        m.forall_telescope_reducing_aux(t2, Some(xs.len()), false, false, |m, xs2, _| {
            let mut minor = crate::meta::app_builder::exports::mk_numeral(
                m,
                mk_const0(NAT.get()),
                Nat::small(1),
            )?;
            for (x, x2) in xs.iter().zip(xs2.iter()) {
                if is_inductive_hypothesis(m, motive_fvars, x)? {
                    continue;
                }
                if ignore_field(m, x)? {
                    continue;
                }
                match is_rec_field_q(m, motive_fvars, &xs, x)? {
                    Some(idx) => {
                        let f = mk_size_of_rec_field_form_ih(
                            m,
                            xs2.get(idx).cloned().unwrap_or_else(default_expr),
                        )?;
                        minor = crate::meta::app_builder::exports::mk_add(m, minor, f)?;
                    }
                    None => {
                        let s = mk_app_m(m, SIZE_OF_SIZE_OF.get(), &[x2.clone()])?;
                        minor = crate::meta::app_builder::exports::mk_add(m, minor, s)?;
                    }
                }
            }
            let minor = mk_lambda_fvars(m, xs2, minor)?;
            trace(m, TR.get(), || m!("minor: ", minor))?;
            let mut minors = minors;
            minors.push(minor);
            mk_size_of_minors_loop(m, motive_fvars, minor_fvars, minor_fvars2, i + 1, minors, k)
        })
    })
}

/// `withInstImplicitAsImplicit xs k`.
fn with_inst_implicit_as_implicit<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let ctx = m.context().clone();
    let mut lctx = ctx.lctx().clone();
    for x in xs {
        let d = m.get_fvar_local_decl(x)?;
        if d.binder_info() == BinderInfo::InstImplicit {
            lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                lctx,
                fvar_id_of(x),
                BinderInfo::Implicit,
            );
        }
    }
    m.with_meta_ctx(&ctx.with_lctx(lctx), k)
}

fn rec_first_minor_idx(r: &lean_types::lean::declaration::RecursorVal) -> usize {
    small(r.num_params()) + small(r.num_motives())
}

fn rec_first_index_idx(r: &lean_types::lean::declaration::RecursorVal) -> usize {
    rec_first_minor_idx(r) + small(r.num_minors())
}

fn rec_major_idx(r: &lean_types::lean::declaration::RecursorVal) -> usize {
    rec_first_index_idx(r) + small(r.num_indices())
}

fn slice(xs: &[Expr], a: usize, b: usize) -> Vec<Expr> {
    let n = xs.len();
    xs[a.min(n)..b.min(n).max(a.min(n))].to_vec()
}

fn level_params(lps: &List<Name>) -> Vec<Level> {
    vec_of(lps).into_iter().map(Level::param).collect()
}

/// `mkSizeOfFn recName declName`: declares the `_sizeOf_<i>` function of a recursor.
pub fn mk_size_of_fn(m: &mut MetaM<'_>, rec_name: &Name, decl_name: &Name) -> R<()> {
    trace(m, TR.get(), || m!("recName: ", rec_name))?;
    let rec_info = get_const_info_rec(m, rec_name)?;
    let rcval = rec_info.to_constant_val().clone();
    m.forall_telescope_reducing(rcval.r#type().clone(), false, false, |m, xs, _| {
        let level_params_tail: List<Name> =
            list(vec_of(rcval.level_params()).into_iter().skip(1).collect());
        let np = small(rec_info.num_params());
        let nmot = small(rec_info.num_motives());
        let params = slice(xs, 0, np);
        let motive_fvars = slice(xs, np, np + nmot);
        let fm = rec_first_minor_idx(&rec_info);
        let minor_fvars = slice(xs, fm, fm + small(rec_info.num_minors()));
        let fi = rec_first_index_idx(&rec_info);
        let indices = slice(xs, fi, fi + small(rec_info.num_indices()));
        let major = xs
            .get(rec_major_idx(&rec_info))
            .cloned()
            .unwrap_or_else(default_expr);
        let nat_ty = mk_const0(NAT.get());
        mk_local_instances(m, &params, |m, local_insts| {
            mk_size_of_motives(m, &motive_fvars, |m, motives| {
                let mut us = vec![Level::succ(Level::zero())];
                us.extend(level_params(&level_params_tail));
                let rec_fn = mk_const(rec_name.clone(), list(us));
                let mut pm = params.clone();
                pm.extend(motives.iter().cloned());
                let val = mk_app_n(rec_fn, &pm);
                let vt = infer(m, &val)?;
                m.forall_telescope_reducing_aux(
                    vt,
                    Some(small(rec_info.num_minors())),
                    false,
                    false,
                    |m, minor_fvars2, _| {
                        let minor_fvars2 = minor_fvars2.to_vec();
                        mk_size_of_minors(
                            m,
                            &motive_fvars,
                            &minor_fvars,
                            &minor_fvars2,
                            |m, minors| {
                                with_inst_implicit_as_implicit(m, &params, |m| {
                                    let mut size_of_params = params.clone();
                                    size_of_params.extend(local_insts.iter().cloned());
                                    size_of_params.extend(indices.iter().cloned());
                                    size_of_params.push(major.clone());
                                    let size_of_type =
                                        mk_forall_fvars(m, &size_of_params, nat_ty.clone())?;
                                    let mut args = minors.clone();
                                    args.extend(indices.iter().cloned());
                                    args.push(major.clone());
                                    let val = mk_app_n(val.clone(), &args);
                                    let size_of_value = mk_lambda_fvars(m, &size_of_params, val)?;
                                    trace(m, TR.get(), || m!("declName: ", decl_name))?;
                                    trace(m, TR.get(), || m!("type: ", size_of_type))?;
                                    trace(m, TR.get(), || m!("val: ", size_of_value))?;
                                    add_decl(
                                        m,
                                        Declaration::defn_decl(DefinitionVal::mk(
                                            ConstantVal::mk(
                                                decl_name.clone(),
                                                level_params_tail.clone(),
                                                size_of_type,
                                            ),
                                            size_of_value,
                                            ReducibilityHints::abbrev(),
                                            DefinitionSafety::Safe,
                                            List::cons(decl_name.clone(), List::nil()),
                                        )),
                                    )?;
                                    crate::meta_match::constructions::enable_realizations_for_const(
                                        m, decl_name,
                                    )
                                })
                            },
                        )
                    },
                )
            })
        })
    })
}

/// `mkSizeOfFns typeName`: the `_sizeOf_<i>` functions of a mutual/nested block, and the map
/// from recursor names to them.
pub fn mk_size_of_fns(m: &mut MetaM<'_>, type_name: &Name) -> R<(Vec<Name>, Vec<(Name, Name)>)> {
    let ind_info = get_const_info_induct(m, type_name)?;
    let all = vec_of(ind_info.all());
    let head = all
        .first()
        .cloned()
        .unwrap_or_else(crate::meta_match::names::anonymous);
    let base_name = name_append(&head, SIZE_OF_BASE.get());
    let mut result = Vec::new();
    let mut rec_map = Vec::new();
    let mut i = 1;
    for ind_type_name in &all {
        let size_of_name = append_index_after(&base_name, i);
        let rec_name = crate::data::vocab::declaration::mk_rec_name(ind_type_name.clone());
        mk_size_of_fn(m, &rec_name, &size_of_name)?;
        rec_map.push((rec_name, size_of_name.clone()));
        result.push(size_of_name);
        i += 1;
    }
    for j in 0..small(ind_info.num_nested()) {
        let rec_name = append_index_after(
            &crate::data::vocab::declaration::mk_rec_name(head.clone()),
            j + 1,
        );
        let size_of_name = append_index_after(&base_name, i);
        mk_size_of_fn(m, &rec_name, &size_of_name)?;
        rec_map.push((rec_name, size_of_name.clone()));
        result.push(size_of_name);
        i += 1;
    }
    Ok((result, rec_map))
}

/// `NameMap.insert` of the pairs, in order.
fn name_map(
    pairs: &[(Name, Name)],
) -> lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name> {
    use slean_rt::containers::TreeMapExt;
    let mut mp = lean_types::lean_std::data::tree_map::basic::TreeMap::empty();
    for (k, v) in pairs {
        mp = mp.insert(name_quick_cmp, k.clone(), v.clone());
    }
    mp
}

fn name_quick_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `mkSizeOfSpecLemmaName ctorName`.
pub fn mk_size_of_spec_lemma_name(ctor_name: &Name) -> Name {
    name_append(ctor_name, SIZE_OF_SPEC.get())
}

/// `matchConst e failK k` (`Lean/MonadEnv.lean`): `k` on the environment constant at the head of `e`.
fn match_const_info(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> R<Option<(lean_types::lean::declaration::ConstantInfo, List<Level>)>> {
    let ExprView::Const { decl_name, us } = e.view() else {
        return Ok(None);
    };
    Ok(env_find(m, decl_name).map(|c| (c, us.clone())))
}

/// `mkSizeOfSpecLemmaInstance ctorApp`: the `sizeOf_spec` lemma of a constructor application.
pub fn mk_size_of_spec_lemma_instance(m: &mut MetaM<'_>, ctor_app: &Expr) -> R<Expr> {
    let ctor_info = match match_const_info(m, get_app_fn(ctor_app))? {
        Some((c, _)) => match c.view() {
            ConstantInfoView::CtorInfo { val } => val.clone(),
            _ => {
                return throw_error(
                    m,
                    m!(
                        "failed to apply 'sizeOf' spec, constructor expected",
                        indent_expr(ctor_app)
                    ),
                );
            }
        },
        None => {
            return throw_error(
                m,
                m!(
                    "failed to apply 'sizeOf' spec, constructor expected",
                    indent_expr(ctor_app)
                ),
            );
        }
    };
    let ctor_args = get_app_args(ctor_app);
    let np = small(ctor_info.num_params());
    let ctor_params = slice(&ctor_args, 0, np);
    let ctor_fields = slice(&ctor_args, np, ctor_args.len());
    let lemma_name = mk_size_of_spec_lemma_name(ctor_info.to_constant_val().name());
    let lemma_info = crate::core::rt::monad_env::get_const_info(m, (&lemma_name).clone())?;
    let lt = crate::data::vocab::declaration::to_constant_val(&lemma_info)
        .r#type()
        .clone();
    let lemma_arity = m.forall_telescope_reducing(lt, false, false, |_, xs, _| Ok(xs.len()))?;
    let mut mask: Vec<lean_types::Option<Expr>> = ctor_params
        .iter()
        .map(|e| lean_types::Option::some(e.clone()))
        .collect();
    let nones = lemma_arity
        .saturating_sub(np)
        .saturating_sub(small(ctor_info.num_fields()));
    mask.extend((0..nones).map(|_| lean_types::Option::none()));
    mask.extend(
        ctor_fields
            .iter()
            .map(|e| lean_types::Option::some(e.clone())),
    );
    crate::meta::app_builder::exports::mk_app_opt_m(m, lemma_name, LArray::from_vec(mask))
}

/// `SizeOfSpecNested.Context`.
pub struct Ctx {
    size_of_fns: Vec<Name>,
    ctor_name: Name,
    params: Vec<Expr>,
    local_insts: Vec<Expr>,
    rec_map: HashMap<Name, Name>,
}

impl Ctx {
    pub fn from_lean(c: &lean_types::lean::meta::size_of::Context) -> Ctx {
        use lean_types::lean::meta::size_of::ContextApi as _;
        use slean_rt::containers::TreeMapExt;
        let mut rec_map = HashMap::new();
        let rm: lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name> =
            lean_obj::Value::from_obj(c.rec_map().clone());
        rm.foldl((), |(), k, v| {
            rec_map.insert(k.clone(), v.clone());
        });
        Ctx {
            size_of_fns: vec_of_array(c.size_of_fns()),
            ctor_name: c.ctor_name().clone(),
            params: vec_of_array(c.params()),
            local_insts: vec_of_array(c.local_insts()),
            rec_map,
        }
    }
}

/// `SizeOfSpecNested.throwUnexpected msg`.
fn throw_unexpected<T>(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    msg: lean_types::lean::message::MessageData,
) -> R<T> {
    throw_error(
        m,
        m!(
            "failed to generate sizeOf theorem for ",
            cx.ctor_name,
            " (use `set_option genSizeOfSpec false` to disable theorem generation), ",
            msg
        ),
    )
}

/// `SizeOfSpecNested.throwFailed`.
fn throw_failed<T>(m: &mut MetaM<'_>, cx: &Ctx) -> R<T> {
    throw_error(
        m,
        m!(
            "failed to generate sizeOf theorem for ",
            cx.ctor_name,
            ", (use `set_option genSizeOfSpec false` to disable theorem generation)"
        ),
    )
}

/// `SizeOfSpecNested.recToSizeOf e`.
fn rec_to_size_of(m: &mut MetaM<'_>, cx: &Ctx, e: &Expr) -> R<Expr> {
    let (info, us) = match match_const_info(m, get_app_fn(e))? {
        Some((c, us)) => match c.view() {
            ConstantInfoView::RecInfo { val } => (val.clone(), us),
            _ => return throw_failed(m, cx),
        },
        None => return throw_failed(m, cx),
    };
    match cx.rec_map.get(info.to_constant_val().name()) {
        None => throw_unexpected(m, cx, m!("expected recursor application ", indent_expr(e))),
        Some(size_of_name) => {
            let args = get_app_args(e);
            let fi = rec_first_index_idx(&info);
            let indices = slice(&args, fi, fi + small(info.num_indices()));
            let major = args
                .get(rec_major_idx(&info))
                .cloned()
                .unwrap_or_else(default_expr);
            let us_tail: List<Level> = list(vec_of(&us).into_iter().skip(1).collect());
            let mut a = cx.params.clone();
            a.extend(cx.local_insts.iter().cloned());
            a.extend(indices);
            a.push(major);
            Ok(mk_app_n(mk_const(size_of_name.clone(), us_tail), &a))
        }
    }
}

fn whnf_i(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    crate::meta::meta_basic::exports::whnf_i(m, e.clone())
}

fn nat_add_q(e: &Expr) -> Option<(Expr, Expr)> {
    crate::data::util::recognizers::nat_add_q(e)
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

fn congr_add(m: &mut MetaM<'_>, p1: Expr, p2: Expr) -> R<Expr> {
    let c = crate::meta::app_builder::exports::mk_congr_arg(m, mk_const0(NAT_ADD.get()), p1)?;
    crate::meta::app_builder::exports::mk_congr(m, c, p2)
}

/// `SizeOfSpecNested.mkMinorProof ys lhs rhs`.
fn mk_minor_proof(m: &mut MetaM<'_>, cx: &Ctx, ys: &[Expr], lhs: &Expr, rhs: &Expr) -> R<Expr> {
    trace(m, TR_MINOR.get(), || m!(lhs, " =?= ", rhs))?;
    if is_def_eq(m, lhs, rhs)? {
        return mk_eq_refl(m, rhs.clone());
    }
    let l = whnf_i(m, lhs)?;
    let r = whnf_i(m, rhs)?;
    match (nat_add_q(&l), nat_add_q(&r)) {
        (Some((a1, b1)), Some((a2, b2))) => {
            let p1 = mk_minor_proof(m, cx, ys, &a1, &a2)?;
            let p2 = mk_minor_proof_step(m, cx, ys, &b1, &b2)?;
            congr_add(m, p1, p2)
        }
        _ => throw_unexpected(
            m,
            cx,
            m!(
                "expected 'Nat.add' application, lhs is ",
                indent_expr(lhs),
                "\nrhs is",
                indent_expr(rhs)
            ),
        ),
    }
}

/// `SizeOfSpecNested.mkMinorProofStep ys lhs rhs`.
fn mk_minor_proof_step(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    ys: &[Expr],
    lhs: &Expr,
    rhs: &Expr,
) -> R<Expr> {
    if is_def_eq(m, lhs, rhs)? {
        return mk_eq_refl(m, rhs.clone());
    }
    let lhs = rec_to_size_of(m, cx, lhs)?;
    trace(m, TR_MINOR_STEP.get(), || m!(lhs, " =?= ", rhs))?;
    let target = mk_eq(m, lhs.clone(), rhs.clone())?;
    for y in ys {
        let t = infer(m, y)?;
        if is_def_eq(m, &t, &target)? {
            return Ok(y.clone());
        }
    }
    mk_size_of_aux_lemma(m, cx, &lhs, rhs)
}

/// `mkSizeOfAuxLemmaProof.mkSizeOf ys`: the first `_sizeOf_<idx>` application to `ys` that is
/// type correct.
fn mk_size_of_aux_lemma_proof_mk_size_of(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    size_of_base_args: &[Expr],
    size_of_levels: &List<Level>,
    ys: &[Expr],
) -> R<Expr> {
    let mut args = Vec::with_capacity(size_of_base_args.len() + ys.len());
    args.extend_from_slice(size_of_base_args);
    args.extend_from_slice(ys);
    let mut ty_args = Vec::with_capacity(args.len());
    for a in &args {
        ty_args.push(infer(m, a)?);
    }
    let args_arr = LArray::from_vec(args.clone());
    for size_of_fn in &cx.size_of_fns {
        let Some(cinfo) = crate::env::environment::find_q(m.env(), size_of_fn.clone(), false)
            .get()
            .cloned()
        else {
            continue;
        };
        let size_of_fn_ty =
            crate::env::environment::instantiate_type_level_params(&cinfo, size_of_levels);
        let valid = m.forall_telescope_reducing(size_of_fn_ty, false, false, |m, xs, _| {
            if xs.len() < args.len() {
                return Ok(false);
            }
            let xs_prefix = &xs[..args.len()];
            let xs_arr = LArray::from_vec(xs_prefix.to_vec());
            for (x, tyy) in xs_prefix.iter().zip(ty_args.iter()) {
                let tx = infer(m, x)?;
                let tyx = crate::data::vocab::expr2::replace_fvars(&tx, &xs_arr, &args_arr);
                // Lean v4.38 (lean4#16491): structural equality respecting binder info & annotations.
                if !slean_leanobj::expr_eq::expr_equal(&tyx, tyy) {
                    return Ok(false);
                }
            }
            Ok(true)
        })?;
        if valid {
            return Ok(mk_app_n(
                mk_const(size_of_fn.clone(), size_of_levels.clone()),
                &args,
            ));
        }
    }
    throw_failed(m, cx)
}

/// `SizeOfSpecNested.mkSizeOfAuxLemmaProof info lhs`.
fn mk_size_of_aux_lemma_proof(
    m: &mut MetaM<'_>,
    cx: &Ctx,
    info: &InductiveVal,
    lhs: &Expr,
) -> R<Expr> {
    let lhs_args = get_app_args(lhs);
    let ni = small(info.num_indices());
    let cut = lhs_args.len().saturating_sub(ni + 1);
    let size_of_base_args = slice(&lhs_args, 0, cut);
    let indices_major = slice(&lhs_args, cut, lhs_args.len());
    let size_of_levels = const_levels(get_app_fn(lhs));
    let mk_size_of = |m: &mut MetaM<'_>, ys: &[Expr]| -> R<Expr> {
        mk_size_of_aux_lemma_proof_mk_size_of(m, cx, &size_of_base_args, &size_of_levels, ys)
    };
    let major = app_arg(lhs);
    let mt = infer(m, &major)?;
    let major_type = whnf(m, &mt)?;
    let major_type_args = get_app_args(&major_type);
    let ExprView::Const { us, .. } = get_app_fn(&major_type).view() else {
        return throw_failed(m, cx);
    };
    let us = us.clone();
    let rec_name =
        crate::data::vocab::declaration::mk_rec_name(info.to_constant_val().name().clone());
    let rec_info = get_const_info_rec(m, &rec_name)?;
    let r = mk_const(rec_name.clone(), List::cons(Level::zero(), us));
    let r = mk_app_n(r, &slice(&major_type_args, 0, small(info.num_params())));
    let rt = infer(m, &r)?;
    m.forall_telescope_reducing_aux(
        rt,
        Some(small(rec_info.num_motives())),
        false,
        false,
        |m, motive_fvars, _| {
            let mut r = r.clone();
            for motive_fvar in motive_fvars {
                let mt = infer(m, motive_fvar)?;
                let motive = m.forall_telescope_reducing(mt, false, false, |m, ys, _| {
                    let lhs = mk_size_of(m, ys)?;
                    let rhs = mk_app_m(
                        m,
                        SIZE_OF_SIZE_OF.get(),
                        &[ys.last().cloned().unwrap_or_else(default_expr)],
                    )?;
                    let eq = mk_eq(m, lhs, rhs)?;
                    mk_lambda_fvars(m, ys, eq)
                })?;
                r = Expr::app(r, motive);
            }
            let rt = infer(m, &r)?;
            m.forall_telescope_reducing_aux(
                rt,
                Some(small(rec_info.num_minors())),
                false,
                false,
                |m, minor_fvars, _| {
                    let mut r = r.clone();
                    for minor_fvar in minor_fvars {
                        let mt = infer(m, minor_fvar)?;
                        let minor =
                            m.forall_telescope_reducing(mt, false, false, |m, ys, target| {
                                let target = whnf(m, &target)?;
                                let Some(p) =
                                    crate::data::util::recognizers::eq_q(&target).get().cloned()
                                else {
                                    return throw_failed(m, cx);
                                };
                                let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                                if is_def_eq(m, &lhs, &rhs)? {
                                    let rf = mk_eq_refl(m, rhs)?;
                                    return mk_lambda_fvars(m, ys, rf);
                                }
                                let lhs = crate::meta::whnf::exports::unfold_definition(m, lhs)?;
                                let ctor_app = app_arg(&rhs);
                                let spec_lemma = mk_size_of_spec_lemma_instance(m, &ctor_app)?;
                                let st = infer(m, &spec_lemma)?;
                                let spec_eq = whnf(m, &st)?;
                                let Some(q) = crate::data::util::recognizers::eq_q(&spec_eq)
                                    .get()
                                    .cloned()
                                else {
                                    return throw_failed(m, cx);
                                };
                                let rhs_expanded = q.snd().snd().clone();
                                let lhs_eq = mk_minor_proof(m, cx, ys, &lhs, &rhs_expanded)?;
                                let rhs_eq = mk_eq_symm(m, spec_lemma)?;
                                let t = crate::meta::app_builder::exports::mk_eq_trans(
                                    m, lhs_eq, rhs_eq,
                                )?;
                                mk_lambda_fvars(m, ys, t)
                            })?;
                        r = Expr::app(r, minor);
                    }
                    Ok(mk_app_n(r, &indices_major))
                },
            )
        },
    )
}

/// `SizeOfSpecNested.mkSizeOfAuxLemma lhs rhs`: the `_sizeOf_<i>_eq` lemma for a nested
/// occurrence.
fn mk_size_of_aux_lemma(m: &mut MetaM<'_>, cx: &Ctx, lhs: &Expr, rhs: &Expr) -> R<Expr> {
    m.with_inc_rec_depth(|m| {
        trace(m, TR_AUX.get(), || m!(lhs, " =?= ", rhs))?;
        let ExprView::Const {
            decl_name: f_name,
            us,
        } = get_app_fn(lhs).view()
        else {
            return throw_failed(m, cx);
        };
        let (f_name, us) = (f_name.clone(), us.clone());
        let mut thm_level_params = Vec::new();
        for u in us.iter() {
            match u.view() {
                LevelView::Param { a0: name } => thm_level_params.push(name.clone()),
                _ => return throw_failed(m, cx),
            }
        }
        let thm_name =
            slean_init::core_data::init::meta::defs::name_append_after(f_name, LString::new("_eq"));
        if has_const(m, &thm_name) {
            return Ok(mk_app_n(mk_const(thm_name, us), &get_app_args(lhs)));
        }
        let x = app_arg(lhs);
        let xt = infer(m, &x)?;
        let x_type = whnf(m, &xt)?;
        let info = match match_const_info(m, get_app_fn(&x_type))? {
            Some((c, _)) => match c.view() {
                ConstantInfoView::InductInfo { val } => val.clone(),
                _ => return throw_failed(m, cx),
            },
            None => return throw_failed(m, cx),
        };
        let xf = get_app_fn(&x_type).clone();
        let params = slice(&get_app_args(&x_type), 0, small(info.num_params()));
        let pt = infer(m, &mk_app_n(xf.clone(), &params))?;
        m.forall_telescope_reducing(pt, false, false, |m, indices, _| {
            let major_type = mk_app_n(mk_app_n(xf.clone(), &params), indices);
            with_local_decl_d(m, X.get().clone(), major_type, |m, major| {
                let lhs_args = get_app_args(lhs);
                let mut lhs_args_new = slice(
                    &lhs_args,
                    0,
                    lhs_args.len().saturating_sub(1 + indices.len()),
                );
                lhs_args_new.extend(indices.iter().cloned());
                lhs_args_new.push(major.clone());
                let lhs_new = mk_app_n(get_app_fn(lhs).clone(), &lhs_args_new);
                let rhs_new = mk_app_m(m, SIZE_OF_SIZE_OF.get(), &[major.clone()])?;
                let eq = mk_eq(m, lhs_new.clone(), rhs_new)?;
                let thm_type = mk_forall_fvars(m, &lhs_args_new, eq)?;
                let thm_value = mk_size_of_aux_lemma_proof(m, cx, &info, &lhs_new)?;
                let thm_value = mk_lambda_fvars(m, &lhs_args_new, thm_value)?;
                trace(m, TR.get(), || m!("thmValue: ", thm_value))?;
                add_decl(
                    m,
                    Declaration::thm_decl(TheoremVal::mk(
                        ConstantVal::mk(thm_name.clone(), list(thm_level_params.clone()), thm_type),
                        thm_value,
                        List::cons(thm_name.clone(), List::nil()),
                    )),
                )?;
                Ok(mk_app_n(
                    mk_const(thm_name.clone(), us.clone()),
                    &get_app_args(lhs),
                ))
            })
        })
    })
}

/// `SizeOfSpecNested.main lhs rhs`: the proof of a nested type's `sizeOf_spec`.
pub fn spec_nested_main(m: &mut MetaM<'_>, cx: &Ctx, lhs: &Expr, rhs: &Expr) -> R<Expr> {
    if is_def_eq(m, lhs, rhs)? {
        return mk_eq_refl(m, rhs.clone());
    }
    let lhs = whnf_i(m, lhs)?;
    let lhs = crate::meta::whnf::exports::unfold_definition(m, lhs)?;
    spec_nested_loop(m, cx, &lhs, rhs)
}

fn spec_nested_loop(m: &mut MetaM<'_>, cx: &Ctx, lhs: &Expr, rhs: &Expr) -> R<Expr> {
    trace(m, TR_LOOP.get(), || m!(lhs, " =?= ", rhs))?;
    if is_def_eq(m, lhs, rhs)? {
        return mk_eq_refl(m, rhs.clone());
    }
    let l = whnf_i(m, lhs)?;
    let r = whnf_i(m, rhs)?;
    match (nat_add_q(&l), nat_add_q(&r)) {
        (Some((a1, b1)), Some((a2, b2))) => {
            let p1 = spec_nested_loop(m, cx, &a1, &a2)?;
            let p2 = spec_nested_step(m, cx, &b1, &b2)?;
            congr_add(m, p1, p2)
        }
        _ => throw_unexpected(
            m,
            cx,
            m!(
                "expected 'Nat.add' application, lhs is ",
                indent_expr(lhs),
                "\nrhs is",
                indent_expr(rhs)
            ),
        ),
    }
}

fn spec_nested_step(m: &mut MetaM<'_>, cx: &Ctx, lhs: &Expr, rhs: &Expr) -> R<Expr> {
    if is_def_eq(m, lhs, rhs)? {
        return mk_eq_refl(m, rhs.clone());
    }
    let lhs = rec_to_size_of(m, cx, lhs)?;
    mk_size_of_aux_lemma(m, cx, &lhs, rhs)
}

/// `` `(attr| grind =) `` in `MetaM`: the `grind =` attribute syntax, with `SourceInfo.fromRef` of
/// the current reference (no identifiers, so no macro scopes).
fn grind_eq_attr_syntax(m: &MetaM<'_>) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, Syntax, SyntaxApi};
    use lean_types::lean::core_m::ContextApi;
    let r = m.inner().ctx().r#ref().clone();
    let info: SourceInfo = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(info.clone(), k.clone(), LArray::from_vec(args));
    let null0 = node(NULL_KIND.get(), Vec::new());
    let grind_eq = node(ATTR_GRIND_EQ.get(), vec![atom("="), null0]);
    let grind_mod = node(ATTR_GRIND_MOD.get(), vec![grind_eq]);
    let null1 = node(NULL_KIND.get(), vec![grind_mod]);
    node(ATTR_GRIND.get(), vec![atom("grind"), null1])
}

/// `ofExcept <| getAttributeImpl env attrName` at `MetaM`.
fn get_attribute_impl(
    m: &mut MetaM<'_>,
    attr_name: &Name,
) -> R<lean_types::lean::attributes::AttributeImpl> {
    use lean_types::init::prelude::ExceptView;
    let r = crate::env::attributes::get_attribute_impl(m.env().clone(), attr_name.clone());
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::core::rt::message::of_str(a0.as_str());
            throw_error(m, msg)
        }
    }
}

/// `attr.add declName stx kind` (an `AttrM` = `CoreM` action).
fn attribute_add(
    m: &mut MetaM<'_>,
    attr: &lean_types::lean::attributes::AttributeImpl,
    decl_name: &Name,
    stx: lean_types::init::prelude::Syntax,
    kind: u8,
) -> R<()> {
    use lean_types::lean::attributes::AttributeImplApi;
    let add: lean_obj::closure::Closure = lean_obj::Value::from_obj(attr.add().clone());
    add.call(
        m.inner_mut(),
        vec![
            decl_name.clone().into_obj(),
            stx.into_obj(),
            lean_obj::Obj::boxed(kind as usize),
        ],
    )
    .map(drop)
    .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `mkSizeOfSpecTheorem indInfo sizeOfFns recMap ctorName`: the `ctor.sizeOf_spec` theorem,
/// tagged `@[simp, grind =]`.
fn mk_size_of_spec_theorem(
    m: &mut MetaM<'_>,
    ind_info: &InductiveVal,
    size_of_fns: &[Name],
    rec_map: &[(Name, Name)],
    ctor_name: &Name,
) -> R<()> {
    use crate::meta_match::constructions::ctor_idx::with_exporting;
    let exporting = !is_private_name(ctor_name);
    with_exporting(m, exporting, |m| {
        let ctor_info = crate::meta_match::constructions::get_const_info_ctor(m, ctor_name)?;
        let ccval = ctor_info.to_constant_val().clone();
        let us = list(level_params(ccval.level_params()));
        let simp_attr = get_attribute_impl(m, SIMP.get())?;
        let grind_attr = get_attribute_impl(m, GRIND.get())?;
        let grind_attr_stx = grind_eq_attr_syntax(m);
        let np = small(ctor_info.num_params());
        m.forall_telescope_reducing(ccval.r#type().clone(), false, false, |m, xs, _| {
            let params = slice(xs, 0, np);
            let fields = slice(xs, np, xs.len());
            let ctor_app = mk_app_n(mk_const(ctor_name.clone(), us.clone()), xs);
            mk_local_instances(m, &params, |m, local_insts| {
                let ctor_app_type = infer(m, &ctor_app)?;
                let ctor_app_type_args = get_app_args(&ctor_app_type);
                let indices_from_type = slice(
                    &ctor_app_type_args,
                    small(ind_info.num_params()),
                    ctor_app_type_args.len(),
                );
                let inst_decl_name =
                    name_append(ind_info.to_constant_val().name(), SIZE_OF_INST.get());
                let mut inst_args = params.clone();
                inst_args.extend(indices_from_type);
                inst_args.extend(local_insts.iter().cloned());
                let inst = mk_app_n(mk_const(inst_decl_name, us.clone()), &inst_args);
                let u = get_level(m, &ctor_app_type)?;
                let lhs = mk_app_n(
                    mk_const(SIZE_OF_SIZE_OF.get().clone(), list(vec![u])),
                    &[ctor_app_type.clone(), inst, ctor_app.clone()],
                );
                let mut rhs = crate::meta::app_builder::exports::mk_numeral(
                    m,
                    mk_const0(NAT.get()),
                    Nat::small(1),
                )?;
                for field in &fields {
                    if !ignore_field(m, field)? {
                        let s = mk_app_m(m, SIZE_OF_SIZE_OF.get(), std::slice::from_ref(field))?;
                        rhs = crate::meta::app_builder::exports::mk_add(m, rhs, s)?;
                    }
                }
                let target = mk_eq(m, lhs.clone(), rhs.clone())?;
                trace(m, TR.get(), || {
                    m!("ctor: ", ccval.name(), ", target: ", target)
                })?;
                let thm_name = mk_size_of_spec_lemma_name(ctor_name);
                let mut thm_params = params.clone();
                thm_params.extend(local_insts.iter().cloned());
                thm_params.extend(fields.iter().cloned());
                let thm_type = mk_forall_fvars(m, &thm_params, target)?;
                trace(m, TR.get(), || m!("sizeOf spec theorem name: ", thm_name))?;
                trace(m, TR.get(), || m!("sizeOf spec theorem type: ", thm_type))?;
                let thm_value = with_exporting(m, false, |m| {
                    let thm_value = if small(ind_info.num_nested()) > 0 {
                        let cx = Ctx {
                            size_of_fns: size_of_fns.to_vec(),
                            ctor_name: ctor_name.clone(),
                            params: params.clone(),
                            local_insts: local_insts.clone(),
                            rec_map: rec_map.iter().cloned().collect(),
                        };
                        spec_nested_main(m, &cx, &lhs, &rhs)?
                    } else {
                        mk_eq_refl(m, rhs.clone())?
                    };
                    let thm_value = mk_lambda_fvars(m, &thm_params, thm_value)?;
                    trace(m, TR.get(), || m!("sizeOf spec theorem value: ", thm_value))?;
                    let t = infer(m, &thm_value)?;
                    if !is_def_eq(m, &t, &thm_type)? {
                        return throw_error(m, m!("type mismatch"));
                    }
                    Ok(thm_value)
                })?;
                add_decl(
                    m,
                    Declaration::thm_decl(TheoremVal::mk(
                        ConstantVal::mk(thm_name.clone(), ccval.level_params().clone(), thm_type),
                        thm_value,
                        List::cons(thm_name.clone(), List::nil()),
                    )),
                )?;
                attribute_add(
                    m,
                    &simp_attr,
                    &thm_name,
                    lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)),
                    0,
                )?;
                attribute_add(m, &grind_attr, &thm_name, grind_attr_stx.clone(), 0)
            })
        })
    })
}

/// `mkSizeOfSpecTheorems indTypeNames sizeOfFns recMap`.
fn mk_size_of_spec_theorems(
    m: &mut MetaM<'_>,
    ind_type_names: &[Name],
    size_of_fns: &[Name],
    rec_map: &[(Name, Name)],
) -> R<()> {
    for ind_type_name in ind_type_names {
        let ind_info = get_const_info_induct(m, ind_type_name)?;
        for ctor_name in vec_of(ind_info.ctors()) {
            mk_size_of_spec_theorem(m, &ind_info, size_of_fns, rec_map, &ctor_name)?;
        }
    }
    Ok(())
}

fn opt(
    o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    m: &MetaM<'_>,
) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(o);
    get_bool(m.options(), &name, default)
}

/// `mkSizeOfInstances typeName`: the `SizeOf` instances of an inductive type's block, and their
/// specification theorems.
pub fn mk_size_of_instances(m: &mut MetaM<'_>, type_name: &Name) -> R<()> {
    use crate::meta_match::constructions::ctor_idx::{prepend_error, with_exporting};
    let msg = m!(
        "failed to generate `SizeOf` instance for `",
        of_const_name(type_name),
        "`:"
    );
    prepend_error(m, msg, |m| {
        let ind_info = with_exporting(m, false, |m| get_const_info_induct(m, type_name))?;
        let exporting =
            !is_private_name(type_name) && !ind_info.ctors().iter().any(is_private_name);
        with_exporting(m, exporting, |m| {
            // The nested actions of the condition all run before it is tested.
            let has_size_of = has_const(m, SIZE_OF.get());
            let gen_size_of = opt(
                crate::lean_globals::lean::meta::size_of::GEN_SIZE_OF.get(),
                m,
            );
            let is_pred =
                crate::meta::basic_misc::exports::is_inductive_predicate(m, type_name.clone())?;
            // spec 036 FR5: `isLargeEliminating` guard was added in v4.35.
            let large =
                crate::meta_match::constructions::cases_on::is_large_eliminating(m, type_name)?;
            if !(has_size_of && gen_size_of && !is_pred && large) {
                return Ok(());
            }
            let msg_name = type_name.clone();
            with_trace_node(
                m,
                TR.get(),
                default_trace_result,
                move |_, _| Ok(m!(of_name(&msg_name))),
                |m| {
                    if ind_info.is_unsafe() {
                        return Ok(());
                    }
                    let (fns, rec_map) = mk_size_of_fns(m, type_name)?;
                    for (ind_type_name, fn_) in vec_of(ind_info.all()).iter().zip(fns.iter()) {
                        let ind_info = get_const_info_induct(m, ind_type_name)?;
                        let icval = ind_info.to_constant_val().clone();
                        let np = small(ind_info.num_params());
                        m.forall_telescope_reducing(
                            icval.r#type().clone(),
                            false,
                            false,
                            |m, xs, _| {
                                let xs = xs.to_vec();
                                let params = slice(&xs, 0, np);
                                with_inst_implicit_as_implicit(m, &params, |m| {
                                    let indices = slice(&xs, np, xs.len());
                                    mk_local_instances(m, &params, |m, local_insts| {
                                        let us = list(level_params(icval.level_params()));
                                        let ind_type = mk_app_n(
                                            mk_const(ind_type_name.clone(), us.clone()),
                                            &xs,
                                        );
                                        let size_of_ind_type =
                                            mk_app_m(m, SIZE_OF.get(), &[ind_type.clone()])?;
                                        with_local_decl_d(m, MM.get().clone(), ind_type, |m, mm| {
                                            let mut args = params.clone();
                                            args.extend(local_insts.iter().cloned());
                                            args.extend(indices.iter().cloned());
                                            args.push(mm.clone());
                                            let v = mk_lambda_fvars(
                                                m,
                                                &[mm],
                                                mk_app_n(mk_const(fn_.clone(), us.clone()), &args),
                                            )?;
                                            let size_of_mk = mk_app_m(m, SIZE_OF_MK.get(), &[v])?;
                                            let inst_decl_name =
                                                name_append(ind_type_name, SIZE_OF_INST.get());
                                            let mut fv = xs.clone();
                                            fv.extend(local_insts.iter().cloned());
                                            let inst_decl_type =
                                                mk_forall_fvars(m, &fv, size_of_ind_type.clone())?;
                                            let inst_decl_value =
                                                mk_lambda_fvars(m, &fv, size_of_mk)?;
                                            trace(m, TR.get(), || {
                                                m!(">> ", inst_decl_name, " : ", inst_decl_type)
                                            })?;
                                            let decl = Declaration::defn_decl(DefinitionVal::mk(
                                                ConstantVal::mk(
                                                    inst_decl_name.clone(),
                                                    icval.level_params().clone(),
                                                    inst_decl_type,
                                                ),
                                                inst_decl_value,
                                                ReducibilityHints::abbrev(),
                                                DefinitionSafety::Safe,
                                                List::cons(inst_decl_name.clone(), List::nil()),
                                            ));
                                            with_exporting(m, true, |m| add_decl(m, decl))?;
                                            crate::meta::instances::exports::register_instance(
                                                m,
                                                inst_decl_name.clone(),
                                                lean_types::lean::attributes::AttributeKind::from_repr(0),
                                                Nat::small(1000),
                                            )?;
                                            crate::meta_match::constructions::enable_realizations_for_const(
                                                m,
                                                &inst_decl_name,
                                            )
                                        })
                                    })
                                })
                            },
                        )?;
                    }
                    if opt(
                        crate::lean_globals::lean::meta::size_of::GEN_SIZE_OF_SPEC.get(),
                        m,
                    ) {
                        mk_size_of_spec_theorems(m, &vec_of(ind_info.all()), &fns, &rec_map)?;
                    }
                    Ok(())
                },
                true,
                "",
            )
        })
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.mkSizeOfFn", boxed)]
    pub fn mk_size_of_fn(m: &mut MetaM<'_>, rec_name: Name, decl_name: Name) -> R<()> {
        super::mk_size_of_fn(m, &rec_name, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.mkSizeOfFns", boxed)]
    pub fn mk_size_of_fns(
        m: &mut MetaM<'_>,
        type_name: Name,
    ) -> R<
        lean_types::Prod<
            LArray<Name>,
            lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name>,
        >,
    > {
        let (fns, rec_map) = super::mk_size_of_fns(m, &type_name)?;
        Ok(pair(LArray::from_vec(fns), name_map(&rec_map)))
    }

    #[lean_obj::lean_export("Lean.Meta.mkSizeOfSpecLemmaName")]
    pub fn mk_size_of_spec_lemma_name(ctor_name: Name) -> Name {
        super::mk_size_of_spec_lemma_name(&ctor_name)
    }

    #[lean_obj::lean_export("Lean.Meta.mkSizeOfSpecLemmaInstance", boxed)]
    pub fn mk_size_of_spec_lemma_instance(m: &mut MetaM<'_>, ctor_app: Expr) -> R<Expr> {
        super::mk_size_of_spec_lemma_instance(m, &ctor_app)
    }

    #[lean_obj::lean_export("Lean.Meta.mkSizeOfInstances", boxed)]
    pub fn mk_size_of_instances(m: &mut MetaM<'_>, type_name: Name) -> R<()> {
        super::mk_size_of_instances(m, &type_name)
    }
}

/// The entries of `SizeOfSpecNested.M` (`ReaderT Context MetaM`): the Rust context built from the
/// reader's.
pub mod spec_nested_entries {
    use super::*;
    use lean_types::monad::SizeOfSpecNestedM;

    #[lean_obj::lean_export("Lean.Meta.SizeOfSpecNested.main", boxed)]
    pub fn main(m: &mut SizeOfSpecNestedM<'_>, lhs: Expr, rhs: Expr) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::spec_nested_main(m.inner_mut(), &cx, &lhs, &rhs)
    }

    #[lean_obj::lean_export("Lean.Meta.SizeOfSpecNested.throwFailed", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn throw_failed(m: &mut SizeOfSpecNestedM<'_>) -> R<lean_obj::Obj> {
        let cx = Ctx::from_lean(m.ctx());
        super::throw_failed(m.inner_mut(), &cx)
    }

    #[lean_obj::lean_export("Lean.Meta.SizeOfSpecNested.throwUnexpected", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn throw_unexpected(
        m: &mut SizeOfSpecNestedM<'_>,
        msg: lean_types::lean::message::MessageData,
    ) -> R<lean_obj::Obj> {
        let cx = Ctx::from_lean(m.ctx());
        super::throw_unexpected(m.inner_mut(), &cx, msg)
    }
}

/// The private helpers' compiled entries (Lean/Meta/SizeOf.lean).
pub mod private_entries {
    use super::*;

    /// The continuation `k : Array Expr → MetaM α`, applied in the current context.
    fn call_k(m: &mut MetaM<'_>, k: &Obj, xs: Vec<Expr>) -> R<Obj> {
        lean_obj::closure::Closure::cast_ref(k)
            .call(m, vec![LArray::from_vec(xs).into_obj()])
            .map_err(Value::from_obj)
    }
    fn nat_usize(n: &Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }
    /// `mkLocalInstances params k`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkLocalInstances", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_local_instances_e(m: &mut MetaM<'_>, params: LArray<Expr>, k: Obj) -> R<Obj> {
        let params: Vec<Expr> = params.iter().cloned().collect();
        super::mk_local_instances(m, &params, move |m, insts| call_k(m, &k, insts))
    }
    /// `mkLocalInstances.loop params k i insts`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkLocalInstances.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_local_instances_loop_e(
        m: &mut MetaM<'_>,
        params: LArray<Expr>,
        k: Obj,
        i: Nat,
        insts: LArray<Expr>,
    ) -> R<Obj> {
        let params: Vec<Expr> = params.iter().cloned().collect();
        let insts: Vec<Expr> = insts.iter().cloned().collect();
        super::mk_local_instances_loop(
            m,
            &params,
            nat_usize(&i),
            insts,
            Box::new(move |m, insts| call_k(m, &k, insts)),
        )
    }
    /// `mkSizeOfMotives motiveFVars k`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfMotives", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_size_of_motives_e(m: &mut MetaM<'_>, motive_fvars: &LArray<Expr>, k: Obj) -> R<Obj> {
        let mf: Vec<Expr> = motive_fvars.iter().cloned().collect();
        super::mk_size_of_motives(m, &mf, move |m, xs| call_k(m, &k, xs))
    }
    /// `mkSizeOfMotives.loop motiveFVars k i motives`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfMotives.loop", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_size_of_motives_loop_e(
        m: &mut MetaM<'_>,
        motive_fvars: &LArray<Expr>,
        k: Obj,
        i: Nat,
        motives: LArray<Expr>,
    ) -> R<Obj> {
        let mf: Vec<Expr> = motive_fvars.iter().cloned().collect();
        let acc: Vec<Expr> = motives.iter().cloned().collect();
        super::mk_size_of_motives_loop(m, &mf, nat_usize(&i), acc, move |m, xs| call_k(m, &k, xs))
    }
    /// `mkSizeOfMinors motiveFVars minorFVars minorFVars' k`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfMinors", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_size_of_minors_e(
        m: &mut MetaM<'_>,
        motive_fvars: LArray<Expr>,
        minor_fvars: LArray<Expr>,
        minor_fvars2: LArray<Expr>,
        k: Obj,
    ) -> R<Obj> {
        let a: Vec<Expr> = motive_fvars.iter().cloned().collect();
        let b: Vec<Expr> = minor_fvars.iter().cloned().collect();
        let c: Vec<Expr> = minor_fvars2.iter().cloned().collect();
        super::mk_size_of_minors(m, &a, &b, &c, move |m, xs| call_k(m, &k, xs))
    }
    /// `mkSizeOfMinors.loop motiveFVars minorFVars minorFVars' k i minors`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfMinors.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn mk_size_of_minors_loop_e(
        m: &mut MetaM<'_>,
        motive_fvars: LArray<Expr>,
        minor_fvars: LArray<Expr>,
        minor_fvars2: LArray<Expr>,
        k: Obj,
        i: Nat,
        minors: LArray<Expr>,
    ) -> R<Obj> {
        let a: Vec<Expr> = motive_fvars.iter().cloned().collect();
        let b: Vec<Expr> = minor_fvars.iter().cloned().collect();
        let c: Vec<Expr> = minor_fvars2.iter().cloned().collect();
        let acc: Vec<Expr> = minors.iter().cloned().collect();
        super::mk_size_of_minors_loop(
            m,
            &a,
            &b,
            &c,
            nat_usize(&i),
            acc,
            Box::new(move |m, xs| call_k(m, &k, xs)),
        )
    }
    use lean_obj::{LArray, Nat, Obj, Value};
    use lean_types::monad::SizeOfSpecNestedM;

    type LOption<T> = lean_types::Option<T>;

    fn pairs_of(rec_map: &Obj) -> Vec<(Name, Name)> {
        use slean_rt::containers::TreeMapExt;
        let mp =
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::cast_ref(rec_map);
        mp.foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })
    }

    /// `isInductiveHypothesis? motiveFVars fvar`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.isInductiveHypothesis?", boxed)]
    pub fn is_inductive_hypothesis_q(
        m: &mut MetaM<'_>,
        motive_fvars: LArray<Expr>,
        fvar: Expr,
    ) -> R<LOption<Expr>> {
        let v: Vec<Expr> = motive_fvars.iter().cloned().collect();
        Ok(LOption::from_option(super::is_inductive_hypothesis_q(
            m, &v, &fvar,
        )?))
    }
    /// `isInductiveHypothesis motiveFVars fvar`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.isInductiveHypothesis", boxed)]
    pub fn is_inductive_hypothesis(
        m: &mut MetaM<'_>,
        motive_fvars: LArray<Expr>,
        fvar: Expr,
    ) -> R<bool> {
        let v: Vec<Expr> = motive_fvars.iter().cloned().collect();
        super::is_inductive_hypothesis(m, &v, &fvar)
    }
    /// `isRecField? motiveFVars minorFVars fvar`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.isRecField?", boxed)]
    pub fn is_rec_field_q(
        m: &mut MetaM<'_>,
        motive_fvars: LArray<Expr>,
        minor_fvars: &LArray<Expr>,
        fvar: &Expr,
    ) -> R<LOption<Nat>> {
        let a: Vec<Expr> = motive_fvars.iter().cloned().collect();
        let b: Vec<Expr> = minor_fvars.iter().cloned().collect();
        Ok(LOption::from_option(
            super::is_rec_field_q(m, &a, &b, fvar)?.map(Nat::small),
        ))
    }
    /// `ignoreFieldType type`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.ignoreFieldType", boxed)]
    pub fn ignore_field_type(m: &mut MetaM<'_>, ty: Expr) -> R<bool> {
        super::ignore_field_type(m, &ty)
    }
    /// `ignoreField x`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.ignoreField", boxed)]
    pub fn ignore_field(m: &mut MetaM<'_>, x: Expr) -> R<bool> {
        super::ignore_field(m, &x)
    }
    /// `mkSizeOfRecFieldFormIH ih`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfRecFieldFormIH", boxed)]
    pub fn mk_size_of_rec_field_form_ih(m: &mut MetaM<'_>, ih: Expr) -> R<Expr> {
        super::mk_size_of_rec_field_form_ih(m, ih)
    }
    /// `mkSizeOfSpecTheorem indInfo sizeOfFns recMap ctorName`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfSpecTheorem", boxed)]
    pub fn mk_size_of_spec_theorem(
        m: &mut MetaM<'_>,
        ind_info: lean_types::lean::declaration::InductiveVal,
        size_of_fns: LArray<Name>,
        rec_map: Obj,
        ctor_name: Name,
    ) -> R<()> {
        let fns: Vec<Name> = size_of_fns.iter().cloned().collect();
        super::mk_size_of_spec_theorem(m, &ind_info, &fns, &pairs_of(&rec_map), &ctor_name)
    }
    /// `mkSizeOfSpecTheorems indTypeNames sizeOfFns recMap`.
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.mkSizeOfSpecTheorems", boxed)]
    pub fn mk_size_of_spec_theorems(
        m: &mut MetaM<'_>,
        ind_type_names: &LArray<Name>,
        size_of_fns: LArray<Name>,
        rec_map: Obj,
    ) -> R<()> {
        let names: Vec<Name> = ind_type_names.iter().cloned().collect();
        let fns: Vec<Name> = size_of_fns.iter().cloned().collect();
        super::mk_size_of_spec_theorems(m, &names, &fns, &pairs_of(&rec_map))
    }

    /// `SizeOfSpecNested.recToSizeOf e`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.recToSizeOf",
        boxed
    )]
    pub fn rec_to_size_of(m: &mut SizeOfSpecNestedM<'_>, e: Expr) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::rec_to_size_of(m.inner_mut(), &cx, &e)
    }
    /// `SizeOfSpecNested.main.loop lhs rhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.main.loop",
        boxed
    )]
    pub fn main_loop(m: &mut SizeOfSpecNestedM<'_>, lhs: Expr, rhs: Expr) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::spec_nested_loop(m.inner_mut(), &cx, &lhs, &rhs)
    }
    /// `SizeOfSpecNested.main.step lhs rhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.main.step",
        boxed
    )]
    pub fn main_step(m: &mut SizeOfSpecNestedM<'_>, lhs: Expr, rhs: Expr) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::spec_nested_step(m.inner_mut(), &cx, &lhs, &rhs)
    }
    /// `SizeOfSpecNested.mkMinorProof ys lhs rhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.mkMinorProof",
        boxed
    )]
    pub fn mk_minor_proof(
        m: &mut SizeOfSpecNestedM<'_>,
        ys: &LArray<Expr>,
        lhs: Expr,
        rhs: Expr,
    ) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        let ys: Vec<Expr> = ys.iter().cloned().collect();
        super::mk_minor_proof(m.inner_mut(), &cx, &ys, &lhs, &rhs)
    }
    /// `SizeOfSpecNested.mkMinorProofStep ys lhs rhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.mkMinorProofStep",
        boxed
    )]
    pub fn mk_minor_proof_step(
        m: &mut SizeOfSpecNestedM<'_>,
        ys: &LArray<Expr>,
        lhs: Expr,
        rhs: Expr,
    ) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        let ys: Vec<Expr> = ys.iter().cloned().collect();
        super::mk_minor_proof_step(m.inner_mut(), &cx, &ys, &lhs, &rhs)
    }
    /// `SizeOfSpecNested.mkSizeOfAuxLemma lhs rhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.mkSizeOfAuxLemma",
        boxed
    )]
    pub fn mk_size_of_aux_lemma(m: &mut SizeOfSpecNestedM<'_>, lhs: Expr, rhs: Expr) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::mk_size_of_aux_lemma(m.inner_mut(), &cx, &lhs, &rhs)
    }
    /// `SizeOfSpecNested.mkSizeOfAuxLemmaProof info lhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SizeOf.0.Lean.Meta.SizeOfSpecNested.mkSizeOfAuxLemmaProof",
        boxed
    )]
    pub fn mk_size_of_aux_lemma_proof(
        m: &mut SizeOfSpecNestedM<'_>,
        info: lean_types::lean::declaration::InductiveVal,
        lhs: Expr,
    ) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        super::mk_size_of_aux_lemma_proof(m.inner_mut(), &cx, &info, &lhs)
    }
    /// `SizeOfSpecNested.mkSizeOfAuxLemmaProof.mkSizeOf sizeOfBaseArgs sizeOfLevels ys`
    /// (`sizeOfBaseArgs` a subarray).
    pub fn mk_size_of_aux_lemma_proof_mk_size_of_e(
        m: &mut SizeOfSpecNestedM<'_>,
        size_of_base_args: lean_obj::Obj,
        size_of_levels: List<Level>,
        ys: &LArray<Expr>,
    ) -> R<Expr> {
        let cx = Ctx::from_lean(m.ctx());
        let c = size_of_base_args.ctor().expect("Subarray");
        let arr = LArray::<Expr>::cast_ref(c.field(0));
        let bound = |o: &lean_obj::Obj| {
            lean_obj::Nat::cast_ref(o)
                .to_u64()
                .map_or(usize::MAX, |n| n as usize)
        };
        let (start, stop) = (bound(c.field(1)), bound(c.field(2)));
        let base: Vec<Expr> = (start..stop.min(arr.len()))
            .map(|i| arr.get(i).expect("in range").clone())
            .collect();
        let ys: Vec<Expr> = ys.iter().cloned().collect();
        super::mk_size_of_aux_lemma_proof_mk_size_of(
            m.inner_mut(),
            &cx,
            &base,
            &size_of_levels,
            &ys,
        )
    }
}
