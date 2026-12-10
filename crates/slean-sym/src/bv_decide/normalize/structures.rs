//! Port of `structuresPass`'s body and `structuresPass.postprocess` from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Structures.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): hypotheses about the fields of the interesting structures in the local context,
//! then the structure simp lemmas. `addStructureSimpLemmas` stays compiled.

use crate::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_containers::HashSetExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as R, ResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, HypApi, HypSource, HypSourceApi, PreProcessContextApi, PreProcessStateApi, TypeAnalysisApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{PreProcessM, SimpFamily, SymM};
use lean_types::prelude::*;
use slean_core::rt::message::{MessageData, of_expr, of_str};
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    H = "h",
}

fn sym<'b, 'a>(m: &'b mut PreProcessM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `{}`: `Sym.Simp.Methods` whose procedures return `.rfl`.
fn default_methods() -> Methods {
    let rfl = || {
        Closure::from_monadic_fn::<SimpFamily>(1, |_d, _args| Ok(R::rfl(false, false).into_obj()))
            .into_obj()
    };
    Methods::mk(rfl(), rfl())
}

fn get_app(e: &Expr) -> (Expr, Vec<Expr>) {
    let (f, args) = crate::elab::pre_definition::structural::b_rec_on::get_app(e);
    (f, args.to_vec())
}

/// `getConstInfo declName` (an inductive type or a constructor), `throwError` on another kind.
fn const_info(
    m: &mut PreProcessM<'_>,
    n: &Name,
    what: &str,
) -> Res<lean_types::lean::declaration::ConstantInfo> {
    use slean_core::rt::core_m::CoreOps;
    let env = sym(m).inner().inner().env();
    let found = lean_calls::lean::environment::environment_find_q_(env, n.clone(), false)
        .get()
        .cloned();
    match found {
        Some(i) => Ok(i),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("`"),
                    lean_calls::lean::message::of_const_name(n.clone(), false),
                ),
                of_str(what),
            );
            slean_meta::imports::throw_error_meta(sym(m).inner_mut(), msg)
        }
    }
}

/// `PreProcessM.addHyps hyps`.
fn add_hyps(m: &mut PreProcessM<'_>, hyps: Vec<Hyp>) -> Res<()> {
    for hyp in &hyps {
        let t = hyp.r#type().clone();
        slean_core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
            MessageData::compose(of_str("Learned hypothesis: "), of_expr(&t))
        })?;
    }
    let old: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
    let all = LArray::from_vec(old.into_iter().chain(hyps).collect());
    m.state().update(|s| s.with_hypotheses(all));
    Ok(())
}

/// `structuresPass.postprocess goal`: the hypotheses simplified with the structure and default
/// type-analysis lemmas.
pub fn postprocess(m: &mut PreProcessM<'_>, goal: &MVarId) -> Res<bool> {
    with_mvar_context(m, goal, |m| {
        let methods = lean_calls::lean::meta::tactic::bv_decide::normalize::structures::add_structure_simp_lemmas(
            m,
            default_methods(),
        )?;
        let methods =
            lean_calls::lean::meta::tactic::bv_decide::normalize::type_analysis::add_default_type_analysis_lemmas(
                m, methods,
            )?;
        let cfg = m.ctx().config().clone();
        let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
        map_simp_hyps(m, &methods, &config)
    })
}

type Item = (Expr, Name, lean_types::List<Level>, Vec<Expr>);

/// `structuresPass.run'`.
pub fn structures_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    use lean_types::lean::structure::StructureInfoApi;
    use slean_core::rt::core_m::CoreOps;
    let interesting = m.with_state(|s| s.type_analysis().interesting_structures().clone());
    if interesting.is_empty() {
        return Ok(false);
    }
    let goal = m.with_state(|s| target_mvar_id(s.target()));
    with_mvar_context(m, &goal, |m| {
        let mut worklist: Vec<Item> = Vec::new();
        let lctx = sym(m).inner().lctx().clone();
        for decl in crate::elab::pre_definition::eqns::lctx_decls_pub(&lctx) {
            if lean_calls::lean::local_context::is_let(&decl, false)
                || lean_calls::lean::local_context::is_implementation_detail(&decl)
            {
                continue;
            }
            let ty = lean_calls::lean::local_context::r_type(&decl);
            let (f, args) = get_app(&ty);
            let ExprView::Const { decl_name, us } = f.view() else {
                continue;
            };
            if interesting.contains(decl_name) {
                let fv = Expr::fvar(lean_calls::lean::local_context::fvar_id(&decl));
                let v = crate::sym_m::share(sym(m), fv)?;
                worklist.push((v, decl_name.clone(), us.clone(), args));
            }
        }
        let mut new_hyps: Vec<Hyp> = Vec::new();
        let env = sym(m).inner().inner().env();
        while let Some((value, struct_const, us, params)) = worklist.pop() {
            let fields =
                lean_calls::lean::structure::get_structure_info(env.clone(), struct_const.clone())
                    .field_names()
                    .len();
            let ind_info = const_info(m, &struct_const, "` is not an inductive type")?;
            let ConstantInfoView::InductInfo { val } = ind_info.view() else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        of_str("`"),
                        lean_calls::lean::message::of_const_name(struct_const.clone(), false),
                    ),
                    of_str("` is not an inductive type"),
                );
                return slean_meta::imports::throw_error_meta(sym(m).inner_mut(), msg);
            };
            let ctor = match val.ctors().iter().next() {
                Some(c) => c.clone(),
                None => {
                    crate::sym_m::lean_panic(
                        "PANIC at List.head! Init.Data.List.BasicAux:23:12: head of empty list",
                    );
                    Name::anonymous()
                }
            };
            let ctor_info = const_info(m, &ctor, "` is not a constructor")?;
            let ConstantInfoView::CtorInfo { val: ctor_val } = ctor_info.view() else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        of_str("`"),
                        lean_calls::lean::message::of_const_name(ctor.clone(), false),
                    ),
                    of_str("` is not a constructor"),
                );
                return slean_meta::imports::throw_error_meta(sym(m).inner_mut(), msg);
            };
            let ctor_val = ctor_val.clone();
            let params_arr = LArray::from_vec(params.clone());
            for proj in 0..fields {
                let pv = lean_calls::lean::meta::whnf::mk_proj_fn(
                    sym(m).inner_mut().inner_mut(),
                    ctor_val.clone(),
                    us.clone(),
                    &params_arr,
                    Nat::from_u64(proj as u64),
                    value.clone(),
                )?;
                let proj_value = crate::sym_m::share(sym(m), pv)?;
                let proj_type = crate::infer_type::infer_type(sym(m), proj_value.clone())?;
                if slean_meta::infer_type::is_prop(sym(m).inner_mut(), &proj_type)? {
                    new_hyps.push(Hyp::mk(
                        H.get().clone(),
                        proj_type,
                        proj_value.clone(),
                        HypSource::structure_projection(proj_value),
                    ));
                } else {
                    let (f, args) = get_app(&proj_type);
                    let ExprView::Const { decl_name, us } = f.view() else {
                        continue;
                    };
                    if interesting.contains(decl_name) {
                        worklist.push((proj_value, decl_name.clone(), us.clone(), args));
                    }
                }
            }
        }
        add_hyps(m, new_hyps)?;
        postprocess(m, &goal)
    })
}

/// `structuresPass._lam_1`.
pub fn entry_structures_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(structures_run(m)? as usize))
}

/// `structuresPass.postprocess goal`.
pub fn entry_postprocess(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<bool> {
    postprocess(m, &goal)
}
