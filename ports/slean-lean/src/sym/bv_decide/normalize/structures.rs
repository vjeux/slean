//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Structures.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the pre processing pass that splits up the
//! interesting structures of the local context into their fields recursively, asserting the
//! propositional ones, and post-processes with the structures' `ext_iff` lemmas and simprocs that
//! push projections into `ite` and `cond`.

use crate::core::rt::message::MessageData;
use crate::core::rt::trace::MetaStack;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::core::Sum;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::{ConstantValApi, InductiveVal, InductiveValApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::TypeAnalysisApi;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::Simprocs;
use lean_types::monad::{MetaM, PreProcessM};
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    H = "h",
    ITE = "ite",
    COND = "cond",
    APPLY_ITE_SIMPROC = "Lean.Meta.Tactic.BVDecide.Normalize.applyIteSimproc",
    APPLY_COND_SIMPROC = "Lean.Meta.Tactic.BVDecide.Normalize.applyCondSimproc",
}

lean_obj::import! {
    /// `applyIteSimproc` (`Normalize/ApplyControlFlow.lean`) as a `Simp.Simproc` closure.
    pap fn apply_ite_simproc_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___boxed" / 9;
    /// `applyCondSimproc` (`Normalize/ApplyControlFlow.lean`) as a `Simp.Simproc` closure.
    pap fn apply_cond_simproc_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___boxed" / 9;
}

/// `simprocs.addCore path ``applyIteSimproc false (.inl applyIteSimproc)`.
pub(super) fn add_apply_ite_simproc(
    simprocs: Simprocs,
    path: LArray<lean_types::lean::meta::discr_tree::types::Key>,
) -> Simprocs {
    crate::simp::simproc::simprocs_add_core(
        simprocs,
        path,
        APPLY_ITE_SIMPROC.get().clone(),
        false,
        Sum::inl(apply_ite_simproc_pap().into_obj()),
    )
}

/// `simprocs.addCore path ``applyCondSimproc false (.inl applyCondSimproc)`.
pub(super) fn add_apply_cond_simproc(
    simprocs: Simprocs,
    path: LArray<lean_types::lean::meta::discr_tree::types::Key>,
) -> Simprocs {
    crate::simp::simproc::simprocs_add_core(
        simprocs,
        path,
        APPLY_COND_SIMPROC.get().clone(),
        false,
        Sum::inl(apply_cond_simproc_pap().into_obj()),
    )
}

/// The names of a `Std.HashSet Name`, in its iteration order.
fn names_of(set: &lean_types::lean_std::data::hash_set::basic::HashSet<Name>) -> Vec<Name> {
    set.fold(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    })
}

/// `addStructureSimpLemmas simprocs theorems`: for each interesting structure, its `ext_iff`
/// theorem (if any) added to `theorems`, and simprocs that push its projections into `ite` and
/// `cond` (as `pre`, eagerly, so that complex structure expressions only projected from need not
/// be simplified) added to `simprocs`.
pub fn add_structure_simp_lemmas(
    m: &mut PreProcessM<'_>,
    simprocs: Simprocs,
    theorems: LArray<SimpTheorems>,
) -> Res<(Simprocs, LArray<SimpTheorems>)> {
    use lean_types::lean::structure::StructureInfoApi as _;
    let mut simprocs = simprocs;
    let mut theorems = theorems;
    let interesting = super::basic::get_type_analysis(m)
        .interesting_structures()
        .clone();
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.meta_m_mut().inner().env()
    };
    for c in names_of(&interesting) {
        let const_info =
            crate::meta_match::constructions::get_const_info_induct(m.meta_m_mut(), &c)?;
        if let Some(ext_iff_thm) = find_ext_iff(m.meta_m_mut(), &const_info)? {
            let t = ext_iff_thm.clone();
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), move || {
                MessageData::compose(
                    crate::core::rt::message::of_str("Using ext_iff: "),
                    crate::data::vocab::message::message_of_name(t),
                )
            })?;
            theorems = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
                m.meta_m_mut(),
                theorems,
                Origin::decl(ext_iff_thm.clone(), true, false),
                Expr::r#const(ext_iff_thm, lean_types::List::nil()),
                crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                    .get()
                    .clone(),
            )?;
        }
        let fields = crate::env::structure::get_structure_info(env.clone(), c.clone())
            .field_names()
            .len();
        let num_params = const_info.num_params().clone();
        for proj in 0..fields {
            let proj = Nat::from_u64(proj as u64);
            let path = super::apply_control_flow::mk_apply_proj_control_discr_path(
                c.clone(),
                num_params.clone(),
                proj.clone(),
                ITE.get().clone(),
                Nat::small(5),
            );
            simprocs = add_apply_ite_simproc(simprocs, path);
            let path = super::apply_control_flow::mk_apply_proj_control_discr_path(
                c.clone(),
                num_params.clone(),
                proj,
                COND.get().clone(),
                Nat::small(4),
            );
            simprocs = add_apply_cond_simproc(simprocs, path);
        }
    }
    Ok((simprocs, theorems))
}

/// `addStructureSimpLemmas.findExtIff? info`: the `_iff` form of the type's first ext theorem,
/// if it exists.
fn find_ext_iff(m: &mut MetaM<'_>, info: &InductiveVal) -> Res<Option<Name>> {
    use lean_types::lean::meta::tactic::ext::ExtTheoremApi as _;
    let pat = mk_const_app_with_mvars(m, info.to_constant_val().name().clone())?;
    let thms = crate::tactic_meta::meta::tactic::ext::exports::get_ext_theorems(m, pat)?;
    let Some(first) = thms.get(0) else {
        return Ok(None);
    };
    let NameView::Str { pre: root, str: s } = first.decl_name().view() else {
        return Ok(None);
    };
    let ext_iff_thm = Name::str(
        root.clone(),
        lean_obj::LString::new(&format!("{}_iff", s.as_str())),
    );
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.inner().env()
    };
    if !crate::env::environment::contains(env, ext_iff_thm.clone(), true) {
        return Ok(None);
    }
    Ok(Some(ext_iff_thm))
}

/// `addStructureSimpLemmas.mkConstAppWithMVars declName`: `declName ?m.1 ?m.2 ...`, a synthetic
/// discrimination tree pattern for the ext theorems of `declName`.
fn mk_const_app_with_mvars(m: &mut MetaM<'_>, decl_name: Name) -> Res<Expr> {
    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, decl_name)?;
    let ty = m.infer_type(c.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        m,
        ty,
        lean_types::Option::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    Ok(crate::meta::imports::mk_app_n(c, r.fst()))
}

/// A field to split: `(value, structConst, us, params)`.
type Item = (Expr, Name, lean_types::List<Level>, LArray<Expr>);

/// `e.getAppFn` as `.const c us`, and `e.getAppArgs`.
fn const_app(e: &Expr) -> Option<(Name, lean_types::List<Level>, LArray<Expr>)> {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    Some((
        decl_name.clone(),
        us.clone(),
        crate::data::vocab::expr::get_app_args(e.clone()),
    ))
}

/// `structuresPass.run' goal`: the fields of the local declarations of an interesting structure
/// type split up recursively, the propositional ones asserted, then `postprocess`.
pub fn structures_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let interesting = super::basic::get_type_analysis(m)
        .interesting_structures()
        .clone();
    if interesting.is_empty() {
        return Ok(Some(goal));
    }
    let g = goal.clone();
    super::basic::with_mvar_context(m, &g, |m| structures_split(m, &interesting, goal))
}

/// `structuresPass.run'`'s body in the goal's context (`structuresPass._lam_0`).
fn structures_split(
    m: &mut PreProcessM<'_>,
    interesting: &lean_types::lean_std::data::hash_set::basic::HashSet<Name>,
    goal: MVarId,
) -> Res<Option<MVarId>> {
    use lean_types::lean::structure::StructureInfoApi as _;
    let mut worklist: Vec<Item> = Vec::new();
    let lctx = m.meta_m_mut().lctx().clone();
    for decl in crate::sym::elab::pre_definition::eqns::lctx_decls_pub(&lctx) {
        if crate::data::vocab::local_context::is_let(&decl, false)
            || crate::data::vocab::local_context::is_implementation_detail(&decl)
        {
            continue;
        }
        let ty = crate::data::vocab::local_context::ty(&decl);
        let Some((c, us, params)) = const_app(&ty) else {
            continue;
        };
        if interesting.contains(&c) {
            let fvar = Expr::fvar(crate::data::vocab::local_context::fvar_id(&decl));
            worklist.push((fvar, c, us, params));
        }
    }
    let mut new_hyps: Vec<crate::meta::meta_tactic::assert::Hypothesis> = Vec::new();
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.meta_m_mut().inner().env()
    };
    while let Some((value, struct_const, us, params)) = worklist.pop() {
        let fields = crate::env::structure::get_structure_info(env.clone(), struct_const.clone())
            .field_names()
            .len();
        let const_info =
            crate::meta_match::constructions::get_const_info_induct(m.meta_m_mut(), &struct_const)?;
        let ctor = Name::from_obj(
            slean_init::core_data::init::data::list::basic_aux::list_head_bang(
                ::lean_obj::retype_ref(&lean_types::init::prelude::Inhabited::<Name>::mk(
                    Name::anonymous(),
                )),
                ::lean_obj::retype_ref(const_info.ctors()),
            ),
        );
        let ctor_info =
            crate::meta_match::constructions::get_const_info_ctor(m.meta_m_mut(), &ctor)?;
        for proj in 0..fields {
            let proj_value = crate::meta::whnf::exports::mk_proj_fn(
                m.meta_m_mut().inner_mut(),
                ctor_info.clone(),
                us.clone(),
                &params,
                Nat::from_u64(proj as u64),
                value.clone(),
            )?;
            let proj_type = m.meta_m_mut().infer_type(proj_value.clone())?;
            if crate::meta::infer_type::is_prop(m.meta_m_mut(), &proj_type)? {
                new_hyps.push(crate::meta::meta_tactic::assert::Hypothesis {
                    user_name: H.get().clone(),
                    ty: proj_type,
                    value: proj_value,
                    binder_info: lean_types::lean::expr::BinderInfo::Default,
                    kind: lean_types::lean::local_context::LocalDeclKind::Default,
                });
            } else {
                let Some((c, us, args)) = const_app(&proj_type) else {
                    continue;
                };
                if interesting.contains(&c) {
                    worklist.push((proj_value, c, us, args));
                }
            }
        }
    }
    let (_, goal) =
        crate::meta::meta_tactic::assert::assert_hypotheses(m.meta_m_mut(), &goal, &new_hyps)?;
    postprocess(m, goal)
}

/// `structuresPass.postprocess goal`: the hypotheses simplified with the structure and default
/// type-analysis lemmas; `none` once the goal is closed.
pub fn postprocess(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let g = goal.clone();
    super::basic::with_mvar_context(m, &g, |m| {
        use lean_types::init::meta_types::SimpConfigApi as _;
        use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi as _;
        let simprocs =
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_SIMPROCS_DEFAULT
                .get()
                .clone();
        let relevant_lemmas = LArray::new();
        let (simprocs, relevant_lemmas) = add_structure_simp_lemmas(m, simprocs, relevant_lemmas)?;
        let relevant_lemmas =
            super::type_analysis::add_default_type_analysis_lemmas(m, relevant_lemmas)?;
        let cfg = super::basic::get_config(m);
        let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone()
            .with_fail_if_unchanged(false)
            // leanprover/lean4/pull/7509
            .with_implicit_def_eq_proofs(false)
            .with_max_steps(cfg.max_steps().clone());
        let congr_theorems =
            crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
                m.meta_m_mut().inner_mut(),
            )?;
        let simp_ctx = crate::simp::types::mk_context(
            m.meta_m_mut(),
            config,
            relevant_lemmas,
            congr_theorems,
            crate::data::data::options::empty(),
        );
        let hyps = crate::meta::tactic_util::get_prop_hyps(m.meta_m_mut())?;
        let (result, _) = crate::simp::main::simp_goal(
            m.meta_m_mut(),
            goal,
            simp_ctx,
            LArray::new().push(simprocs),
            lean_types::Option::none(),
            true,
            LArray::from_vec(hyps),
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get()
                .clone(),
        )?;
        Ok(result.map(|(_, new_goal)| new_goal))
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `addStructureSimpLemmas simprocs theorems`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.addStructureSimpLemmas", boxed)]
pub fn entry_add_structure_simp_lemmas(
    m: &mut PreProcessM<'_>,
    simprocs: Simprocs,
    theorems: LArray<SimpTheorems>,
) -> Res<lean_types::Prod<Simprocs, LArray<SimpTheorems>>> {
    let (s, t) = add_structure_simp_lemmas(m, simprocs, theorems)?;
    Ok(lean_types::Prod::new(s, t))
}

/// `addStructureSimpLemmas.findExtIff? info`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.addStructureSimpLemmas.findExtIff?",
    boxed
)]
pub fn entry_find_ext_iff(m: &mut MetaM<'_>, info: InductiveVal) -> Res<lean_types::Option<Name>> {
    Ok(lean_types::Option::from_option(find_ext_iff(m, &info)?))
}

/// `addStructureSimpLemmas.mkConstAppWithMVars declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.addStructureSimpLemmas.mkConstAppWithMVars",
    boxed
)]
pub fn entry_mk_const_app_with_mvars(m: &mut MetaM<'_>, decl_name: Name) -> Res<Expr> {
    mk_const_app_with_mvars(m, decl_name)
}

/// `structuresPass._lam_1`: `structuresPass.run'`, the function its constant's closure runs.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.structuresPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_structures_run(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(structures_run(m, goal)?))
}

/// `structuresPass.postprocess goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.structuresPass.postprocess",
    boxed
)]
pub fn entry_postprocess(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(postprocess(m, goal)?))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_structurespass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass___lam__1___boxed" / 8;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.structuresPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.Structures")] pub c_l_lean_meta_tactic_bvdecide_normalize_structurespass "Lean.Meta.Tactic.BVDecide.Normalize.structuresPass" = {
        let v_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_structurespass_lam_1_boxed_0());
        let v_name = s("structures");
        let v_x_2 = f_l_lean_name_mkstr1(v_name.clone());
        ctor(0, [v_x_2.clone(), v_x_1.clone()], 0).finish()
    } }
}
