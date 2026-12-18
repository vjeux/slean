//! Port of `typeAnalysisPass`'s analysis from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/TypeAnalysis.lean` (Copyright (c) 2025 Lean FRO,
//! LLC, Apache 2.0): which constants the structures and enums passes find interesting
//! (`seedRestrictedTypes`, `analyzeConst`, `analyzeStructure`, `typeCasesRelevant`).
//! `isSupportedMatch` is in `procs.rs`; the pass itself (`checkContext`'s `withContext` and
//! `forEachWhere` continuations) stays Lean's.

use super::procs::{is_enum_type, is_supported_match};
use crate::core::rt::message::{MessageData, of_str};
use crate::core::rt::monad_env::get_const_info;
use crate::core::rt::trace::MetaStack;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessStateApi, TypeAnalysisApi,
};
use lean_types::monad::{AnalysisM, PreProcessM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    BITVEC = "BitVec",
    BOOL = "Bool",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    UINT64 = "UInt64",
    USIZE = "USize",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    INT64 = "Int64",
    ISIZE = "ISize",
}

/// The names of `builtinTypes`, in order.
fn builtin_type_names() -> [&'static Name; 12] {
    [
        BITVEC.get(),
        BOOL.get(),
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        UINT64.get(),
        USIZE.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
        ISIZE.get(),
    ]
}

/// `builtinTypes`: the types the analysis knows.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.builtinTypes",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis"
)]
pub fn builtin_types() -> lean_obj::LArray<Name> {
    lean_obj::LArray::from_vec(builtin_type_names().iter().map(|n| (*n).clone()).collect())
}

/// `isBuiltIn n`: `builtinTypes.contains n`.
fn is_built_in(n: &Name) -> bool {
    builtin_type_names()
        .iter()
        .any(|b| lean_types::externs::init::prelude::name_beq(b, n))
}

fn env<'a, M: MetaStack<'a>>(m: &mut M) -> lean_types::lean::environment::LeanEnvironment {
    use crate::core::rt::core_m::CoreOps;
    m.meta_m().inner().env()
}

fn is_structure(env: &lean_types::lean::environment::LeanEnvironment, n: &Name) -> bool {
    crate::env::structure::is_structure(env.clone(), n.clone())
}

/// `typeAnalysisPass.seedRestrictedTypes types`.
pub fn seed_restricted_types(m: &mut PreProcessM<'_>, types: &LArray<Name>) -> Res<()> {
    for ty in types.iter() {
        if is_enum_type(m.meta_m_mut(), ty)? {
            mark(
                m,
                |ta, n| {
                    ta.clone()
                        .with_interesting_enums(ta.interesting_enums().clone().insert(n))
                },
                ty,
            );
        } else if is_structure(&env(m), ty) {
            mark(
                m,
                |ta, n| {
                    ta.clone()
                        .with_interesting_structures(ta.interesting_structures().clone().insert(n))
                },
                ty,
            );
        } else {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("`"),
                    crate::data::vocab::message::message_of_name(ty.clone()),
                ),
                of_str("` is neither a structure nor an enum inductive"),
            );
            return crate::meta::imports::throw_error_meta(m.meta_m_mut(), msg);
        }
    }
    Ok(())
}

/// `PreProcessM.modifyTypeAnalysis` with one name added by `f`.
fn mark(
    m: &mut PreProcessM<'_>,
    f: impl FnOnce(
        &lean_types::lean::meta::tactic::bv_decide::normalize::basic::TypeAnalysis,
        Name,
    ) -> lean_types::lean::meta::tactic::bv_decide::normalize::basic::TypeAnalysis,
    n: &Name,
) {
    m.state().update(|s| {
        let ta = f(s.type_analysis(), n.clone());
        s.with_type_analysis(ta)
    });
}

/// `typeAnalysisPass.analyzeConst n`: whether `n` should be revealed by case splitting on the
/// structures that contain it, recording the verdict.
pub fn analyze_const(m: &mut AnalysisM<'_>, n: &Name) -> Res<bool> {
    if is_built_in(n) {
        return Ok(true);
    }
    let analysis = m.inner().with_state(|s| s.type_analysis().clone());
    if analysis.interesting_structures().contains(n) || analysis.interesting_enums().contains(n) {
        return Ok(true);
    } else if analysis.uninteresting().contains(n) || analysis.interesting_matchers().contains(n) {
        return Ok(false);
    }
    let restricted = m.val() != 0;
    if let Some(kind) = is_supported_match(m.meta_m_mut(), n)? {
        let info = super::basic::match_kind_get_enum_info(&kind);
        use lean_types::lean::declaration::InductiveValApi;
        let enum_name = info.to_constant_val().name().clone();
        if !restricted || analysis.interesting_enums().contains(&enum_name) {
            let k2 = kind.clone();
            mark(
                m.inner_mut(),
                move |ta, n| {
                    ta.clone()
                        .with_interesting_matchers(ta.interesting_matchers().clone().insert(n, k2))
                },
                n,
            );
        } else {
            mark(
                m.inner_mut(),
                |ta, n| {
                    ta.clone()
                        .with_uninteresting(ta.uninteresting().clone().insert(n))
                },
                n,
            );
        }
        return Ok(false);
    } else if restricted {
        mark(
            m.inner_mut(),
            |ta, n| {
                ta.clone()
                    .with_uninteresting(ta.uninteresting().clone().insert(n))
            },
            n,
        );
        return Ok(false);
    } else if is_structure(&env(m), n) {
        if analyze_structure(m, n)? {
            mark(
                m.inner_mut(),
                |ta, n| {
                    ta.clone()
                        .with_interesting_structures(ta.interesting_structures().clone().insert(n))
                },
                n,
            );
            return Ok(true);
        }
        mark(
            m.inner_mut(),
            |ta, n| {
                ta.clone()
                    .with_uninteresting(ta.uninteresting().clone().insert(n))
            },
            n,
        );
        return Ok(false);
    } else if is_enum_type(m.meta_m_mut(), n)? {
        mark(
            m.inner_mut(),
            |ta, n| {
                ta.clone()
                    .with_interesting_enums(ta.interesting_enums().clone().insert(n))
            },
            n,
        );
        return Ok(true);
    }
    mark(
        m.inner_mut(),
        |ta, n| {
            ta.clone()
                .with_uninteresting(ta.uninteresting().clone().insert(n))
        },
        n,
    );
    Ok(false)
}

/// `typeAnalysisPass.analyzeStructure n`: a non-recursive structure with a field of interest.
pub fn analyze_structure(m: &mut AnalysisM<'_>, n: &Name) -> Res<bool> {
    use lean_types::lean::declaration::{ConstructorValApi, InductiveValApi};
    // getConstInfoInduct n
    let ci = get_const_info(m.meta_m_mut(), n.clone())?;
    let ConstantInfoView::InductInfo { val } = ci.view() else {
        let msg = MessageData::compose(
            MessageData::compose(
                of_str("`"),
                crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
            ),
            of_str("` is not an inductive type"),
        );
        return crate::meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    };
    if val.is_rec() {
        return Ok(false);
    }
    // `ctors.head!`: on an empty list, the panic and then `default` (the anonymous name).
    let ctor = match val.ctors().iter().next() {
        Some(c) => c.clone(),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
            );
            Name::anonymous()
        }
    };
    // getConstInfoCtor ctor
    let cc = get_const_info(m.meta_m_mut(), ctor.clone())?;
    let ConstantInfoView::CtorInfo { val: cval } = cc.view() else {
        let msg = MessageData::compose(
            MessageData::compose(
                of_str("`"),
                crate::data::vocab::message_format::of_const_name_port(ctor.clone(), false),
            ),
            of_str("` is not a constructor"),
        );
        return crate::meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    };
    let ctor_ty = cval.to_constant_val().r#type().clone();
    // The fields' types' heads, read inside the telescope (lookups only), then analyzed in order:
    // `analyzeConst` reads no local context.
    use crate::meta::basic::MetaOps;
    let heads: Vec<Option<Name>> =
        m.meta_m_mut()
            .forall_telescope(ctor_ty, false, |mm, args, _| {
                let mut v = Vec::with_capacity(args.len());
                for a in args {
                    let fvar = crate::data::vocab::expr::fvar_id_bang(a);
                    let decl = crate::meta::imports::fvar_id_get_decl(mm, fvar)?;
                    use lean_types::lean::local_context::LocalDeclView;
                    let ty = match decl.view() {
                        LocalDeclView::Cdecl { r#type, .. }
                        | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
                        LocalDeclView::_Phantom(..) => unreachable!(),
                    };
                    let f = crate::data::vocab::expr::get_app_fn(&ty);
                    v.push(match f.view() {
                        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
                        _ => None,
                    });
                }
                Ok(v)
            })?;
    let mut state = false;
    for h in heads {
        // `state || (← typeCasesRelevant ..)`: the call runs for every field.
        let r = match h {
            Some(c) => analyze_const(m, &c)?,
            None => false,
        };
        state = state || r;
    }
    Ok(state)
}

/// `typeAnalysisPass.typeCasesRelevant expr`.
pub fn type_cases_relevant(m: &mut AnalysisM<'_>, e: &Expr) -> Res<bool> {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let n = decl_name.clone();
    analyze_const(m, &n)
}

// ----- C entries (the compiled signatures' argument forms)

/// `typeAnalysisPass.seedRestrictedTypes types`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.seedRestrictedTypes",
    boxed
)]
pub fn entry_seed_restricted_types(m: &mut PreProcessM<'_>, types: &LArray<Name>) -> Res<()> {
    seed_restricted_types(m, types)
}

/// `typeAnalysisPass.analyzeConst n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeConst",
    boxed
)]
pub fn entry_analyze_const(m: &mut AnalysisM<'_>, n: Name) -> Res<bool> {
    analyze_const(m, &n)
}

/// `typeAnalysisPass.analyzeStructure n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeStructure",
    boxed
)]
pub fn entry_analyze_structure(m: &mut AnalysisM<'_>, n: Name) -> Res<bool> {
    analyze_structure(m, &n)
}

/// `typeAnalysisPass.typeCasesRelevant expr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.typeCasesRelevant",
    boxed
)]
pub fn entry_type_cases_relevant(m: &mut AnalysisM<'_>, e: &Expr) -> Res<bool> {
    type_cases_relevant(m, e)
}

crate::name! {
    DITE_EQ_ITE = "dite_eq_ite",
    GET_ELEM_EQ_GET_LSBD = "Std.Tactic.BVDecide.Normalize.BitVec.getElem_eq_getLsbD",
}

/// `addDefaultTypeAnalysisLemmas methods`: `dite_eq_ite` and `getElem_eq_getLsbD` rewritten
/// after the methods' `pre`.
pub fn add_default_type_analysis_lemmas(
    m: &mut PreProcessM<'_>,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Methods> {
    use lean_types::lean::meta::sym::simp::simp_m::MethodsApi;
    let mut lemmas = super::basic::empty_theorems();
    for name in [DITE_EQ_ITE.get(), GET_ELEM_EQ_GET_LSBD.get()] {
        let thm =
            crate::sym::simp::theorems::entry_mk_theorem_from_decl(m.meta_m_mut(), name.clone())?;
        lemmas = crate::sym::simp::theorems::theorems_insert(lemmas, thm);
    }
    let pre = super::basic::simproc_and_then(
        methods.pre().clone(),
        super::basic::theorems_rewrite_simproc(lemmas),
    );
    Ok(methods.with_pre(pre))
}

/// `addDefaultTypeAnalysisLemmas methods`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.addDefaultTypeAnalysisLemmas",
    boxed
)]
pub fn entry_add_default_type_analysis_lemmas(
    m: &mut PreProcessM<'_>,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Methods> {
    add_default_type_analysis_lemmas(m, methods)
}

// `typeAnalysisPass.run'` and its `checkContext`/`analyzeType` (src/Lean/Meta/Tactic/BVDecide/
// Normalize/TypeAnalysis.lean:151): the pass function its constant's closure runs.

/// `typeAnalysisPass.analyzeType expr`: `analyzeConst` on every constant of `expr`
/// (`expr.forEachWhere Expr.isConst`).
fn analyze_type(m: &mut AnalysisM<'_>, e: &Expr) -> Res<()> {
    crate::data::util::for_each_expr_where::for_each_where(
        e,
        |e| matches!(e.view(), ExprView::Const { .. }),
        |e| {
            let ExprView::Const { decl_name, .. } = e.view() else {
                unreachable!("forEachWhere Expr.isConst passes constants");
            };
            analyze_const(m, decl_name).map(drop)
        },
        false,
    )
}

/// `typeAnalysisPass.checkContext goal`: in the goal's context, the types of the local
/// declarations that are neither `let`s nor implementation details nor propositions
/// (`Sym.instantiateMVarsS`'d), then those of the hypotheses, analyzed.
fn check_context(m: &mut AnalysisM<'_>, goal: &lean_types::lean::expr::MVarId) -> Res<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessStateApi as _;
    use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::HypApi as _;
    let restricted = m.val();
    super::basic::with_mvar_context(m.inner_mut(), goal, |pm| {
        let lctx = MetaStack::meta_m_mut(pm).lctx().clone();
        let mut am = AnalysisM::new(restricted, pm.reborrow());
        for decl in crate::sym::elab::pre_definition::eqns::lctx_decls_pub(&lctx) {
            if crate::data::vocab::local_context::is_let(&decl, false)
                || crate::data::vocab::local_context::is_implementation_detail(&decl)
            {
                continue;
            }
            let ty = crate::data::vocab::local_context::ty(&decl);
            if crate::meta::infer_type::is_prop(MetaStack::meta_m_mut(am.inner_mut()), &ty)? {
                continue;
            }
            let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_s(
                am.inner_mut().inner_mut().inner_mut().inner_mut(),
                ty,
            )?;
            analyze_type(&mut am, &ty)?;
        }
        let hyps: LArray<lean_types::lean::meta::tactic::bv_decide::normalize::hyp::Hyp> =
            am.inner().with_state(|s| s.hypotheses().clone());
        for hyp in hyps.iter() {
            analyze_type(&mut am, hyp.r#type())?;
        }
        Ok(())
    })
}

/// `typeAnalysisPass.run'`: the restricted types seeded, the goal's context analyzed, the
/// findings traced; it never changes the goal (`false`).
pub fn type_analysis_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessContextApi as _, PreProcessStateApi as _, TypeAnalysisApi as _,
    };
    let restricted = super::basic::mode_restricted_types(m.ctx().mode());
    if let Some(types) = restricted.get() {
        seed_restricted_types(m, types)?;
    }
    let goal = m.with_state(|s| super::basic::target_mvar_id(s.target()));
    {
        let mut am = AnalysisM::new(restricted.get().is_some() as u8, m.reborrow());
        check_context(&mut am, &goal)?;
    }
    let analysis = m.with_state(|s| s.type_analysis().clone());
    let beq = slean_init::lean_globals::init::prelude::INST_B_EQ.get();
    let hashable = slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME.get();
    let names_msg = |l: lean_types::List<Name>| {
        let msgs: Vec<MessageData> = l
            .iter()
            .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
            .collect();
        crate::data::vocab::message::message_of_list(lean_types::List::from_vec(msgs))
    };
    let structures = analysis.interesting_structures().clone();
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        MessageData::compose(
            of_str("Type analysis found structures: "),
            names_msg(::lean_obj::retype(
                slean_init::core_data::lean_std::data::hash_set::basic::hash_set_to_list(
                    ::lean_obj::retype_ref(beq),
                    ::lean_obj::retype_ref(hashable),
                    ::lean_obj::retype(structures),
                ),
            )),
        )
    })?;
    let enums = analysis.interesting_enums().clone();
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        MessageData::compose(
            of_str("Type analysis found enums: "),
            names_msg(::lean_obj::retype(
                slean_init::core_data::lean_std::data::hash_set::basic::hash_set_to_list(
                    ::lean_obj::retype_ref(beq),
                    ::lean_obj::retype_ref(hashable),
                    ::lean_obj::retype(enums),
                ),
            )),
        )
    })?;
    let matchers = analysis.interesting_matchers().clone();
    crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
        MessageData::compose(
            of_str("Type analysis found matchers: "),
            names_msg(::lean_obj::retype(
                slean_init::core_data::lean_std::data::hash_map::basic::hash_map_keys(
                    ::lean_obj::retype_ref(beq),
                    ::lean_obj::retype_ref(hashable),
                    ::lean_obj::retype(matchers),
                ),
            )),
        )
    })?;
    Ok(false)
}

/// `typeAnalysisPass._lam_1`, the pass function its constant's closure runs.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_type_analysis_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(type_analysis_run(m)? as usize))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass___lam__1___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis")] pub c_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass "Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass" = {
        let v1181_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass_lam_1_boxed_0());
        let v1180_x_1 = s("typeAnalysis");
        let v1181_x_2 = f_l_lean_name_mkstr1(v1180_x_1.clone());
        ctor(0, [v1181_x_2.clone(), v1181_x_1.clone()], 0).finish()
    } }
}
