//! Port of `typeAnalysisPass`'s analysis from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/TypeAnalysis.lean` (Copyright (c) 2025 Lean FRO,
//! LLC, Apache 2.0): which constants the structures and enums passes find interesting
//! (`seedRestrictedTypes`, `analyzeConst`, `analyzeStructure`, `typeCasesRelevant`).
//! `isSupportedMatch` is in `procs.rs`; the pass itself (`checkContext`'s `withContext` and
//! `forEachWhere` continuations) stays Lean's.

use super::procs::{is_enum_type, is_supported_match};
use lean_containers::{HashMapExt, HashSetExt};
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
use slean_core::rt::message::{MessageData, of_str};
use slean_core::rt::monad_env::get_const_info;
use slean_core::rt::trace::MetaStack;

type Res<T> = Result<T, Exception>;

crate::name! {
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
pub fn builtin_types() -> lean_obj::LArray<Name> {
    lean_obj::LArray::from_vec(builtin_type_names().iter().map(|n| (*n).clone()).collect())
}

/// `isBuiltIn n`: `builtinTypes.contains n`.
fn is_built_in(n: &Name) -> bool {
    builtin_type_names()
        .iter()
        .any(|b| lean_calls::init::prelude::name_beq(b, n))
}

fn env<'a, M: MetaStack<'a>>(m: &mut M) -> lean_types::lean::environment::LeanEnvironment {
    use slean_core::rt::core_m::CoreOps;
    m.meta_m().inner().env()
}

fn is_structure(env: &lean_types::lean::environment::LeanEnvironment, n: &Name) -> bool {
    lean_calls::lean::structure::is_structure(env.clone(), n.clone())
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
                MessageData::compose(of_str("`"), lean_calls::lean::message::of_name(ty.clone())),
                of_str("` is neither a structure nor an enum inductive"),
            );
            return slean_meta::imports::throw_error_meta(m.meta_m_mut(), msg);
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
                lean_calls::lean::message::of_const_name(n.clone(), false),
            ),
            of_str("` is not an inductive type"),
        );
        return slean_meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    };
    if val.is_rec() {
        return Ok(false);
    }
    // `ctors.head!`: on an empty list, the panic and then `default` (the anonymous name).
    let ctor = match val.ctors().iter().next() {
        Some(c) => c.clone(),
        None => {
            crate::sym_m::lean_panic(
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
                lean_calls::lean::message::of_const_name(ctor.clone(), false),
            ),
            of_str("` is not a constructor"),
        );
        return slean_meta::imports::throw_error_meta(m.meta_m_mut(), msg);
    };
    let ctor_ty = cval.to_constant_val().r#type().clone();
    // The fields' types' heads, read inside the telescope (lookups only), then analyzed in order:
    // `analyzeConst` reads no local context.
    use slean_meta::basic::MetaOps;
    let heads: Vec<Option<Name>> =
        m.meta_m_mut()
            .forall_telescope(ctor_ty, false, |mm, args, _| {
                let mut v = Vec::with_capacity(args.len());
                for a in args {
                    let fvar = lean_calls::lean::expr::fvar_id_bang(a);
                    let decl = slean_meta::imports::fvar_id_get_decl(mm, fvar)?;
                    use lean_types::lean::local_context::LocalDeclView;
                    let ty = match decl.view() {
                        LocalDeclView::Cdecl { r#type, .. }
                        | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
                        LocalDeclView::_Phantom(..) => unreachable!(),
                    };
                    let f = lean_calls::lean::expr::get_app_fn(&ty);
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
    let f = lean_calls::lean::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let n = decl_name.clone();
    analyze_const(m, &n)
}

// ----- C entries (the compiled signatures' argument forms)

/// `typeAnalysisPass.seedRestrictedTypes types`.
pub fn entry_seed_restricted_types(m: &mut PreProcessM<'_>, types: &LArray<Name>) -> Res<()> {
    seed_restricted_types(m, types)
}

/// `typeAnalysisPass.analyzeConst n`.
pub fn entry_analyze_const(m: &mut AnalysisM<'_>, n: Name) -> Res<bool> {
    analyze_const(m, &n)
}

/// `typeAnalysisPass.analyzeStructure n`.
pub fn entry_analyze_structure(m: &mut AnalysisM<'_>, n: Name) -> Res<bool> {
    analyze_structure(m, &n)
}

/// `typeAnalysisPass.typeCasesRelevant expr`.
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
        let thm = lean_calls::lean::meta::sym::simp::theorems::mk_theorem_from_decl(
            m.meta_m_mut(),
            name.clone(),
        )?;
        lemmas = lean_calls::lean::meta::sym::simp::theorems::insert(lemmas, thm);
    }
    let pre = super::basic::simproc_and_then(
        methods.pre().clone(),
        super::basic::theorems_rewrite_simproc(lemmas),
    );
    Ok(methods.with_pre(pre))
}

/// `addDefaultTypeAnalysisLemmas methods`.
pub fn entry_add_default_type_analysis_lemmas(
    m: &mut PreProcessM<'_>,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Methods> {
    add_default_type_analysis_lemmas(m, methods)
}
