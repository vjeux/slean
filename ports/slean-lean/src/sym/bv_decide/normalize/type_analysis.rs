//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/TypeAnalysis.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the enum matchers the enums pass rewrites
//! (`isSupportedMatch`), the lemmas the structures and enums passes always use
//! (`addDefaultTypeAnalysisLemmas`), and `typeAnalysisPass`, which records the structures, enums
//! and matchers of the goal's local context that those passes treat.

use crate::core::rt::message::{MessageData, of_str};
use crate::core::rt::trace::MetaStack;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorVal, ConstructorValApi, InductiveVal,
    InductiveValApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    MatchKind, MatchKindApi, TypeAnalysisApi,
};
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi, SimpTheorems};
use lean_types::monad::{MetaM, PreProcessM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    UNIT = "Unit",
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
    NE_EQ = "ne_eq",
    DIF_EQ_IF = "dif_eq_if",
    GET_ELEM_EQ_GET_LSBD = "Std.Tactic.BVDecide.Normalize.BitVec.getElem_eq_getLsbD",
}

const MODULE: &str = "Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis";
const PRIVATE: &str = "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize";
const UNREACHABLE: &str = "unreachable code has been reached";

/// `xs[i]!`: out of range, the runtime's panic and `default`.
fn get_bang(xs: &[Expr], i: usize) -> Expr {
    xs.get(i).cloned().unwrap_or_else(|| {
        crate::compiler_ir::array_get_bang_out_of_bounds(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone(),
        )
    })
}

/// `e.arrow?`: the domain and codomain of a non-dependent arrow.
fn arrow(e: &Expr) -> Option<(Expr, Expr)> {
    crate::data::util::recognizers::arrow_q(e)
        .get()
        .map(|p| (p.fst().clone(), p.snd().clone()))
}

/// `let some (.const ``Unit [], (.app m (.const c ..))) := argType.arrow?`: `(m, c)`.
fn unit_arm(ty: &Expr) -> Option<(Expr, Name)> {
    let (dom, body) = arrow(ty)?;
    let ExprView::Const { decl_name, us } = dom.view() else {
        return None;
    };
    if !lean_types::externs::init::prelude::name_beq(decl_name, UNIT.get())
        || us.iter().next().is_some()
    {
        return None;
    }
    let ExprView::App { r#fn, arg } = body.view() else {
        return None;
    };
    let ExprView::Const { decl_name: c, .. } = arg.view() else {
        return None;
    };
    Some((r#fn.clone(), c.clone()))
}

/// `e.withApp fun fn arg => fn == motive && arg.size == 1 && arg[0]! == x`.
fn is_motive_app(e: &Expr, motive: &Expr, x: &Expr) -> bool {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    slean_leanobj::expr_eq::expr_eqv(&f, motive)
        && args.len() == 1
        && args
            .get(0)
            .is_some_and(|a| slean_leanobj::expr_eq::expr_eqv(a, x))
}

/// The arms `xs[2]`, ..., `xs[n + 1]` as `h_i : Unit → motive T.ctor_i`: their constructors, or
/// `none` at the first arm of another shape.
fn concrete_arms(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    n: usize,
    motive: &Expr,
) -> Res<Option<Vec<ConstructorVal>>> {
    let mut handled_ctors = Vec::with_capacity(n);
    for i in 0..n {
        let arg_type = m.infer_type(get_bang(xs, i + 2))?;
        let Some((mm, c)) = unit_arm(&arg_type) else {
            return Ok(None);
        };
        if !slean_leanobj::expr_eq::expr_eqv(&mm, motive) {
            return Ok(None);
        }
        let info = crate::core::rt::monad_env::get_const_info(m, c)?;
        let ConstantInfoView::CtorInfo { val } = info.view() else {
            return Ok(None);
        };
        handled_ctors.push(val.clone());
    }
    Ok(Some(handled_ctors))
}

/// `isSupportedMatch declName`: the kind of `declName` when it is an enum inductive's `.match_x`
/// definition of a shape `MatchKind` describes.
pub fn is_supported_match(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Option<MatchKind>> {
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.inner().env()
    };
    let Some(info) = crate::meta::imports::get_matcher_info_q(&env, decl_name) else {
        return Ok(None);
    };
    if info.discr_infos().len() != 1 {
        return Ok(None);
    }
    if info
        .discr_infos()
        .get(0)
        .is_some_and(|d| d.h_name_q().get().is_some())
    {
        return Ok(None);
    }
    let ci = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::DefnInfo { val: defn_info } = ci.view() else {
        return Ok(None);
    };
    let ty = defn_info.to_constant_val().r#type().clone();
    m.forall_telescope(ty, false, |m, xs, a| {
        if xs.len() < 2 {
            return Ok(None);
        }
        // Check that discriminator is `EnumInductive`
        let discr = xs[1].clone();
        let discr_ty = m.infer_type(discr.clone())?;
        let ExprView::Const {
            decl_name: discr_type_name,
            ..
        } = discr_ty.view()
        else {
            return Ok(None);
        };
        let discr_type_name = discr_type_name.clone();
        if !crate::meta_match::constructions::no_confusion::is_enum_type(m, &discr_type_name)? {
            return Ok(None);
        }
        let ind = crate::core::rt::monad_env::get_const_info(m, discr_type_name.clone())?;
        let ConstantInfoView::InductInfo {
            val: inductive_info,
        } = ind.view()
        else {
            return crate::meta::imports::panic_meta(
                m,
                "Lean.Meta.Tactic.BVDecide.Normalize.isSupportedMatch",
                MODULE,
                37,
                65,
                UNREACHABLE,
            );
        };
        let inductive_info = inductive_info.clone();
        // Check that motive is `EnumInductive → Sort u`
        let motive = xs[0].clone();
        let motive_type = m.infer_type(motive.clone())?;
        let Some((dom, cod)) = arrow(&motive_type) else {
            return Ok(None);
        };
        let ExprView::Const {
            decl_name: dom_type_name,
            ..
        } = dom.view()
        else {
            return Ok(None);
        };
        let ExprView::Sort { u } = cod.view() else {
            return Ok(None);
        };
        if !matches!(u.view(), lean_types::lean::level::LevelView::Param { .. }) {
            return Ok(None);
        }
        if !lean_types::externs::init::prelude::name_beq(dom_type_name, &discr_type_name) {
            return Ok(None);
        }
        // Check that resulting type is `motive discr`
        if !is_motive_app(&a, &motive, &discr) {
            return Ok(None);
        }
        let num_ctors = inductive_info.ctors().iter().count();
        // At this point the control flow splits and tries to establish that the match is one of
        // the kinds that we support.
        if xs.len() == num_ctors + 2 {
            // Most likely a full match, but possibly as many arms as constructors with a default
            // last one.
            if let Some(kind) = try_simple_enum(m, inductive_info.clone(), xs, num_ctors, &motive)?
            {
                return Ok(Some(kind));
            }
        }
        if xs.len() > 2 {
            // Probably a match with default case: all parameters except the last are
            // `h_n EnumInductive.ctor`.
            let num_concrete_cases = xs.len() - 3;
            let Some(handled_ctors) = concrete_arms(m, xs, num_concrete_cases, &motive)? else {
                return Ok(None);
            };
            // Check that the last parameter looks like a default case one
            let default_arg_type = m.infer_type(xs[xs.len() - 1].clone())?;
            let default_ok = m.forall_telescope(default_arg_type, false, |m, args, dom| {
                if args.len() != 1 {
                    return Ok(false);
                }
                let input = args[0].clone();
                let input_ty = m.infer_type(input.clone())?;
                if !crate::data::vocab::expr::is_const_of(&input_ty, &discr_type_name) {
                    return Ok(false);
                }
                Ok(is_motive_app(&dom, &motive, &input))
            })?;
            if !default_ok {
                return Ok(None);
            }
            Ok(Some(MatchKind::enum_with_default(
                inductive_info,
                LArray::from_vec(handled_ctors),
            )))
        } else {
            Ok(None)
        }
    })
}

/// `isSupportedMatch.trySimpleEnum inductiveInfo xs numCtors motive`: every arm `h_n
/// EnumInductive.ctor`, a match on all constructors.
fn try_simple_enum(
    m: &mut MetaM<'_>,
    inductive_info: InductiveVal,
    xs: &[Expr],
    num_ctors: usize,
    motive: &Expr,
) -> Res<Option<MatchKind>> {
    let Some(handled_ctors) = concrete_arms(m, xs, num_ctors, motive)? else {
        return Ok(None);
    };
    Ok(Some(MatchKind::simple_enum(
        inductive_info,
        LArray::from_vec(handled_ctors),
    )))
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

/// `isBuiltIn n`: `builtinTypes.contains n`.
fn is_built_in(n: &Name) -> bool {
    builtin_type_names()
        .iter()
        .any(|b| lean_types::externs::init::prelude::name_beq(b, n))
}

/// `addDefaultTypeAnalysisLemmas lemmas`: `ne_eq`, `dif_eq_if` and `getElem_eq_getLsbD` added.
pub fn add_default_type_analysis_lemmas(
    m: &mut PreProcessM<'_>,
    lemmas: LArray<SimpTheorems>,
) -> Res<LArray<SimpTheorems>> {
    let mut lemmas = lemmas;
    for name in [NE_EQ.get(), DIF_EQ_IF.get(), GET_ELEM_EQ_GET_LSBD.get()] {
        lemmas = crate::simp::simp_theorems::simp_theorems_array_add_theorem(
            m.meta_m_mut(),
            lemmas,
            Origin::decl(name.clone(), true, false),
            Expr::r#const(name.clone(), lean_types::List::nil()),
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                .get()
                .clone(),
        )?;
    }
    Ok(lemmas)
}

/// `typeAnalysisPass.run' goal`: the goal's local context analyzed and the findings traced; the
/// goal unchanged.
pub fn type_analysis_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    check_context(m, &goal)?;
    let analysis = super::basic::get_type_analysis(m);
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
    Ok(Some(goal))
}

/// `typeAnalysisPass.checkContext goal`: in the goal's context, the types of the local
/// declarations that are neither `let`s nor implementation details analyzed.
fn check_context(m: &mut PreProcessM<'_>, goal: &MVarId) -> Res<()> {
    super::basic::with_mvar_context(m, goal, check_context_body)
}

/// `typeAnalysisPass.checkContext`'s body (`checkContext._lam_0`), in the goal's context.
fn check_context_body(m: &mut PreProcessM<'_>) -> Res<()> {
    let lctx = m.meta_m_mut().lctx().clone();
    for decl in crate::sym::elab::pre_definition::eqns::lctx_decls_pub(&lctx) {
        if !crate::data::vocab::local_context::is_let(&decl, false)
            && !crate::data::vocab::local_context::is_implementation_detail(&decl)
        {
            let ty = m
                .meta_m_mut()
                .instantiate_mvars(crate::data::vocab::local_context::ty(&decl));
            analyze_type(m, ty)?;
        }
    }
    Ok(())
}

/// `typeAnalysisPass.analyzeType expr`: `analyzeConst` on every constant of `expr`
/// (`expr.forEachWhere Expr.isConst`).
fn analyze_type(m: &mut PreProcessM<'_>, expr: Expr) -> Res<()> {
    crate::data::util::for_each_expr_where::for_each_where(
        &expr,
        |e| matches!(e.view(), ExprView::Const { .. }),
        |e| analyze_type_visit(m, e.clone()),
        false,
    )
}

/// `typeAnalysisPass.analyzeType`'s visitor (`analyzeType._lam_0`): `analyzeConst` on the
/// constant's name.
fn analyze_type_visit(m: &mut PreProcessM<'_>, e: Expr) -> Res<()> {
    let ExprView::Const { decl_name, .. } = e.view() else {
        return crate::meta::imports::panic_meta(
            m.meta_m_mut(),
            &format!("{PRIVATE}.typeAnalysisPass.analyzeType"),
            MODULE,
            153,
            36,
            UNREACHABLE,
        );
    };
    analyze_const(m, decl_name).map(drop)
}

/// `typeAnalysisPass.analyzeConst n`: whether `n` is something that we would like to see revealed
/// by case splitting on the structures that contain it, the verdict recorded.
fn analyze_const(m: &mut PreProcessM<'_>, n: &Name) -> Res<bool> {
    if is_built_in(n) {
        return Ok(true);
    }
    let analysis = super::basic::get_type_analysis(m);
    if analysis.interesting_structures().contains(n) || analysis.interesting_enums().contains(n) {
        return Ok(true);
    } else if analysis.uninteresting().contains(n) || analysis.interesting_matchers().contains(n) {
        return Ok(false);
    }
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.meta_m_mut().inner().env()
    };
    if crate::env::structure::is_structure(env, n.clone()) {
        if analyze_structure(m, n)? {
            super::basic::mark_interesting_structure(m, n.clone());
            Ok(true)
        } else {
            super::basic::mark_uninteresting_const(m, n.clone());
            Ok(false)
        }
    } else if crate::meta_match::constructions::no_confusion::is_enum_type(m.meta_m_mut(), n)? {
        super::basic::mark_interesting_enum(m, n.clone());
        Ok(true)
    } else if let Some(kind) = is_supported_match(m.meta_m_mut(), n)? {
        super::basic::mark_interesting_matcher(m, n.clone(), kind);
        Ok(false)
    } else {
        super::basic::mark_uninteresting_const(m, n.clone());
        Ok(false)
    }
}

/// `typeAnalysisPass.analyzeStructure n`: whether the structure is appropriate for case splitting
/// and contains fields of interest.
fn analyze_structure(m: &mut PreProcessM<'_>, n: &Name) -> Res<bool> {
    let const_info = crate::meta_match::constructions::get_const_info_induct(m.meta_m_mut(), n)?;
    if const_info.is_rec() {
        return Ok(false);
    }
    let ctor = Name::from_obj(
        slean_init::core_data::init::data::list::basic_aux::list_head_bang(
            ::lean_obj::retype_ref(&lean_types::init::prelude::Inhabited::<Name>::mk(
                Name::anonymous(),
            )),
            ::lean_obj::retype_ref(const_info.ctors()),
        ),
    );
    let ctor_typ = crate::meta_match::constructions::get_const_info_ctor(m.meta_m_mut(), &ctor)?
        .to_constant_val()
        .r#type()
        .clone();
    // The telescope's body runs in `PreProcessM`: the same configuration and state over the
    // telescope's `MetaM`.
    use lean_obj::monad::MonadHandle as _;
    let cfg = m.ctx();
    let st = m.state_ref();
    m.meta_m_mut()
        .forall_telescope(ctor_typ, false, |mm, args, body| {
            lean_obj::monad::Layer::with_state_ref(cfg, &st, mm.reborrow(), |pm| {
                analyze_structure_fold(pm, false, args, &body)
            })
        })
}

/// `typeAnalysisPass.analyzeStructure`'s telescope body (`analyzeStructure._lam_0`, the fold's
/// initial value captured): `typeCasesRelevant` on every field's type, without short-circuiting
/// so that all of them are analyzed.
fn analyze_structure_fold(
    m: &mut PreProcessM<'_>,
    init: bool,
    args: &[Expr],
    _body: &Expr,
) -> Res<bool> {
    let mut state = init;
    for arg in args {
        let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
            m.meta_m_mut(),
            crate::data::vocab::expr::fvar_id_bang(arg),
        )?;
        let relevant = type_cases_relevant(m, &ty)?;
        state = state || relevant;
    }
    Ok(state)
}

/// `typeAnalysisPass.typeCasesRelevant expr`: `analyzeConst` on the head constant of `expr`.
fn type_cases_relevant(m: &mut PreProcessM<'_>, expr: &Expr) -> Res<bool> {
    let f = crate::data::vocab::expr::get_app_fn(expr);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let n = decl_name.clone();
    analyze_const(m, &n)
}

// ----- C entries (the compiled signatures' argument forms)

/// `isSupportedMatch declName`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.isSupportedMatch", boxed)]
pub fn entry_is_supported_match(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<MatchKind>> {
    Ok(lean_types::Option::from_option(is_supported_match(
        m, &decl_name,
    )?))
}

/// `isSupportedMatch.trySimpleEnum inductiveInfo xs numCtors motive`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.isSupportedMatch.trySimpleEnum",
    boxed
)]
pub fn entry_try_simple_enum(
    m: &mut MetaM<'_>,
    inductive_info: InductiveVal,
    xs: &LArray<Expr>,
    num_ctors: &Nat,
    motive: &Expr,
) -> Res<lean_types::Option<MatchKind>> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    let num_ctors = num_ctors.to_small().unwrap_or(usize::MAX);
    Ok(lean_types::Option::from_option(try_simple_enum(
        m,
        inductive_info,
        &xs,
        num_ctors,
        motive,
    )?))
}

/// `builtinTypes`: the types the analysis knows.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.builtinTypes",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis"
)]
pub fn entry_builtin_types() -> LArray<Name> {
    LArray::from_vec(builtin_type_names().iter().map(|n| (*n).clone()).collect())
}

/// `isBuiltIn n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.isBuiltIn",
    boxed
)]
pub fn entry_is_built_in(n: Name) -> bool {
    is_built_in(&n)
}

/// `addDefaultTypeAnalysisLemmas lemmas`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.addDefaultTypeAnalysisLemmas",
    boxed
)]
pub fn entry_add_default_type_analysis_lemmas(
    m: &mut PreProcessM<'_>,
    lemmas: LArray<SimpTheorems>,
) -> Res<LArray<SimpTheorems>> {
    add_default_type_analysis_lemmas(m, lemmas)
}

/// `typeAnalysisPass._lam_1`: `typeAnalysisPass.run'`, the function its constant's closure runs.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_type_analysis_run(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(type_analysis_run(m, goal)?))
}

/// `typeAnalysisPass.checkContext goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.checkContext",
    boxed
)]
pub fn entry_check_context(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<()> {
    check_context(m, &goal)
}

/// `typeAnalysisPass.checkContext._lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.checkContext._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_check_context_body(m: &mut PreProcessM<'_>) -> Res<()> {
    check_context_body(m)
}

/// `typeAnalysisPass.analyzeType expr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeType",
    boxed
)]
pub fn entry_analyze_type(m: &mut PreProcessM<'_>, expr: Expr) -> Res<()> {
    analyze_type(m, expr)
}

/// `typeAnalysisPass.analyzeType._lam_0 e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeType._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_analyze_type_visit(m: &mut PreProcessM<'_>, e: Expr) -> Res<()> {
    analyze_type_visit(m, e)
}

/// `typeAnalysisPass.analyzeConst n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeConst",
    boxed
)]
pub fn entry_analyze_const(m: &mut PreProcessM<'_>, n: Name) -> Res<bool> {
    analyze_const(m, &n)
}

/// `typeAnalysisPass.analyzeStructure n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeStructure",
    boxed
)]
pub fn entry_analyze_structure(m: &mut PreProcessM<'_>, n: Name) -> Res<bool> {
    analyze_structure(m, &n)
}

/// `typeAnalysisPass.analyzeStructure._lam_0 init args body`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.analyzeStructure._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_analyze_structure_fold(
    m: &mut PreProcessM<'_>,
    init: bool,
    args: &LArray<Expr>,
    body: &Expr,
) -> Res<bool> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    analyze_structure_fold(m, init, &args, body)
}

/// `typeAnalysisPass.typeCasesRelevant expr`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis.0.Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass.typeCasesRelevant",
    boxed
)]
pub fn entry_type_cases_relevant(m: &mut PreProcessM<'_>, expr: &Expr) -> Res<bool> {
    type_cases_relevant(m, expr)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass___lam__1___boxed" / 8;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis")] pub c_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass "Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass" = {
        let v_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_typeanalysispass_lam_1_boxed_0());
        let v_name = s("typeAnalysis");
        let v_x_2 = f_l_lean_name_mkstr1(v_name.clone());
        ctor(0, [v_x_2.clone(), v_x_1.clone()], 0).finish()
    } }
}
