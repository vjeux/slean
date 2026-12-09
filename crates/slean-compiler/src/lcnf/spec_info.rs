//! Port of `Lean.Compiler.LCNF.SpecInfo` (`src/Lean/Compiler/LCNF/SpecInfo.lean`):
//! `computeSpecEntries`, which parameters of an SCC's declarations qualify for specialization.
//! Lean's `saveSpecEntries` (its extension write and trace) calls this one through the export.

use lean_calls::lean::compiler::lcnf::types;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Decl, Param};
use lean_types::lean::compiler::lcnf::spec_info::{SpecEntry, SpecParamInfo};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;

type Res<T> = Result<T, Exception>;

/// The nullary `SpecParamInfo` constructors and `.fixedInst weak`.
#[derive(Clone, Copy, PartialEq)]
enum Info {
    FixedInst(bool),
    FixedHO,
    FixedNeutral,
    User,
    Other,
}

impl Info {
    /// `SpecParamInfo.causesSpecialization`.
    fn causes_specialization(self) -> bool {
        matches!(self, Info::FixedInst(false) | Info::FixedHO | Info::User)
    }

    fn to_lean(self) -> SpecParamInfo {
        match self {
            Info::FixedInst(weak) => SpecParamInfo::fixed_inst(weak),
            Info::FixedHO => SpecParamInfo::fixed_ho(),
            Info::FixedNeutral => SpecParamInfo::fixed_neutral(),
            Info::User => SpecParamInfo::user(),
            Info::Other => SpecParamInfo::other(),
        }
    }
}

/// `isNoSpecType` / `isWeakSpecType`: `type` (after its arrows) is an application of a constant
/// satisfying `p`.
fn head_const_satisfies(mut ty: &Expr, p: impl Fn(&Name) -> bool) -> bool {
    while let ExprView::ForallE { body, .. } = ty.view() {
        ty = body;
    }
    let mut f = ty;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    match f.view() {
        ExprView::Const { decl_name, .. } => p(decl_name),
        _ => false,
    }
}

/// `Expr.containsFVar` (Lean's own: it traverses every subterm, including the unfolded type
/// definitions LCNF types keep, which `Expr.forFVarM` does not).
fn contains_fvar(e: &Expr, f: &lean_types::lean::expr::FVarId) -> bool {
    lean_calls::lean::expr::contains_f_var(e, f)
}

/// `hasFwdDeps`.
fn has_fwd_deps(params: &LArray<Param>, infos: &[Info], j: usize) -> bool {
    let param = params.get(j).expect("parameter j");
    for k in (j + 1)..params.len() {
        let info = infos.get(k).copied().unwrap_or(Info::Other);
        if info.causes_specialization() || matches!(info, Info::FixedInst(_)) {
            let param2 = params.get(k).expect("parameter k");
            if contains_fvar(param2.r#type(), param.fvar_id()) {
                return true;
            }
        }
    }
    false
}

/// `Lean.Compiler.LCNF.computeSpecEntries`.
pub fn compute_spec_entries(
    m: &mut CompilerM<'_>,
    decls: LArray<Decl>,
    auto_specialize: Obj,
    already_specialized: &LArray<lean_types::Boxed<bool>>,
) -> Res<LArray<SpecEntry>> {
    let auto = Closure::from_obj(auto_specialize);
    let mut auto_fn = |name: &Name, spec_args: &lean_types::Option<LArray<lean_obj::Nat>>| {
        auto.apply(vec![name.clone().into_obj(), spec_args.clone().into_obj()])
            .unbox()
            .is_some_and(|b| b != 0)
    };
    let already = |i: usize| already_specialized.get(i).map(|b| b.get()).unwrap_or(false);
    compute_spec_entries_with(m, &decls, &mut auto_fn, &already)
}

/// `computeSpecEntries` with Rust `autoSpecialize` and `alreadySpecialized`.
pub(crate) fn compute_spec_entries_with(
    m: &mut CompilerM<'_>,
    decls: &LArray<Decl>,
    auto_fn: &mut dyn FnMut(&Name, &lean_types::Option<LArray<lean_obj::Nat>>) -> bool,
    already: &dyn Fn(usize) -> bool,
) -> Res<LArray<SpecEntry>> {
    use lean_calls::lean::compiler::specialize as attr;
    let mut decls_info: Vec<Vec<Info>> = Vec::new();
    for decl in decls.iter() {
        let sig = decl.to_signature();
        let env = m.inner().env().clone();
        if attr::has_nospecialize_attribute(env.clone(), sig.name().clone()) {
            decls_info.push(vec![Info::Other; sig.params().len()]);
            continue;
        }
        let spec_args = attr::get_specialization_args_q(env.clone(), sig.name().clone());
        let contains = |i: usize| {
            spec_args
                .get()
                .is_some_and(|a| a.iter().any(|n| n.to_u64() == Some(i as u64)))
        };
        let mut params_info = Vec::new();
        for (i, param) in sig.params().iter().enumerate() {
            let ty = param.r#type();
            let info = if contains(i) {
                Info::User
            } else if head_const_satisfies(ty, |n| {
                attr::has_nospecialize_attribute(env.clone(), n.clone())
            }) {
                Info::Other
            } else if types::is_type_former_type(ty.clone()) {
                Info::FixedNeutral
            } else if types::is_arrow_class_q(m.inner_mut(), ty.clone())?
                .get()
                .is_some()
            {
                Info::FixedInst(head_const_satisfies(ty, |n| {
                    attr::has_weak_specialize_attribute(env.clone(), n.clone())
                }))
            } else {
                let auto_on = auto_fn(sig.name(), &spec_args);
                if auto_on && matches!(ty.view(), ExprView::ForallE { .. }) {
                    Info::FixedHO
                } else {
                    Info::Other
                }
            };
            params_info.push(info);
        }
        decls_info.push(params_info);
    }
    let mk_entry = |decl: &Decl, infos: &[Info], i: usize| {
        let arr: LArray<SpecParamInfo> = infos.iter().map(|x| x.to_lean()).collect();
        SpecEntry::mk(decl.to_signature().name().clone(), arr, already(i))
    };
    if decls_info
        .iter()
        .any(|ps| ps.iter().any(|x| x.causes_specialization()))
    {
        let fixed_obj =
            lean_calls::lean::compiler::lcnf::fixed_params::mk_fixed_params_map(decls.clone());
        // `NameMap (Array Bool)`: a `Std.TreeMap` ordered by `Name.quickCmp`.
        let fixed = <lean_types::lean_std::data::tree_map::basic::TreeMap<
            Name,
            LArray<lean_types::Boxed<bool>>,
        > as Value>::cast_ref(&fixed_obj);
        let mut entries = Vec::with_capacity(decls.len());
        for (i, decl) in decls.iter().enumerate() {
            let name = decl.to_signature().name();
            let mask = fixed
                .get(
                    |a: &Name, b: &Name| lean_containers::name::quick_cmp(a, b),
                    name,
                )
                .expect("mkFixedParamsMap has every declaration");
            // `Array.zipWith`: as long as the shorter of the two.
            let mut infos: Vec<Info> = decls_info[i]
                .iter()
                .zip(mask.iter())
                .map(|(info, fixed)| {
                    if fixed.get() || *info == Info::User {
                        *info
                    } else {
                        Info::Other
                    }
                })
                .collect();
            for j in 0..infos.len() {
                if infos[j] == Info::FixedNeutral
                    && !has_fwd_deps(decl.to_signature().params(), &infos, j)
                {
                    infos[j] = Info::Other;
                }
            }
            if infos.is_empty() {
                // `Array.zipWith`'s accumulator: the module's `#[]` when nothing is pushed.
                let empty = crate::closed!(LArray<SpecParamInfo>, LArray::new());
                entries.push(SpecEntry::mk(
                    decl.to_signature().name().clone(),
                    empty,
                    already(i),
                ));
                continue;
            }
            entries.push(mk_entry(decl, &infos, i));
        }
        return Ok(LArray::from_vec(entries));
    }
    Ok(decls
        .iter()
        .enumerate()
        .map(|(i, decl)| {
            mk_entry(
                decl,
                &vec![Info::Other; decl.to_signature().params().len()],
                i,
            )
        })
        .collect())
}
