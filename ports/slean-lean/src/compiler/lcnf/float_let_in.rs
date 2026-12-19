//! Port of `Lean.Compiler.LCNF.FloatLetIn` (`src/Lean/Compiler/LCNF/FloatLetIn.lean`): moves each
//! declaration of a basic block that only one arm of the block's `cases` uses into that arm.

use crate::compiler::lcnf::basic::{
    FKey, alt_code, alt_update_code, attach, code_update_cases, map_mono_m,
};
use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::compiler::lcnf::fvar_util::{alt_for_fvar, code_decl_for_fvar};
use lean_obj::{LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue,
    DeclValueView, LetDecl, LetValue, LetValueView, Purity,
};
use lean_types::lean::compiler::lcnf::float_let_in::{Decision as LeanDecision, DecisionApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::key::Key;
use std::convert::Infallible;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `FloatLetIn.Decision` (`deriving BEq, Hashable`: an arm's name compares with `Name.beq`).
#[derive(Clone)]
enum Decision {
    Arm(Name),
    Default,
    Dont,
    Unknown,
}

impl PartialEq for Decision {
    fn eq(&self, o: &Self) -> bool {
        match (self, o) {
            (Decision::Arm(a), Decision::Arm(b)) => a.key_eq(b),
            (Decision::Default, Decision::Default)
            | (Decision::Dont, Decision::Dont)
            | (Decision::Unknown, Decision::Unknown) => true,
            _ => false,
        }
    }
}

impl Eq for Decision {}

impl std::hash::Hash for Decision {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        match self {
            Decision::Arm(n) => {
                0u8.hash(h);
                n.key_hash().hash(h);
            }
            Decision::Default => 1u8.hash(h),
            Decision::Dont => 2u8.hash(h),
            Decision::Unknown => 3u8.hash(h),
        }
    }
}

impl Decision {
    /// `Decision.ofAlt`.
    fn of_alt(alt: &Alt) -> Decision {
        match alt.view() {
            AltView::Alt { ctor_name, .. } => Decision::Arm(ctor_name.clone()),
            AltView::Default { .. } => Decision::Default,
            _ => unreachable!("Decision.ofAlt: an impure alternative"),
        }
    }

    /// The Lean value, for its derived `Repr` in the trace.
    fn to_lean(&self) -> LeanDecision {
        match self {
            Decision::Arm(n) => <LeanDecision as DecisionApi>::arm(n.clone()),
            Decision::Default => <LeanDecision as DecisionApi>::default(),
            Decision::Dont => <LeanDecision as DecisionApi>::dont(),
            Decision::Unknown => <LeanDecision as DecisionApi>::unknown(),
        }
    }
}

/// `CodeDecl.fvarId`.
fn code_decl_fvar_id(d: &CodeDecl) -> FVarId {
    match d.view() {
        CodeDeclView::Let { decl } => decl.fvar_id().clone(),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => decl.fvar_id().clone(),
        CodeDeclView::Uset { fvar_id, .. }
        | CodeDeclView::Oset { fvar_id, .. }
        | CodeDeclView::Sset { fvar_id, .. }
        | CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => fvar_id.clone(),
    }
}

/// `FloatState`: `newArms`' lists are kept in reverse (Lean prepends; `toArray` reverses here).
struct FloatState {
    decision: FxHashMap<FKey, Decision>,
    new_arms: FxHashMap<Decision, Vec<CodeDecl>>,
}

/// `ignore?`: a type class instance, or a projection out of one.
fn ignore(m: &mut CompilerM<'_>, decl: &LetDecl) -> Res<bool> {
    if crate::compiler::lcnf::types::entries::is_arrow_class_q(
        m.inner_mut(),
        decl.r#type().clone(),
    )?
    .get()
    .is_some()
    {
        return Ok(true);
    }
    if let LetValueView::Proj {
        r#struct: fvar_id, ..
    } = decl.value().view()
    {
        let ty = crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar_id.clone())?;
        return Ok(
            crate::compiler::lcnf::types::entries::is_arrow_class_q(m.inner_mut(), ty)?
                .get()
                .is_some(),
        );
    }
    Ok(false)
}

/// `initialDecisions.visitArg`.
fn visit_arg(owned: &mut FxHashSet<FKey>, var: &Arg, borrowed: bool) -> bool {
    let ArgView::Fvar { fvar_id } = var.view() else {
        return false;
    };
    let k = FKey(fvar_id.clone());
    let res = owned.contains(&k);
    if !borrowed {
        owned.insert(k);
    }
    res
}

/// `initialDecisions.visitLetValue`.
fn visit_let_value(
    m: &mut CompilerM<'_>,
    owned: &mut FxHashSet<FKey>,
    value: &LetValue,
) -> Res<bool> {
    Ok(match value.view() {
        LetValueView::Proj { r#struct: x, .. } => visit_arg(owned, &Arg::fvar(x.clone()), true),
        LetValueView::Const {
            decl_name, args, ..
        } => {
            let sig = crate::compiler::lcnf::phase_ext::get_impure_signature(
                m.inner_mut(),
                decl_name.clone(),
            )?;
            match sig.get() {
                None => args
                    .iter()
                    .fold(false, |b, arg| visit_arg(owned, arg, false) || b),
                Some(sig) => {
                    let params = sig.params();
                    let mut res = false;
                    for (i, arg) in args.iter().enumerate() {
                        let borrowed = params.get(i).is_some_and(|p| p.borrow());
                        if visit_arg(owned, arg, borrowed) {
                            res = true;
                        }
                    }
                    res
                }
            }
        }
        LetValueView::Fvar { fvar_id: x, args } => {
            let init = visit_arg(owned, &Arg::fvar(x.clone()), false);
            args.iter()
                .fold(init, |b, arg| visit_arg(owned, arg, false) || b)
        }
        LetValueView::Erased | LetValueView::Lit { .. } => false,
        _ => unreachable!("visitLetValue: an impure value in pure code"),
    })
}

/// `initialDecisions.goFVar`.
fn initial_go_fvar(map: &mut FxHashMap<FKey, Decision>, planned: &Decision, var: &FVarId) {
    let k = FKey(var.clone());
    if let Some(decision) = map.get(&k) {
        if *decision == Decision::Unknown {
            map.insert(k, planned.clone());
        } else if decision != planned {
            map.insert(k, Decision::Dont);
        }
    }
}

/// `initialDecisions`: `decls` in collection order (Lean's list is the reverse).
fn initial_decisions(
    m: &mut CompilerM<'_>,
    decls: &[CodeDecl],
    cs: &Cases,
) -> Res<FxHashMap<FKey, Decision>> {
    let mut map = FxHashMap::default();
    let type_name = cs.type_name();
    let is = |a: &str, b: &str| {
        type_name.key_eq(&Name::str(
            Name::str(Name::anonymous(), LString::new(a)),
            LString::new(b),
        ))
    };
    // v4.35 on: no floating into the arms of a `cases` on `ST.Out`/`EST.Out` (lean4#15086).
    if is("EST", "Out") || is("ST", "Out") {
        for d in decls.iter().rev() {
            map.insert(FKey(code_decl_fvar_id(d)), Decision::Dont);
        }
        return Ok(map);
    }
    let mut owned = FxHashSet::default();
    for val in decls.iter().rev() {
        if let CodeDeclView::Let { decl } = val.view()
            && ignore(m, decl)?
        {
            map.insert(FKey(decl.fvar_id().clone()), Decision::Dont);
            continue;
        }
        let dont = match val.view() {
            CodeDeclView::Let { decl } => visit_let_value(m, &mut owned, decl.value())?,
            _ => false,
        };
        let d = if dont {
            Decision::Dont
        } else {
            Decision::Unknown
        };
        map.insert(FKey(code_decl_fvar_id(val)), d);
    }
    let discr = FKey(cs.discr().clone());
    if map.contains_key(&discr) {
        map.insert(discr, Decision::Dont);
    }
    for alt in cs.alts().iter() {
        let planned = Decision::of_alt(alt);
        let _ = alt_for_fvar(alt, &mut |v| -> Result<(), Infallible> {
            initial_go_fvar(&mut map, &planned, v);
            Ok(())
        });
    }
    Ok(map)
}

/// `initialNewArms`.
fn initial_new_arms(cs: &Cases) -> FxHashMap<Decision, Vec<CodeDecl>> {
    let mut map = FxHashMap::default();
    map.insert(Decision::Dont, Vec::new());
    for alt in cs.alts().iter() {
        map.insert(Decision::of_alt(alt), Vec::new());
    }
    map
}

/// `dontFloat`.
fn dont_float(st: &mut FloatState, decl: &CodeDecl) {
    let _ = code_decl_for_fvar(decl, &mut |fvar| -> Result<(), Infallible> {
        let k = FKey(fvar.clone());
        if st.decision.contains_key(&k) {
            st.decision.insert(k, Decision::Dont);
        }
        Ok(())
    });
    st.new_arms
        .get_mut(&Decision::Dont)
        .expect("newArms[.dont]")
        .push(decl.clone());
}

/// `float`.
fn float(st: &mut FloatState, decl: &CodeDecl) {
    let arm = st.decision[&FKey(code_decl_fvar_id(decl))].clone();
    let _ = code_decl_for_fvar(decl, &mut |fvar| -> Result<(), Infallible> {
        let k = FKey(fvar.clone());
        if let Some(decision) = st.decision.get(&k) {
            if *decision == Decision::Unknown {
                st.decision.insert(k, arm.clone());
            } else if *decision != arm {
                st.decision.insert(k, Decision::Dont);
            }
        }
        Ok(())
    });
    st.new_arms
        .get_mut(&arm)
        .expect("newArms[arm]")
        .push(decl.clone());
}

/// `floatLetIn.go`: `decls` is the basic block's declarations so far, in order (Lean keeps them
/// reversed in a list). A candidate's continuation is the rest of the walk.
fn go(m: &mut CompilerM<'_>, mut decls: Vec<CodeDecl>, code: &Code) -> Res<Code> {
    let mut c = code.clone();
    loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                decls.push(CodeDecl::r#let(decl.clone()));
                k.clone()
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                let value = go(m, Vec::new(), decl.value())?;
                let decl2 = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    decl.clone(),
                    decl.r#type().clone(),
                    decl.params().clone(),
                    value,
                )?;
                decls.push(if matches!(c.view(), CodeView::Jp { .. }) {
                    CodeDecl::jp(decl2)
                } else {
                    CodeDecl::fun(decl2)
                });
                k.clone()
            }
            CodeView::Cases { cases } => return go_cases(m, &decls, &c, cases),
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => {
                return Ok(attach(&decls, c.clone()));
            }
            _ => unreachable!("floatLetIn.go: impure code"),
        };
        c = next;
    }
}

/// `floatLetIn.go`'s `cases` case, with `goCases`.
fn go_cases(m: &mut CompilerM<'_>, decls: &[CodeDecl], code: &Code, cs: &Cases) -> Res<Code> {
    let decision = initial_decisions(m, decls, cs)?;
    let mut st = FloatState {
        decision,
        new_arms: initial_new_arms(cs),
    };
    for decl in decls.iter().rev() {
        let current = st.decision[&FKey(code_decl_fvar_id(decl))].clone();
        if current == Decision::Unknown {
            // Unused in its continuation: removed.
            crate::compiler::lcnf::compiler_m_ports::entries::erase_code_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                decl,
            )?;
        } else if current == Decision::Dont {
            dont_float(&mut st, decl);
        } else {
            float(&mut st, decl);
        }
    }
    let rev = |v: &Vec<CodeDecl>| -> Vec<CodeDecl> { v.iter().rev().cloned().collect() };
    let remainders = rev(&st.new_arms[&Decision::Dont]);
    let new_alts = map_mono_m(cs.alts(), |alt| {
        let decision = Decision::of_alt(alt);
        let new_code = rev(&st.new_arms[&decision]);
        crate::core::rt::trace::trace(
            &mut CompilerTrace(m),
            &Name::str(
                Name::str(Name::anonymous(), LString::new("Compiler")),
                LString::new("floatLetIn"),
            ),
            || {
                let repr = ::lean_types::lean::compiler::lcnf::float_let_in::lean_compiler_lcnf_float_let_in_inst_repr_decision_repr::<crate::data::derive_rt::Rt>(
                    decision.to_lean(),
                    &Nat::from_u64(0),
                );
                crate::m!(
                    "Size of code that was pushed into arm: ",
                    crate::core::rt::message::of_format(repr),
                    " ",
                    new_code.len()
                )
            },
        )?;
        let fused = go(m, Vec::new(), &attach(&new_code, alt_code(alt).clone()))?;
        Ok(alt_update_code(alt, fused))
    })?;
    let new_cases = code_update_cases(code, cs.result_type().clone(), cs.discr().clone(), new_alts);
    Ok(attach(&remainders, new_cases))
}

/// `Lean.Compiler.LCNF.Decl.floatLetIn`: `{ decl with value := ← decl.value.mapCodeM go }`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.floatLetIn", boxed)]
pub fn decl_float_let_in(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(go(m, Vec::new(), code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `FloatLetIn.lean`'s remaining definitions at Lean's ABI (spec 002 FR3) that need no
/// `BaseFloatM`/`FloatM` handle: the pass, its driver and `Decision.ofAlt`.
pub mod entries {
    use super::*;
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::pass_manager::Pass;

    mod paps {
        lean_obj::import! {
            /// `FloatLetIn.floatLetIn` as a closure over its exported entry.
            pub pap fn float_let_in() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___boxed" / 6;
            /// `floatLetIn`'s `fun h => .mkPerDeclaration …` (exported below).
            pub pap fn float_lam(phase: lean_obj::Obj, decl_fn: lean_obj::Obj, occurrence: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_floatLetIn___lam__0___boxed" / 4;
        }
    }

    /// `Decision.ofAlt alt`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.Decision.ofAlt", boxed)]
    pub fn decision_of_alt(alt: &Alt) -> LeanDecision {
        match alt.view() {
            AltView::Alt { ctor_name, .. } => LeanDecision::arm(ctor_name.clone()),
            AltView::Default { .. } => LeanDecision::default(),
            _ => unreachable!("Decision.ofAlt: an impure alternative"),
        }
    }

    /// `initialNewArms cs`: an empty list for `.dont` and for each alternative's decision
    /// (`Std.HashMap` through Decision's derived `BEq`/`Hashable` instances; `Array.foldr` inserts
    /// the last alternative first).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.initialNewArms", boxed)]
    pub fn initial_new_arms(
        cs: &lean_types::lean::compiler::lcnf::basic::Cases,
    ) -> lean_types::lean_std::data::hash_map::basic::HashMap<
        LeanDecision,
        lean_types::List<CodeDecl>,
    > {
        use lean_types::lean::compiler::lcnf::basic::CasesApi;
        type Arms = lean_types::lean_std::data::hash_map::basic::HashMap<
            LeanDecision,
            lean_types::List<CodeDecl>,
        >;
        let (beq, hash) = (
            crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_B_EQ_DECISION.get(),
            crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_HASHABLE_DECISION.get(),
        );
        let cap = Nat::from_u64(cs.alts().len() as u64 + 1);
        let mut map = ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_empty_with_capacity(
                ::lean_obj::retype_ref(beq),
                ::lean_obj::retype_ref(hash),
                &cap,
            ),
        );
        // `map.insert d []`
        let insert = |map: Arms, d: LeanDecision| -> Arms {
            ::lean_obj::retype(
                slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
                    ::lean_obj::retype(beq.clone()),
                    ::lean_obj::retype(hash.clone()),
                    ::lean_obj::retype(map),
                    d.into_obj(),
                    lean_types::List::<CodeDecl>::nil().into_obj(),
                ),
            )
        };
        map = insert(map, LeanDecision::dont());
        let alts: Vec<&Alt> = cs.alts().iter().collect();
        for alt in alts.into_iter().rev() {
            map = insert(map, decision_of_alt(alt));
        }
        map
    }

    /// `Decl.floatLetIn decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.floatLetIn", boxed)]
    pub fn decl_float_let_in_entry(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
        decl_float_let_in(m, decl)
    }

    /// `floatLetIn phase occurrence`: `phase.withPurityCheck .pure fun h =>
    /// .mkPerDeclaration `floatLetIn phase (h ▸ Decl.floatLetIn) occurrence`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.floatLetIn", boxed, repr(x0 = u8))]
    pub fn float_let_in_pass(
        phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
        occurrence: Nat,
    ) -> Pass {
        let k = paps::float_lam(
            lean_obj::Obj::boxed(phase as usize),
            crate::compiler::closed!(lean_obj::Obj, paps::float_let_in().into_obj()),
            occurrence.into_obj(),
        );
        ::lean_obj::retype(
            crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
                ::lean_obj::retype_ref(
                    crate::lean_globals::lean::compiler::lcnf::pass_manager::INST_INHABITED_PASS
                        .get(),
                ),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase as u8),
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                k.into_obj(),
            ),
        )
    }

    /// `floatLetIn._lam_0 phase declFn occurrence _`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.floatLetIn._lam_0", erased = [3], boxed)]
    pub fn float_lam_0(
        phase: u8,
        decl_fn: lean_obj::Obj,
        occurrence: lean_obj::Obj,
    ) -> lean_obj::Obj {
        let name = crate::compiler::closed!(
            Name,
            Name::str(Name::anonymous(), lean_obj::LString::new("floatLetIn"))
        );
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            name,
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
            decl_fn,
            Nat::from_obj(occurrence),
        )
        .into_obj()
    }
}

/// `FloatLetIn.lean`'s `BaseFloatM`/`FloatM` functions at Lean's ABI (their handles; the walk
/// itself is this module's Rust `go`, the reader's declarations handed over in collection
/// order). `initialDecisions`' helpers in anonymous `StateRefT` stacks stay forwarders.
pub mod monad_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    use lean_types::List;
    use lean_types::lean::compiler::lcnf::float_let_in::{
        BaseFloatContext, BaseFloatContextApi, FloatState as LeanFloatState, FloatStateApi,
    };
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::monad::{BaseFloatM, FloatM};
    use slean_rt::containers::hash_map::HashMapExt;

    type DecisionMap = HashMap<FVarId, LeanDecision>;
    type ArmsMap = HashMap<LeanDecision, List<CodeDecl>>;

    /// The reader's declarations in collection order (Lean's list holds them reversed).
    fn decls_in_order(ctx: &BaseFloatContext) -> Vec<CodeDecl> {
        let mut v: Vec<CodeDecl> = ctx.decls().iter().cloned().collect();
        v.reverse();
        v
    }

    fn beq(a: &LeanDecision, b: &LeanDecision) -> bool {
        ::lean_types::lean::compiler::lcnf::float_let_in::lean_compiler_lcnf_float_let_in_inst_beq_decision_beq::<crate::data::derive_rt::Rt>(a, b)
    }

    fn arms_get(arms: &ArmsMap, d: &LeanDecision) -> List<CodeDecl> {
        let nil = lean_types::init::prelude::Inhabited::<List<CodeDecl>>::from_obj(
            List::<CodeDecl>::nil().into_obj(),
        );
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_get_bang(
                ::lean_obj::retype(
                    crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_B_EQ_DECISION
                        .get()
                        .clone(),
                ),
                ::lean_obj::retype(
                    crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_HASHABLE_DECISION
                        .get()
                        .clone(),
                ),
                ::lean_obj::retype_ref(&nil),
                ::lean_obj::retype_ref(arms),
                ::lean_obj::retype(d.clone()),
            ),
        )
    }

    fn arms_insert(arms: ArmsMap, d: LeanDecision, v: List<CodeDecl>) -> ArmsMap {
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
                ::lean_obj::retype(
                    crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_B_EQ_DECISION
                        .get()
                        .clone(),
                ),
                ::lean_obj::retype(
                    crate::lean_globals::lean::compiler::lcnf::float_let_in::INST_HASHABLE_DECISION
                        .get()
                        .clone(),
                ),
                ::lean_obj::retype(arms),
                ::lean_obj::retype(d),
                ::lean_obj::retype(v),
            ),
        )
    }

    /// `decision[fvar]!`: past the map, `Decision`'s default (Lean's panic).
    fn decision_get_bang(map: &DecisionMap, f: &FVarId) -> LeanDecision {
        map.get(f).cloned().unwrap_or_else(|| {
            crate::compiler::panic_at(
                crate::lean_globals::lean::compiler::lcnf::float_let_in::DEFAULT
                    .get()
                    .clone(),
                "Lean.Compiler.LCNF.FloatLetIn.float",
                "Lean.Compiler.LCNF.FloatLetIn",
                0,
                0,
                "key is not in the map",
            )
        })
    }

    /// `withNewCandidate decl x`: `x` with `decl` in front of the reader's declarations.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.withNewCandidate", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_new_candidate(b: &mut BaseFloatM<'_>, decl: CodeDecl, x: Obj) -> Res<Obj> {
        let ctx = BaseFloatContext::mk(List::cons(decl, b.ctx().decls().clone()));
        b.with_ctx(&ctx, |b| {
            Closure::cast_ref(&x)
                .call(b, vec![])
                .map_err(Exception::from_obj)
        })
    }

    /// `withNewScope x`: `x` with no declarations.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.withNewScope", erased = [0], boxed, red_arg(x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_new_scope(b: &mut BaseFloatM<'_>, x: Obj) -> Res<Obj> {
        let ctx = BaseFloatContext::mk(List::nil());
        b.with_ctx(&ctx, |b| {
            Closure::cast_ref(&x)
                .call(b, vec![])
                .map_err(Exception::from_obj)
        })
    }

    /// `ignore? decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.ignore?", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn ignore_q(b: &mut BaseFloatM<'_>, decl: LetDecl) -> Res<bool> {
        ignore(b.inner_mut(), &decl)
    }

    /// `initialDecisions cs`: Lean's map, its keys inserted in the reader's list order (later
    /// updates replace values in place).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.initialDecisions", boxed)]
    pub fn initial_decisions_entry(b: &mut BaseFloatM<'_>, cs: Cases) -> Res<DecisionMap> {
        let lean_list: Vec<CodeDecl> = b.ctx().decls().iter().cloned().collect();
        let in_order = decls_in_order(b.ctx());
        let decided = initial_decisions(b.inner_mut(), &in_order, &cs)?;
        let type_name = cs.type_name();
        let is = |a: &str, n: &str| {
            type_name.key_eq(&Name::str(
                Name::str(Name::anonymous(), LString::new(a)),
                LString::new(n),
            ))
        };
        // `Std.HashMap.ofList` (default capacity) on the `ST.Out`/`EST.Out` path.
        let mut map: DecisionMap = if is("EST", "Out") || is("ST", "Out") {
            HashMapExt::empty()
        } else {
            HashMapExt::with_capacity(lean_list.len())
        };
        for d in &lean_list {
            let f = code_decl_fvar_id(d);
            let v = decided.get(&FKey(f.clone())).expect("decided").to_lean();
            map = map.insert(f, v);
        }
        Ok(map)
    }

    /// `dontFloat decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.dontFloat", boxed)]
    pub fn dont_float_entry(s: &mut FloatM<'_>, decl: CodeDecl) -> Res<()> {
        let _ = code_decl_for_fvar(&decl, &mut |fvar| -> Result<(), Infallible> {
            dont_float_go_fvar_at(s, fvar);
            Ok(())
        });
        s.state().update(|st| {
            let arms = ArmsMap::from_obj(st.new_arms().clone().into_obj());
            let dont = LeanDecision::dont();
            let l = List::cons(decl.clone(), arms_get(&arms, &dont));
            let arms = arms_insert(arms, dont, l);
            st.with_new_arms(arms)
        });
        Ok(())
    }

    fn dont_float_go_fvar_at(s: &mut FloatM<'_>, fvar: &FVarId) {
        s.state().update(|st| {
            if st.decision().contains(fvar) {
                let d = st
                    .decision()
                    .clone()
                    .insert(fvar.clone(), LeanDecision::dont());
                st.with_decision(d)
            } else {
                st
            }
        });
    }

    /// `dontFloat.goFVar fvar`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.dontFloat.goFVar", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn dont_float_go_fvar(s: &mut FloatM<'_>, fvar: FVarId) -> Res<()> {
        dont_float_go_fvar_at(s, &fvar);
        Ok(())
    }

    /// `float decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FloatLetIn.float", boxed)]
    pub fn float_entry(s: &mut FloatM<'_>, decl: CodeDecl) -> Res<()> {
        let arm = s.with_state(|st| decision_get_bang(st.decision(), &code_decl_fvar_id(&decl)));
        let _ = code_decl_for_fvar(&decl, &mut |fvar| -> Result<(), Infallible> {
            float_go_fvar_at(s, fvar, &arm);
            Ok(())
        });
        s.state().update(|st| {
            let arms = ArmsMap::from_obj(st.new_arms().clone().into_obj());
            let l = List::cons(decl.clone(), arms_get(&arms, &arm));
            let arms = arms_insert(arms, arm.clone(), l);
            st.with_new_arms(arms)
        });
        Ok(())
    }

    fn float_go_fvar_at(s: &mut FloatM<'_>, fvar: &FVarId, arm: &LeanDecision) {
        s.state().update(|st| {
            let Some(decision) = st.decision().get(fvar).cloned() else {
                return st;
            };
            if beq(&decision, &LeanDecision::unknown()) {
                let d = st.decision().clone().insert(fvar.clone(), arm.clone());
                st.with_decision(d)
            } else if !beq(&decision, arm) {
                let d = st
                    .decision()
                    .clone()
                    .insert(fvar.clone(), LeanDecision::dont());
                st.with_decision(d)
            } else {
                st
            }
        });
    }

    /// `float.goFVar fvar arm`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.float.goFVar", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn float_go_fvar(s: &mut FloatM<'_>, fvar: FVarId, arm: LeanDecision) -> Res<()> {
        float_go_fvar_at(s, &fvar, &arm);
        Ok(())
    }

    /// `floatLetIn.goCases`: each collected declaration erased, kept or floated by its decision.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.floatLetIn.goCases",
        boxed
    )]
    pub fn float_let_in_go_cases(s: &mut FloatM<'_>) -> Res<()> {
        let decls: Vec<CodeDecl> = s.inner().ctx().decls().iter().cloned().collect();
        for decl in decls {
            let current =
                s.with_state(|st| decision_get_bang(st.decision(), &code_decl_fvar_id(&decl)));
            if beq(&current, &LeanDecision::unknown()) {
                crate::compiler::lcnf::compiler_m_ports::entries::erase_code_decl(
                    s.inner_mut().inner_mut(),
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    &decl,
                )?;
            } else if beq(&current, &LeanDecision::dont()) {
                dont_float_entry(s, decl)?;
            } else {
                float_entry(s, decl)?;
            }
        }
        Ok(())
    }

    /// `floatLetIn.go code`: this module's walk from the reader's declarations.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.floatLetIn.go",
        boxed
    )]
    pub fn float_let_in_go(b: &mut BaseFloatM<'_>, code: Code) -> Res<Code> {
        let decls = decls_in_order(b.ctx());
        go(b.inner_mut(), decls, &code)
    }

    #[allow(dead_code)]
    fn _state_type_check(st: &LeanFloatState) -> &DecisionMap {
        st.decision()
    }
}

/// `initialDecisions`' helpers at Lean's ABI (their `StateRefT` handles, spec 016), over the
/// Lean states as `FloatLetIn.lean` writes them.
pub mod decision_entries {
    use super::*;
    use lean_types::lean::environment::LeanEnvironment;
    use lean_types::monad::{FloatDecisionsM, InitialDecisionsM};
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::hash_set::HashSetExt;

    /// `initialDecisions.visitArg var borrowed`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.visitArg", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn visit_arg_entry(s: &mut InitialDecisionsM<'_>, var: Arg, borrowed: bool) -> Res<bool> {
        let ArgView::Fvar { fvar_id } = var.view() else {
            return Ok(false);
        };
        let res = s.with_state(|o| o.contains(fvar_id));
        if !borrowed {
            let v = fvar_id.clone();
            s.state().update(|o| o.insert(v));
        }
        Ok(res)
    }

    /// `initialDecisions.visitLetValue env value`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.visitLetValue", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn visit_let_value_entry(
        s: &mut InitialDecisionsM<'_>,
        _env: &LeanEnvironment,
        value: LetValue,
    ) -> Res<bool> {
        Ok(match value.view() {
            LetValueView::Proj { r#struct: x, .. } => {
                visit_arg_entry(s, Arg::fvar(x.clone()), true)?
            }
            LetValueView::Const {
                decl_name, args, ..
            } => {
                let sig = crate::compiler::lcnf::phase_ext::get_impure_signature(
                    s.inner_mut().inner_mut(),
                    decl_name.clone(),
                )?;
                match sig.get() {
                    None => {
                        let mut b = false;
                        for arg in args.iter() {
                            // `visitArg arg false <||> pure b`.
                            b = visit_arg_entry(s, arg.clone(), false)? || b;
                        }
                        b
                    }
                    Some(sig) => {
                        let params = sig.params();
                        let mut res = false;
                        for (i, arg) in args.iter().enumerate() {
                            let borrowed = params.get(i).is_some_and(|p| p.borrow());
                            if visit_arg_entry(s, arg.clone(), borrowed)? {
                                res = true;
                            }
                        }
                        res
                    }
                }
            }
            LetValueView::Fvar { fvar_id: x, args } => {
                let mut b = visit_arg_entry(s, Arg::fvar(x.clone()), false)?;
                for arg in args.iter() {
                    b = visit_arg_entry(s, arg.clone(), false)? || b;
                }
                b
            }
            LetValueView::Erased | LetValueView::Lit { .. } => false,
            _ => unreachable!("visitLetValue: an impure value in pure code"),
        })
    }

    /// `initialDecisions.visitDecl env value`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.visitDecl", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn visit_decl_entry(
        s: &mut InitialDecisionsM<'_>,
        env: &LeanEnvironment,
        value: CodeDecl,
    ) -> Res<bool> {
        match value.view() {
            CodeDeclView::Let { decl } => visit_let_value_entry(s, env, decl.value().clone()),
            _ => Ok(false),
        }
    }

    /// `initialDecisions.goFVar plannedDecision var`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.goFVar", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn go_fvar_entry(
        s: &mut FloatDecisionsM<'_>,
        planned: LeanDecision,
        var: FVarId,
    ) -> Res<()> {
        go_fvar_at(s, &planned, &var);
        Ok(())
    }

    fn go_fvar_at(s: &mut FloatDecisionsM<'_>, planned: &LeanDecision, var: &FVarId) {
        s.state().update(|map| {
            let Some(decision) = map.get(var).cloned() else {
                return map;
            };
            if matches!(
                decision.view(),
                lean_types::lean::compiler::lcnf::float_let_in::DecisionView::Unknown
            ) {
                map.insert(var.clone(), planned.clone())
            } else if !::lean_types::lean::compiler::lcnf::float_let_in::lean_compiler_lcnf_float_let_in_inst_beq_decision_beq::<crate::data::derive_rt::Rt>(
                &decision, planned,
            ) {
                map.insert(var.clone(), LeanDecision::dont())
            } else {
                map
            }
        });
    }

    /// `initialDecisions.goAlt alt`: `forFVarM (goFVar (.ofAlt alt)) alt`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.goAlt",
        boxed
    )]
    pub fn go_alt_entry(s: &mut FloatDecisionsM<'_>, alt: Alt) -> Res<()> {
        let planned = entries::decision_of_alt(&alt);
        let _ = alt_for_fvar(&alt, &mut |v| -> Result<(), Infallible> {
            go_fvar_at(s, &planned, v);
            Ok(())
        });
        Ok(())
    }

    /// `initialDecisions.goCases cs`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.FloatLetIn.0.Lean.Compiler.LCNF.FloatLetIn.initialDecisions.goCases",
        boxed
    )]
    pub fn go_cases_entry(s: &mut FloatDecisionsM<'_>, cs: &Cases) -> Res<()> {
        for alt in cs.alts().iter() {
            go_alt_entry(s, alt.clone())?;
        }
        Ok(())
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "float_let_in/derived.rs"]
pub mod derived;
