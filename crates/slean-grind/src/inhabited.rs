//! The `deriving Inhabited` defaults of `Types.lean`'s structures and inductives, built once
//! (spec 002 FR16) and exported as the modules' `instInhabited…` globals.
//!
//! A derived instance on a structure is `{}` with each field's default and `default` for the
//! rest; on an inductive it is the first constructor applied to `default`s
//! (Lean/Elab/Deriving/Inhabited.lean).

use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::InhabitedApi;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::types::{
    CaseTrace, CaseTraceApi, CleanState, CleanStateApi, Counters, CountersApi,
    DelayedTheoremInstance, DelayedTheoremInstanceApi, EMatchDiagInfo, EMatchDiagInfoApi,
    EMatchDiagNode, EMatchDiagNodeApi, EMatchDiagSource, EMatchDiagSourceApi, EMatchState,
    EMatchStateApi, InjectiveInfo, InjectiveInfoApi, InjectiveState, InjectiveStateApi, NewRawFact,
    NewRawFactApi, SolverTerms, SolverTermsApi, SplitInfo, SplitInfoApi, SplitSource,
    SplitSourceApi, SplitState, SplitStateApi, TheoremGuard, TheoremGuardApi, UnitLikeState,
    UnitLikeStateApi,
};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

fn expr_default() -> Expr {
    lean_calls::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

fn origin_default() -> lean_types::lean::meta::tactic::grind::theorems::Origin {
    crate::emt_misc::inst_inhabited_origin_default()
}

/// `{}` of a `PersistentHashMap` (or a `PersistentHashSet`, its one-field wrapper): the entries
/// root of 32 nulls, whatever the key type.
fn phashmap() -> Obj {
    use lean_containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        Nat,
    >::empty()
    .into_obj()
}

/// `{}` of a `PersistentArray`.
fn parray() -> Obj {
    use lean_containers::PersistentArrayExt;
    lean_types::lean::data::persistent_array::PersistentArray::<Obj>::empty().into_obj()
}

/// `{}` of a `Std.HashMap`/`Std.HashSet` (`emptyWithCapacity 8`), whatever the key type.
fn std_hash_map<T: Value>() -> T {
    use lean_containers::HashSetExt;
    T::from_obj(lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty().into_obj())
}

macro_rules! defaults {
    ($( $(#[$doc:meta])* $name:ident: $ty:ty = $init:expr; )*) => {
        $(
            $(#[$doc])*
            pub fn $name() -> $ty {
                static V: LeanLazy<$ty> = LeanLazy::new(|| $init);
                V.get().clone()
            }
        )*
    };
}

defaults! {
    /// `instInhabitedSplitSource.default`: `.ematch default`.
    split_source: SplitSource = SplitSource::ematch(origin_default());
    /// `instInhabitedEMatchDiagSource.default`: `.ematch default default`.
    ematch_diag_source: EMatchDiagSource = EMatchDiagSource::ematch(origin_default(), expr_default());
    /// `instInhabitedSplitInfo.default`: `.default default default`.
    split_info: SplitInfo = SplitInfo::default(expr_default(), split_source());
    /// `instInhabitedSolverTerms.default`: `.nil`.
    solver_terms: SolverTerms = SolverTerms::nil();
    /// `instInhabitedCounters.default`: four empty maps.
    counters: Counters = Counters::mk(phashmap(), phashmap(), phashmap(), phashmap());
    /// `instInhabitedEMatchDiagNode.default`.
    ematch_diag_node: EMatchDiagNode = EMatchDiagNode::mk(origin_default(), expr_default());
    /// `instInhabitedEMatchDiagInfo.default`.
    ematch_diag_info: EMatchDiagInfo = EMatchDiagInfo::mk(
        lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT.get().default().clone(),
        List::nil(),
        ematch_diag_node(),
    );
    /// `instInhabitedNewRawFact.default`.
    new_raw_fact: NewRawFact = NewRawFact::mk(
        expr_default(),
        expr_default(),
        Nat::small(0),
        split_source(),
        ematch_diag_source(),
    );
    /// `instInhabitedCaseTrace.default`.
    case_trace: CaseTrace = CaseTrace::mk(expr_default(), Nat::small(0), Nat::small(0), split_source());
    /// `instInhabitedTheoremGuard.default`.
    theorem_guard: TheoremGuard = TheoremGuard::mk(expr_default(), false);
    /// `instInhabitedDelayedTheoremInstance.default`.
    delayed_theorem_instance: DelayedTheoremInstance = DelayedTheoremInstance::mk(
        crate::emt_misc::inst_inhabited_ematch_theorem_default(),
        expr_default(),
        expr_default(),
        Nat::small(0),
        List::nil(),
        List::nil(),
    );
    /// `instInhabitedInjectiveInfo.default`.
    injective_info: InjectiveInfo = InjectiveInfo::mk(
        List::nil(),
        expr_default(),
        expr_default(),
        expr_default(),
        LOption::none(),
    );
    /// `EMatch.instInhabitedState.default`.
    ematch_state: EMatchState = EMatchState::mk(
        LArray::<Obj>::from_vec(Vec::new()).into_obj(),
        Nat::small(0),
        parray(),
        parray(),
        Nat::small(0),
        Nat::small(0),
        Nat::small(0),
        phashmap(),
        Nat::small(0),
        phashmap(),
        phashmap(),
    );
    /// `Split.instInhabitedState.default`.
    split_state: SplitState = SplitState::mk(
        Nat::small(0),
        List::nil(),
        std_hash_map(),
        phashmap(),
        List::nil(),
        List::nil(),
        std_hash_map(),
        phashmap(),
    );
    /// `Clean.instInhabitedState.default`.
    clean_state: CleanState = CleanState::mk(phashmap(), phashmap());
    /// `UnitLike.instInhabitedState.default`.
    unit_like_state: UnitLikeState = UnitLikeState::mk(phashmap());
    /// `Injective.instInhabitedState.default`.
    injective_state: InjectiveState =
        InjectiveState::mk(LArray::<Obj>::from_vec(Vec::new()).into_obj(), phashmap());
}

/// `instInhabitedParentSet.default`: `{ parents := [] }` (a one-field structure: the list).
pub fn parent_set() -> lean_types::lean::meta::tactic::grind::types::ParentSet {
    lean_types::lean::meta::tactic::grind::types::ParentSet::from_obj(
        List::<Expr>::nil().into_obj(),
    )
}

// ---------------------------------------------------------------------------------------------
// Order/Types.lean
// ---------------------------------------------------------------------------------------------

use lean_types::lean::meta::tactic::grind::order::types as ot;

fn weight_default() -> ot::Weight {
    use ot::WeightApi;
    ot::Weight::mk(lean_obj::Int::from_i64(0), false)
}

fn order_cnstr_nat_default() -> ot::Cnstr<Nat> {
    use ot::CnstrApi;
    ot::Cnstr::<Nat>::mk(
        ot::CnstrKind::Le,
        Nat::small(0),
        Nat::small(0),
        lean_obj::Int::from_i64(0),
        expr_default(),
        LOption::none(),
    )
}

defaults! {
    /// `Order.instInhabitedWeight.default`: `{ k := 0, strict := false }`.
    order_weight: ot::Weight = weight_default();
    /// `Order.instInhabitedProofInfo.default`.
    order_proof_info: ot::ProofInfo = {
        use ot::ProofInfoApi;
        ot::ProofInfo::mk(Nat::small(0), weight_default(), expr_default())
    };
    /// `Order.instInhabitedTermMapEntry.default`.
    order_term_map_entry: ot::TermMapEntry = {
        use ot::TermMapEntryApi;
        ot::TermMapEntry::mk(expr_default(), expr_default(), expr_default())
    };
    /// `Order.instInhabitedToPropagate.default`: `.eqTrue` over `default`s.
    order_to_propagate: ot::ToPropagate = {
        use ot::ToPropagateApi;
        ot::ToPropagate::eq_true(
            order_cnstr_nat_default(),
            expr_default(),
            Nat::small(0),
            Nat::small(0),
            weight_default(),
            weight_default(),
        )
    };
    /// `Order.instInhabitedState.default`.
    order_state: ot::State = {
        use ot::StateApi;
        ot::State::mk(LArray::from_vec(Vec::new()), phashmap(), phashmap(), phashmap(), phashmap())
    };
}

// ---------------------------------------------------------------------------------------------
// AC/Types.lean (its instances are hand-written)
// ---------------------------------------------------------------------------------------------

use lean_types::lean::meta::tactic::grind::ac::types as act;

defaults! {
    /// `AC.instInhabitedEqCnstrProof.default`: `.core default default default default`.
    ac_eq_cnstr_proof: act::EqCnstrProof = {
        use act::EqCnstrProofApi;
        let ac_expr = || lean_calls::init::grind::ac::INST_INHABITED_EXPR.get().default().clone();
        act::EqCnstrProof::core(expr_default(), expr_default(), ac_expr(), ac_expr())
    };
    /// `AC.instInhabitedEqCnstr.default`: `{ lhs := default, rhs := default, h := default, id := 0 }`.
    ac_eq_cnstr: act::EqCnstr = {
        use act::EqCnstrApi;
        let seq = || lean_calls::init::grind::ac::INST_INHABITED_SEQ.get().default().clone();
        act::EqCnstr::mk(seq(), seq(), ac_eq_cnstr_proof(), Nat::small(0))
    };
}

defaults! {
    /// `AC.instInhabitedState.default`: `{}` (`steps := 0`).
    ac_state: act::State = {
        use act::StateApi;
        act::State::mk(LArray::from_vec(Vec::new()), phashmap(), phashmap(), Nat::small(0))
    };
}

// ---------------------------------------------------------------------------------------------
// Extension.lean
// ---------------------------------------------------------------------------------------------

use lean_types::lean::meta::tactic::grind::extension as ext;

defaults! {
    /// `instInhabitedCnstrRHS.default`.
    cnstr_rhs: ext::CnstrRHS = {
        use ext::CnstrRHSApi;
        ext::CnstrRHS::mk(LArray::from_vec(Vec::new()), Nat::small(0), expr_default())
    };
    /// `instInhabitedEMatchTheoremConstraint.default`: `.notDefEq default default`.
    ematch_theorem_constraint: ext::EMatchTheoremConstraint = {
        use ext::EMatchTheoremConstraintApi;
        ext::EMatchTheoremConstraint::not_def_eq(Nat::small(0), cnstr_rhs())
    };
    /// `instInhabitedInjectiveTheorem.default`.
    injective_theorem: ext::InjectiveTheorem = {
        use ext::InjectiveTheoremApi;
        ext::InjectiveTheorem::mk(LArray::from_vec(Vec::new()), expr_default(), List::nil(), origin_default())
    };
    /// `instInhabitedEntry.default`: `.ext default`.
    entry: ext::Entry = {
        use ext::EntryApi;
        ext::Entry::ext(lean_types::init::prelude::Name::anonymous())
    };
}

/// `instInhabitedCasesTypes.default`: `{ casesMap := {} }` (a one-field structure: the map).
pub fn cases_types() -> ext::CasesTypes {
    ext::CasesTypes::from_obj(phashmap())
}

/// `instInhabitedSymbolPriorities.default`: `{ map := {} }` (a one-field structure: the map).
pub fn symbol_priorities() -> ext::SymbolPriorities {
    ext::SymbolPriorities::from_obj(phashmap())
}

// ---------------------------------------------------------------------------------------------
// EMatch.lean and EMatchDiagnostics.lean
// ---------------------------------------------------------------------------------------------

use lean_types::lean::meta::tactic::grind::e_match as em;
use lean_types::lean::meta::tactic::grind::e_match_diagnostics as emd;

defaults! {
    /// `EMatch.instInhabitedChoice.default`.
    ematch_choice: em::Choice = {
        use em::ChoiceApi;
        em::Choice::mk(List::nil(), Nat::small(0), LArray::from_vec(Vec::new()), phashmap())
    };
    /// `EMatch.instInhabitedCnstr.default`: `.match default default default`.
    ematch_cnstr: em::Cnstr = {
        use em::CnstrApi;
        em::Cnstr::r#match(LOption::none(), expr_default(), expr_default())
    };
    /// `EMatch.instInhabitedContext.default`: `{ useMT := true, thm := default, initApp := default }`.
    ematch_context: em::Context = {
        use em::ContextApi;
        em::Context::mk(true, crate::emt_misc::inst_inhabited_ematch_theorem_default(), expr_default())
    };
    /// `EMatch.instInhabitedSearchState.default`: `{}`.
    ematch_search_state: em::SearchState = {
        use em::SearchStateApi;
        em::SearchState::mk(List::nil(), std_hash_map())
    };
    /// `instInhabitedInstGraph.default` (private): `{ info := {} }`.
    inst_graph: emd::InstGraph = {
        use emd::InstGraphApi;
        emd::InstGraph::mk(std_hash_map())
    };
    /// `instInhabitedNodeInfo.default` (private).
    node_info: emd::NodeInfo = {
        use emd::NodeInfoApi;
        emd::NodeInfo::mk(
            std_hash_map(),
            lean_calls::lean::local_context::INST_INHABITED_LOCAL_CONTEXT.get().default().clone(),
        )
    };
}

// ---------------------------------------------------------------------------------------------
// AC/Seq.lean, Cutsat's Search.lean and Proof.lean
// ---------------------------------------------------------------------------------------------

defaults! {
    /// `instInhabitedStartsWithResult.default` (private, `AC/Seq.lean`): `.false`.
    ac_starts_with_result: lean_types::lean::meta::tactic::grind::ac::seq::StartsWithResult = {
        use lean_types::lean::meta::tactic::grind::ac::seq::{StartsWithResult, StartsWithResultApi};
        StartsWithResult::r#false()
    };
    /// `Cutsat.instInhabitedFindIntValResult.default`: `.found default`.
    cutsat_find_int_val_result: lean_types::lean::meta::tactic::grind::arith::cutsat::search::FindIntValResult = {
        use lean_types::lean::meta::tactic::grind::arith::cutsat::search::{FindIntValResult, FindIntValResultApi};
        FindIntValResult::found(lean_obj::Int::from_i64(0))
    };
    /// `Cutsat.instInhabitedEpochDecls.default` (private, `Cutsat/Proof.lean`): three empty maps.
    cutsat_epoch_decls: lean_types::lean::meta::tactic::grind::arith::cutsat::proof::EpochDecls = {
        use lean_types::lean::meta::tactic::grind::arith::cutsat::proof::{EpochDecls, EpochDeclsApi};
        EpochDecls::mk(std_hash_map(), std_hash_map(), std_hash_map())
    };
}

// ---------------------------------------------------------------------------------------------
// Types.lean: ENode, ENodeMap
// ---------------------------------------------------------------------------------------------

defaults! {
    /// `instInhabitedENode.default`.
    enode: lean_types::lean::meta::tactic::grind::types::ENode = {
        use lean_types::lean::meta::tactic::grind::types::{ENode, ENodeApi};
        ENode::mk(
            expr_default(),
            expr_default(),
            expr_default(),
            expr_default(),
            LOption::none(),
            LOption::none(),
            false,
            Nat::small(1),
            false,
            false,
            false,
            false,
            Nat::small(0),
            Nat::small(0),
            Nat::small(0),
            solver_terms(),
            true,
            ematch_diag_source(),
        )
    };
}

/// `instInhabitedENodeMap`: `{}`, an empty `PHashMap ExprPtr ENode`.
pub fn enode_map() -> Obj {
    phashmap()
}
