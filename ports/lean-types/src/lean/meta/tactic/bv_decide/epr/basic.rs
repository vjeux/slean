//! Lean module `Lean.Meta.Tactic.BVDecide.EPR.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.BvPredInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <BvPredInfo as BvPredInfoApi>::mk(<PredInfo as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct BvPredInfo {
    to_pred_info: PredInfo,
    bv_pred: crate::lean::expr::Expr,
    eq_thm: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.BvSortInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default =<BvSortInfo as BvSortInfoApi>:: mk (< BvUniverse as crate::derive::Inhabited>:: default_value () ,<lean_obj::LArray<Segment>>:: new () ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::Nat>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct BvSortInfo {
    to_bv_universe: BvUniverse,
    segments: lean_obj::LArray<Segment>,
    segment_idx:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.EprBvProblem")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default =<EprBvProblem as EprBvProblemApi>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<SortId, BvSortInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<SortId, BvSortInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<SortId, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<SortId, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<SortId, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, SortId> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, SortId>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, BvPredInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, BvPredInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, FunInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, FunInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>>:: new () ,<lean_obj::LArray<BvQuantifiedFact>>:: new () ,<crate::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements> as crate::lean_std::data::hash_map::basic::HashMapApi<SortId, IntroducedElements>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<SortId, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<SortId, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<SortId, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct EprBvProblem {
    sort_info: crate::lean_std::data::hash_map::basic::HashMap<SortId, BvSortInfo>,
    sort_map: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, SortId>,
    pred_info: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, BvPredInfo>,
    fun_info: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, FunInfo>,
    ground_facts: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>,
    quantified_facts: lean_obj::LArray<BvQuantifiedFact>,
    introduced: crate::lean_std::data::hash_map::basic::HashMap<SortId, IntroducedElements>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.EprProblem")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default =<EprProblem as EprProblemApi>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<SortId, SortInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<SortId, SortInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<SortId, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<SortId, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<SortId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<SortId, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, SortId> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, SortId>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, PredInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, PredInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, FunInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, FunInfo>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16])))) ,<lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>>:: new () ,<lean_obj::LArray<QuantifiedFact>>:: new ()))]
pub struct EprProblem {
    sort_info: crate::lean_std::data::hash_map::basic::HashMap<SortId, SortInfo>,
    sort_map: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, SortId>,
    pred_info: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, PredInfo>,
    fun_info: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, FunInfo>,
    ground_facts: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>,
    quantified_facts: lean_obj::LArray<QuantifiedFact>,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.EPR.PredEncoding")]
#[derive(LeanHashable, LeanInhabited)]
#[lean(skip(Hashable), skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean::meta::tactic::bv_decide::epr::basic::PredEncoding::Prop)]
pub enum PredEncoding {
    Prop,
    Bool,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.PredInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <PredInfo as PredInfoApi>::mk(<lean_obj::LArray<SortId>>::new(), <PredEncoding as crate::derive::Inhabited>::default_value()))]
pub struct PredInfo {
    argument_sorts: lean_obj::LArray<SortId>,
    #[lean(scalar = u8)]
    encoding: PredEncoding,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.QuantifiedFact")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <QuantifiedFact as QuantifiedFactApi>::mk(<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<SortId>>::new()))]
pub struct QuantifiedFact {
    hyp: crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
    bound_sorts: lean_obj::LArray<SortId>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.SortId", trivial)]
#[derive(LeanHashable, LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(borrowed(Repr))]
#[lean(default = <SortId as SortIdApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct SortId {
    idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.SortInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SortInfo as SortInfoApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::expr::Expr>>::new()))]
pub struct SortInfo {
    r#type: crate::lean::expr::Expr,
    level: crate::lean::level::Level,
    elements: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.BvQuantifiedFact")]
#[derive(LeanInhabited)]
#[lean(default =<BvQuantifiedFact as BvQuantifiedFactApi>:: mk (< QuantifiedFact as crate::derive::Inhabited>:: default_value (), lean_obj::LArray::from_vec (vec ! [])))]
pub struct BvQuantifiedFact {
    to_quantified_fact: QuantifiedFact,
    introduction_templates: lean_obj::LArray<IntroductionTemplate>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.BvUniverse")]
#[derive(LeanInhabited)]
#[lean(default =<BvUniverse as BvUniverseApi>:: mk (< crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::level::Level as crate::derive::Inhabited>:: default_value () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()), lean_obj::Nat::from_u64 (0) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()), lean_obj::Nat::from_u64 (0) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ())))]
pub struct BvUniverse {
    r#type: crate::lean::expr::Expr,
    level: crate::lean::level::Level,
    default: crate::lean::expr::Expr,
    width: lean_obj::Nat,
    to_bv: crate::lean::expr::Expr,
    to_sort: crate::lean::expr::Expr,
    size: lean_obj::Nat,
    elem_list: crate::lean::expr::Expr,
    elem_list_lt: crate::lean::expr::Expr,
    in_image: crate::lean::expr::Expr,
    elem_list_length: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.EncodedTerm")]
#[derive(LeanInhabited)]
#[lean(default =<EncodedTerm as EncodedTermApi>:: mk (< SortId as crate::derive::Inhabited>:: default_value () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ())))]
pub struct EncodedTerm {
    sort: SortId,
    bv: crate::lean::expr::Expr,
    decode_proof: crate::lean::expr::Expr,
    image_proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.FunInfo")]
#[derive(LeanInhabited)]
#[lean(default =<FunInfo as FunInfoApi>:: mk (< lean_obj::LArray<SortId>>:: new () ,<SortId as crate::derive::Inhabited>:: default_value ()))]
pub struct FunInfo {
    argument_sorts: lean_obj::LArray<SortId>,
    result_sort: SortId,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.IntroducedElement")]
#[derive(LeanInhabited)]
#[lean(default =<IntroducedElement as IntroducedElementApi>:: mk (< crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ())))]
pub struct IntroducedElement {
    bv: crate::lean::expr::Expr,
    image_proof: crate::lean::expr::Expr,
    display: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.IntroducedElements")]
#[derive(LeanInhabited)]
#[lean(default =<IntroducedElements as IntroducedElementsApi>:: mk (lean_obj::LArray::from_vec (vec ! []) ,<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::Expr, lean_obj::Nat>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::Expr, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::Expr, lean_obj::Obj>>:: nil () ; 16]))))))]
pub struct IntroducedElements {
    elems: lean_obj::LArray<IntroducedElement>,
    index: crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.IntroductionTemplate")]
#[derive(LeanInhabited)]
#[lean(default =<IntroductionTemplate as IntroductionTemplateApi>:: mk (< SortId as crate::derive::Inhabited>:: default_value () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ())))]
pub struct IntroductionTemplate {
    sort: SortId,
    bv: crate::lean::expr::Expr,
    image_proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.Segment")]
pub struct Segment {
    to_segment_descr: SegmentDescr,
    lift_mem_proof: crate::lean::expr::Expr,
    lift_idx_proof: lean_obj::Obj,
    encode: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EPR.SegmentDescr")]
pub struct SegmentDescr {
    list: crate::lean::expr::Expr,
    length: lean_obj::Nat,
    length_proof: crate::lean::expr::Expr,
    heads: lean_obj::LArray<crate::lean::expr::Expr>,
    mk_mem: lean_obj::Obj,
    #[lean("mkIdx?")]
    mk_idx_q: lean_obj::Obj,
    encode_template: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BvPredInfo;
    pub struct BvSortInfo;
    pub struct EprBvProblem;
    pub struct EprProblem;
    pub struct PredInfo;
    pub struct QuantifiedFact;
    pub struct SortId;
    pub struct SortInfo;
    pub struct BvQuantifiedFact;
    pub struct BvUniverse;
    pub struct EncodedTerm;
    pub struct FunInfo;
    pub struct IntroducedElement;
    pub struct IntroducedElements;
    pub struct IntroductionTemplate;
    pub struct Segment;
    pub struct SegmentDescr;
}
