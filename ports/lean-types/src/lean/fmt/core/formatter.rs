//! Lean module `Lean.Fmt.Core.Formatter`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.DefaultCost")]
#[derive(LeanBEq, LeanHashable)]
pub struct DefaultCost {
    failure_fallback_penalty: lean_obj::Nat,
    overflow_cost: lean_obj::Nat,
    overflow_fallback_penalty: lean_obj::Nat,
    height_cost: lean_obj::Nat,
    height_fallback_penalty: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Fmt.FormattingError")]
#[derive(LeanInhabited)]
#[lean(default = FormattingError::Tainted)]
pub enum FormattingError {
    Tainted,
    Failure,
}

#[lean_obj::lean_struct("Lean.Fmt.Output")]
#[derive(LeanInhabited)]
#[lean(default =<Output as OutputApi>:: mk (lean_obj::LString::new ("") ,<crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Nat, crate::lean_std::data::hash_set::basic::HashSet<crate::init::data::string::subslice::Subslice>> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::Nat, crate::lean_std::data::hash_set::basic::HashSet<crate::init::data::string::subslice::Subslice>>>:: mk (< crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::Nat, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Nat, lean_obj::Obj>>:: leaf ()))))]
pub struct Output {
    rendering: lean_obj::LString,
    tags: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::lean_std::data::hash_set::basic::HashSet<
            crate::init::data::string::subslice::Subslice,
        >,
    >,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.InternalOutput")]
#[derive(LeanInhabited)]
#[lean(default =<InternalOutput as InternalOutputApi>:: mk (lean_obj::LString::new ("") ,<crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Nat, crate::lean_std::data::hash_set::basic::HashSet<crate::Prod<crate::init::prelude::PosRaw, crate::init::prelude::PosRaw>>> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::Nat, crate::lean_std::data::hash_set::basic::HashSet<crate::Prod<crate::init::prelude::PosRaw, crate::init::prelude::PosRaw>>>>:: mk (< crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::Nat, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Nat, lean_obj::Obj>>:: leaf ()))))]
pub struct InternalOutput {
    rendering: lean_obj::LString,
    tags: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::lean_std::data::hash_set::basic::HashSet<
            crate::Prod<crate::init::prelude::PosRaw, crate::init::prelude::PosRaw>,
        >,
    >,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.Measure")]
pub struct Measure<T0> {
    last_line_length: lean_obj::Nat,
    cost: T0,
    has_pending_non_cumulative_indentation: bool,
    output: lean_obj::Obj,
}

#[lean_obj::lean_enum("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.MeasureSet")]
pub enum MeasureSet<T0> {
    Tainted { tm: TaintedMeasure<T0> },
    Set { ms: lean_obj::Obj },
}

#[lean_obj::lean_struct("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.PreprocessingCacheKey")]
pub struct PreprocessingCacheKey<T0> {
    doc_ptr: crate::lean::fmt::core::basic::PtrKey<crate::lean::fmt::core::basic::Doc<T0>>,
    is_flattened: bool,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.SetCacheKey")]
pub struct SetCacheKey<T0> {
    doc_ptr: crate::lean::fmt::core::basic::PtrKey<crate::lean::fmt::core::basic::Doc<T0>>,
    column_pos: lean_obj::Nat,
    indentation: lean_obj::Nat,
    non_cumulative_indentation: lean_obj::Nat,
    fullness: u8,
}

#[lean_obj::lean_enum("_private.Lean.Fmt.Core.Formatter.0.Lean.Fmt.TaintedMeasure")]
pub enum TaintedMeasure<T0> {
    MergeTainted {
        tm1: TaintedMeasure<T0>,
        tm2: TaintedMeasure<T0>,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    TaintedAppend {
        tm1: TaintedMeasure<T0>,
        d2: crate::lean::fmt::core::basic::Doc<T0>,
        indentation: lean_obj::Nat,
        non_cumulative_indentation: lean_obj::Nat,
        fullness: u8,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    AppendTainted {
        m1: Measure<T0>,
        tm2: TaintedMeasure<T0>,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    SetTaintedHasPendingNonCumulativeIndentation {
        tm: TaintedMeasure<T0>,
        pending_non_cumulative_indentation: lean_obj::Nat,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    AddTag {
        tm: TaintedMeasure<T0>,
        tag: lean_obj::Nat,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    AddCost {
        tm: TaintedMeasure<T0>,
        c: T0,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
    ResolveTainted {
        d: crate::lean::fmt::core::basic::Doc<T0>,
        column_pos: lean_obj::Nat,
        indentation: lean_obj::Nat,
        non_cumulative_indentation: lean_obj::Nat,
        fullness: u8,
        #[lean("maxNewlineCount?")]
        max_newline_count_q: crate::Option<lean_obj::Nat>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DefaultCost;
    pub struct Output;
    pub struct InternalOutput;
    pub struct Measure<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MeasureSet<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PreprocessingCacheKey<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SetCacheKey<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TaintedMeasure<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
