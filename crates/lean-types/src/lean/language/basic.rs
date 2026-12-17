//! Lean module `Lean.Language.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Language.DynamicSnapshot")]
pub struct DynamicSnapshot {
    val: lean_obj::Obj,
    to_snapshot_tree_m: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Language.ProcessingContext", trivial)]
pub struct ProcessingContext {
    to_input_context: crate::lean::parser::types::InputContext,
}

#[lean_obj::lean_struct("Lean.Language.Snapshot")]
pub struct Snapshot {
    desc: lean_obj::LString,
    diagnostics: Diagnostics,
    #[lean("infoTree?")]
    info_tree_q: crate::Option<crate::lean::elab::info_tree::types::InfoTree>,
    traces: crate::lean::util::trace::TraceState,
    is_fatal: bool,
}

#[lean_obj::lean_struct(
    "Lean.Language.Snapshot.Diagnostics",
    ctor = "_private.Lean.Language.Basic.0.Lean.Language.Snapshot.Diagnostics.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <Diagnostics as DiagnosticsApi>::mk(<crate::lean::message::MessageLog as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none()))]
pub struct Diagnostics {
    msg_log: crate::lean::message::MessageLog,
    #[lean("interactiveDiagsRef?")]
    interactive_diags_ref_q: crate::Option<lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Language.SnapshotBundle")]
pub struct SnapshotBundle<T0> {
    #[lean("old?")]
    old_q: crate::Option<SyntaxGuarded<SnapshotTask<T0>>>,
    new: crate::init::system::promise::Promise<T0>,
}

#[lean_obj::lean_struct("Lean.Language.SnapshotLeaf", trivial)]
pub struct SnapshotLeaf {
    to_snapshot: Snapshot,
}

#[lean_obj::lean_struct("Lean.Language.SnapshotTask")]
pub struct SnapshotTask<T0> {
    #[lean("stx?")]
    stx_q: crate::Option<crate::init::prelude::Syntax>,
    reporting_range: ReportingRange,
    #[lean("cancelTk?")]
    cancel_tk_q: crate::Option<crate::init::system::cancel_token::CancelToken>,
    task: crate::Task<T0>,
}

#[lean_obj::lean_enum("Lean.Language.SnapshotTask.ReportingRange")]
#[derive(LeanInhabited)]
#[lean(default = <ReportingRange as ReportingRangeApi>::inherit())]
pub enum ReportingRange {
    Inherit,
    Some { range: crate::lean::syntax::Range },
    Skip,
}

#[lean_obj::lean_struct("Lean.Language.SnapshotTree")]
#[derive(LeanInhabited)]
#[lean(default = <SnapshotTree as SnapshotTreeApi>::mk(<Snapshot as SnapshotApi>::mk(lean_obj::LString::new(""), <Diagnostics as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::elab::info_tree::types::InfoTree> as crate::OptionApi<_>>::none(), <crate::lean::util::trace::TraceState as crate::lean::util::trace::TraceStateApi>::mk(0u64, <crate::lean::data::persistent_array::PersistentArray<crate::lean::util::trace::TraceElem> as crate::lean::data::persistent_array::PersistentArrayApi<crate::lean::util::trace::TraceElem>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<crate::lean::util::trace::TraceElem> as crate::lean::data::persistent_array::PersistentArrayNodeApi<crate::lean::util::trace::TraceElem>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<crate::lean::util::trace::TraceElem>>>::new()), <lean_obj::LArray<crate::lean::util::trace::TraceElem>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false), <lean_obj::LArray<SnapshotTask<SnapshotTree>>>::new()))]
pub struct SnapshotTree {
    element: Snapshot,
    children: lean_obj::LArray<SnapshotTask<SnapshotTree>>,
}

#[lean_obj::lean_struct("Lean.Language.SnapshotTreeTransform", trivial)]
pub struct SnapshotTreeTransform {
    add_trailing: crate::init::prelude::SubstringRaw,
}

#[lean_obj::lean_struct("Lean.Language.SyntaxGuarded")]
pub struct SyntaxGuarded<T0> {
    stx: crate::init::prelude::Syntax,
    val: T0,
}

#[lean_obj::lean_struct("Lean.Language.ToSnapshotTree", trivial)]
pub struct ToSnapshotTree<T0> {
    to_snapshot_tree_m: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Language.TransformedSnap")]
pub struct TransformedSnap<T0> {
    raw: T0,
    transform: SnapshotTreeTransform,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DynamicSnapshot;
    pub struct ProcessingContext;
    pub struct Snapshot;
    pub struct Diagnostics;
    pub struct SnapshotBundle<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SnapshotLeaf;
    pub struct SnapshotTask<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ReportingRange;
    pub struct SnapshotTree;
    pub struct SnapshotTreeTransform;
    pub struct SyntaxGuarded<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ToSnapshotTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TransformedSnap<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
