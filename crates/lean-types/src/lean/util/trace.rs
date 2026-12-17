//! Lean module `Lean.Util.Trace`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ExceptToTraceResult", trivial)]
pub struct ExceptToTraceResult<T0, T1> {
    to_trace_result: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.MonadAlwaysExcept", trivial)]
pub struct MonadAlwaysExcept<T1> {
    except: crate::init::prelude::MonadExceptOf<T1>,
}

#[lean_obj::lean_struct("Lean.MonadTrace")]
pub struct MonadTrace<T0> {
    modify_trace_state: lean_obj::Obj,
    get_trace_state: T0,
    get_inherited_trace_options: T0,
}

#[lean_obj::lean_struct("Lean.TraceElem")]
#[derive(LeanInhabited)]
#[lean(default = <TraceElem as TraceElemApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::message::MessageData as crate::derive::Inhabited>::default_value()))]
pub struct TraceElem {
    r#ref: crate::init::prelude::Syntax,
    msg: crate::lean::message::MessageData,
}

#[lean_obj::lean_struct("Lean.TraceState")]
#[derive(LeanInhabited)]
#[lean(default = <TraceState as TraceStateApi>::mk(0u64, <crate::lean::data::persistent_array::PersistentArray<TraceElem> as crate::lean::data::persistent_array::PersistentArrayApi<TraceElem>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<TraceElem> as crate::lean::data::persistent_array::PersistentArrayNodeApi<TraceElem>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<TraceElem>>>::new()), <lean_obj::LArray<TraceElem>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))))]
pub struct TraceState {
    tid: u64,
    traces: crate::lean::data::persistent_array::PersistentArray<TraceElem>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExceptToTraceResult<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct MonadAlwaysExcept<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct MonadTrace<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TraceElem;
    pub struct TraceState;
}
