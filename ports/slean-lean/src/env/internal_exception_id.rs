//! Lean/InternalExceptionId.lean: an internal exception id is its index (one field).

use lean_obj::{LString, Nat, Value};
use lean_types::lean::internal_exception_id::InternalExceptionId;
use slean_base::names::NameLit;

fn idx(id: &InternalExceptionId) -> &Nat {
    Nat::cast_ref(id.as_obj())
}

/// `InternalExceptionId.toString id`: `internal exception #<idx>`.
pub fn to_string(id: InternalExceptionId) -> LString {
    LString::new(&format!("internal exception #{}", idx(&id)))
}
/// The derived `BEq`: equal indices.
pub fn beq(a: &InternalExceptionId, b: &InternalExceptionId) -> bool {
    idx(a) == idx(b)
}

lean_obj::global! {
    /// `internalExceptionsRef : IO.Ref (Array Name)`.
    pub static INTERNAL_EXCEPTIONS_REF: lean_obj::Obj = "l_Lean_internalExceptionsRef";
}

/// The names Lean's own modules register, in the order `lean` initializes them.
const LEANS: [NameLit; 17] = [
    name!("interrupt"),
    name!("postpone"),
    name!("unsupportedSyntax"),
    name!("abortCommandElab"),
    name!("abortTermElab"),
    name!("abortTactic"),
    name!("autoBoundImplicit"),
    name!("isDefEqStuck"),
    // (v4.36.0: after `delabFailure`)
    name!("backtrackFormatter"),
    name!("analyzeFailure"),
    name!("delabFailure"),
    name!("congrHypothesisFailed"),
    name!("discrGeneralizationFailure"),
    name!("ConfigEval.unsupportedExpr"),
    name!("Lean.Meta.LibrarySearch.abortSpeculation"),
    name!("checkAssignment"),
    name!("outOfScope"),
];

/// spec 044 FR45: the index in [`LEANS`] of `name`, which a module of Lean's registers in a program that
/// initializes some of them late (`lake`, spec 031 FR85): an index is part of what a user sees
/// ("internal exception #7"), so it is the one `lean` gives, whatever the order here.
fn index_of_leans(name: &lean_types::init::prelude::Name) -> Option<usize> {
    let late = slean_leanobj::port::deferred_count() > 0 && !lean_obj::session::bound();
    if !late || !lean_types::externs::init::system::io::initializing() {
        return None;
    }
    LEANS
        .iter()
        .position(|lit| crate::data::names::of(*lit) == *name)
}

/// `registerInternalExceptionId name`: the next index, once per name (a repeated name is
/// an IO error).
#[lean_obj::lean_export("Lean.registerInternalExceptionId", io, boxed)]
pub fn register_internal_exception_id(
    name: lean_types::init::prelude::Name,
) -> Result<InternalExceptionId, lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::new(INTERNAL_EXCEPTIONS_REF.get().clone())
        .expect("internalExceptionsRef: an IO.Ref");
    let exs = lean_obj::LArray::<lean_types::init::prelude::Name>::from_obj(r.get());
    if let Some(i) = index_of_leans(&name) {
        if exs.len() < LEANS.len() {
            let all = LEANS.map(crate::data::names::of);
            r.set(lean_obj::LArray::from_vec(all.to_vec()).into_obj());
        }
        return Ok(InternalExceptionId::from_obj(Nat::small(i).into_obj()));
    }
    if exs
        .iter()
        .any(|n| lean_types::externs::init::prelude::name_beq(n, &name))
    {
        use lean_types::init::system::io_error::{Error, ErrorApi as _};
        let n = slean_init::core_data::init::data::to_string::name::name_to_string(name, true);
        return Err(Error::user_error(lean_obj::LString::new(&format!(
            "invalid internal exception id, '{}' has already been used",
            n.as_str()
        ))));
    }
    let next = Nat::small(exs.len());
    r.set(exs.push(name).into_obj());
    Ok(InternalExceptionId::from_obj(next.into_obj()))
}

/// `InternalExceptionId.getName id`: the registered name at the id's index.
#[lean_obj::lean_export("Lean.InternalExceptionId.getName", io, boxed)]
pub fn get_name(
    id: &InternalExceptionId,
) -> Result<lean_types::init::prelude::Name, lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::new(INTERNAL_EXCEPTIONS_REF.get().clone())
        .expect("internalExceptionsRef: an IO.Ref");
    let names = lean_obj::LArray::<lean_types::init::prelude::Name>::from_obj(r.get());
    let i = idx(id).to_u64().map_or(usize::MAX, |i| i as usize);
    match names.get(i) {
        Some(n) => Ok(n.clone()),
        None => Err(slean_init::system::init::system::io_error::user_error(
            LString::new("invalid internal exception id"),
        )),
    }
}

/// `builtin_initialize internalExceptionsRef : IO.Ref (Array Name) ← IO.mkRef #[]`
/// (InternalExceptionId.lean:22): its `initFn`, a fresh reference to an empty array (spec 002
/// FR24, the all-Rust start-up; elaborator core's module).
#[lean_obj::lean_export(
    "_private.Lean.InternalExceptionId.0.Lean.initFn._@.Lean.InternalExceptionId.3474817028._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_internal_exceptions_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(
        lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
    )
    .as_obj()
    .clone())
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "internal_exception_id/derived.rs"]
pub mod derived;
