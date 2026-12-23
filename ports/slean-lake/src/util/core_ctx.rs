//! The `CoreM` context and state of Lake's own elaborations that run outside a Lean frontend's
//! command loop: `lake translate-config`'s pretty printing and `lake lint`'s builtin linters
//! (`CoreM.toIO` on `{fileName, fileMap}` and `{env}`), as Lean's compiled closed constants build
//! them (spec 031 FR25): `Core.Context`'s field defaults (empty options, `maxRecDepth` 1000, no
//! namespace or open declarations, the frontend's first macro scope, no inherited trace options),
//! and `Core.State`'s.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::{List, ListApi};

/// An empty `PersistentHashMap` (its root, an empty entries node).
fn phash_map_empty() -> Obj {
    let entries = slean_lean::data::data::persistent_hash_map::mk_empty_entries_array();
    Obj::new_ctor(0, [entries.into_obj()], 0).finish()
}

/// An empty `PersistentArray`.
fn parray_empty() -> Obj {
    slean_lean::data::data::persistent_array::empty().into_obj()
}

/// `{ traces := traces, tid := 0 }`: a `TraceState` (Lean's layout: the `traces` object, then the
/// `tid` scalar).
pub fn empty_trace_state(traces: Obj) -> Obj {
    use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};
    TraceState::mk(0, Value::from_obj(traces)).into_obj()
}

/// `{env}`: the `Core.State` of an environment, every other field its default.
pub fn core_state(env: Obj) -> Obj {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    use lean_types::lean::core_m::{
        Cache, CacheApi as _, DeclNameGenerator, DeclNameGeneratorApi as _, State, StateApi as _,
    };
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    let next_macro_scope = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .clone()
        .add(&Nat::from_u64(1));
    let ngen = NameGenerator::mk(
        Name::str(Name::anonymous(), LString::new("_uniq")),
        Nat::from_u64(1),
    );
    let aux_ngen = DeclNameGenerator::mk(Name::anonymous(), Nat::from_u64(1), List::nil());
    let trace_state = empty_trace_state(parray_empty());
    // `{ instLevelType := {}, instLevelValue := {} }`
    let cache = Cache::mk(
        Value::from_obj(phash_map_empty()),
        Value::from_obj(phash_map_empty()),
    );
    let messages = slean_lean::lean_globals::lean::message::EMPTY.get().clone();
    // `{ enabled := true, assignment := {}, lazyAssignment := {}, trees := {} }`
    let info_state = InfoState::mk(
        true,
        Value::from_obj(phash_map_empty()),
        Value::from_obj(phash_map_empty()),
        Value::from_obj(parray_empty()),
    );

    {
        use lean_types::lean::core_m::{RecordedDeps, RecordedDepsApi as _};
        let nat0 = || Nat::from_u64(0);
        let recorded_deps = RecordedDeps::mk(
            LArray::new(),
            slean_lean::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            LArray::new(),
            nat0(),
            nat0(),
            nat0(),
        );
        State::mk(
            Value::from_obj(env),
            next_macro_scope,
            ngen,
            aux_ngen,
            Value::from_obj(trace_state),
            cache,
            recorded_deps,
            messages,
            info_state,
            LArray::new(),
        )
        .into_obj()
    }
}

/// `{fileName, fileMap}`: the `Core.Context` of an input, every other field its default.
pub fn core_context(file_name: Obj, file_map: Obj) -> Obj {
    let options = slean_lean::lean_globals::lean::data::options::EMPTY.get();
    let max_heartbeats = slean_lean::env::core_m::get_max_heartbeats(options);
    let flags = slean_lean::env::core_m::option_flags_of_options(options);
    context(file_name, file_map, max_heartbeats, flags)
}

/// [`core_context`] with what it has of the options: their objects are made when `Lean.CoreM` is initialized.
pub fn context(file_name: Obj, file_map: Obj, max_heartbeats: Nat, flags: u16) -> Obj {
    let options = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    // `maxRecDepth := 1000`: `Core.Context.Cold`'s field default, not the `maxRecDepth` option's
    // (512, `defaultMaxRecDepth`), which only a frontend reads into its context.
    let max_rec_depth = Nat::from_u64(1000).into_obj();
    // `inheritedTraceOptions := {}`: the field's default, not the trace classes registered as
    // inherited at startup (`Lean.inheritedTraceOptions`, which only a frontend reads into its
    // context).
    let inherited = {
        use slean_rt::containers::hash_set::HashSetExt as _;
        lean_types::lean_std::data::hash_set::basic::HashSet::<Name>::empty().into_obj()
    };
    let cold = Obj::new_ctor(
        0,
        [
            file_name,
            file_map,
            options.into_obj(),
            max_rec_depth,
            Name::anonymous().into_obj(),
            List::<Obj>::nil().into_obj(),
            Nat::from_u64(0).into_obj(),
            max_heartbeats.into_obj(),
            Name::anonymous().into_obj(),
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .clone()
                .into_obj(),
            Obj::boxed(0),
            inherited,
        ],
        0,
    )
    .finish();
    // `currRecDepth := 0`, `ref := .missing`, the option flags, no suppressed errors or recording.

    Obj::new_ctor(
        0,
        [
            cold,
            Nat::from_u64(0).into_obj(),
            quote_missing().into_obj(),
        ],
        4,
    )
    .u16(0, flags)
    .u8(2, 0)
    .u8(3, 0)
    .finish()
}

/// `Syntax.missing`.
fn quote_missing() -> Syntax {
    use lean_types::init::prelude::SyntaxApi;
    Syntax::missing()
}
