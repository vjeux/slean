//! The `{}` contexts and states of `MetaM` and `TermElabM` (Lean v4.36.0's `Meta.Context`,
//! `Meta.State`, `Term.Context` and `Term.State` with every field at its declared default,
//! src/Lean/Meta/Basic.lean and src/Lean/Elab/Term/TermElabM.lean, Copyright Microsoft
//! Corporation and Lean FRO, Apache 2.0): what `x.run' {} {}` and `x |>.run {} {}` start from,
//! as the compiled code builds them (its closed constants, scalars from the `sset` lines). One
//! shared copy for every port that runs a `MetaM`/`TermElabM` computation from scratch.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// An empty `PersistentHashMap` (the same object whatever its key and value types).
fn empty_phm<T: Value>() -> T {
    use lean_containers::phash_map::PersistentHashMapExt as _;
    let m: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Nat, Obj> =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    T::from_obj(m.into_obj())
}

/// The empty `Std.TreeMap`/`TreeSet`/`NameMap` (`DTreeMap.Internal.Impl.leaf`, a boxed scalar).
fn leaf() -> Obj {
    Obj::boxed(1)
}

/// `Meta.Context`'s `{}` (the default `Config`, its key computed as the compiled constant's).
pub fn meta_context() -> lean_types::lean::meta::basic::Context {
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
    use lean_types::lean::meta::basic::{
        Config, ConfigApi as _, ConfigWithKey, ConfigWithKeyApi as _, Context, ContextApi as _,
        ProjReductionKind,
    };
    // `Meta.Config.canUnfoldPredicateConfig` arrived in v4.34; `stringLitToCtor := true` in v4.37.
    let config = slean_version::if_else_ge_4_37!({
        Config::mk(
            false,
            false,
            false,
            false,
            false,
            true,
            true,
            false,
            true,
            TransparencyMode::from_repr(1),
            EtaStructMode::from_repr(0),
            true,
            true,
            true,
            ProjReductionKind::from_repr(2),
            true,
            true,
            true,
            true,
            false,
            true,
        )
    } else {
        slean_version::if_else_ge_4_34!({
            Config::mk(
                false,
                false,
                false,
                false,
                false,
                true,
                true,
                false,
                true,
                TransparencyMode::from_repr(1),
                EtaStructMode::from_repr(0),
                true,
                true,
                true,
                ProjReductionKind::from_repr(2),
                true,
                true,
                true,
                true,
                false,
            )
        } else {
            Config::mk(
                false,
                false,
                false,
                false,
                false,
                true,
                true,
                false,
                true,
                TransparencyMode::from_repr(1),
                EtaStructMode::from_repr(0),
                true,
                true,
                true,
                ProjReductionKind::from_repr(2),
                true,
                true,
                true,
                true,
            )
        })
    });
    let key = crate::meta::basic_state::exports::config_to_key(&config);
    Context::mk(
        ConfigWithKey::mk(config, key),
        false,
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(leaf()),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        LArray::new(),
        LOption::none(),
        Nat::small(0),
        LOption::none(),
        false,
        false,
        true,
    )
}

/// `Meta.State`'s `{}`.
pub fn meta_state() -> lean_types::lean::meta::basic::State {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::lean::meta::basic::{Diagnostics, DiagnosticsApi as _, State, StateApi as _};
    let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(
        crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .clone()
            .into_obj(),
    );
    State::mk(
        mctx,
        // v4.37's `{} : Cache` is the compiled `default`: its `inferType` is a `BudgetedCache`,
        // its `synthInstance` a `SynthInstanceCache` (`raw` and `shared` maps), and it adds the
        // `unfold` cache (two empty generations, `newSize := 0`), all empty. An empty map in place
        // of the `SynthInstanceCache` structure crashed compiled `findCachedResult?`.
        slean_version::if_else_ge_4_37!({
            lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT // lean-calls: spec 036 FR4 (v4.37 empty cache)
                .get()
                .clone()
        } else {{
            use lean_types::lean::meta::basic::{Cache, CacheApi as _};
            Cache::mk(
                empty_phm(),
                empty_phm(),
                empty_phm(),
                empty_phm(),
                empty_phm(),
                empty_phm(),
            )
        }}),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(leaf()),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
        Diagnostics::mk(
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
        ),
    )
}

/// `Term.Context`'s `{}` (`errToSorry := true`; `{ errToSorry := false }` is
/// `term_context().with_err_to_sorry(false)`).
pub fn term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean::elab::term::term_elab_m::{Context, ContextApi as _};
    // `autoBoundImplicitForbidden`'s default `fun _ => false`.
    let never = lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, |_, _| Obj::boxed(0));
    // The fields up to `holesAsSyntheticOpaque`, then (up to v4.36) `checkDeprecated := true`,
    // which v4.37 moved to `Core.Context`, then `fixedTermElabs := #[]`.
    macro_rules! context {
        ($($up_to_4_36:expr),*) => {
            Context::mk(
                LOption::none(),
                lean_types::List::nil(),
                true,
                true,
                LOption::none(),
                never.into_obj(),
                leaf(),
                leaf(),
                true,
                true,
                false,
                false,
                false,
                false,
                LOption::none(),
                true,
                false,
                $($up_to_4_36,)*
                LArray::new(),
            )
        };
    }
    slean_version::if_else_ge_4_37!({ context!() } else { context!(true) })
}

/// `Term.State`'s `{}`.
pub fn term_state() -> lean_types::lean::elab::term::term_elab_m::TermState {
    use lean_types::lean::elab::term::term_elab_m::{TermState, TermStateApi as _};
    // v4.37 adds `stuckTCMVars := {}` (an `MVarIdMap`) last.
    macro_rules! state {
        ($($v4_37:expr),*) => {
            TermState::mk(
                lean_types::List::nil(),
                leaf(),
                lean_types::List::nil(),
                lean_types::List::nil(),
                lean_types::List::nil(),
                leaf(),
                lean_types::List::nil(),
                $($v4_37),*
            )
        };
    }
    slean_version::if_else_ge_4_37!({ state!(leaf()) } else { state!() })
}
