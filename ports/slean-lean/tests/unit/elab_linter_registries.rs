//! Unit tests of `slean_lean::elab::linter_registries`, moved from `src/elab/linter_registries.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::environment::LeanEnvironment;
use slean_lean::elab::linter_registries::*;
use slean_lean::env::environment::{closure_rank, initializing_module, visible_order};
use std::sync::Mutex;

mod tests {
    use slean_lean::env::environment::visible_order;

    /// spec 011 FR32: an environment runs the linters its imports registered, builtin ones first,
    /// then each module's in the environment's order; another closure's are left out.
    #[test]
    fn each_environment_sees_its_own_imports_linters_in_fresh_order() {
        // Modules 10, 20, 30 registered in that order; the environment imports 30 then 10.
        let tags = [None, Some(10), None, Some(20), Some(30), Some(10)];
        let rank = |t: Option<u64>| match t {
            None => Some(0),
            Some(30) => Some(1),
            Some(10) => Some(2),
            _ => None,
        };
        assert_eq!(visible_order(&tags, 6, rank), Some(vec![0, 2, 4, 1, 5]));
        // An entry past the tags is builtin.
        assert_eq!(visible_order(&tags, 7, rank), Some(vec![0, 2, 6, 4, 1, 5]));
    }

    /// spec 011 FR32: a process that imported one closure keeps the registry as it is.
    #[test]
    fn one_closure_keeps_the_registry_as_registered() {
        let tags = [None, None, Some(10), Some(20)];
        let rank = |t: Option<u64>| match t {
            None => Some(0),
            Some(10) => Some(1),
            Some(20) => Some(2),
            _ => None,
        };
        assert_eq!(visible_order(&tags, 4, rank), None);
    }

    /// spec 011 FR32: builtin persistent extensions registered out of `initialize_Lean` order
    /// (for example under `lake`'s deferred frontend, spec 031 FR85, where `Lean.Namespace` runs
    /// before `Lean.DeclarationRange`) are ordered by their defining module's canonical DFS rank,
    /// before any non-builtin imported extensions.
    #[test]
    fn builtin_persistent_extensions_follow_canonical_init_order() {
        use slean_lean::env::environment::{builtin_init_rank, visible_persistent_order};

        let decl_range = builtin_init_rank("Lean.DeclarationRange")
            .expect("Lean.DeclarationRange in initialize_Lean DFS");
        let namespace =
            builtin_init_rank("Lean.Namespace").expect("Lean.Namespace in initialize_Lean DFS");
        assert!(
            decl_range < namespace,
            "Lean.DeclarationRange ({decl_range}) must precede Lean.Namespace ({namespace})"
        );

        // Builtins registered out of order under deferral: Namespace (0), Lake builtin (1),
        // DeclarationRange (2), plus imported module 10 (3).
        let tags = [None, None, None, Some(10)];
        let builtins = [
            Some("Lean.Namespace"),
            Some("Lake.DSL.AttributesCore"),
            Some("Lean.DeclarationRange"),
            None,
        ];
        assert_eq!(
            visible_persistent_order(&tags, &builtins, 4, builtin_init_rank, |h| (h == 10)
                .then_some(0)),
            Some(vec![2, 0, 1, 3])
        );
        // Already in canonical order -> fast-path `None`.
        let ordered_builtins = [
            Some("Lean.DeclarationRange"),
            Some("Lean.Namespace"),
            Some("Lake.DSL.AttributesCore"),
            None,
        ];
        assert_eq!(
            visible_persistent_order(&tags, &ordered_builtins, 4, builtin_init_rank, |h| (h
                == 10)
                .then_some(0)),
            None
        );
    }
}

/// spec 011 FR32: the registries know a module by its name's number, the same for equal names and another for a
/// name of the same `Name.hash`: a registration of the one module's initializers is not the other's.
#[test]
fn names_of_one_hash_have_numbers_of_their_own() {
    use lean_obj::{LString, Obj, Value as _};
    use lean_types::init::prelude::{Name, NameApi as _};
    use slean_lean::env::environment::name_number;
    let name = |s: &str| Name::str(Name::anonymous(), LString::new(s));
    let a = name("Pkg.A");
    let hash = a.as_obj().ctor().map(|c| c.u64(0)).expect("a constructor");
    // (`Name.str` of `anonymous` and "Pkg.B", with the hash of "Pkg.A" cached in it)
    let fields = [
        Name::anonymous().into_obj(),
        LString::new("Pkg.B").into_obj(),
    ];
    let other = Name::from_obj(Obj::new_ctor(1, fields, 8).u64(0, hash).finish());
    assert_eq!(other.as_obj().ctor().map(|c| c.u64(0)), Some(hash));
    assert_eq!(name_number(&a), name_number(&name("Pkg.A")));
    assert_ne!(name_number(&a), name_number(&other));
    assert_eq!(name_number(&other), name_number(&other.clone()));
}
