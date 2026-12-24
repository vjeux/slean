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
        use slean_lean::env::environment::Registrant::{Builtin, Module};
        use slean_lean::env::environment::{builtin_init_rank, visible_persistent_order};

        let decl_range = builtin_init_rank("Lean.DeclarationRange")
            .expect("Lean.DeclarationRange in initialize_Lean DFS");
        let namespace =
            builtin_init_rank("Lean.Namespace").expect("Lean.Namespace in initialize_Lean DFS");
        assert!(
            decl_range < namespace,
            "Lean.DeclarationRange ({decl_range}) must precede Lean.Namespace ({namespace})"
        );
        let order = |exts: &[_]| {
            visible_persistent_order(exts, builtin_init_rank, |m| (m == 10).then_some(0))
        };

        // Builtins registered out of order under deferral: Namespace (0), Lake builtin (1),
        // DeclarationRange (2), plus imported module 10 (3).
        let late = [
            (0, Builtin(Some("Lean.Namespace"))),
            (1, Builtin(Some("Lake.DSL.AttributesCore"))),
            (2, Builtin(Some("Lean.DeclarationRange"))),
            (3, Module(10)),
        ];
        assert_eq!(order(&late), Some(vec![2, 0, 1, 3]));
        // Already in canonical order -> fast-path `None`.
        let in_order = [
            (0, Builtin(Some("Lean.DeclarationRange"))),
            (1, Builtin(Some("Lean.Namespace"))),
            (2, Builtin(Some("Lake.DSL.AttributesCore"))),
            (3, Module(10)),
        ];
        assert_eq!(order(&in_order), None);
    }

    /// spec 011 FR30, FR32: the imported modules' persistent extensions come in the modules' order, however the
    /// process's imports registered them, and another import's are left out. One that an initializer moved in the
    /// list stays where it put it, as in a process that made this import alone: only the registrations' order says
    /// whether another import came first.
    #[test]
    fn a_moved_extension_stays_where_it_was_put() {
        use slean_lean::env::environment::Registrant::{Builtin, Module};
        use slean_lean::env::environment::visible_persistent_order;
        // The import's modules: 10, then 20.
        let order = |exts: &[_]| {
            let rank = |m| [10, 20].iter().position(|n| *n == m);
            visible_persistent_order(exts, |_| None, rank)
        };
        let lean = (0, Builtin(None));
        assert_eq!(order(&[lean, (1, Module(10)), (2, Module(20))]), None);
        // The initializers of 20 put its extension first.
        assert_eq!(order(&[(2, Module(20)), lean, (1, Module(10))]), None);
        // An earlier import had 20 without 10.
        let earlier = [lean, (1, Module(20)), (2, Module(10))];
        assert_eq!(order(&earlier), Some(vec![0, 2, 1]));
        // Another one had 30, which put its extension first.
        let other = [(1, Module(30)), lean, (2, Module(10)), (3, Module(20))];
        assert_eq!(order(&other), Some(vec![1, 2, 3]));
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
