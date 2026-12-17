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
}
