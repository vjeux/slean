//! Unit tests of `slean_lean::elab::import`, moved from `src/elab/import.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Inhabited, Name, NameView, PosRaw, Syntax, TSyntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog, MessageSeverity};
use lean_types::lean::parser::types::InputContext;
use lean_types::lean::setup::{Import, ModuleHeader, Plugin};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;
use slean_lean::data::data::name_map::basic::name_map_find_q_as as name_map_find_q;
use slean_lean::elab::import::*;
use slean_rt::string as rstr;

mod frozen_import_tests {
    use super::*;

    fn imports(module: &str) -> LArray<Import> {
        use lean_types::lean::setup::ImportApi as _;
        LArray::from_vec(vec![Import::mk(
            Name::str(Name::anonymous(), LString::new(module)),
            false,
            true,
            false,
        )])
    }

    /// `Options` (a `KVMap`) is its list of entries: no entry, or `pp := "x"`
    /// (`DataValue.ofString`, constructor 0).
    fn opts(set: bool) -> Options {
        if !set {
            return Options::from_obj(Obj::boxed(0));
        }
        let v = Obj::new_ctor(0, [LString::new("x").into_obj()], 0).finish();
        let entry = Prod::<Name, Obj>::new(Name::str(Name::anonymous(), LString::new("pp")), v);
        Options::from_obj(lean_types::List::from_vec(vec![entry.into_obj()]).into_obj())
    }

    /// spec 011 FR32: the imports of a module's environment are compared with its source's by all they say
    /// (`check_is_of`): the modules, their order, and how each is imported.
    #[test]
    fn imports_are_the_same_only_with_every_flag() {
        let import = |m: &str, all, exported, meta| {
            Import::mk(
                Name::str(Name::anonymous(), LString::new(m)),
                all,
                exported,
                meta,
            )
        };
        let of = |v: Vec<Import>| LArray::from_vec(v);
        let a = || import("A", false, true, false);
        let b = || import("B", false, true, false);
        assert!(same_imports(&of(vec![a(), b()]), &of(vec![a(), b()])));
        assert!(same_imports(&LArray::new(), &of(vec![])));
        // (one name made of other objects)
        let deep = Name::str(
            Name::str(Name::anonymous(), LString::new("A")),
            LString::new("B"),
        );
        let deep_again = Name::str(
            Name::str(Name::anonymous(), LString::new("A")),
            LString::new("B"),
        );
        let of_name = |n: Name| of(vec![Import::mk(n, false, true, false)]);
        assert!(same_imports(&of_name(deep), &of_name(deep_again)));
        for other in [
            vec![],
            vec![a()],
            vec![b(), a()],
            vec![a(), b(), b()],
            vec![a(), import("B", true, true, false)],
            vec![a(), import("B", false, false, false)],
            vec![a(), import("B", false, true, true)],
        ] {
            assert!(!same_imports(&of(vec![a(), b()]), &of(other)));
        }
    }

    /// spec 011 FR32: the key of an import is its arguments' values: equal arguments built apart
    /// give the same key (a process's later import of the same header meets its kept one), and another
    /// module, option, trust level, import level or search path another key.
    #[test]
    fn frozen_imports_are_keyed_by_the_arguments_values() {
        let key = |m: &str, set: bool, trust: u32, level: u8, sp: &[String]| {
            import_key(
                &imports(m),
                &opts(set),
                trust,
                &LArray::new(),
                true,
                level,
                &Obj::boxed(0),
                sp,
            )
        };
        let k = key("Mathlib", true, 0, 2, &[]);
        assert_eq!(k, key("Mathlib", true, 0, 2, &[]));
        assert_ne!(k, key("Lean", true, 0, 2, &[]));
        assert_ne!(k, key("Mathlib", false, 0, 2, &[]));
        assert_ne!(k, key("Mathlib", true, 1024, 2, &[]));
        assert_ne!(k, key("Mathlib", true, 0, 1, &[]));
        assert_ne!(k, key("Mathlib", true, 0, 2, &["/lib".to_string()]));
        // (the same letters, cut elsewhere)
        let path = |dirs: [&str; 2]| key("Mathlib", true, 0, 2, &dirs.map(String::from));
        assert_ne!(path(["/a", "/b/c"]), path(["/a/b", "/c"]));
        // Nothing frozen in this process: no import is taken from the cache.
        assert!(frozen_get(k, &Obj::boxed(0)).is_none());
    }
}
