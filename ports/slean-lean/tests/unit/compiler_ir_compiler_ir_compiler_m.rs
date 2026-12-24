//! Unit tests of `slean_lean::compiler_ir::compiler::ir::compiler_m`, moved from `src/compiler_ir/compiler/ir/compiler_m.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::compiler::ir::basic::{Decl, DeclInfoApi, DeclView};
use lean_types::lean::compiler::ir::compiler_m::{LogEntry, LogEntryView};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanEntries, OLeanEntriesApi, OLeanLevel,
    PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_lean::compiler_ir::compiler::ir::basic::decl_name_ref;
use slean_lean::compiler_ir::compiler::ir::compiler_m::*;
use slean_lean::compiler_ir::compiler::ir::format::{format_decl_ref, pretty};
use slean_lean::core::rt::core_m::CoreOps;
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::name::quick_cmp;

mod find_at_sorted_tests {
    use super::find_at_sorted_q_ref;
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::ir::basic::{
        Decl, DeclApi, DeclInfo, DeclInfoApi, FnBody, FnBodyApi, IRType, IRTypeApi,
    };
    use lean_types::{Option as LOption, OptionApi};
    use slean_lean::compiler_ir::compiler::ir::basic::decl_name_ref;
    use slean_rt::containers::name::quick_cmp;

    /// `Name.anonymous` (`lean_box(0)`), without Init's compiled `Name.anonymous`, which a unit test
    /// binary doesn't link.
    fn anon() -> Name {
        Name::from_obj(Obj::boxed(0))
    }

    fn decl(n: &Name) -> Decl {
        let info = DeclInfo::mk(LOption::none(), Nat::from_u64(0), Nat::from_u64(0));
        Decl::fdecl(
            n.clone(),
            LArray::new(),
            IRType::object(),
            FnBody::unreachable(),
            info,
        )
    }

    fn name(s: &str) -> Name {
        lean_types::computed::name_str(anon(), LString::new(s))
    }

    /// spec 023 FR76: where a module has two declarations of one name, the search finds the one that Lean's steps come
    /// to first (`Array.binSearchAux`, its first step at `(0 + (n - 1)) / 2`; worked out by hand), which is the first of
    /// the two in one module and the second in another.
    #[test]
    fn of_two_declarations_the_one_that_leans_steps_come_to_is_found() {
        // The number of declarations, where the first of the two is, and where the one found is.
        let cases = [
            (2, 0, 0),
            (4, 1, 1),
            (4, 2, 2),
            (5, 3, 3),
            (6, 3, 4),
            (7, 2, 3),
            (8, 0, 1),
        ];
        for (n, first, found) in cases {
            let mut names: Vec<Name> = (1..n).map(|i| name(&format!("d{i}"))).collect();
            names.sort_by(quick_cmp);
            let twice = names[first].clone();
            names.insert(first, twice.clone());
            let decls: LArray<Decl> = LArray::from_vec(names.iter().map(decl).collect());
            let its = find_at_sorted_q_ref(&decls, &twice).unwrap().as_obj();
            let at = (0..n).find(|&i| decls.get(i).unwrap().as_obj().ptr_eq(its));
            assert_eq!(at, Some(found), "{n} declarations, two from {first} on");
        }
    }
}
