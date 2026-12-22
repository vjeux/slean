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

mod find_by_hashes_tests {
    use super::{find_at_sorted_q_ref, find_by_hashes};
    use lean_obj::{LArray, LString, Nat, Obj, Value};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::ir::basic::{
        Decl, DeclApi, DeclInfo, DeclInfoApi, FnBody, FnBodyApi, IRType, IRTypeApi,
    };
    use lean_types::{Option as LOption, OptionApi};
    use slean_lean::compiler_ir::compiler::ir::basic::decl_name_ref;
    use slean_rt::containers::Key as _;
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

    /// A `Name.str` whose cached hash is `h`, not its own: distinct names of one hash.
    fn name_with_hash(s: &str, h: u64) -> Name {
        Name::from_obj(
            Obj::new_ctor(1, [anon().into_obj(), LString::new(s).into_obj()], 8)
                .u64(0, h)
                .finish(),
        )
    }

    /// The declarations sorted as Lean stores a module's IR entries (`declLt`: `Name.quickLt`),
    /// and the column of their names' hashes.
    fn sorted(names: &[Name]) -> (LArray<Decl>, Vec<u64>) {
        let mut ds: Vec<Decl> = names.iter().map(decl).collect();
        ds.sort_by(|a, b| quick_cmp(decl_name_ref(a), decl_name_ref(b)));
        let hashes = ds.iter().map(|d| decl_name_ref(d).key_hash()).collect();
        (LArray::from_vec(ds), hashes)
    }

    fn same(a: Option<&Decl>, b: Option<&Decl>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => a.as_obj().ptr_eq(b.as_obj()),
            (None, None) => true,
            _ => false,
        }
    }

    /// spec 023 FR76: the search by hashes finds what `findAtSorted?` finds: every declaration,
    /// none for an absent name, and in a run of names of one hash the one of that name.
    #[test]
    fn a_search_by_hashes_finds_what_find_at_sorted_finds() {
        let mut names: Vec<Name> = (0..300).map(|i| name(&format!("decl{i}"))).collect();
        let h = name("decl7").key_hash();
        names.extend((0..3).map(|i| name_with_hash(&format!("twin{i}"), h)));
        let (decls, hashes) = sorted(&names);
        for n in &names {
            let found = find_by_hashes(&hashes, &decls, n);
            assert!(found.is_some(), "{n:?}");
            assert!(same(found, find_at_sorted_q_ref(&decls, n)), "{n:?}");
        }
        for n in [name("absent"), name("decl300"), name_with_hash("twin3", h)] {
            assert!(find_by_hashes(&hashes, &decls, &n).is_none());
            assert!(find_at_sorted_q_ref(&decls, &n).is_none());
        }
    }
}
