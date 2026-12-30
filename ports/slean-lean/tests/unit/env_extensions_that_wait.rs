//! spec 017 FR59, FR101: which extensions' entries an import leaves to whoever asks for them, and what they make of these.

use lean_obj::{LArray, Obj};
use lean_types::lean::environment::{PersistentEnvExtension, PersistentEnvExtensionApi as _};
use slean_lean::env::env_extension::looks_at_entries;
use slean_lean::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF;
use slean_pack::form::order::LEFT_TO_WHO_ASKS;

lean_obj::import! {
    fn initialize_init(builtin: u8) -> Obj = "initialize_Init";
    fn initialize_std(builtin: u8) -> Obj = "initialize_Std";
    fn initialize_lean(builtin: u8) -> Obj = "initialize_Lean";
}

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

/// The extensions of Lean's own, in this process, which goes on alone.
fn all_of_leans() -> LArray<Ext> {
    for package in [initialize_init, initialize_std, initialize_lean] {
        let done = lean_obj::closure::decode_est_out(package(1));
        assert!(done.is_ok(), "an initializer of Lean's");
    }
    let all =
        lean_obj::monad::LeanRef::<LArray<Ext>>::new(PERSISTENT_ENV_EXTENSIONS_REF.get().clone());
    let all = all.expect("a reference").get();
    assert!(all.len() > 150, "{} extensions", all.len());
    all
}

/// spec 017 FR59: a library's file has the entries of some extensions apart from what an import goes through, by their names. An import goes by the functions that Lean registers. So each of these names is an
/// extension's whose function doesn't look at the entries: one that's looked at would have every import unpack what lies apart, and one that Lean has under another name now would lie among what each
/// import reads.
#[test]
fn what_lies_apart_in_a_library_s_file_waits_at_an_import() {
    if !crate::goes_on_alone(
        "env_extensions_that_wait::what_lies_apart_in_a_library_s_file_waits_at_an_import",
    ) {
        return;
    }
    let all = all_of_leans();
    let (looked_at, wait): (Vec<&Ext>, Vec<&Ext>) =
        all.iter().partition(|ext| looks_at_entries(ext));
    assert!(looked_at.len() > 50 && wait.len() > 50);
    for name in LEFT_TO_WHO_ASKS {
        let is = |ext: &&Ext| lean_types::names::is(ext.name(), *name);
        assert!(wait.iter().any(is), "{name:?}: no extension's that waits");
    }
}

/// spec 017 FR101: writing a module's files asks each extension for the entries that the module adds. The table of all imported copies of functions (`specCacheExt`) is made for a program's function
/// there, and never for the one that Lean registers: that looks at what's new alone. (Its closure has the function in an `Option`, which was taken for something of a program's: each module's build made
/// the table again, a tenth of a second over Mathlib. Dec 30, 2026.)
#[test]
fn whoever_writes_a_module_makes_no_table_of_all_copies() {
    if !crate::goes_on_alone(
        "env_extensions_that_wait::whoever_writes_a_module_makes_no_table_of_all_copies",
    ) {
        return;
    }
    let all = all_of_leans();
    let name = slean_base::name!(
        "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt"
    );
    let its = all
        .iter()
        .find(|ext| lean_types::names::is(ext.name(), name));
    let its = its.expect("the extension");
    for f in [its.export_entries_fn(), its.add_entry_fn()] {
        assert!(lean_obj::states::is_own_through(f));
    }
    // (anything else is taken for a program's)
    let no_function = Obj::new_ctor(1, [Obj::boxed(3)], 0).finish();
    assert!(!lean_obj::states::is_own_through(&no_function));
}
