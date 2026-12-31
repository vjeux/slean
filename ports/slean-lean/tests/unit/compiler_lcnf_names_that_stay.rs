//! spec 010 FR120: what's asked of the names in a module's code, which leaves none of them in the process.

use lean_obj::{LArray, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::names::printed;
use lean_types::{Prod, ProdApi as _};

unsafe extern "C-unwind" {
    safe fn lean_io_mark_end_initialization();
}

lean_obj::import! {
    fn initialize_init(builtin: u8) -> Obj = "initialize_Init";
    fn initialize_std(builtin: u8) -> Obj = "initialize_Std";
    fn initialize_lean(builtin: u8) -> Obj = "initialize_Lean";
    fn slean_late_modules(env: &LeanEnvironment, opts: &Options, uses: &LArray<Prod<Name, LArray<Name>>>) -> LArray<Name> = "slean_late_modules";
}

/// How many bytes the names take that are functions' to this process, for good.
fn names() -> usize {
    let all = slean_base::mem::footprints();
    let its = all
        .iter()
        .find(|(what, _)| *what == "slean-ir's function names");
    its.map_or(0, |(_, bytes)| *bytes)
}

/// spec 010 FR120: which modules a file's C initializes beside its imports is asked of all that its code names, once a module, and hardly any of these is ever a function that the process runs. None of them
/// stays for the question: a build of Mathlib in one process had 267 MiB of them in the end, Dec 30, 2026.
#[test]
fn who_asks_which_modules_begin_leaves_no_name() {
    if !crate::goes_on_alone(
        "compiler_lcnf_names_that_stay::who_asks_which_modules_begin_leaves_no_name",
    ) {
        return;
    }
    slean_frontend::install();
    for package in [initialize_init, initialize_std, initialize_lean] {
        let done = lean_obj::closure::decode_est_out(package(1));
        assert!(done.is_ok(), "an initializer of Lean's");
    }
    lean_io_mark_end_initialization();
    let env = slean_lean::env::environment::mk_empty_environment(0).expect("an environment");
    let opts = slean_lean::data::data::options::empty();
    // (a function, a constant, a closed term, and what the compiler makes for another one; each of them is one that nobody has)
    let ask = |n: usize| {
        let texts = ["f", "c", "f._closed_0", "g._at_.f.spec_0"];
        let named = texts.map(|text| printed(&format!("nobodys{n}.{text}")));
        let uses = LArray::from_vec(named.to_vec());
        let all = named.map(|f| Prod::new(f, uses.clone()));
        assert_eq!(
            slean_late_modules(&env, &opts, &LArray::from_vec(all.to_vec())).len(),
            0
        );
    };
    ask(0);
    let before = names();
    (1..200).for_each(ask);
    assert_eq!(names(), before);
}
