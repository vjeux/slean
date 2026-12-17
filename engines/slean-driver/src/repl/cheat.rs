//! Cheat checks of `slean repl` (spec 034 FR10): for the declarations a command added, the axioms
//! they depend on beyond Lean's standard ones (spec 033 FR8), the kernel's verdict on replaying
//! them (spec 033 FR9), and whether one rests on a `sorry` that no message reports (spec 033
//! FR10).

use super::{jstr, mk_obj};
use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::s_map::SMapApi as _;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{KernelEnvironmentApi as _, LeanEnvironment};
use slean_rt::containers::HashMapExt as _;

/// Lean's standard axioms, and `sorryAx` (the `sorry` verdict, reported apart).
const STANDARD: [&str; 4] = ["propext", "Classical.choice", "Quot.sound", "sorryAx"];

fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// The report of a command that turned `before` into `after`, given how many of its messages are
/// errors and whether one is a `sorry` warning: `{"declarations": […], "axioms": […], "kernel":
/// null or the kernel's error, "hiddenSorry": …}`.
pub fn report(
    before: &LeanEnvironment,
    after: &LeanEnvironment,
    errors: usize,
    warned_sorry: bool,
) -> Json {
    let kbefore = slean_lean::env::environment::to_kernel_env(before.clone());
    let kafter = slean_lean::env::environment::to_kernel_env(after.clone());
    // The constants `after` holds beyond the imports that `before` does not.
    let mut added: Vec<(Name, ConstantInfo)> = slean_rt::containers::phash_map::raw::foldl(
        slean_rt::containers::const_map::ConstMapExt::local(kafter.constants()).as_obj(),
        vec![],
        |mut v, n, c| {
            v.push((Name::cast_ref(n).clone(), ConstantInfo::cast_ref(c).clone()));
            v
        },
    );
    added.retain(|(n, _)| !slean_lean::env::environment::contains(before.clone(), n.clone(), true));
    added.sort_by_key(|(n, _)| name_string(n));
    // `pure` for `collectAxioms`' continuation: the axioms themselves.
    let pure = lean_obj::closure::Closure::from_fn(2, |args| args[1].clone());
    let mut axioms = std::collections::BTreeSet::new();
    let mut sorry_ax = false;
    for (n, _) in &added {
        let r = slean_lean::env::collect_axioms::generic::collect_lam_0(
            slean_lean::env::collect_axioms::generic::INST_INHABITED_STATE
                .get()
                .clone(),
            n.clone().into_obj(),
            pure.clone().into_obj(),
            after.clone().into_obj(),
        );
        for a in LArray::<Name>::from_obj(r).iter() {
            let s = name_string(a);
            if s == "sorryAx" {
                sorry_ax = true;
            } else if !STANDARD.contains(&s.as_str()) {
                axioms.insert(s);
            }
        }
    }
    let new_constants = added.iter().fold(
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::empty(),
        |m, (n, c)| m.insert(n.clone(), c.clone()),
    );
    let kernel = match slean_lean::env::replay::kernel_replay(&new_constants, kbefore) {
        Ok(_) => Json::null(),
        Err(e) => jstr(slean_init::system::init::system::io_error::to_string(e).as_str()),
    };
    let strings = |v: Vec<String>| Json::arr(LArray::from_vec(v.iter().map(|s| jstr(s)).collect()));
    mk_obj(vec![
        (
            "declarations",
            strings(added.iter().map(|(n, _)| name_string(n)).collect()),
        ),
        ("axioms", strings(axioms.into_iter().collect())),
        ("kernel", kernel),
        (
            "hiddenSorry",
            Json::bool(errors == 0 && !warned_sorry && sorry_ax),
        ),
    ])
}
