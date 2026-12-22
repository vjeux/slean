//! Cheat checks of `slean repl` (spec 034 FR10): for the declarations a command made, also the ones
//! its environment does not hold (an `example`, a theorem taken out again: spec 033 FR12), the axioms
//! they depend on beyond Lean's standard ones (spec 033 FR8), the kernel's verdict on replaying
//! them (spec 033 FR9), and whether one rests on a `sorry` that no message reports (spec 033
//! FR10).

use super::{jstr, mk_obj};
use lean_obj::LArray;
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::environment::LeanEnvironment;
use slean_lean::env::claims::{Claim, judge};

/// The report of a command that turned `before` into `after` and made `claims`, given how many of
/// its messages are errors and whether one is a `sorry` warning: `{"declarations": […], "axioms":
/// […], "kernel": null or the kernel's error, "hiddenSorry": …}`.
pub fn report(
    before: &LeanEnvironment,
    after: &LeanEnvironment,
    claims: &[Claim],
    errors: usize,
    warned_sorry: bool,
) -> Json {
    let j = judge(before, after, claims, true);
    let strings = |v: Vec<String>| Json::arr(LArray::from_vec(v.iter().map(|s| jstr(s)).collect()));
    let mut declarations: Vec<String> = j
        .declarations
        .iter()
        .map(|n| {
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                .as_str()
                .to_string()
        })
        .collect();
    declarations.sort();
    mk_obj(vec![
        ("declarations", strings(declarations)),
        ("axioms", strings(j.axioms)),
        ("kernel", j.kernel.map_or_else(Json::null, |e| jstr(&e))),
        (
            "hiddenSorry",
            Json::bool(errors == 0 && !warned_sorry && j.sorry),
        ),
    ])
}
