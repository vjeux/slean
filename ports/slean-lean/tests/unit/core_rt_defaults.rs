//! Unit tests of `src/core/rt/defaults.rs` (the crate's library has no unit-test target: spec 004
//! FR34).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::ProdApi as _;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::environment::ModuleDataApi as _;
use slean_lean::core::rt::defaults;
use slean_rt::lean::{LeanArray, LeanClosure, LeanMPZ, LeanMaxCtorTag, LeanString};

/// The first difference between Lean's value and the port's, compared structurally: the same
/// scalar, or the same kind of object with the same constructor tag, shape, scalar bytes and fields
/// (recursively), the same string, array elements or big number. A function of the port's stands
/// where Lean's side wrote "function".
#[allow(non_upper_case_globals)] // the tags have the names of Lean's C header
fn first_difference(path: &str, lean: &Obj, port: &Obj) -> Option<String> {
    let string = |o: &Obj| LString::cast_ref(o).as_str().to_string();
    match (lean.tag(), port.tag()) {
        (None, None) => (lean.unbox() != port.unbox())
            .then(|| format!("{path}: {:?} vs {:?}", lean.unbox(), port.unbox())),
        (Some(LeanString), Some(LeanClosure)) if string(lean) == "function" => None,
        (Some(a), Some(b)) if a != b => Some(format!("{path}: tag {a} vs {b}")),
        (Some(LeanString), Some(_)) => {
            let (a, b) = (string(lean), string(port));
            (a != b).then(|| format!("{path}: {a:?} vs {b:?}"))
        }
        (Some(LeanMPZ), Some(_)) => {
            (Nat::cast_ref(lean) != Nat::cast_ref(port)).then(|| format!("{path}: big numbers"))
        }
        (Some(LeanArray), Some(_)) => {
            let (a, b) = (LArray::<Obj>::cast_ref(lean), LArray::<Obj>::cast_ref(port));
            if a.len() != b.len() {
                return Some(format!("{path}: {} elements vs {}", a.len(), b.len()));
            }
            a.iter()
                .zip(b.iter())
                .enumerate()
                .find_map(|(i, (a, b))| first_difference(&format!("{path}[{i}]"), a, b))
        }
        (Some(t), Some(_)) if t <= LeanMaxCtorTag => {
            let (a, b) = (
                lean.ctor().expect("a constructor"),
                port.ctor().expect("a constructor"),
            );
            let bytes =
                |c: &lean_obj::Ctor<'_>| (0..c.scalar_size()).map(|o| c.u8(o)).collect::<Vec<_>>();
            if a.num_objs() != b.num_objs() || bytes(&a) != bytes(&b) {
                return Some(format!(
                    "{path}: {} fields and {:?} vs {} and {:?}",
                    a.num_objs(),
                    bytes(&a),
                    b.num_objs(),
                    bytes(&b)
                ));
            }
            (0..a.num_objs())
                .find_map(|i| first_difference(&format!("{path}.{i}"), a.field(i), b.field(i)))
        }
        (Some(t), None) => Some(format!("{path}: an object of tag {t} vs a scalar")),
        (None, Some(t)) => Some(format!("{path}: a scalar vs an object of tag {t}")),
        (Some(t), Some(_)) => Some(format!("{path}: objects of tag {t}, not compared")),
    }
}

/// spec 023 FR28: the `{}` contexts and states of `MetaM` and `TermElabM` the port's shared layer
/// builds equal, field by field, the ones stock Lean builds (it writes them to a module file). A
/// context with one field changed does not.
#[test]
fn the_empty_contexts_and_states_are_leans() {
    let Some(lean) = slean_test_env::stock_lean() else {
        return;
    };
    let file = std::env::temp_dir().join(format!("slean-defaults-{}.olean", std::process::id()));
    let out = std::process::Command::new(lean.join("bin").join("lean"))
        .args(["--run", "core_rt_defaults.lean"])
        .arg(&file)
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .output()
        .expect("stock Lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "stock Lean: {err}");
    let path = FilePath::mk(LString::new(file.to_str().expect("a path in UTF-8")));
    let data = slean_lean::env::module_data::read_module_data(&path);
    std::fs::remove_file(&file).expect("the module file");
    let data = data.unwrap_or_else(|_| panic!("{} is read", file.display()));
    let entries = data.fst().entries();
    let entries = LArray::<Obj>::cast_ref(entries.get(0).expect("one extension").snd().as_obj());
    let port = [
        ("Meta.Context", defaults::meta_context().into_obj()),
        ("Meta.State", defaults::meta_state().into_obj()),
        ("Term.Context", defaults::term_context().into_obj()),
        ("Term.State", defaults::term_state().into_obj()),
    ];
    assert_eq!(entries.len(), port.len() + 1);
    for ((name, port), lean) in port.iter().zip(entries.iter()) {
        assert_eq!(first_difference(name, lean, port), None);
    }
    let changed = first_difference("Meta.Context", entries.get(4).expect("changed"), &port[0].1);
    assert!(changed.is_some(), "a changed field goes unnoticed");
}
