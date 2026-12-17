//! Lean.Elab.ErrorUtils' safe port, on the examples of its Lean source's docstrings.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Value};
use lean_types::List;
use lean_types::lean::elab::error_utils::HasOxfordStrings;
use lean_types::prelude::*;
use slean_lean::elab::error_utils::*;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// spec 023 FR1: Nat.toOrdinal on its docstring's examples and the suffix rules.
#[test]
fn ordinals() {
    let o = |n: u64| to_ordinal(Nat::from_u64(n)).as_str().to_string();
    assert_eq!(o(0), "zeroth");
    assert_eq!(o(3), "third");
    assert_eq!(o(10), "tenth");
    assert_eq!(o(11), "11th");
    assert_eq!(o(12), "12th");
    assert_eq!(o(22), "22nd");
    assert_eq!(o(103), "103rd");
    assert_eq!(o(212), "212th");
    assert_eq!(o(1292), "1292nd");
    assert_eq!(o(1113), "1113th");
    let big = Nat::from_u64(u64::MAX)
        .mul(&Nat::from_u64(10))
        .add(&Nat::small(2));
    assert_eq!(to_ordinal(big).as_str(), "184467440737095516152nd");
}

fn strings(xs: &[&str]) -> List<LString> {
    List::from_vec(xs.iter().map(|s| LString::new(s)).collect())
}

/// spec 023 FR1: List.toOxford on its docstring's examples.
#[test]
fn oxford_lists() {
    let append = Closure::from_fn(2, |args: Vec<lean_obj::Obj>| {
        let a = LString::cast_ref(&args[0]).as_str().to_string();
        let b = LString::cast_ref(&args[1]).as_str().to_string();
        LString::new(&(a + &b)).into_obj()
    });
    let strs = HasOxfordStrings::mk(
        LString::new(""),
        LString::new(" and "),
        LString::new(", "),
        LString::new(", and "),
    );
    let ox = |xs: &[&str]| to_oxford(&append, &strs, &strings(xs)).as_str().to_string();
    assert_eq!(ox(&[]), "");
    assert_eq!(ox(&["eats"]), "eats");
    assert_eq!(ox(&["eats", "shoots"]), "eats and shoots");
    assert_eq!(
        ox(&["eats", "shoots", "leaves"]),
        "eats, shoots, and leaves"
    );
    assert_eq!(ox(&["a", "b", "c", "d"]), "a, b, c, and d");
}

/// spec 023 FR1: Nat.plural on its docstring's examples.
#[test]
fn plurals() {
    let wug = LString::new("wug");
    assert_eq!(
        plural(&Nat::small(1), &wug, &plural_string(&wug)).as_str(),
        "wug"
    );
    assert_eq!(
        plural(&Nat::small(2), &wug, &plural_string(&wug)).as_str(),
        "wugs"
    );
    assert_eq!(
        plural(&Nat::small(0), &LString::new("it"), &LString::new("they")).as_str(),
        "they"
    );
}
