//! Unit tests of `slean_lean::data::data::options`, how a port reads an option (spec 002 FR42).

use lean_obj::{LString, Nat};
use lean_types::Boxed;
use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
use lean_types::prelude::*;
use slean_lean::data::data::options::{empty, get, get_q, insert, is_on, marks, set_bool};

/// What is set counts, and else the default in the option's object; a value of another type is none.
#[test]
fn an_option_has_its_own_default() {
    let on = LeanOption::mk(slean_lean::lean_name!("a.flag"), Boxed::new(true));
    assert!(get(&empty(), &on));
    assert_eq!(get_q(&empty(), &on), None);
    let set = set_bool(empty(), slean_lean::lean_name!("a.flag"), false);
    assert!(!get(&set, &on));
    assert_eq!(get_q(&set, &on), Some(false));
    let number = insert(
        empty(),
        slean_lean::lean_name!("a.flag"),
        DataValue::of_nat(Nat::small(0)),
    );
    assert!(get(&number, &on));

    let limit = LeanOption::mk(slean_lean::lean_name!("a.limit"), Nat::from_u64(1 << 40));
    assert_eq!(get(&empty(), &limit), Nat::from_u64(1 << 40));
    let set = insert(
        empty(),
        slean_lean::lean_name!("a.limit"),
        DataValue::of_nat(Nat::small(0)),
    );
    assert_eq!(get(&set, &limit), Nat::small(0));
    let flag = set_bool(empty(), slean_lean::lean_name!("a.limit"), true);
    assert_eq!(get(&flag, &limit), Nat::from_u64(1 << 40));

    let file = LeanOption::mk(slean_lean::lean_name!("a.file"), LString::new("out"));
    assert_eq!(get(&empty(), &file).as_str(), "out");
    let set = insert(
        empty(),
        slean_lean::lean_name!("a.file"),
        DataValue::of_string(LString::new("")),
    );
    assert_eq!(get(&set, &file).as_str(), "");
}

/// A name without an option object is off where nothing sets it.
#[test]
fn a_mark_is_off_until_it_is_set() {
    assert!(!is_on(&empty(), &marks::TRACE_ELAB_REUSE));
    let set = |v| set_bool(empty(), marks::TRACE_ELAB_REUSE.name().clone(), v);
    assert!(is_on(&set(true), &marks::TRACE_ELAB_REUSE));
    assert!(!is_on(&set(false), &marks::TRACE_ELAB_REUSE));
    assert!(!is_on(&set(true), &marks::IN_PATTERN));
}
