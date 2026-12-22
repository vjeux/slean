//! Unit tests of `slean_lean::data::names`.

use lean_obj::Value as _;
use slean_lean::data::names::{name, name_dotted};

/// spec 010 FR24, spec 044 FR51: the name of a literal is made once a process, as the closed term compiled Lean makes it: one
/// object, never freed, for every thread that asks.
#[test]
fn a_literal_s_name_is_made_once_a_process() {
    let ask = || {
        let a = name(&["SleanTest", "OnceAProcess"]);
        let b = name_dotted("SleanTest.OnceAProcess");
        assert!(lean_obj::Persistent::of(&a).is_some() && a.as_obj().ptr_eq(b.as_obj()));
        a.as_obj().addr()
    };
    let here = ask();
    let there = std::thread::spawn(ask).join().expect("the test thread");
    assert_eq!(here, there);
    // a slice made at run time, at the address of another
    for part in ["A", "B"] {
        let parts = [part];
        let fresh = slean_lean::data::names::name_fresh(&parts);
        assert!(lean_types::externs::init::prelude::name_beq(
            &name(&parts),
            &fresh
        ));
    }
}
