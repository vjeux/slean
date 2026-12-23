//! Unit tests of `slean_lean::env::digest_of` (spec 011 FR32).

use lean_obj::{LArray, LString, Obj, Value as _};
use slean_lean::env::digest_of::*;

fn of(write: impl FnOnce(&mut DigestOf)) -> Digest {
    let mut d = DigestOf::default();
    write(&mut d);
    d.digest()
}

/// spec 011 FR32: equal values made apart have one digest, and no others do: not the same texts cut
/// elsewhere, nor two closures at one address.
#[test]
fn a_digest_is_that_of_one_list_of_values() {
    let texts = |t: &[&str]| of(|d| t.iter().for_each(|t| d.text(t)));
    assert_eq!(texts(&["ab", "c"]), texts(&["ab", "c"]));
    assert_ne!(texts(&["ab", "c"]), texts(&["a", "bc"]));
    assert_ne!(texts(&["ab"]), texts(&["ab", ""]));
    let value = |o: &Obj| of(|d| d.value(o));
    let text = |t: &str| LString::new(t).into_obj();
    let pair = |a, b| Obj::new_ctor(0, [a, b], 1).u8(0, 7).finish();
    assert_eq!(
        value(&pair(text("a"), Obj::boxed(3))),
        value(&pair(text("a"), Obj::boxed(3)))
    );
    let nested = pair(pair(text("a"), text("b")), text("c"));
    assert_ne!(
        value(&nested),
        value(&pair(text("a"), pair(text("b"), text("c"))))
    );
    let array = |a: &[&str]| {
        let a = a.iter().map(|t| text(t));
        a.fold(LArray::new(), |all, t| all.push(t)).into_obj()
    };
    assert_ne!(value(&array(&["a"])), value(&array(&["a", "a"])));
    assert_ne!(value(&array(&["a"])), value(&text("a")));
    let cell = lean_types::externs::init::system::st::prim_mk_ref::<Obj, _>(text("a")).into_obj();
    assert_ne!(value(&cell), value(&cell));
    // as deep as a name can be, and longer than what is handed on at once
    let deep = |first: &str| (0..200_000).fold(text(first), |o, _| pair(o, Obj::boxed(0)));
    assert_eq!(value(&deep("a")), value(&deep("a")));
    assert_ne!(value(&deep("a")), value(&deep("b")));
}
