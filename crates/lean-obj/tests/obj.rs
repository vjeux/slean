//! Tests of lean-obj's checked core (SAFETY.md section 3), on slean-rt alone.

use lean_obj::{LArray, LString, Obj, Value};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

#[test]
fn ctor_fields_and_scalars_are_checked() {
    let a = LString::new("a").into_obj();
    let b = Obj::boxed(7);
    let o = Obj::new_ctor(3, [a, b], 9)
        .u8(8, 42)
        .u64(0, 1 << 40)
        .finish();
    let c = o.ctor().expect("a constructor");
    assert_eq!((c.tag(), c.num_objs()), (3, 2));
    assert!(c.has_shape(2, 9));
    assert!(!c.has_shape(1, 0));
    assert_eq!(LString::cast_ref(c.field(0)).as_str(), "a");
    assert_eq!(c.field(1).unbox(), Some(7));
    assert_eq!((c.u8(8), c.u64(0)), (42, 1 << 40));
    assert!(Obj::boxed(1).ctor().is_none());
}

#[test]
#[should_panic(expected = "field 2 of a constructor with 2 fields")]
fn out_of_range_fields_panic() {
    let o = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(2)], 0).finish();
    let _ = o.ctor().unwrap().field(2);
}

#[test]
#[should_panic(expected = "scalar bytes")]
fn out_of_range_scalars_panic() {
    let o = Obj::new_ctor(0, [], 8).finish();
    let _ = o.ctor().unwrap().u64(8);
}

/// spec 003 FR4: constructors take exactly their arguments' references; make_mut copies a shared
/// object and leaves the other holder's value unchanged.
#[test]
fn make_mut_copies_shared_objects() {
    let s = LString::new("x").into_obj();
    let mut o = Obj::new_ctor(1, [s.clone(), Obj::boxed(0)], 0).finish();
    let shared = o.clone();
    o.make_mut().unwrap().set(1, Obj::boxed(5));
    assert_eq!(o.ctor().unwrap().field(1).unbox(), Some(5));
    assert_eq!(shared.ctor().unwrap().field(1).unbox(), Some(0));
    assert!(!o.ptr_eq(&shared));
    drop(shared);
    // Now exclusive: updated in place.
    let before = o.addr();
    o.make_mut().unwrap().set(1, Obj::boxed(6));
    assert_eq!(o.addr(), before);
    assert_eq!(LString::cast_ref(o.ctor().unwrap().field(0)).as_str(), "x");
    drop(o);
    // The string is still alive through `s`.
    assert_eq!(LString::cast_ref(&s).as_str(), "x");
}

#[test]
fn arrays_push_and_iterate() {
    let a: LArray<LString> = LArray::from_vec(vec![LString::new("p"), LString::new("q")]);
    assert_eq!(a.len(), 2);
    let v: Vec<&str> = a.iter().map(|s| s.as_str()).collect();
    assert_eq!(v, ["p", "q"]);
    assert!(a.get(2).is_none());
}
