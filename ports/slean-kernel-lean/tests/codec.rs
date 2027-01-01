//! `slean_kernel_lean::codec` on objects that Lean never makes, and a module file or unsafe code can.

use lean_obj::Nat;
use slean_kernel_lean::codec;
use slean_kernel_lean::names::Unfit;
use slean_term::{NatValue, Store, Terms as _};

/// spec 014 FR15, FR78: a number of Lean's is the number that its digits say, small below 2^64, so that one number is one number of a store. One in a form that Lean never makes is
/// another one to Lean: an object where Lean has a scalar, with zeros above its digits, or below 0. It's refused, and none of them is a variable or a count.
#[test]
fn a_number_in_a_form_that_lean_never_makes_is_refused() {
    let store = Store::new();
    let mut st = store.builder();
    for n in [0, 5, (1 << 63) - 1, 1 << 63, u64::MAX] {
        let got = codec::nat_value(&mut st, &Nat::from_u64(n));
        assert!(
            matches!(got, Ok(NatValue::Small(k)) if k == n),
            "{n}: {got:?}"
        );
    }
    match codec::nat_value(&mut st, &Nat::from_limbs(&[5, 7])) {
        Ok(NatValue::Big(n)) => assert_eq!(st.nat(n).limbs(), [5, 7]),
        other => panic!("{other:?}"),
    }
    let odd = [
        &[][..],
        &[5],
        &[(1 << 63) - 1],
        &[5, 0],
        &[u64::MAX, 0],
        &[5, 7, 0],
    ];
    for limbs in odd {
        let n = Nat::object_with(false, limbs);
        let got = codec::nat_value(&mut st, &n);
        assert!(matches!(got, Err(Unfit::AnotherForm)), "{limbs:?}: {got:?}");
        assert_eq!(codec::index(&n), None, "{limbs:?}");
    }
    for limbs in [&[5][..], &[5, 7]] {
        let got = codec::nat_value(&mut st, &Nat::object_with(true, limbs));
        assert!(
            matches!(got, Err(Unfit::NegativeNumber)),
            "{limbs:?}: {got:?}"
        );
    }
}
