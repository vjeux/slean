//! `slean_kernel_lean::codec` on objects that Lean never makes, and a module file or unsafe code can.

use lean_obj::{Int, Nat, Value as _, ffi};
use slean_kernel_lean::codec;
use slean_term::{NatValue, Store, Terms as _};

/// spec 014 FR15, FR95: a number of a module file can have zeros above its digits. It is the number that the digits say,
/// small below 2^64, so that one number is one number of a store; and a number below 0 is none.
#[test]
fn a_number_with_zeros_above_its_digits_is_that_number() {
    let object = |limbs: &[u64]| -> Nat {
        // SAFETY: a new object, owned.
        unsafe { ffi::from_raw(slean_rt::lean::alloc_mpz(false, limbs)) }
    };
    let store = Store::new();
    let mut st = store.builder();
    for (limbs, n) in [
        (&[5, 0][..], 5),
        (&[0, 0, 0], 0),
        (&[u64::MAX, 0], u64::MAX),
    ] {
        let got = codec::nat_value(&mut st, &object(limbs));
        assert!(
            matches!(got, Ok(NatValue::Small(k)) if k == n),
            "{limbs:?}: {got:?}"
        );
    }
    let long = codec::nat_value(&mut st, &object(&[5, 7, 0]));
    let same = codec::nat_value(&mut st, &Nat::from_limbs(&[5, 7]));
    match (long, same) {
        (Ok(NatValue::Big(a)), Ok(NatValue::Big(b))) => {
            assert_eq!(a, b);
            assert_eq!(st.nat(a).limbs(), [5, 7]);
        }
        other => panic!("{other:?}"),
    }
    let below = Nat::from_obj(Int::from_parts(true, &[5, 7]).into_obj());
    assert!(codec::nat_value(&mut st, &below).is_err());
}
