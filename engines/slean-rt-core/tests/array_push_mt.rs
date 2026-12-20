//! Pushing onto a multi-threaded array the caller holds alone (spec 010 FR53): this binary links
//! slean-rt-core alone and builds its objects with the runtime's own allocator.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::object::{lean_array_push, lean_mark_mt};

/// A one-field constructor holding `n`, single-threaded.
unsafe fn leaf(n: usize) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(o, 0, lean_box(n));
        o
    }
}

/// spec 010 FR53: a multi-threaded array with a count of -1 (an `IO.Ref`'s value taken out of a
/// shared reference) grows in place, as an exclusive one does, its new element marked
/// multi-threaded; past its capacity it moves to a larger multi-threaded array with its elements
/// (none retained again) and its linearity mark (as `lean_copy_expand_array` keeps it). One that another reference also holds is copied, and stays as it was.
/// Before, every push copied a multi-threaded array whole: a session's registries
/// (`persistentEnvExtensionsRef.modify (·.push ext)`) at each of its modules' registrations.
#[test]
fn a_multi_threaded_array_held_alone_grows_in_place() {
    // SAFETY: objects built and owned here; references are taken and released in pairs.
    unsafe {
        let a = lean_alloc_array(0, 2);
        let first = leaf(1);
        let a = lean_array_push(a, first);
        lean_mark_mt(a);
        assert_eq!(lean_internal_get_rc(a), -1);
        assert_eq!(lean_internal_get_rc(first), -1, "marked with its array");
        // room left: in place, the new element marked
        let second = leaf(2);
        let b = lean_array_push(a, second);
        assert_eq!(b, a, "grown in place");
        assert_eq!(lean_array_size(b), 2);
        assert!(
            lean_internal_get_rc(second) < 0,
            "the new element is multi-threaded"
        );
        // no room: a larger array, multi-threaded, its elements moved, its linearity mark kept
        lean_array_mark_linear_core(b);
        let third = leaf(3);
        let c = lean_array_push(b, third);
        assert!(lean_array_is_marked_linear(c), "the linearity mark kept");
        assert_eq!(lean_array_size(c), 3);
        assert!(lean_array_capacity(c) > 2);
        assert_eq!(
            lean_internal_get_rc(c),
            -1,
            "the larger array is multi-threaded"
        );
        assert_eq!(
            lean_internal_get_rc(first),
            -1,
            "an element moved, not retained"
        );
        assert_eq!(lean_array_get_core(c, 0), first);
        assert_eq!(lean_array_get_core(c, 2), third);
        // another reference: copied, the original left as it was
        lean_inc(c);
        let fourth = leaf(4);
        let d = lean_array_push(c, fourth);
        assert_ne!(d, c, "a shared array is copied");
        assert_eq!(lean_array_size(c), 3);
        assert_eq!(lean_array_size(d), 4);
        assert_eq!(
            lean_internal_get_rc(first),
            -2,
            "the copy retains each element"
        );
        lean_dec(d);
        lean_dec(c);
    }
}
