//! `ShareCommon.shareCommon'` (`lean_sharecommon_quick`, spec 010 FR40): this binary links
//! slean-rt-core alone and builds its objects with the runtime's own allocator.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::sharecommon::lean_sharecommon_quick;

/// A constructor of tag `tag` over `fields`, with the scalar bytes `scalars`.
unsafe fn ctor(tag: u32, fields: &[*mut lean_object], scalars: &[u8]) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(tag, fields.len() as u32, scalars.len() as u32);
        for (i, &f) in fields.iter().enumerate() {
            lean_ctor_set(o, i as u32, f);
        }
        let base = (o as *mut u8).add(8 + 8 * fields.len());
        core::ptr::copy_nonoverlapping(scalars.as_ptr(), base, scalars.len());
        o
    }
}

/// The `i`-th field of `o`.
unsafe fn field(o: *mut lean_object, i: u32) -> *mut lean_object {
    unsafe { lean_ctor_get(o, i) }
}

/// spec 010 FR40: equal subterms of the input come out as one object, whatever their address,
/// while objects that differ in a tag, a field or a scalar byte stay apart; the input is unchanged.
#[test]
fn shares_equal_subterms_and_keeps_distinct_ones_apart() {
    // SAFETY: objects built and owned here; `lean_sharecommon_quick` borrows its argument.
    unsafe {
        // two separately allocated copies of `leaf(7)` (8 scalar bytes, like an `Expr` node's data)
        let leaf_a = ctor(1, &[lean_box(7)], &[1, 2, 3, 4, 5, 6, 7, 8]);
        let leaf_b = ctor(1, &[lean_box(7)], &[1, 2, 3, 4, 5, 6, 7, 8]);
        // the same fields, another scalar byte
        let leaf_c = ctor(1, &[lean_box(7)], &[1, 2, 3, 4, 5, 6, 7, 9]);
        // the same fields and scalars, another tag
        let leaf_d = ctor(2, &[lean_box(7)], &[1, 2, 3, 4, 5, 6, 7, 8]);
        // parents over the equal leaves are equal too, a level up
        let app_a = ctor(5, &[leaf_a, lean_box(0)], &[]);
        let app_b = ctor(5, &[leaf_b, lean_box(0)], &[]);
        let root = ctor(0, &[app_a, app_b, leaf_c, leaf_d], &[]);

        let r = lean_sharecommon_quick(root);
        assert!(r != root, "the input itself is not changed in place");
        assert_eq!(field(r, 0), field(r, 1), "equal parents become one object");
        let leaf = field(field(r, 0), 0);
        assert_ne!(leaf, field(r, 2), "a scalar byte keeps leaves apart");
        assert_ne!(leaf, field(r, 3), "a tag keeps leaves apart");
        assert_ne!(field(r, 2), field(r, 3));
        // the shared parent is referenced by both fields of the root, its leaf by that parent only
        assert_eq!(lean_internal_get_rc(field(r, 0)), 2);
        assert_eq!(lean_internal_get_rc(leaf), 1);
        // the input is untouched
        assert_eq!(field(root, 0), app_a);
        assert_eq!(field(root, 1), app_b);
        assert_eq!(field(app_b, 0), leaf_b);
        assert_eq!(lean_internal_get_rc(leaf_b), 1);
        lean_dec(r);
        lean_dec(root);
    }
}

/// spec 010 FR40: an input with a shared node (reached twice) and one whose children were already
/// shared gives the same result as a tree with the duplicates spelled out.
#[test]
fn a_dag_and_its_tree_share_to_the_same_shape() {
    // SAFETY: as above.
    unsafe {
        let leaf = ctor(1, &[lean_box(3)], &[0xaa; 3]);
        lean_inc(leaf);
        let dag = ctor(0, &[leaf, leaf], &[]);
        let tree = ctor(
            0,
            &[
                ctor(1, &[lean_box(3)], &[0xaa; 3]),
                ctor(1, &[lean_box(3)], &[0xaa; 3]),
            ],
            &[],
        );
        let rd = lean_sharecommon_quick(dag);
        let rt = lean_sharecommon_quick(tree);
        assert_eq!(field(rd, 0), field(rd, 1));
        assert_eq!(field(rt, 0), field(rt, 1));
        assert_eq!(lean_internal_get_rc(field(rd, 0)), 2);
        assert_eq!(lean_internal_get_rc(field(rt, 0)), 2);
        // odd-sized scalars (3 bytes) compare without their padding
        assert_eq!(
            *((field(rt, 0) as *const u8).add(16)),
            0xaa,
            "scalars are copied"
        );
        for o in [rd, rt, dag, tree] {
            lean_dec(o);
        }
    }
}
